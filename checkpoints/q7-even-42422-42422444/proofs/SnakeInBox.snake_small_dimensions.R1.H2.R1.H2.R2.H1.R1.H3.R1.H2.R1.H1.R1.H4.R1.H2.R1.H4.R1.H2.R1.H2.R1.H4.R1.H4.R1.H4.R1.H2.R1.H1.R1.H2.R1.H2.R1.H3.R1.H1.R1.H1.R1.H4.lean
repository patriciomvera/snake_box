import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s40473 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3244397) (lf 82471157268502) (lf 2113542)) (node (lf 3691307015) (lf 7896044227642150830124) (lf 3691307015) (lf 3691307015)) (node (lf 119860459298954) (lf 91268122460196) (lf 119860459298954) (lf 119860459298954)) (node (lf 2040009) (lf 7748326142271943819276) (lf 2040009) (lf 2040009))) (node (node (lf 112710479093893) (lf 9297870661063897497616) (lf 9076707896060143026202) (lf 112710479093893)) (node (lf 11879702673) (lf 9371900852629469298742) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 17247928388) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979483) (lf 6124994650483552600078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1237015) (lf 8043618169236979400728) (lf 891803990382641190) (lf 1237015)) (node (lf 33539064487963) (lf 88519813791752) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061472918) (lf 9076437670186895654920) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 9076707889463073259534) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 8855419025868775440412) (lf 111058459639876) (lf 8043492070650799079562)) (node (lf 1564857) (lf 91262015512596) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 891787497708224520) (lf 8389369933) (lf 8389369933)) (node (lf 3227955) (lf 7785185300) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3228023) (lf 9224317875248083648534) (lf 4765048839)) (node (lf 12416524455) (lf 9371909854331165917228) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 141303753916452) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734767) (lf 7453232280287582666764) (lf 17114734767) (lf 17114734767))) (node (node (lf 43432789794823) (lf 7527109330774125920272) (lf 91266713174052) (lf 43432789794823)) (node (lf 33538661720085) (lf 9150566947541339553850) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327403610195) (lf 141300532674630) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727732084797) (lf 7748326143371455447054) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100615582834835) (lf 7526983236581629083676) (lf 9076707902657212792870) (lf 100615582834835)) (node (lf 1126004373065261210) (lf 141296639967244) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 675614713312362504) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 82467935666196) (lf 3162391) (lf 3162391))) (node (node (lf 121508719730829) (lf 7822230222052832739358) (lf 9076707920249398837318) (lf 121508719730829)) (node (lf 1459212463857270853) (lf 8657993748) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 9224281838754483224584) (lf 6376087631) (lf 6376087631)) (node (lf 3227973) (lf 1108000964973576212) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 747682205102555162) (lf 92919001391241)) (node (lf 7315234829) (lf 7822239241346715402292) (lf 7315234829) (lf 7315234829)) (node (lf 122609439695047) (lf 91267250044961) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675407239156768852) (lf 76973599129612) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1187857) (lf 7379400274593406222360) (lf 7785185316) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 9298239993616737894484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960776315090) (lf 1126010966175072330) (lf 120960776315090) (lf 120960776315090)) (node (lf 14093889002893308837950) (lf 747675608032788494) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 48929945346057) (lf 8043555121041219354652) (lf 7785185330) (lf 48929945346057)) (node (lf 16980091067) (lf 725164211931660302) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 7453178234893030866952) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440925) (lf 84670180179988) (lf 3440925) (lf 3440925))) (node (node (lf 87421577519247) (lf 8043681222930297585694) (lf 111058459918410) (lf 87421577519247)) (node (lf 117661570236615) (lf 88520753250326) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038111) (lf 7453124193896525578252) (lf 14967038111) (lf 14967038111)) (node (lf 3391821) (lf 9224065673668950442006) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 7526956208386795044880) (lf 891797393312874522) (lf 1155085)) (node (lf 11879702695) (lf 9371864822732938641460) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 115457378631730) (lf 5436448841) (lf 5436448841)) (node (lf 136905775308983) (lf 1125976880844734476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674566190327676371080) (lf 6715425574329711493144) (lf 1108000964973576228) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 1157502079175065608) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 630578717978099720) (lf 135804250415315) (lf 135804250415315)) (node (lf 3187075) (lf 891790796243107854) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 7527109337371195686940) (lf 1108000964973576242) (lf 50031738724379)) (node (lf 12819325111) (lf 78072573599758) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 747672309497905160) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162407) (lf 91266713174036) (lf 3162407) (lf 3162407))) (node (node (lf 1319069) (lf 7379508369780556333096) (lf 1319069) (lf 1319069)) (node (lf 14564270217) (lf 909815645750247450) (lf 14564270217) (lf 14564270217)) (node (lf 1810641) (lf 1125976880844013580) (lf 1810641) (lf 1810641)) (node (lf 3539287) (lf 747680008763654166) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 9799024772) (lf 3375473) (lf 7748524306153106620438) (lf 9799024772)) (node (lf 11678318759) (lf 9297996777246626889772) (lf 11678318759) (lf 11678318759)) (node (lf 59928820162635) (lf 108862456250404) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712081577) (lf 76969169682444) (lf 16712081577) (lf 16712081577))) (node (node (lf 7526974222789667537028) (lf 7527046280379342618640) (lf 9224317877447106904090) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 9298276005921082507318) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 909835987185123398) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702428837122097210) (lf 7453160223793056235534) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 30238247673863) (lf 9298059816646293913624) (lf 91267250290726) (lf 30238247673863)) (node (lf 67624193450035) (lf 1157503178955145228) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401673) (lf 74769206771720) (lf 5973401673) (lf 5973401673)) (node (lf 3326221) (lf 9076743918260092289038) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 9372026939125384740892) (lf 115456506216516) (lf 8043618172539877081226)) (node (lf 1548473) (lf 4563673108) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 74774575874056) (lf 14832853197) (lf 14832853197)) (node (lf 3522871) (lf 945864778902454292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133315338247) (lf 3408249) (lf 1107967979625021462) (lf 40133315338247)) (node (lf 163831125229612) (lf 9298276000423524368428) (lf 163831125229612) (lf 163831125229612)) (node (lf 990906280989769868) (lf 91270270042150) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17047617710) (lf 9224119711366920847372) (lf 17047617710) (lf 17047617710))) (node (node (lf 9961593105863934074886) (lf 7822320286348798918672) (lf 4563812388) (lf 9961593105863934074886)) (node (lf 12617973941) (lf 9372080998813587701818) (lf 12617973941) (lf 12617973941)) (node (lf 46734814781461) (lf 1157562556476244038) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366077) (lf 9224065669270903930894) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100615985488019) (lf 8043492070646436053020) (lf 9076743931454231822374) (lf 100615985488019)) (node (lf 1548349) (lf 1157540562351046668) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 7305586267904576503816) (lf 14564270233) (lf 14564270233)) (node (lf 3408153) (lf 82470620020756) (lf 3408153) (lf 3408153))) (node (node (lf 990895282853224588) (lf 8043600158137004769310) (lf 9076743949046417866822) (lf 990895282853224588)) (node (lf 1630279) (lf 725164212468531222) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 9224317867551502254088) (lf 8523604055) (lf 8523604055)) (node (lf 3211591) (lf 135247850012692) (lf 3211591) (lf 3211591)))) (node (node (node (lf 756688309946753156) (lf 3473789) (lf 747682207786909722) (lf 756688309946753156)) (node (lf 103365905588364) (lf 9371765743541136310324) (lf 103365905588364) (lf 103365905588364)) (node (lf 122609439694991) (lf 1107976776456257574) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523817079) (lf 891789699281633292) (lf 8523817079) (lf 8523817079))) (node (node (lf 26939175854089) (lf 6641539518842936737816) (lf 945864778902454308) (lf 26939175854089)) (node (lf 105015642742935) (lf 9372081014206750490710) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 141301337981010) (lf 1761367) (lf 1761367)) (node (lf 17114783935) (lf 747675610717143054) (lf 17114783935) (lf 17114783935))) (node (node (lf 84628054252200188107210760) (lf 7379481341585722294300) (lf 945864778902454322) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 747686058359308302) (lf 16980091053) (lf 16980091053)) (node (lf 104576584816600607743361050) (lf 9224065665972369047560) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3359007) (lf 108856349065236) (lf 3359007) (lf 3359007))) (node (node (lf 122606218043535) (lf 8043708244528061857822) (lf 1126010965705261130) (lf 122606218043535)) (node (lf 1646665) (lf 1125988427595989014) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 9076437672385918910476) (lf 778329) (lf 778329)) (node (lf 3539279) (lf 891795194289356822) (lf 3539279) (lf 3539279)))) (node (node (node (lf 42334217805837) (lf 6420169578360718196752) (lf 84670180524058) (lf 42334217805837)) (node (lf 11745419407) (lf 8043735278220454035508) (lf 11745419407) (lf 11745419407)) (node (lf 5436416017) (lf 137449758998578) (lf 5436416017) (lf 5436416017)) (node (lf 136356019486902) (lf 747675606019375118) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10403111059) (lf 7600869289869380583448) (lf 137447141638180) (lf 10403111059)) (node (lf 3825541145) (lf 725162012505718792) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 639585915219591176) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260675) (lf 78073110757390) (lf 3260675) (lf 3260675))) (node (node (lf 1270064576834273307) (lf 8043618171436002656284) (lf 137447141638194) (lf 1270064576834273307)) (node (lf 12819292319) (lf 88520216444942) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 747672312182259720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522857) (lf 4563812372) (lf 3522857) (lf 3522857))) (node (node (lf 160531650773029) (lf 9372026945722454507560) (lf 160531650773029) (lf 160531650773029)) (node (lf 1486237360290627659) (lf 1157540563290570778) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2105561) (lf 675616914483101708) (lf 2105561) (lf 2105561)) (node (lf 3318163) (lf 82467935895574) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1543577607) (lf 3482023) (lf 9224263832052555104278) (lf 1543577607)) (node (lf 31338833174565) (lf 9298077842039919706156) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625469003) (lf 115459526115364) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 945832893064970252) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980976582788) (lf 8043555114444149587984) (lf 1107970178648277018) (lf 7527046286980976582788)) (node (lf 168229171789875) (lf 7896125300132025040954) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410953375891) (lf 945864784204152902) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204578660539) (lf 9076473702282449567758) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 47830836371463) (lf 8043744270026546003992) (lf 7748524314949199642662) (lf 47830836371463)) (node (lf 8254873651) (lf 1157507577001721868) (lf 8254873651) (lf 8254873651)) (node (lf 8120901717) (lf 891787497707831304) (lf 8120901717) (lf 8120901717)) (node (lf 3440913) (lf 1125977980356362254) (lf 3440913) (lf 3440913))) (node (node (lf 51129237069845) (lf 6862963501421172195358) (lf 135247849947204) (lf 51129237069845)) (node (lf 1515697) (lf 108856349040660) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 7748524298456525225992) (lf 16980353237) (lf 16980353237)) (node (lf 3408193) (lf 1126008766681628692) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 891797393312612378) (lf 40133852274697)) (node (lf 19998916654) (lf 7896044228741662457902) (lf 19998916654) (lf 19998916654)) (node (lf 43435743043599) (lf 91268122705958) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706608) (lf 945832893065084940) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 113810124972175) (lf 7600977371862391160848) (lf 7248166948) (lf 113810124972175)) (node (lf 12617973941) (lf 9298140910026889052236) (lf 12617973941) (lf 12617973941)) (node (lf 64327672045637) (lf 111061479817290) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067049149) (lf 891790796242845710) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 963857191877664914) (lf 9371657643955939688476) (lf 1125991174495895590) (lf 963857191877664914)) (node (lf 8389107771) (lf 141296640360460) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 675614718681071624) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522841) (lf 84664811470868) (lf 3522841) (lf 3522841))) (node (node (lf 52228882915351) (lf 7527109338470707314718) (lf 1126008766681940038) (lf 52228882915351)) (node (lf 47833655336967) (lf 88520752775190) (lf 47833655336967) (lf 47833655336967)) (node (lf 8523603999) (lf 639588114242846732) (lf 8523603999) (lf 8523603999)) (node (lf 3490121) (lf 693636809342795798) (lf 3490121) (lf 3490121)))) (node (node (node (lf 900812294652559497) (lf 3383707) (lf 84666959151130) (lf 900812294652559497)) (node (lf 12617883788) (lf 8043618184630142189620) (lf 12617883788) (lf 12617883788)) (node (lf 13893165199) (lf 108862456250418) (lf 13893165199) (lf 13893165199)) (node (lf 66528440148023) (lf 9076707888363561631756) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82208726765350394861289480) (lf 9297870665461944008728) (lf 1126008766681628708) (lf 82208726765350394861289480)) (node (lf 1107989974287311014) (lf 9372081028500401651824) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232641470487) (lf 137449758998636) (lf 52232641470487) (lf 52232641470487)) (node (lf 1056893) (lf 78069889384462) (lf 1056893) (lf 1056893))) (node (node (lf 828750302635278472) (lf 6862999529118679597084) (lf 1126008766681628722) (lf 828750302635278472)) (node (lf 4228341807) (lf 141296774037518) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 891787497707962376) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490079) (lf 7784923156) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843104910) (lf 8855419026968287068190) (lf 1126015363751772242) (lf 8191210140627843104910)) (node (lf 44535120437257) (lf 747682209196195866) (lf 44535120437257) (lf 44535120437257)) (node (lf 1056857) (lf 747674506507747340) (lf 1056857) (lf 1056857)) (node (lf 3277139) (lf 82471157006358) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1207006484530167821) (lf 7822122127965194256400) (lf 7748524308352129875994) (lf 1207006484530167821)) (node (lf 3288719377) (lf 9371900851529957670964) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 141300532297796) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393817) (lf 909805195020632078) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 29139004497941) (lf 8855247886883911794712) (lf 91264028917798) (lf 29139004497941)) (node (lf 12416639145) (lf 74770146402312) (lf 12416639145) (lf 12416639145)) (node (lf 118211661586583) (lf 6124958618387998687240) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 7748524301755060109326) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 9371783744745506291740) (lf 909835981346619460) (lf 102815008792731)) (node (lf 17114325151) (lf 1125988427059118094) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 74771354501128) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 7248166932) (lf 3260715) (lf 3260715))) (node (node (lf 25841275035655) (lf 7822230229749414133804) (lf 25841275035655) (lf 25841275035655)) (node (lf 181425459019851) (lf 88521021751322) (lf 181425459019851) (lf 181425459019851)) (node (lf 9445732885817342951584) (lf 675616917167456268) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440993) (lf 82470620250134) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 2617368583) (lf 3277173) (lf 9076707893861119770646) (lf 2617368583)) (node (lf 10920724719606218145800) (lf 8855392013067104190508) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59929625468997) (lf 10805477412) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639378441600868396) (lf 1125976880844144652) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 25840603766799) (lf 7527055287578597376016) (lf 91264028819492) (lf 25840603766799)) (node (lf 33538661834789) (lf 8043708259921224646714) (lf 33538661834789) (lf 33538661834789)) (node (lf 119860996235410) (lf 108862456561734) (lf 119860996235410) (lf 119860996235410)) (node (lf 138555311210682) (lf 693632411296284686) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 10256777031044749778950) (lf 6420178592157042720796) (lf 9224263840848648126502) (lf 10256777031044749778950)) (node (lf 138001394393243) (lf 141296639705100) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 74774575480840) (lf 8120901657) (lf 8120901657)) (node (lf 3178773) (lf 693636807732150292) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736230924) (lf 8043564129339985739806) (lf 1126035154961088580) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 115459526115348) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 9224263824355973709832) (lf 16980353181) (lf 16980353181)) (node (lf 3522881) (lf 1107996566926999572) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205152083120300038) (lf 3244411) (lf 84670180261914) (lf 9740205152083120300038)) (node (lf 4094009381) (lf 9372026949020989390894) (lf 4094009381) (lf 4094009381)) (node (lf 14027448523) (lf 1157536166049300518) (lf 14027448523) (lf 14027448523)) (node (lf 68727597867093) (lf 1125976880844259340) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927828394321764490) (lf 5829873772398985314328) (lf 108856349327396) (lf 927828394321764490)) (node (lf 30239992635415) (lf 9372081008709192351820) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 1107996569813041226) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 78073110495246) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 6641602571436743295004) (lf 108856349327410) (lf 1253401)) (node (lf 4094009373) (lf 88520215658510) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 6125012661583527231496) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 891797393312530452) (lf 3293467) (lf 3293467))) (node (node (lf 52228882882575) (lf 8855274911780210950174) (lf 945866979670638666) (lf 52228882882575)) (node (lf 5302181895) (lf 891795194289332246) (lf 5302181895) (lf 5302181895)) (node (lf 17114587355) (lf 6124958620587021942796) (lf 17114587355) (lf 17114587355)) (node (lf 3244363) (lf 7748326147769501958166) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10403045515) (lf 3539327) (lf 84669643505690) (lf 10403045515)) (node (lf 3154436111) (lf 8043681235024925491252) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 111059332055090) (lf 5436465229) (lf 5436465229)) (node (lf 7986667575) (lf 9076743917160580661260) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849055752) (lf 7527046284777389129752) (lf 1107996566926999588) (lf 82209907429036952849055752)) (node (lf 1107989974220062870) (lf 88521021857818) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426780905495) (lf 1126035154961088545) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105597) (lf 78072573739022) (lf 2105597) (lf 2105597))) (node (node (lf 972878685320454280) (lf 6863008536317934354460) (lf 1107996566926999602) (lf 972878685320454280)) (node (lf 8523341879) (lf 909815644944941070) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066907) (lf 74774575611912) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 91264028819476) (lf 3227941) (lf 3227941))) (node (node (lf 270365) (lf 9298239963929923944478) (lf 1126035154961088620) (lf 270365)) (node (lf 14027399367) (lf 88521021358106) (lf 14027399367) (lf 14027399367)) (node (lf 1827025) (lf 909804095509004300) (lf 1827025) (lf 1827025)) (node (lf 3424597) (lf 747680006079299606) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112709673787525) (lf 6862900443329807499280) (lf 9224263834251578359834) (lf 112709673787525)) (node (lf 3288670225) (lf 9371846809433940754486) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 10805411908) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070710125068344) (lf 1107963581577723918) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1243022086335823893) (lf 7379517368183718068248) (lf 91266713272358) (lf 1243022086335823893)) (node (lf 12416524441) (lf 141296371531784) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 7453124191697502322696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3514795) (lf 9224263827654508593166) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558603) (lf 8043699236229295472668) (lf 1107994367903711300) (lf 102814874558603)) (node (lf 499769) (lf 88521021014036) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 74774038855688) (lf 6241869853) (lf 6241869853)) (node (lf 3457327) (lf 108856349327380) (lf 3457327) (lf 3457327))) (node (node (lf 2751782919) (lf 9150404810258172526636) (lf 2751782919) (lf 2751782919)) (node (lf 120410416439435) (lf 1125988427864424474) (lf 120410416439435) (lf 120410416439435)) (node (lf 196820500791334) (lf 6125012663782550487052) (lf 196820500791334) (lf 196820500791334)) (node (lf 3539297) (lf 891795194289618966) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 1138821) (lf 3309933) (lf 1107967979624628246) (lf 1138821)) (node (lf 10846928735012546469894) (lf 8043618180232095678508) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 119860593516682) (lf 10804936740) (lf 119860593516682) (lf 119860593516682)) (node (lf 2039977) (lf 693631315676971020) (lf 2039977) (lf 2039977))) (node (node (lf 112711552835717) (lf 6420241635954756255760) (lf 945840591391571994) (lf 112711552835717)) (node (lf 11879686289) (lf 9150566945342316298294) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846528083) (lf 137449758998596) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979451) (lf 675618012786769934) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 17044108140551) (lf 7822320290746845429784) (lf 909818389160558630) (lf 17044108140551)) (node (lf 8254890043) (lf 141296371925000) (lf 8254890043) (lf 8254890043)) (node (lf 9076798001593970114710) (lf 9224011622776840503304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 9224281842053018107918) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263826) (lf 9150566931048665137180) (lf 1107996566926999620) (lf 8043618172539944263826)) (node (lf 1564849) (lf 91270269943828) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 909801896486141960) (lf 6241755165) (lf 6241755165)) (node (lf 3277107) (lf 135247849619476) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3252619) (lf 82471157596182) (lf 1122313)) (node (lf 11342766217) (lf 9150666019036560490540) (lf 11342766217) (lf 11342766217)) (node (lf 120960239378634) (lf 137449758998564) (lf 120960239378634) (lf 120960239378634)) (node (lf 16174932143) (lf 7748380185467472363532) (lf 16174932143) (lf 16174932143))) (node (node (lf 43433863667727) (lf 7822257235954015617040) (lf 91267250044964) (lf 43433863667727)) (node (lf 64325524299813) (lf 9298140900131284402234) (lf 64325524299813) (lf 64325524299813)) (node (lf 51132995625029) (lf 1157560357452955718) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727732019293) (lf 693632415188598798) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 118207768879251) (lf 7600770212876601507868) (lf 9224281855247157641254) (lf 118207768879251)) (node (lf 1126004373065261210) (lf 891801246301208588) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 6124994647185017716744) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 891795194289242132) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413228684) (lf 7896017198347805163550) (lf 9224281872839343685702) (lf 846764701413228684)) (node (lf 178125984563269) (lf 17247928340) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604059) (lf 945830695786921992) (lf 8523604059) (lf 8523604059)) (node (lf 3260741) (lf 1126015363751493652) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 7305658335394219212826) (lf 110511187435657)) (node (lf 59926672416805) (lf 7896026217641687826484) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 91270270582822) (lf 13893198023) (lf 13893198023)) (node (lf 1675405039931916340) (lf 1125976880844406796) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 9346855575561) (lf 7526974227183351070744) (lf 135247849619492) (lf 9346855575561)) (node (lf 101717107859607) (lf 9372026969911710318676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14497259730) (lf 1157562556744679498) (lf 14497259730) (lf 14497259730)) (node (lf 17114816759) (lf 7305658328797149446158) (lf 17114816759) (lf 17114816759))) (node (node (lf 48929945329673) (lf 9297933718055750565916) (lf 135247849619506) (lf 48929945329673)) (node (lf 12685058221) (lf 1157509776159227918) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 693629116653715464) (lf 67626072629275) (lf 67626072629275)) (node (lf 3473693) (lf 91262015537172) (lf 3473693) (lf 3473693))) (node (node (lf 105014032031887) (lf 7600977379558972555294) (lf 1107996566927278154) (lf 105014032031887)) (node (lf 13826064583) (lf 141297311383574) (lf 13826064583) (lf 13826064583)) (node (lf 17114587343) (lf 7748272099076415275020) (lf 17114587343) (lf 17114587343)) (node (lf 3457357) (lf 747680004066017302) (lf 3457357) (lf 3457357)))) (node (node (node (lf 24740957921293) (lf 7822104113566684741648) (lf 909811792090791962) (lf 24740957921293)) (node (lf 11879702671) (lf 7822347327737772490804) (lf 11879702671) (lf 11879702671)) (node (lf 7583965261) (lf 17247862834) (lf 7583965261) (lf 7583965261)) (node (lf 140204310192311) (lf 675618010907705358) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850316) (lf 6862999526919656341528) (lf 1126015363751493668) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 725157614459142152) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 630578719186059272) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 909805195021025294) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 7600896313666168111132) (lf 1126015363751493682) (lf 50031738740763)) (node (lf 12819325103) (lf 88520216379406) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 7305658325498614562824) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211559) (lf 91267250044948) (lf 3211559) (lf 3211559))) (node (node (lf 1319065) (lf 7822230227550390878248) (lf 1319065) (lf 1319065)) (node (lf 972891882211819656) (lf 945840589646340122) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105565) (lf 5682272791614206427148) (lf 2105565) (lf 2105565)) (node (lf 3359067) (lf 747680009300525078) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 9463472261) (lf 3408241) (lf 891795196839772182) (lf 9463472261)) (node (lf 12215189671) (lf 7896125292435443646508) (lf 12215189671) (lf 12215189671)) (node (lf 51132458688581) (lf 141300532297764) (lf 51132458688581) (lf 51132458688581)) (node (lf 16174882985) (lf 76970377641996) (lf 16174882985) (lf 16174882985))) (node (node (lf 7527046280383705464964) (lf 7600833256674315042832) (lf 84670180851738) (lf 7527046280383705464964)) (node (lf 32439284441139) (lf 9372062982216054931510) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 909835985037639750) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702429936633724986) (lf 7748308128972945932302) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 47830433718279) (lf 9371846792941266337816) (lf 1107976775717650470) (lf 47830433718279)) (node (lf 4228341787) (lf 88520081440780) (lf 4228341787) (lf 4228341787)) (node (lf 8120901719) (lf 747672307484491784) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 9224317870850037137422) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 9372080982320913285148) (lf 1108000964973576260) (lf 1286173)) (node (lf 1548465) (lf 10805084180) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 1107960283043233800) (lf 16980353243) (lf 16980353243)) (node (lf 3359035) (lf 108858899480596) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666164743) (lf 3424633) (lf 747682203089272858) (lf 22541666164743)) (node (lf 163831125229612) (lf 9372062976718496792620) (lf 163831125229612) (lf 163831125229612)) (node (lf 120960038027404) (lf 91268122558502) (lf 120960038027404) (lf 120960038027404)) (node (lf 16107815086) (lf 76970377756684) (lf 16107815086) (lf 16107815086))) (node (node (lf 9961593105864873598982) (lf 7896107262643771342864) (lf 108856349179940) (lf 9961593105864873598982)) (node (lf 12617973941) (lf 9372026963314640552008) (lf 12617973941) (lf 12617973941)) (node (lf 64327135158293) (lf 945866983227408458) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 747675606019506190) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118208171532435) (lf 8855148809891132719132) (lf 9224317884044176670758) (lf 118208171532435)) (node (lf 4094124085) (lf 88520082161676) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 7453160220494521352200) (lf 16711884953) (lf 16711884953)) (node (lf 3424537) (lf 82471156891668) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 9297978755151535980574) (lf 9224317901636362715206) (lf 1302559)) (node (lf 5302198343) (lf 88520752660502) (lf 5302198343) (lf 5302198343)) (node (lf 6376054815) (lf 74774576201736) (lf 6376054815) (lf 6376054815)) (node (lf 3342663) (lf 137447141703700) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900803498022609028) (lf 3506557) (lf 747682208323780634) (lf 900803498022609028)) (node (lf 12617908397) (lf 7379535397975390371892) (lf 12617908397) (lf 12617908397)) (node (lf 13893197967) (lf 1125991177113255974) (lf 13893197967) (lf 13893197967)) (node (lf 69827109511255) (lf 891789699818504204) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 44531361898505) (lf 6862900447727854010392) (lf 108858899480612) (lf 44531361898505)) (node (lf 135802505322663) (lf 9372026973210245202010) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587207) (lf 1157562557281550418) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445881521099733975230) (lf 747675611254013966) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84628054252200188107194376) (lf 7527055294175667142684) (lf 108858899480626) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 78068681285646) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 747672307484622856) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408159) (lf 111055640756244) (lf 3408159) (lf 3408159))) (node (node (lf 7010483411371519295630) (lf 9298086841542593069086) (lf 9224480033421971603530) (lf 7010483411371519295630)) (node (lf 44535120453701) (lf 88521021095962) (lf 44535120453701) (lf 44535120453701)) (node (lf 778321) (lf 9224011624975863758860) (lf 778321) (lf 778321)) (node (lf 3162451) (lf 909809593067274262) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1206988891270283277) (lf 6862891436130552741904) (lf 1107970178647883802) (lf 1206988891270283277)) (node (lf 12819226767) (lf 8855392017465150701620) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 141304022384690) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371592886) (lf 78068681179150) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14161207443) (lf 7822230218754297856024) (lf 135247850012708) (lf 14161207443)) (node (lf 8120639529) (lf 725164211529007112) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 5534662808028219293704) (lf 135804653068499) (lf 135804653068499)) (node (lf 3293443) (lf 1107963581578117134) (lf 3293443) (lf 3293443))) (node (node (lf 1270064576834289691) (lf 8855274910680699322396) (lf 135247850012722) (lf 1270064576834289691)) (node (lf 17114325175) (lf 141296774578190) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 747672312719130632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 108856349179924) (lf 3162411) (lf 3162411))) (node (node (lf 160532187643941) (lf 9372080988917983051816) (lf 160532187643941) (lf 160532187643941)) (node (lf 1486237360290627659) (lf 84669643366426) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1777825) (lf 7305586270103599759372) (lf 1777825) (lf 1777825)) (node (lf 3342687) (lf 891795194289471510) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 2617319431) (lf 3506545) (lf 7748542320551616135190) (lf 2617319431)) (node (lf 22542605918217) (lf 9371864818334892130348) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 141301337702436) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 76973061996556) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 9150359758868735950864) (lf 1125984577426194458) (lf 1171471)) (node (lf 168229171806259) (lf 8043699252721969889338) (lf 168229171806259) (lf 168229171806259)) (node (lf 119861130461395) (lf 945864782056669254) (lf 119861130461395) (lf 119861130461395)) (node (lf 139654890217690) (lf 9224047654872394416142) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 47832447049751) (lf 9372026936926361485336) (lf 891803992932794406) (lf 47832447049751)) (node (lf 67623924949019) (lf 725164211797442572) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 909801896485748744) (lf 5973385241) (lf 5973385241)) (node (lf 3457297) (lf 1107963581578510350) (lf 3457297) (lf 3457297))) (node (node (lf 85837127537679366701088780) (lf 7527046288075924013086) (lf 137447141638212) (lf 85837127537679366701088780)) (node (lf 1515681) (lf 108862456250388) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 891787500258377736) (lf 14832803997) (lf 14832803997)) (node (lf 3440961) (lf 945866977925742612) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 909811792090529818) (lf 40134926016521)) (node (lf 1417261) (lf 8043618181331607306286) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720623630) (lf 141298384797734) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1657395039200477232) (lf 76973062111244) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 113811198713999) (lf 9298077826646756917264) (lf 7785037860) (lf 113811198713999)) (node (lf 1499191) (lf 9298239989218691383372) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 141300801044554) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754468946140) (lf 909805195020763150) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 963870386017198226) (lf 6862945485923151052828) (lf 1107976775718043686) (lf 963870386017198226)) (node (lf 4094074925) (lf 1107974028415385612) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278171) (lf 9076473698983914684424) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195163) (lf 747682203089190932) (lf 3195163) (lf 3195163))) (node (node (lf 34636696870927) (lf 7600896314765679738910) (lf 1107994367904088134) (lf 34636696870927)) (node (lf 4899528711) (lf 82472029536278) (lf 4899528711) (lf 4899528711)) (node (lf 105785658223678075989245982) (lf 5534662810227242549260) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3539273) (lf 693636810550755350) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9597722763) (lf 3441023) (lf 891797393312727066) (lf 9597722763)) (node (lf 103365905588364) (lf 9150422829054728552500) (lf 103365905588364) (lf 103365905588364)) (node (lf 14966972559) (lf 108860308766770) (lf 14966972559) (lf 14966972559)) (node (lf 8523800663) (lf 9224281840953506480140) (lf 8523800663) (lf 8523800663))) (node (node (lf 82209907356971112272592904) (lf 6641584554839210524696) (lf 945866977925742628) (lf 82209907356971112272592904)) (node (lf 1107989974287310998) (lf 9372081032898448162936) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003847) (lf 141304022384748) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056889) (lf 891790796242960398) (lf 1056889) (lf 1056889))) (node (node (lf 972865490711134344) (lf 7379508363183486566428) (lf 945866977925742642) (lf 972865490711134344)) (node (lf 4228341791) (lf 88520216051726) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139035) (lf 909801896485879816) (lf 138003542139035) (lf 138003542139035)) (node (lf 3522847) (lf 135247849357332) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627843072142) (lf 9150566932148176764958) (lf 9224480037820018114642) (lf 8191210140627843072142)) (node (lf 12101460469257547055112) (lf 88521021210650) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 106390194915959185433296928) (lf 76969169551372) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293523) (lf 1107967979624366102) (lf 3293523) (lf 3293523)))) (node (node (node (lf 86321394720907) (lf 8043483056850111528976) (lf 891797395863027738) (lf 86321394720907)) (node (lf 7583703087) (lf 9372026952319524274228) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 111061479538756) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393785) (lf 945833992576466958) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190542357) (lf 9150395792063801491480) (lf 891803990382493734) (lf 46731190542357)) (node (lf 12416639129) (lf 88519813251080) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 639585917232857096) (lf 135804116164759) (lf 135804116164759)) (node (lf 3416479) (lf 891790798793261070) (lf 3416479) (lf 3416479))) (node (node (lf 120407194837147) (lf 7822320292945868685340) (lf 945864778902454340) (lf 120407194837147)) (node (lf 516157) (lf 1157562552718147598) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 891787497708077064) (lf 6241869909) (lf 6241869909)) (node (lf 3309867) (lf 7785037844) (lf 3309867) (lf 3309867))) (node (node (lf 3154452519) (lf 7896017206044386557996) (lf 3154452519) (lf 3154452519)) (node (lf 120410416455883) (lf 1107970178647597082) (lf 120410416455883) (lf 120410416455883)) (node (lf 974919) (lf 675616917704327180) (lf 974919) (lf 974919)) (node (lf 3473761) (lf 82471157121046) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 4764852231) (lf 3309941) (lf 9224281846451064619030) (lf 4764852231)) (node (lf 97318121824393) (lf 8043744281021662281772) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551661581) (lf 17247928356) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639371844329504812) (lf 747674507313201164) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43432789811215) (lf 7822230214356251344912) (lf 891803990382395428) (lf 43432789811215)) (node (lf 29140480991253) (lf 9298113878533520130106) (lf 29140480991253) (lf 29140480991253)) (node (lf 119861130453138) (lf 108860309078086) (lf 119861130453138) (lf 119861130453138)) (node (lf 139654822838458) (lf 693632412504244238) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 10256777044238889312262) (lf 6641539521041959993372) (lf 7748542329347709157414) (lf 10256777044238889312262)) (node (lf 138001528610971) (lf 747686058225090572) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 1107960283042840584) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 82465788182548) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186381) (lf 9297942726354516951070) (lf 7748542346939895201862) (lf 103914386186381)) (node (lf 2105505) (lf 10805411860) (lf 2105505) (lf 2105505)) (node (lf 9298154428528259072156) (lf 7748542312855034740744) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3547567) (lf 1126010965704917012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083657170950) (lf 3277179) (lf 1107970178647621658) (lf 9740205152083657170950)) (node (lf 3020201997) (lf 7379517383576880857140) (lf 3020201997) (lf 3020201997)) (node (lf 14027448519) (lf 945847186716147745) (lf 14027448519) (lf 14027448519)) (node (lf 68727597867061) (lf 891789696731480076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837190414786698) (lf 6346382606463792283672) (lf 111055641018404) (lf 927837190414786698)) (node (lf 65424633258023) (lf 9372026966613175435342) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400518164) (lf 1157560357721391178) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093889002893577470014) (lf 1107963581577854990) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 13745439023113) (lf 6862963500321660567580) (lf 111055641018418) (lf 13745439023113)) (node (lf 8389107741) (lf 141296773791758) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 693629112761401352) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326235) (lf 909811792090447892) (lf 3326235) (lf 3326235))) (node (node (lf 86441664369572614550798358) (lf 9150422816960100646942) (lf 945866980207509578) (lf 86441664369572614550798358)) (node (lf 5839052807) (lf 891795198249058326) (lf 5839052807) (lf 5839052807)) (node (lf 14967070879) (lf 639588116256112652) (lf 14967070879) (lf 14967070879)) (node (lf 3260747) (lf 693636813235109910) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624270987) (lf 6346364587667236257808) (lf 84670180376602) (lf 13624270987)) (node (lf 4228243471) (lf 9150485879449511854132) (lf 4228243471) (lf 4228243471)) (node (lf 5436465225) (lf 141300800766002) (lf 5436465225) (lf 5436465225)) (node (lf 13798732086666477617206) (lf 9224317869750525509644) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 79724190736521) (lf 9150359763266782461976) (lf 1126010965704917028) (lf 79724190736521)) (node (lf 1515577) (lf 141298384551969) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 1126035155430883446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105593) (lf 78073110609934) (lf 2105593) (lf 2105593))) (node (node (lf 1269787) (lf 7379517370382741323804) (lf 1126010965704917042) (lf 1269787)) (node (lf 4228243487) (lf 1157536164438687758) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 1107960283042971656) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260709) (lf 891803990382395412) (lf 3260709) (lf 3260709))) (node (node (lf 270361) (lf 9372026940224896368670) (lf 1126035154961088628) (lf 270361)) (node (lf 14564270279) (lf 891797393312587802) (lf 14564270279) (lf 14564270279)) (node (lf 2105567) (lf 945832893064839180) (lf 2105567) (lf 2105567)) (node (lf 3473749) (lf 7305658333195195957270) (lf 3473749) (lf 3473749)))) (node (node (node (lf 95118293082253) (lf 7379409277394614468624) (lf 7748542322750639390746) (lf 95118293082253)) (node (lf 7583703081) (lf 9150503894947532996662) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 8657928260) (lf 16174948497) (lf 16174948497)) (node (lf 16712130777) (lf 1125977980355641358) (lf 16712130777) (lf 16712130777))) (node (node (lf 1243039678521868309) (lf 9371765728147973521432) (lf 91267250143270) (lf 1243039678521868309)) (node (lf 16711622809) (lf 891801246032773128) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 7748272096877392019464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3547567) (lf 7748542316153569624078) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 8043708243428550230044) (lf 1126008766681628740) (lf 120407194820755)) (node (lf 466993) (lf 141297579147284) (lf 466993) (lf 466993)) (node (lf 6241820749) (lf 74774575726600) (lf 6241820749) (lf 6241820749)) (node (lf 3522863) (lf 111055641018388) (lf 3522863) (lf 3522863))) (node (node (lf 30239724199943) (lf 9371765739143089799212) (lf 30239724199943) (lf 30239724199943)) (node (lf 119860593524939) (lf 1157562553523453978) (lf 119860593524939) (lf 119860593524939)) (node (lf 2040049) (lf 693631311784656908) (lf 2040049) (lf 2040049)) (node (lf 3359079) (lf 909809593067536406) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 1204357) (lf 3342701) (lf 1125982378402545686) (lf 1204357)) (node (lf 100617059377319) (lf 8855274919476792344620) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 10805084196) (lf 1679437) (lf 1679437)) (node (lf 1646761) (lf 693631316213841932) (lf 1646761) (lf 1646761))) (node (node (lf 112711552966797) (lf 6641602564839673528336) (lf 945840591928442906) (lf 112711552966797)) (node (lf 11879653521) (lf 9150666024534118629430) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 141304022384708) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727731871803) (lf 675618013994729486) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 30238650343447) (lf 7896107267041817853976) (lf 945847186716393510) (lf 30238650343447)) (node (lf 4228341811) (lf 1125988426656464904) (lf 4228341811) (lf 4228341811)) (node (lf 1777753) (lf 675614712372822024) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 945833994321805326) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539944263818) (lf 9298140883638609985564) (lf 1126010965704917060) (lf 8043618172539944263818)) (node (lf 1564833) (lf 141298384551956) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 945830694041976840) (lf 8389369885) (lf 8389369885)) (node (lf 3309875) (lf 137447141310484) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271623) (lf 3277175) (lf 1107967979624955926) (lf 13745036271623)) (node (lf 828759099802173576) (lf 9298239971626505338924) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 990906280989769868) (lf 141304022384676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114456239) (lf 747674511205515276) (lf 17114456239) (lf 17114456239))) (node (node (lf 9961448981879765196806) (lf 7896044212248988041232) (lf 1107976775717404708) (lf 9961448981879765196806)) (node (lf 64324987297813) (lf 9371927876426256826426) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045651) (lf 1126008766681628705) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727732019261) (lf 693632415725469710) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 118208171548823) (lf 7822131141761518780444) (lf 945847188461338662) (lf 118208171548823)) (node (lf 137451571470490) (lf 909815644810723340) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885013) (lf 675614714251886600) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 909809593067159572) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853224602) (lf 8043591150937750011934) (lf 945864780647383110) (lf 990895282853224602)) (node (lf 178126521434181) (lf 135250735710228) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087583) (lf 945830696323792904) (lf 6376087583) (lf 6376087583)) (node (lf 3293509) (lf 7785512980) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 7453232287984164061210) (lf 110512261177481)) (node (lf 59927477723173) (lf 8043600170231632674868) (lf 59927477723173) (lf 59927477723173)) (node (lf 113813078204559) (lf 91268123099174) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407238955171892) (lf 7453376395475658784780) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 26939175854093) (lf 8043483061248158040088) (lf 137447141310500) (lf 26939175854093)) (node (lf 135802102669479) (lf 9372081013107238862932) (lf 135802102669479) (lf 135802102669479)) (node (lf 14765695186) (lf 141301337915474) (lf 14765695186) (lf 14765695186)) (node (lf 17114816735) (lf 7453232281387094294542) (lf 17114816735) (lf 17114816735))) (node (node (lf 48932092846101) (lf 9371720694350722990108) (lf 137447141310514) (lf 48932092846101)) (node (lf 16980091061) (lf 88520215789582) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 693629117190586376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490077) (lf 3355738132) (lf 3490077) (lf 3490077))) (node (node (lf 122606218076303) (lf 7822338308443889827870) (lf 1126010965705195594) (lf 122606218076303)) (node (lf 14362935495) (lf 88520753315862) (lf 14362935495) (lf 14362935495)) (node (lf 14966972575) (lf 639588120148426764) (lf 14966972575) (lf 14966972575)) (node (lf 3359055) (lf 82466727821334) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42333143965709) (lf 5829873768000938803216) (lf 945840589646626842) (lf 42333143965709)) (node (lf 105015105872015) (lf 9298086853637220974644) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 10805477426) (lf 5436448785) (lf 5436448785)) (node (lf 139654621749462) (lf 693632409685622798) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 7674638256168252850312) (lf 7379508360984463310872) (lf 7785512996) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 88519813005320) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 7305541231908302716936) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 945833992576860174) (lf 3227907) (lf 3227907))) (node (node (lf 1270046982769180699) (lf 7822257242551085383708) (lf 7785513010) (lf 1270046982769180699)) (node (lf 12819325087) (lf 78073983500302) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 7453232278088559411208) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 1107976775717404692) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 9371765736944066543656) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 945844442769276954) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 6124994649384040972300) (lf 1810593) (lf 1810593)) (node (lf 3391835) (lf 9076545764274534137878) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 9396355205) (lf 3441009) (lf 891795197376643094) (lf 9396355205)) (node (lf 12215238823) (lf 8043699245025388494892) (lf 12215238823) (lf 12215238823)) (node (lf 59928551710789) (lf 111061479538724) (lf 59928551710789) (lf 59928551710789)) (node (lf 16711753897) (lf 891789696731217932) (lf 16711753897) (lf 16711753897))) (node (node (lf 7527046286980976582794) (lf 7822194185559232315408) (lf 1107970178648211482) (lf 7527046286980976582794)) (node (lf 1378133375436881971) (lf 9372080996614564446262) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 118211795902611) (lf 1157536168196784198) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204713140443) (lf 675618016679084046) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 47832447000599) (lf 7822338305145354944536) (lf 1125991174495567910) (lf 47832447000599)) (node (lf 8254906427) (lf 141296639574028) (lf 8254906427) (lf 8254906427)) (node (lf 5973401625) (lf 74770146295816) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 78073111085070) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 6862945487022662680606) (lf 1126015363751493700) (lf 15944730714125)) (node (lf 1548449) (lf 8657600532) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 1125974681821151240) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 108859436351508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 84665751076890) (lf 40133852209159)) (node (lf 19998818348) (lf 9372080991117006307372) (lf 19998818348) (lf 19998818348)) (node (lf 120960239378572) (lf 91264028819489) (lf 120960239378572) (lf 120960239378572)) (node (lf 17047339182) (lf 891789696731332620) (lf 17047339182) (lf 17047339182))) (node (node (lf 96216999387275) (lf 8043681215233716191248) (lf 111055640870948) (lf 96216999387275)) (node (lf 1507509) (lf 9372081006510169096264) (lf 1507509) (lf 1507509)) (node (lf 64327403610181) (lf 1157540566511796298) (lf 64327403610181) (lf 64327403610181)) (node (lf 114852675792889672121417788) (lf 78068681310222) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118209782210711) (lf 9150296715071022415900) (lf 91267250618406) (lf 118209782210711)) (node (lf 4094124077) (lf 141296640294924) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 7748308125674411048968) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3473689) (lf 1107967979624251412) (lf 3473689) (lf 3473689))) (node (node (lf 17044242358287) (lf 9371765731446508404766) (lf 108859436662854) (lf 17044242358287)) (node (lf 43435608825863) (lf 141297310793750) (lf 43435608825863) (lf 43435608825863)) (node (lf 8523604047) (lf 1107960283043561480) (lf 8523604047) (lf 8523604047)) (node (lf 3424585) (lf 693636808403271702) (lf 3424585) (lf 3424585)))) (node (node (node (lf 900812294115631236) (lf 3539325) (lf 9076545766473557393434) (lf 900812294115631236)) (node (lf 11812577420) (lf 7822257255745224917044) (lf 11812577420) (lf 11812577420)) (node (lf 14966972615) (lf 10805084210) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 9224263826554996965388) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175837705) (lf 7379409281792660979736) (lf 108859436351524) (lf 26939175837705)) (node (lf 135801968320663) (lf 9372081016405773746266) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587159) (lf 17247928428) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105473) (lf 9076545759876487626766) (lf 2105473) (lf 2105473))) (node (node (lf 119307280507017) (lf 7600842270470639566876) (lf 108859436351538) (lf 119307280507017)) (node (lf 9298010295745849426076) (lf 88520215904270) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003542139091) (lf 74770146426888) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440927) (lf 115454224138260) (lf 3440927) (lf 3440927))) (node (node (lf 8191075032088930599054) (lf 8043735266125826129950) (lf 115456506429522) (lf 8191075032088930599054)) (node (lf 48933166964805) (lf 141297579229210) (lf 48933166964805) (lf 48933166964805)) (node (lf 761937) (lf 693631310173995020) (lf 761937) (lf 761937)) (node (lf 3195219) (lf 945838390623109142) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1207006483456327693) (lf 7379400270195359711248) (lf 1125984577425801242) (lf 1207006483456327693)) (node (lf 855780697969049742) (lf 9150539922645040398388) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 108862456250436) (lf 14027448525) (lf 14027448525)) (node (lf 139654554370230) (lf 78069889138702) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 14161240211) (lf 7896017195049270280216) (lf 137447141703716) (lf 14161240211)) (node (lf 8120639513) (lf 88519813136392) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 5682236760618164142088) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 1125977980356034574) (lf 3318163) (lf 3318163))) (node (node (lf 87421711769747) (lf 9150422815860589019164) (lf 137447141703730) (lf 87421711769747)) (node (lf 12819226783) (lf 1107974028549603342) (lf 12819226783) (lf 12819226783)) (node (lf 9224362949183415074970) (lf 9076545756577952743432) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 111055640870932) (lf 3195179) (lf 3195179))) (node (node (lf 160532187676709) (lf 7527055302971760164908) (lf 160532187676709) (lf 160532187676709)) (node (lf 181424653697099) (lf 88521021685786) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105553) (lf 7453160222693544607756) (lf 2105553) (lf 2105553)) (node (lf 3375457) (lf 909809593067388950) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 4764803079) (lf 3539313) (lf 909809595349286934) (lf 4764803079)) (node (lf 26940786647049) (lf 7822347323339725979692) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 10805411876) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 76973598867468) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204103) (lf 9297933711458680799248) (lf 9224480007033692536858) (lf 17043571204103)) (node (lf 1482805) (lf 9150503897146556252218) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 1157540566243360838) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139654890217658) (lf 693632410356760590) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 47832446984199) (lf 9372080980121890029592) (lf 891803993469665318) (lf 47832446984199)) (node (lf 8254873627) (lf 1157509776025010188) (lf 8254873627) (lf 8254873627)) (node (lf 8120901705) (lf 945830694041583624) (lf 8120901705) (lf 8120901705)) (node (lf 3490065) (lf 1125977980356427790) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 7822194193255813709854) (lf 135247850012740) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 108860308766740) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 891787500795248648) (lf 16980353229) (lf 16980353229)) (node (lf 3473729) (lf 111057922768916) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 945840589646364698) (lf 40134926082057)) (node (lf 3288703013) (lf 9297996778346138517550) (lf 3288703013) (lf 3288703013)) (node (lf 12322848423588720590862) (lf 891803990382395425) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188794928) (lf 76973598982156) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113811198828687) (lf 9372026932528314974224) (lf 135247849472036) (lf 113811198828687)) (node (lf 31339772796951) (lf 9372026965513663807564) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135043605) (lf 111061479882826) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609606779068) (lf 945833992576598030) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 963870386419859607) (lf 7379454319987958022172) (lf 1125991174495961126) (lf 963870386419859607)) (node (lf 4094074909) (lf 1125988426924900364) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 9224047651573859532808) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244315) (lf 84665750994964) (lf 3244315) (lf 3244315))) (node (node (lf 52228882915343) (lf 7896044219945569435678) (lf 1126008766682005574) (lf 52228882915343)) (node (lf 5839118407) (lf 141297310908438) (lf 5839118407) (lf 5839118407)) (node (lf 14967070935) (lf 5682236762817187397644) (lf 14967070935) (lf 14967070935)) (node (lf 3162443) (lf 7305604289999667413014) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10403029131) (lf 3473791) (lf 909811792090644506) (lf 10403029131)) (node (lf 1433647) (lf 9297996781644673400884) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 111055640870945) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800631) (lf 945832894810177548) (lf 8523800631) (lf 8523800631))) (node (node (lf 82209907429036952849072140) (lf 7379454317788934766616) (lf 111057922768932) (lf 82209907429036952849072140)) (node (lf 1107986675685179542) (lf 88520216551438) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 47834326425623) (lf 141303753916532) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056881) (lf 909805195020877838) (lf 1056881) (lf 1056881))) (node (node (lf 972878685320454294) (lf 7822230220953321111580) (lf 111057922768946) (lf 972878685320454294)) (node (lf 8523341883) (lf 891801246435426318) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 945830694041714696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178789) (lf 137447141048340) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 9298140884738121613342) (lf 135247850012780) (lf 1318945)) (node (lf 12101460473106039095304) (lf 141297579343898) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827037) (lf 76970377510924) (lf 1827037) (lf 1827037)) (node (lf 3342675) (lf 1125982378402283542) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112711552835723) (lf 9371648630159615164432) (lf 891797396399898650) (lf 112711552835723)) (node (lf 3288703017) (lf 9372080995515052818484) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 141300800766020) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445950812216) (lf 78072573493262) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801155093) (lf 9297969744653746339864) (lf 909818389160411174) (lf 46732801155093)) (node (lf 16711622839) (lf 74775448141832) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 639585918440816648) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 891790799330131982) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 8043681221830785957916) (lf 108858899480644) (lf 102814874558611)) (node (lf 516153) (lf 88520752545812) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 909801896485994504) (lf 6241869901) (lf 6241869901)) (node (lf 3326251) (lf 135247849472020) (lf 3326251) (lf 3326251))) (node (node (lf 30239321546759) (lf 9150395803058917769260) (lf 30239321546759) (lf 30239321546759)) (node (lf 113813212455051) (lf 1107970179386490906) (lf 113813212455051) (lf 113813212455051)) (node (lf 974887) (lf 9224047653772882788364) (lf 974887) (lf 974887)) (node (lf 3490145) (lf 1107967979624480790) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 2617434119) (lf 3342709) (lf 945838392368316438) (lf 2617434119)) (node (lf 11879653543) (lf 8855401020266358947884) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 135247849357345) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441399271468) (lf 747674508521160716) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43433863553039) (lf 9371765723749927010320) (lf 909818389160312868) (lf 43433863553039)) (node (lf 64324987412517) (lf 8043744288718243676218) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 141300532609094) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 7305604285601620901902) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044239291965446) (lf 6862900449926877265948) (lf 909818391442309158) (lf 10256777044239291965446)) (node (lf 104466222637210) (lf 88520081686540) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 1125974681820758024) (lf 14564384969) (lf 14564384969)) (node (lf 3293461) (lf 747680004065902612) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230797) (lf 6862999530218191224862) (lf 909835983628353606) (lf 121506572230797)) (node (lf 9445588753034933305504) (lf 17247862804) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 909801899304763400) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 115455969345556) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92918464454789) (lf 3309947) (lf 1125984577425539098) (lf 92918464454789)) (node (lf 7315234853) (lf 7527091336166825705524) (lf 7315234853) (lf 7315234853)) (node (lf 114912858267791) (lf 945847189870624806) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305913909) (lf 945832893065232396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354318991) (lf 6641530511643681980440) (lf 115454224400420) (lf 927837191354318991)) (node (lf 65424633258007) (lf 9298122900026426048596) (lf 65424633258007) (lf 65424633258007)) (node (lf 120960776315090) (lf 1126010965704917025) (lf 120960776315090) (lf 120960776315090)) (node (lf 115457138711704186634616894) (lf 1125977980355772430) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31337759301653) (lf 7527046286976412385308) (lf 115454224400434) (lf 31337759301653)) (node (lf 12685107373) (lf 725162012908371982) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 693629113969360904) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375389) (lf 945840589646282772) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614550798350) (lf 9297996769550045495326) (lf 9076743951245441122378) (lf 86441664369572614550798350)) (node (lf 12027664488512367419398) (lf 909815645481811990) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967038159) (lf 639588117464072204) (lf 14967038159) (lf 14967038159)) (node (lf 3293515) (lf 693636813771980822) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624369291) (lf 6641512492847125954576) (lf 1107970178647736346) (lf 13624369291)) (node (lf 11142112670088899641358) (lf 9298059832039456702516) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965263) (lf 115454224252961) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672215) (lf 76973599457292) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97316511015053) (lf 6641611576436974796824) (lf 115455969345572) (lf 97316511015053)) (node (lf 3825655861) (lf 141303753916449) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 1157562559697469558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105585) (lf 1107963581577969678) (lf 2105585) (lf 2105585))) (node (node (lf 32437673631771) (lf 8043600157037493141532) (lf 115455969345586) (lf 32437673631771)) (node (lf 8523341871) (lf 945844441963970574) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 1125974681820889096) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309861) (lf 909818389160312852) (lf 3309861) (lf 3309861))) (node (node (lf 270353) (lf 9298275992726942973982) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 891801247240732698) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 76973061865484) (lf 1826977) (lf 1826977)) (node (lf 3359063) (lf 7453232285785140805654) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112710479126669) (lf 7526983229984559317008) (lf 909811794372542490) (lf 112710479126669)) (node (lf 7583703057) (lf 9371864823832450269238) (lf 7583703057) (lf 7583703057)) (node (lf 8855378520966094717072) (lf 17247862852) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153058410315055288) (lf 5682272792713718054926) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1243039680132481045) (lf 7379535382582227583000) (lf 1107976775717503014) (lf 1243039680132481045)) (node (lf 1531963) (lf 945844441561317384) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 639585921125171208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 909805197302775822) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776331) (lf 9298086840443081441308) (lf 945866977925742660) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 10804822036) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 1107960283043086344) (lf 8389369941) (lf 8389369941)) (node (lf 3162419) (lf 115454224400404) (lf 3162419) (lf 3162419))) (node (node (lf 3691372583) (lf 7527109346167288709164) (lf 3691372583) (lf 3691372583)) (node (lf 981897982156300426) (lf 91262015537185) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1974473) (lf 693631312992616460) (lf 1974473) (lf 1974473)) (node (lf 3424615) (lf 945838390623371286) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 1204363) (lf 3285391) (lf 7453376400973216923670) (lf 1204363)) (node (lf 100067236446375) (lf 9150422824656682041388) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535388921925) (lf 17247535140) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081609) (lf 747674506507878412) (lf 16712081609) (lf 16712081609))) (node (node (lf 6346382602072256233604) (lf 6862963493724590800912) (lf 9076743924857162055706) (lf 6346382602072256233604)) (node (lf 16174686377) (lf 9372026953419035902006) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 909835981346619425) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827243499579) (lf 7305586271203111387150) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47830836387863) (lf 8043681219631762702360) (lf 91266713419814) (lf 47830836387863)) (node (lf 34638576115739) (lf 725157614727577612) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401685) (lf 693629111150739464) (lf 5973401685) (lf 5973401685)) (node (lf 3293453) (lf 945833994858676238) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 9371927859933582409756) (lf 115455969345604) (lf 8043618171440365453450)) (node (lf 2105535) (lf 10804936724) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 74774039003144) (lf 14832853205) (lf 14832853205)) (node (lf 3326259) (lf 909835981346619412) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541129293831) (lf 3375481) (lf 1125982378402873366) (lf 22541129293831)) (node (lf 3959808045) (lf 9372026947921477763116) (lf 3959808045) (lf 3959808045)) (node (lf 114362968260748) (lf 91262820859937) (lf 114362968260748) (lf 114362968260748)) (node (lf 17047617742) (lf 9076545758776975998988) (lf 17047617742) (lf 17047617742))) (node (node (lf 9961593097067841052678) (lf 8043618164838932889616) (lf 1125991174495322148) (lf 9961593097067841052678)) (node (lf 12617973941) (lf 9372026955618059157562) (lf 12617973941) (lf 12617973941)) (node (lf 64327135158341) (lf 1126008767151816774) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366109) (lf 9076491716680959082510) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118209782161559) (lf 7895918118056491204636) (lf 945847188998209574) (lf 118209782161559)) (node (lf 137451705688218) (lf 945844441829752844) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 675614715459846152) (lf 14564368537) (lf 14564368537)) (node (lf 3326231) (lf 945838390622994452) (lf 3326231) (lf 3326231))) (node (node (lf 8117414157133615939724) (lf 6863008537417445982238) (lf 945864781184254022) (lf 8117414157133615939724)) (node (lf 178126521466949) (lf 137449758998548) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054863) (lf 9076743914961557405704) (lf 6376054863) (lf 6376054863)) (node (lf 3342661) (lf 135247849947156) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 7748380193164053757978) (lf 110512261243017)) (node (lf 59926403915789) (lf 9150404814656219037748) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 1107976775717404705) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7748524300655548481548) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 6346391613663047041048) (lf 909835981346619428) (lf 44531361898509)) (node (lf 135802102669463) (lf 9372026971011221946454) (lf 135802102669463) (lf 135802102669463)) (node (lf 14765719765) (lf 115459526393938) (lf 14765719765) (lf 14765719765)) (node (lf 17114816703) (lf 7748380186566983991310) (lf 17114816703) (lf 17114816703))) (node (node (lf 84628054252200188107210772) (lf 6862972507520915324956) (lf 909835981346619442) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 141296773922830) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 9076491713382424199176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522845) (lf 4563697684) (lf 3522845) (lf 3522845))) (node (node (lf 105014031999119) (lf 8043699237328807100446) (lf 1107996566927343690) (lf 105014031999119)) (node (lf 14362984647) (lf 141297311449110) (lf 14362984647) (lf 14362984647)) (node (lf 17114587295) (lf 639588120685297676) (lf 17114587295) (lf 17114587295)) (node (lf 3457359) (lf 82467935780886) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42334217707533) (lf 6346382602065745772560) (lf 84669643653146) (lf 42334217707533)) (node (lf 12819226791) (lf 7896161325630509187124) (lf 12819226791) (lf 12819226791)) (node (lf 7583965257) (lf 135250735710258) (lf 7583965257) (lf 7583965257)) (node (lf 139654621749430) (lf 78067741655054) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 7674638256168252833928) (lf 7527082313574408159256) (lf 135247849947172) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 141296371138568) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 630578721870413832) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 78072573886478) (lf 3252619) (lf 3252619))) (node (node (lf 1270064574955225115) (lf 7896044218846057807900) (lf 135247849947186) (lf 1270064574955225115)) (node (lf 12819292335) (lf 141296774512654) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 7748380183268449107976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3424553) (lf 1125991174495322132) (lf 3424553) (lf 3424553))) (node (node (lf 29140078370853) (lf 8043618178033072422952) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 945840592800858138) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 675616913275142156) (lf 1777873) (lf 1777873)) (node (lf 3539291) (lf 9224119716864478986262) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1006706695) (lf 3457393) (lf 9076689879462610255894) (lf 1006706695)) (node (lf 1384489) (lf 9150503889449974857772) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 141300800765988) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549610152) (lf 909804095509135372) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7527046286980775231620) (lf 7895981161854204739600) (lf 1125984577426128922) (lf 7527046286980775231620)) (node (lf 168228903354419) (lf 8043681238323460374586) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410819158163) (lf 945864778902454305) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105067032763) (lf 675618017215954958) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 30238650327047) (lf 9298077831044803428376) (lf 7453376409769309945894) (lf 30238650327047)) (node (lf 3959840795) (lf 725162012774154252) (lf 3959840795) (lf 3959840795)) (node (lf 5973385289) (lf 74771354255368) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 1107963581578444814) (lf 3375377) (lf 3375377))) (node (node (lf 33537051025429) (lf 8043537107742221467678) (lf 7785513028) (lf 33537051025429)) (node (lf 2105533) (lf 17247535124) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 7453376393276635529224) (lf 14832804045) (lf 14832804045)) (node (lf 3375425) (lf 1107994367903711252) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 84666959036442) (lf 22541666230281)) (node (lf 19998916652) (lf 7379508373079091216430) (lf 19998916652) (lf 19998916652)) (node (lf 1695823) (lf 91270270189606) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 909804095509250060) (lf 1974385) (lf 1974385))) (node (node (lf 96217938927759) (lf 9371846788543219826704) (lf 115454224252964) (lf 96217938927759)) (node (lf 1540277) (lf 9298113888429124780108) (lf 1540277) (lf 1540277)) (node (lf 64327403610133) (lf 111057922768929) (lf 64327403610133) (lf 64327403610133)) (node (lf 114852675792886373586534460) (lf 78069889269774) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 819742003801809042) (lf 9297870667660967264284) (lf 1107976775717978150) (lf 819742003801809042)) (node (lf 4094124061) (lf 88520082227212) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 675614718144200712) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 1125982378402168852) (lf 3490073) (lf 3490073))) (node (node (lf 34636696870935) (lf 7379535385880762466334) (lf 1107994367904022598) (lf 34636696870935)) (node (lf 5839069255) (lf 82466727796758) (lf 5839069255) (lf 5839069255)) (node (lf 6375989279) (lf 1125974681821544456) (lf 6375989279) (lf 6375989279)) (node (lf 3457353) (lf 6125012669280108625942) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900812294652502148) (lf 3359103) (lf 9224119719063502241818) (lf 900812294652502148)) (node (lf 103365905588364) (lf 7896044232040197341236) (lf 103365905588364) (lf 103365905588364)) (node (lf 122609439662223) (lf 108856349179937) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147447) (lf 909804097791148044) (lf 8121147447) (lf 8121147447))) (node (node (lf 44533509398537) (lf 8043492068447412797464) (lf 1107994367903711268) (lf 44533509398537)) (node (lf 855785096552431766) (lf 9372063014101892137072) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 52232641470535) (lf 141303753916524) (lf 52232641470535) (lf 52232641470535)) (node (lf 1056895) (lf 9224119712466432475150) (lf 1056895) (lf 1056895))) (node (node (lf 119309428007063) (lf 8043564128240474112028) (lf 1107994367903711282) (lf 119309428007063)) (node (lf 4228341815) (lf 78073983025166) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 74771354386440) (lf 121510733439131) (lf 121510733439131)) (node (lf 3473695) (lf 7248052244) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140627843104918) (lf 8043744273325080887326) (lf 1126015363751706706) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 747682203089248282) (lf 40136939708425) (lf 40136939708425)) (node (lf 729169) (lf 76968230027276) (lf 729169) (lf 729169)) (node (lf 3227987) (lf 82470620135446) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1207006484530069517) (lf 7600761199080276983824) (lf 7453376403172240179226) (lf 1207006484530069517)) (node (lf 3288719401) (lf 9298113875234985246772) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 108860308766788) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 891790796242714638) (lf 2039929) (lf 2039929))) (node (node (lf 115459056910483) (lf 8043591147639215128600) (lf 1126035154961088548) (lf 115459056910483)) (node (lf 12416639157) (lf 141296371269640) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 639585916293333000) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326211) (lf 7453376396575170412558) (lf 3326211) (lf 3326211))) (node (node (lf 87421711769739) (lf 9297996768450533867548) (lf 1126035154961088562) (lf 87421711769739)) (node (lf 17114325167) (lf 1157560353694859278) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956382669815962) (lf 9224119709167897591816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 115454224252948) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 6862999537914772619308) (lf 1368103) (lf 1368103)) (node (lf 181425459003467) (lf 141297579819034) (lf 181425459003467) (lf 181425459003467)) (node (lf 1712289) (lf 7748308127873434304524) (lf 1712289) (lf 1712289)) (node (lf 3408225) (lf 945838390623223830) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1543626759) (lf 3178869) (lf 909809595886157846) (lf 1543626759)) (node (lf 31338833158153) (lf 7896161321232462676012) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 17247862820) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1107962482066227212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25839664226311) (lf 9371720687753653223440) (lf 91262820859940) (lf 25839664226311)) (node (lf 31339638579237) (lf 9298077849736501100602) (lf 31339638579237) (lf 31339638579237)) (node (lf 117661972979858) (lf 108858899480609) (lf 117661972979858) (lf 117661972979858)) (node (lf 1144052860663316666) (lf 6125012664882062114830) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10256632915856673923078) (lf 6346391615862070296604) (lf 9076689888258703278118) (lf 10256632915856673923078)) (node (lf 94905178124558541550665754) (lf 88520081571852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 74774038609928) (lf 5973286937) (lf 5973286937)) (node (lf 3522833) (lf 9224480000436622770190) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 8043555122140730982430) (lf 137447141703748) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 111061479538708) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 9076689871766028861448) (lf 14832738461) (lf 14832738461)) (node (lf 3506497) (lf 111058459639828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205143287027277830) (lf 3219847) (lf 84669643391002) (lf 9740205143287027277830)) (node (lf 3288702989) (lf 9371783754641110941742) (lf 3288702989) (lf 3288702989)) (node (lf 114912858300615) (lf 891803994342080550) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974481) (lf 1107962482066341900) (lf 1974481) (lf 1974481))) (node (node (lf 783713206245908618) (lf 9372080975723843518480) (lf 137447141163044) (lf 783713206245908618)) (node (lf 34638307680279) (lf 9298276018015710412876) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762089264516544363790356) (lf 141300801110090) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140754468700348) (lf 78072573624334) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 963870386419851410) (lf 8043537106642709839900) (lf 9224480013630762303526) (lf 963870386419851410)) (node (lf 8389107765) (lf 1157562552583929868) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905995) (lf 693629111821877256) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 84666958954516) (lf 3277083) (lf 3277083))) (node (node (lf 52231030431771) (lf 8043618172535514284062) (lf 9224480031222948347974) (lf 52231030431771)) (node (lf 47834057990151) (lf 88520752922646) (lf 47834057990151) (lf 47834057990151)) (node (lf 14967070927) (lf 639588115316588556) (lf 14967070927) (lf 14967070927)) (node (lf 3195211) (lf 7453178242589612261398) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624254603) (lf 3506559) (lf 945840589646479386) (lf 13624254603)) (node (lf 3288719375) (lf 7822320306140008218676) (lf 3288719375) (lf 3288719375)) (node (lf 1712209) (lf 111061479538738) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 945832895347048460) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072136) (lf 6641602569237720039448) (lf 111058459639844) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 10805583892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 137449758998644) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105599) (lf 945833992576712718) (lf 2105599) (lf 2105599))) (node (node (lf 7969822190145161576584) (lf 8043591149838238384156) (lf 111058459639858) (lf 7969822190145161576584)) (node (lf 4228309023) (lf 1157533965415399438) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 74774038741000) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195173) (lf 91262820859924) (lf 3195173) (lf 3195173))) (node (node (lf 270367) (lf 9371927861033094037534) (lf 137447141703788) (lf 270367)) (node (lf 12101460473106039078920) (lf 84666959011866) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827033) (lf 891789696731086860) (lf 1827033) (lf 1827033)) (node (lf 3391829) (lf 747680004871340054) (lf 3391829) (lf 3391829)))) (node (node (node (lf 86321394720901) (lf 6346391609265000529936) (lf 9076689881661633511450) (lf 86321394720901)) (node (lf 7583703085) (lf 8043618185729653817398) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 115459526115396) (lf 16174948553) (lf 16174948553)) (node (lf 13872528070710259286072) (lf 78073110364174) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 46732801187861) (lf 9371756720948718764056) (lf 945847186716246054) (lf 46732801187861)) (node (lf 12416622761) (lf 88519813398536) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 7305550239107557474312) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 9076689875064563744782) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 7822338307344378200092) (lf 108859436351556) (lf 120407060603027)) (node (lf 516145) (lf 141297310679060) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 945830694041829384) (lf 8389369947) (lf 8389369947)) (node (lf 3359023) (lf 137447141163028) (lf 3359023) (lf 3359023))) (node (node (lf 3691323431) (lf 9297969755648862617644) (lf 3691323431) (lf 3691323431)) (node (lf 120410282221707) (lf 1157560354500165658) (lf 120410282221707) (lf 120410282221707)) (node (lf 581671) (lf 693631310845132812) (lf 581671) (lf 581671)) (node (lf 3514795) (lf 1125982378402398230) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 4764917767) (lf 3211639) (lf 945838392905187350) (lf 4764917767)) (node (lf 101716168335497) (lf 9298122878036193493036) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 135250735710244) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734799) (lf 7305658327697637818380) (lf 17114734799) (lf 17114734799))) (node (node (lf 25840603750407) (lf 7379535378184181071888) (lf 945847186716147748) (lf 25840603750407)) (node (lf 64324987412501) (lf 8855419042361449857082) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369477) (lf 108862456627270) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727732084845) (lf 7453178238191565750286) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87421443301523) (lf 7379409283991684235292) (lf 909818391979180070) (lf 87421443301523)) (node (lf 137451705696443) (lf 88520081833996) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 5682272789415183171592) (lf 16711885015) (lf 16711885015)) (node (lf 3326229) (lf 82466727706644) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730843) (lf 7379508364282998194206) (lf 909835984165224518) (lf 121508719730843)) (node (lf 46734412161093) (lf 10805477396) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 9076707886164538376200) (lf 6376087639) (lf 6376087639)) (node (lf 3195205) (lf 115456506216468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001325701) (lf 3342715) (lf 747682203894595610) (lf 92919001325701)) (node (lf 4094009357) (lf 7600878312461798129716) (lf 4094009357) (lf 4094009357)) (node (lf 14027448463) (lf 91270270517286) (lf 14027448463) (lf 14027448463)) (node (lf 68727329169461) (lf 76973062258700) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927837191354310794) (lf 6862891440528599253016) (lf 7248314404) (lf 927837191354310794)) (node (lf 65424633159703) (lf 9298140914424935563348) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960776315090) (lf 1126010968322555978) (lf 120960776315090) (lf 120960776315090)) (node (lf 14093889002893577273406) (lf 747675606824828942) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 31337759301641) (lf 7822194192156302082076) (lf 7248314418) (lf 31337759301641)) (node (lf 12685107357) (lf 1157507577135939598) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 7305604282303086018568) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 84669643309076) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614550765582) (lf 9371783745845017919518) (lf 9224317903835385970762) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 945844442500841494) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 7305550241306580729868) (lf 17114587351) (lf 17114587351)) (node (lf 3342667) (lf 9076491721079005593622) (lf 3342667) (lf 3342667)))) (node (node (node (lf 909811796654784651) (lf 7379382255796850196496) (lf 1125984577425653786) (lf 909811796654784651)) (node (lf 97318524477583) (lf 7822338320538517733428) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 115459526115378) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 1107962482066817036) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6493974569610265067656) (lf 7379481339386699038744) (lf 115456506216484) (lf 6493974569610265067656)) (node (lf 3825655849) (lf 725156514947497992) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 5239505895649074839560) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 1125977980355887118) (lf 3162371) (lf 3162371))) (node (node (lf 50029859676187) (lf 9371765730346996776988) (lf 115456506216498) (lf 50029859676187)) (node (lf 8523341855) (lf 1157540562485264398) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 747672308289945608) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326245) (lf 945847186716147732) (lf 3326245) (lf 3326245))) (node (node (lf 1319071) (lf 9372080983420424912926) (lf 1319071) (lf 1319071)) (node (lf 13490512009) (lf 891797397272313882) (lf 13490512009) (lf 13490512009)) (node (lf 1810649) (lf 76973598736396) (lf 1810649) (lf 1810649)) (node (lf 3424599) (lf 7748380190965030502422) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112711552868493) (lf 8043492064049366286352) (lf 909811794909413402) (lf 112711552868493)) (node (lf 11879702701) (lf 9150539923744552026166) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 10805477444) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 675618011847245838) (lf 2056315) (lf 2056315))) (node (node (lf 1243039680132513813) (lf 7527109335172172431384) (lf 1125991174495420454) (lf 1243039680132513813)) (node (lf 4094124083) (lf 141296371859464) (lf 4094124083) (lf 4094124083)) (node (lf 9076770979996205891734) (lf 639585921662042120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 909805197839646734) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 8043744272225569259548) (lf 111057922768964) (lf 6862900449933387776138)) (node (lf 1564861) (lf 17247272980) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1125974681821003784) (lf 6241820701) (lf 6241820701)) (node (lf 3195187) (lf 7248314388) (lf 3195187) (lf 3195187))) (node (node (lf 3154436103) (lf 7822257251347178405932) (lf 3154436103) (lf 3154436103)) (node (lf 113263389532298) (lf 91270269943844) (lf 113263389532298) (lf 113263389532298)) (node (lf 1974441) (lf 7305604284502109274124) (lf 1974441) (lf 1974441)) (node (lf 3178861) (lf 82470620397590) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p40473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a40aa5273a4e6065a972c83125c71fdc39752e196060f3c64052df80b6002296ec6dd0dae09a431452db86760662961c63b25854b661738678a5af1b7436d820f0c1d4b5696887ec8e271cac41687f08def1bdc38952d38df61f9a968c8510e914b3e0a58a490331207e41b881ea59b1214907828ea5970ec41d24ab5993a33142698cce8073030401c4a618dba1b6436b8a61156a2b42954c53d2551482627d8664956b18545164a618dba1b5c3088617144d284e36b86dd156a1b6455c8a610c26257c5094c638c764822530cc63182e1b5c4068a6105362e72964c3a7258b4acc0f552bd8df61c5a546c3990dae1b6455c86dd156a0e3c1298a130c264ab2545c05503492a1e2f6839b073201140734a81905e19e253ec3a314f34acc0f44a498e7e211439449fb8dee203a4d6c00b04a5257e1cc838f049523ee07680088f5f20443d7489d80160022406c395071e0ac23b4c6fb0ed118c696386d90dae2a3436d8a8b150218e436e8a870c6229e42f685e3072a0e3c4068a7d085a0184666861313f601fc042889d12be26b417388fa901b18441cf8c7c8c631b5c36d8a8b0dba2a1c36c8a8d101a29f43088631257923ee1588a488c6318c401185e90bda0f8c36b86dd150e1b64546880d14fa18442f1839b072a2e740ac84bf11f604ec5e180eb09e204ca95eca810c7233324f2c0e9001120364068ccd0dae1b6c54586d9151a17a42f1863913c92bfe02b8008901b18c401186d70dba2a1c36c8a8d0bda17a42f18613101a27ec95e889d085a0184042895f135a27962638a80935b1b6436b8a8d0676161436e8a8708d609f40ee86db15161b341cd86390a2219e4414882b0de61bd439f87110fe2065c06a85d302b606d40498179135918c640692c70c61203636b86db151617a41cd839505da27940ac88fa8c631b5c36d8a8b15021b64546863916061b5c36d8a8b1502144436c8a8d0c721b3433c882b0dea1c4436e8a870c62184453e861313f617b42f192c9085a018403f889d03ba4b12318c6d70db62a2c36e8a870db22a343668aff259218c440686f5105627949638a810c72144433c49e585d60bb44f2804711f518c636b86dd150e1b3431852c984f609f44f2804511394b1e2f485e3098d4b1623580d88c6b09f42358634a5870cdc35752c190524afe4228842a57b17b41cd839900fe039a95dc6390a2215f433c84b90fae20a295cd2b5074d4ade1d092b58f4e1d7c0f652b38eba1e963f487a4a5631bec39852afa47e20a2956cb2d0476305a955c5e307360e3c0d452a986224842953c05903114a9624487d180021f4440386e8a5471b7436b8626a54307040c0529f8276000401d86ff0dbd4a76207823b0186222237fc8350dfd4a6e2a18a76a53313c41e3529781da4a5602c8008a5270a940f652918a7a121a2e1c6d70b8617c2947c37d0cee4a3693a8792a5171b5c3144179870e176c0e8417582f205d4004528983c206923fac5d30fea12ea942c5d3250a1af2943c5d30d824a1693787ec830b07842c68184909f1bf442786c0a507078419f836107394a0613f824ea4ff015400441858b6e17c20c1c185000e060a590cb1f16420e7293ec5db0bba0e725bfcb7f16fa0e7293dc3f308a949e63c8837ca4e349c41be527780aa021a906c31105250d6637d87f885bb0d6416e4723a41a1c8a93ac6f5105549ce2e9873f108a1fba3fac7ef0faf21143eb46578df21fd42e942dd85ba195c1be86c124e31e3c937c851109d49b641b8722a4d7438c29f90daa4d3121c933c16b0f9e1cd64118734a4cb301c602839ca4a7494c3914c2596322c5c1ce4c23984630941ce526383c6055c2f4839c80eb01d4004434386860aa20a8c1e302a1072e0ef81ca970b2e0c5c2839ca4c31b1c314525f82d64964117525d861e43c292dc36106391ee63dc8722a4b31cdc92bc8070ee149561f691f5a3ea08ba0abc1e302ad494e41b87b6a4a3121c927c3ef249b1e743e7524b82d61a2439c92498fd220f2923c8230e191e2e428878aa48b1b0c33652438d86189a920d23d0c311b0636786c0a47f211439f523d8daa18cc1be880f10221e5291dc6d10daa186291cc7cf1073208c41c52378ba61f8c42887ec8fbb21443ee47c5901221443e247d3890e1bb63e986450dda206a91ac61924671dac3ffc8350ffd1b863b586e10ffe1872918c4ef0cd11c964038724a45f002c216522da44e08c2915c259046148a68fd87348de31bc43ba52278ee61bae00086ed0dd548961f89223a3ea08c2399c1ad02d602ac399870b906e1c2a910c4f1026d1f368fe83f08dcb1b9400047b9906e1f323cec8230f711dbe3ce88350ef91b9e3b781e90dce1d623afc6f10ebd487e3aa876aa43b47bc3e551e78002479c0f64719906a1c6290dc18d02d1486631d8639242f0a449078486a42b1fa43e95213900e1f42908c4890526483e3e987e90f09483641b877ea417063407f520981ea2e8a903c2bb052548163be8755906a1d52901c29d05211c0e41a8702a403201c3c151ff87de47f600087b923f7208c37251f980a602ea8fbd1f1074547d63b991f38fd21ef28f8c7b523df20d43ce51ed80a6036c05d51eb83d647a600091e78eaa20d436f51e5831a01c28f1c05300111ea641b87a8a3c3208c3b74763906e1d8a8efc4c909054776233827b0c65) (ReplayFast.packedGroup 6 0x178c1ca838f0562131c53a863d158912ce36b86d925ce2454556802309661b6436b85e90bc60e541c782b114ea225c5d180f510e912ce36b86d925ce24542ed83870736074c4ef8aad0046306c5d684b3168d225e36c86d70bb60e1c1cd81d313be0a945bb8b3b096706e4259482b999a305c1528b9c8967075c36c86d70db62b4c28a80b108ce1b342f485e30bb60bb40838ac90a02191c33b882b106220b43fb87f10e5e174c0a584b310eb131c562484390261e463fb87148e8b09f423580d48e7f015447d46fd902618ca37dc58525b61bd435746f989e204c237ac84b0de71fdc3a2415782ae261c4b881631261055e0ab89bf02be2a9225dc4bb062a0c3c63545498df61d4a25dcbfb06222f52064ca1314c203220abc16102ba275a092c3132421048618a822e81931b5c1cc838f165a093c064887500d2225a064c06500ce2512058c6dd0dae178c1cd838f024202c40d489888163048436b86dd0bda0e6c1cc8395071e0e1c0648101024a039c93188b5122602c4509806515c204ec58640b18bda048405885e30851049636c86d70dba2b442c2833b0046055c56184bb1086244c36d8acf0a320bb42a480f1024915260ec85488977032408086dd0dae17a42ed839b072a0e1c0ad81cf13b6057c39f8aca82af02c406481010db21b5c36e8ad10676161436d8acf0d9a17a42f185db07360e541c386390a22055c0ad81cf13b6057c565856b0ace19fc23f86ab108e1bd43ec84b901e61be20abc6d70db61b7456786d915a20324080833b0b0a17a41cd83950de502c606481010db21b5c36e8ad10676161436d8acf0bd20e6c1ca84bb02b6055c01180b115861bce37c851103b20bb40798549829629240ca41578dba1b5c0ab80b11585055e36b86db0dba2b3c1cc8387071e0e54064810124c6244c17685190db22b44366863917ee055a058c6d70dba12ec0588acb0abe17a42f184be81631b7436b86f30b3e2b1c06481010bd2176c2d08abb070e0e6c2d289db03a6111427d847f0db22b442c284bb02b60f942e58093016222d405a8a3904e21e4437e87e30a9219fc29780ed00ba062c0c3838f063d1e4606481010db21b5c36e8ad1067616140ec8399072a0e3c1c3870f0e7a035c0ca80230276498c48946f38db21b5c36e8ad10de62a9c34287908de71bcc4f2c38f070e0c7a3c8c4bb02b60f9436c86d70dba2b4419d85850db62b3c3668395071e151c3f186fd10824bb435546f38a5e1b6436b86928977032408086dd0db21b5c2ed839b070e073c4ed84bb1596057c379869317f51bce36c86d70dba2b441c783870cfe1a1497b44bb8192040436b86dd0bd20e6c1ca86f90dae1b7425d86f3158603cc5bd44bb8dae1b741c385db019204041cd81cf13b60e3c0d8815d154e1e445618843122603cc25d867f0645210e064810125cd1e4636b86dd019204041cd85e9072a1cfe37986f982aa244a379c6d70dba0e1c2ed80c902020e6c0e789db0bd2178c0838631158d12ee36c86d70dba2b4419d858503b2048436d8acf0d9a17b41cd83990c7214443558843108e212c37986f50df21ca43f787d90e8a174c25d92db082e2a341f98abb08be116c45a8aab01ce2a1c021802313d2244c175814a8c63122c25f40c982421b7436b8399072a0e3c1c38253144e0324318823d184918c606486d70dba04841c7839904a6090451340c98dae1b7406486f310861b6456885850db62b3c36692c30249142e02c89e482af1b5c36e85ed07320e6c09080e7116a1cfc36c8ad10b0a07642f1815725b601942168a8c82af1b7436b85e907360e5407981591225032636b86dd019204964068a7281931e443a587290db21b5c36e8ad10676076409086db159e1b342f6839b07320b9c97a891325f217242858515158e2aac9738125024e276c318835706fa06fc04980e3116a032436e86d70bd20e541bb8279018a27a40df804713b604940ab40c98dae1b7436d8acf25f21454555850b158e172439492f512260b9c3c8874b0db22b4419d81d902421b345888125024e276c318835706fa06fc13c80c913d2011c57052f98dae1b7436d8acf05ce1b64568863b10521b3433c52f585ce076428c80f1028d4bce0ed858501e24b6a967c1db259d4bc6074927ea5df0df40a487930e5720b439552e98bda0e6c1cc80b301c94b869708ca0a51b1e4c1be4c638bc60e6c1c7816d03492fde37988290cf1048636b86dd0242244c36c8ad10db62b3c2f485e3072a0e3c26382b11586318c5394a8ba51a0df23c4c6dd251519ae0ed814b01b205e6395882d0e21048697381790dba1b5c36d8acf023e4ba4091812101d2276c4c48ac70c6219ac32892f317ed0b0641982c10df61e220bcd2eb25ce040403086dd0dae0e6c1c783870012014c02a8057151605e44c489db25de4bd43188127158e16ac97886d90dae1b74568833b0b0a0764366838f070e065c39e87450dfa1be43a4884b03761aac1a9867f25ef0c8c55352f58db21b5c36e8ad1067616140ec86cd0bc6176c1ab92f5032e1cf43a286fd0df21d2442581bb0d56169433f856b15954bd636b86dd25e70e3c1c392f182ba0c7455352ef8dae1b7436c8ad10db62b3c1ca838f25db18ec1558a72a5d717a41cd839500160562974c5e307360e3c97380e903492a2e2f1839b071e2a2a973c39b072a)) (q (ReplayFast.packedGroup 6 0x46a40cc41307d9205e29f830f10230fc414988078f0e1efa400c62d0a5e10bc1f847fd8a7e12223fdd1f307e11fde4fd87ec8ea703b43a946fd83ae1bf2259c1db09651bee0ec86fa8fd31b4495d479b80ba2622389c6d10e251e360ec92da8cf31b4c33c46778da619da0cbc1d9032d06560ec8194832707640c9419983b2066235ec6cf0d791afe36786be8d771b3c35d40d183ba0342069c1dd01a519d6369867481b3077406c40d583ba03520a5c1db0295051e0ed81468293076c0a446ab8da21aaa357c6d10d5d1ab636886ac8ef71e6c3bd47478f361d1a3a8c7f70ea11bbe3c686ee8f0f1e343c3473b8f1a1cea393c78d0e4d1c7e3c6871e8e131e3438447398fd21ce238ec7e90e391c1e3f487068f8f20443e347c390221f0a3bcc8110ef11fbe41687ee8fbf20b43ef47d9905a1f623d6c82d0f591f9642287e48f8321143e045f990a217e23f1c8510fc51fe640388188e6f201c39b471b900e1c6a3f9c82310011c1641187048e0320dc38047f1906a205a2fcc7fb0bf11fbe3fe85f88ba71fe42e947ed8fe6174a3f5c7f10ba51e5e3f785d28f2b1fb42e945b38fd616ca1bec79706f91b7e3ca837c80031b7c00046ef8dde00020ddc1d7037506f60eb81bc81af077406b41bf83ae06fa397c5b70e5d1ec60f287b08e2b079438a404383c6010a2bec3370af91d160ee87448c6b1b5431a434385ee0d0a073c1e501cd03860f280e081bf079406f40e583ca0392071c1e501c5068e0f081a2834f07840d341d383be074a0e7c1df039d2a9e36a91dc82b3078c0ac415383c6054a0aac1e302a91ade36c86b68cfb1b6c33e41cd83be07320e8c1df03a11b2e36b86ca8d6b1b6435a46b38db21aca3a4c1e50e91049e0f181268f2708641be87930ecf20b43b34aa585261e0c11747998d3a1a623c5c4110f151e3e317842f0c551e2e2048b8106b30df42e983590f310c5e1be83170f161e3a54bc78f06f92a361be879b0f312a1e14982310f07495c3c14a8188a20f1a53dc05301b6022a53cc6970d3a1864317862894eb03a40e092a694e7114445a4a6181b602da45ac059116928e6404877790a21dda516c2b30525289e33382cd241127ae2f98cdc8f7b1a2c92487bc89b32dbc26c8b3e8dd31ba400049e98db21b5c34a49db80164bc2371c6e30001275e36c86d70ac61a4a4dfc39b0bda0e64072800b01c5262e3088a7a9313157c20149878db21b5c2ae8692904b201c412483b900e20ea4b8c83f0d1525166548cdd09a6332a498c5e30bb615ac0768564922b150c1f849138d1648e424448fb81d2070409b47758eea1a2c3c6883e916f1a0c3409224916b070405f48b18d0e1a140204899811205b405b48978db2284c54b8681152521d64fe893b00ca221a407c8991162028c43e480d813602744cc4731835a005c386c0ab000247ec386446388c61cc23d8c28301c51d4e0c4849b0b82074a3a4c47b05120392397c46d24f51c5e23985890be118ce36a86328e2b11e407141a983c206a2389c33b0d59049e09382f300851c3e2e992d5037d1bf60dd854525a61d4a2bec6d10afa18fc35745cd853a0a947b54515800248a40b244b385da14642e98713028d069602b83fc808714840aa40418b9a1454020805301261b6436b80b10736178c1c784b30046036c00488b70086077413e846b01ae262c38781a502ea318c0bb885102b62aa44ef8acd0e920d4c2d281bc89670e541c786d70db217a42f184c7158a1b6c56984b30dae1b641cd83950bd2056448a85e3098e2b1428a838f16062e8c079813b13162f1c97881a48a2b002c28a45cd8db21b5c955898b00871b6436b85e90bc60e541c784c7158a173407b80428b9b1b6436b85e90bc6131c56286db15a60e541c784b317450106020889716d50f5e53c83a4808301041eb83df0a2b1b6436b839b0bd2178c1ca838f0562056444b84c714ea24545d180f515890f5e1eb80b10db21b5c55684670db62b4c28a804107520f543d887f710621b341ca838f0562225c96c8a7487af1b6436b8aad073617b41cc802301ca22dc06183d6896718f402143d78dae1b641cd83950bd2056448a86db15a602c401883d7160612cc5734043855629d2020c04100850f5e28c846b04fa077401880d907ae1c5c231c79b0f65010e36c86d70bda17a41f1889725c22ab2020c0410e5e118c36b86d9008622dc0ee80230b9a1fdc38a80d900c21b6436b85ed0bc60e641c7842d04a62ae40338a2c8b9b0104231872f01621b3437e40438082008c36c86d70db62b4c1cd85ed0732038c022804300c227ac48a82eb0a32203c9638ac510ea28b403d898b0b9a0cd44068a7490eb1b5c36c8ab9016218546668c7d09662e72407c6d90dae1b6c569851900c217a42f1807f00fa28b44c5833910ea1736079857f259d118e01186d90dae1b6c56980b1073617b42f485e30732173c2e6846b08c622dc55c80e3008a010c03f807d00c227ac48a8a2d13160bac19c92cf01e621d2397c0b10db21b5c13d827d13d6011445b44b38db21b5c2f485e3096a21d2020c6d70db212cc48a86db15a62ab428a80b108ce1b743668395071e183c02082b1116e29d413e82e70c66203c4088897150112ce25981010db21b5c36d8ad3155a145401186cd03b60bb40a4872f0fee20c433c88978db21b5c36d8ad30bd2) (q (ReplayFast.packedGroup 6 0x47bc1d3934589523d2298bc9f9101613241e3842f07da1efc3da91ef078a0f7c1e483c708a20e8c75793171a9d27e6346880b09a6103485c84c9078a0f1c237842f09ae3f1c6038c050826382c969844d07be0f6c2f890a913f240bc32c881693f301540748553268a27e416192faa6af016407488b5038206043b9818b0e0e01c21c1c3f1249a121a10ec3830722098410e82d3040d4d569008292a6534ca41f652d384c2495e10e820890171a34969823d24ae2b241f7853104f708f456483ed085e2cfc159867f17f61d640f481ed041e082412a822d0ed61ffc30d861d0c5e09ec22e8337104a18cc31d880aa4af103434692d3047a495c2428b3f05664d542558bf722814d567c08ae11ed14d4e375920926a3003c742534f9c822b84715534d830207840ce85f0a69712ac6ea5349a0d212ac79b5347895612129a2c20b026608840ac534385364804148534184460f7c1e183c5009e113429084fca54f14fc953533ba49a0fc2969c4d326824cec11e8bfb0eb21e8456481ed25a644e414e9176a677132411e83c7085e2b3c99d5341881a1964269823d267644e411e933f97ee3de299dc65909920f1c1e2842f08a20f7c56483f10a5e4cea99ec60504154cee302820904aa189411687730ee21bac900933b05260bf434d533b9ae2003c7685339857a288a99bc7d109094cd638487a688cf0d443aa91ef0ffe07b40f483a30c360cac172826f08ce48f2999c3c7078a4cc621783c9265f47dc1f6532d8de208b2995c21303d14ca63dd9213090928e651c825ca64f0054691468d8bea1a3298ac42f151306ac05f47c78f8e1fb2346c68d1512498e2f9909a951308f42f99101081a2fec3d083a7094e44523c5c29d03d91a36346878b2132103459d8f42950b0f2497648db853a3d8a3c5c23d0f160f0c1e292ab085e10ec2268a8911b608bc92a8771081a480487892032211236e33f82fd150a30cc61790f120820af41458fd924c6139c0748e1d0be2015446d4a89847a2a2411792550ee21034900829321e12a2611e867f15122a1611e840d17f60fb454187590f421ed40f681e9074e1ffc19584a70946186c30e8aa710171aac95f880a8f1708f41e48a8321e21e2c3b58755150a07b23c5c23d07920f7c54190f11ac230c4117822d06a2497482082ff264e3f6415e8011262a2b4c37586e50dd24c4414b875d17f6484c0a081e9091209bc29b878aa64f0bf48788a89051607b43ae92150dd61224007852f14ea3b02544d0f115a62a1614e910891b7154c46d468d89ae134c32386590c9a1a3484d90f3047a2fdc7ad4a83881a0e8c53fcbfb0f4127d620692ed23e20fb2346c4c9078e11441e283df07921a344fa4a23853a0a3a4fcc1870012067400649f59a964264755800f13174bb4449d1ef00011a3626483c7089a10bc1e283db07b21a343b987710f4a47cc90083f107da4b4c297853f082643c470e8fd920820a4c02a80e905fa236a346c23d09920f1c1e2822f045a1a344c58255078e114422683c507be0f6c1ec86010bfa18a436381d1112627e409a815907220e24125498b9fae0c3c7d7468d88a2113421783df07b60f6434648db8d361a640c386d703c216642f8468d847a08b412a822f05fa18042fe86290dae1b1c449868d0f4a47cc1f892d30a5e1204617869914fe16442f8489386a20b441c8838905b60bbc17980e5049627d446d889314460cac0ed827125f11a361f28a851506154c346842313162a22541c81b10064c7c541840d0c2212043209108a64b08f40f6532384b208b2990c0db00994c7e117861d05fa1e6298ec2bd051d4c6e1599319841e082a98bc00f0ddd4c5609d9310a62704ec008931182361c94374530f801e1baa986c2bd26171bac3c2828ea6131bbc3df83eca60f083410481c3260b0bc416953038336021a980c9fb0c654bee18c92faa5ff1fb43d783d4a5fb0a7c14752fb86360e7297cc46b24794bde41492bf0d554bd63f8877ca5db10341d152e7818601ba970c4d309ae3f2296dc30f21554b6620684a9074d4b56159820ca5a710341d3848107dd4b3e3fe92c787e24b0e26492bb885e0f1a955c53f07860f1421784c9254f0fc492687fca4c708f42098bfb24c549ee20688458a7e2112931c75903d9495e3e787cb23c21d545625249841e082291cc3c30f9e48a6217879d07e1482600886eaa3f712148eed2150eb932a6383877298d709a41044c63881a2b3c5fd842f0f420f0c1e483a2982f11441e14bfba3c21e743f9822d07da186c12a878e97ef0a6c5694bc789560a7c9664ba385662cfe106820b04aa083c59f4b8195a607b41598759041a478412a822c96f714fc3fe830f0f9e48448f082b316ef08c412a820c96d70f2421783c2967f1b9c1164b3b895220da412c62b0c4e095435c822d0cb620943b84b0d801e030c372870500dd2c0e3758ae78eba1dcc5624a798f6e1ed43dd87bf103e1ffc90986f10cb6122411686b90a5e095453c4ae1853a2b4e1478ad1a40a07b2567c23d159b103456483ec95970c3c5524ac98f6a1efc3aa8ac78de22b160f48ac3845a2aee1078ab984aa0822556c29b001e479a555c4a709092aa632b8856916b22d453a825505fa08c24c4c25d0ef21b7a428c24108261872422d24f0ff920de2428835a43a0e9a416c63f0521208e14787238e46) (ReplayFast.packedGroup 6 0x1ed440f91ef0ffe0e8c1d383c907861144072865b0466090434681e1162e0236048800301191a36228842f092e13c426f84990a9a158441285c30dba2d1c5d68bcd0c520954398465b88ce09ec346822f045a187417e82550d3a1a5410686b90b860acc32d8bab18324c4c33987e894ff3014603882492872bb457788258932125c26f85568813155c2f884e9093509ee1e88467081217cc13d849d104a250c8bb46c58916146c28085d50d8a25f634d869306821ada4a1c23d12f9209611e840d14fd09ee2f9823d1592250c2648af901d620942068bfb07de09ec3d08573074d2be611e84990a5e0fbc206897d22ed2a16005804e92fb2cfc1598ae12271250e24b849301d614bc1f7840d104b3de47fc9139057a2fda363c30f05251026323846707a208f420483c3078a137c2788b3f19c6209411082050bfe18a436382d2904b0824370c6230c1d10261e88467047a2b24323926315f2104454192d307920f6c30286e10412082c12a826904ce0acc11687730ed61d543ff840901da03ac16984c70712164492d8698881308f42048a84882314bc24592bb07e1102611e81e9042a07b41e885fd07b6126c26484e9077e4a8c412934f25260a8c31d861d0c32214420884090c66204c37981991286164c2c8897d07ce26124a1c5f1071a078412586b712854d3e9878ee8950b2a146c4526387be088c1e183c50412082c26f86230c1e338e17a867c95f308f45648a8325a62be459f82b319c60f0c2178451159e0fb41f880e5080a104c2978499000e00149a7808b24c60222671c23d167e2a0c1e483db0c0a1b84104825504d2099c116877319c603ac9a94ce38932125c27883bf2546155c1c982d295f308f45648a8325a64dac1e183c5085e113422884df159e0fb41f880e515f22bdc20284130a5e17c46718499000e001404580890342092a9b5c23d0792181437082091b120954116876b0eaa2a169498d0e950710ec1ec83c290430af414946e1847a2a0a1e8c4670d1a0f4434690bd081a17cc86490df0dc20904708882107da10bc1e183df150a35548f78c8f04d23ad40078000991f0824305862a90431ed43ce91ef191e09a475a8a8526d620846aa536b878a088c649c00b0416049c0274c8f8f6a47bc3ce82090446355497683c90786114475a8821801e1b92370c5f3219210345fd87a110421b841f68c63885e2a141e146e1881a1ed43df87ff0de2187430d822d0c5e0954314820d0d720acc97683a7079218e41e284c90cb50f469b585f303de318c11e8c93191e45cc2068a8317f61d643d081ed03d20e9c1e8863f0dc1318e11e8c63047a2cfc1598ae122794dae2f991a7047a318c8c4536985662b829b3c75926cb47841175363845e0b663c1829085ab0b641c082d4a6c30c3c90344678bea119a13fc08904fe498e1a3824a93f3058c055446793f2119c93149f98bea119c346909f13f242629afc52f09324c7e24e8adb91260e9a4fcc40d13f20fb421783c325320f7c5428fc31a961e9c00886ee93f31ed43df91ef150a0f0c1e2845109e23aac7e187f7802e1bba233c68d047a27e420685f30bea2b6c61b8c3517f62a0c3ac87a103da07a41d3850f07a21dcc3b591f30ffe0fb41f7861b08b616842b987f7154d0f4628782e5081a08f4117822d06560d44233826f0f6a1e4c1f683ef07a216842b9835895b710349ab935f047a08b4117840d15060f241e183c5085e10ec26f83ed0f6a1ffc233931f03aa2b6c2ab535f847a08b4117840d1876119c54187b523f14d5e3b992f18f4a47cc1d191f996d60fb24fcc5f513f217cc8804c338be617d488845578a9a155c2f84c2f81ba47e24fcc9f90d1a4bc42788c2f0ee617d47ec8c3307861144760925d802e1baa619c3df24123582617c23d045e08b412a85f505fa13c427484df26ae0f0c21d8451185e30cc2f8854d0d361a64363859903a6060c92e9040a6af0efc2fe862aa5e317d488249f9847a1a341e383c508de0f6c1ef845113f21dcc2fa8ec1261e35824fcc22f045a0bf4226845113f217d46178c330be2153424985910d3127e688282591dc9202e11082088d1b202c4fc92f10d1a17cc59d93571e912ae655c8a86a6af2cec53c84a71ea14d168f783a294f312143e787cb0f3a47bc1f68b6b074129ce9278488908b224c1d1468d90164d1440593571f8e1a344fc92f1108a40bc32390c114e6382c1208a7917f610bc1e183df1a9e4d7600886e4a6af202c9a2880b0d1a27e49788845205e191c8608a731c1609045fd87cf091214bc53c842f07864d5c1ef8eaf161a353a53ccbfb0f9e12141f692550f6a1efc17e87ff0de21874116863904aa4b5453c52f19016103497893458be642e2161c2210586082a9a0c209041a088c15993131a9d4c5e0cd817ea5e31a34405840d0826382c4fc8647218229cc8178b7b215129ce23f8f47095612143ea921314e63f1c9708d4f00164d02970c0110dd129ce978800b0dde353c0078eaf04d229ca4fcc9f909a6202c346931725c24d1429f92db07de1eec900865926b30a4c8555345a1724d64120934514ff29fc1d35345a68a42e29acd03101d24b4c85c8c0b1812383402a935907da0fbc217852f090222d46a882230412082c13382c3073a4bec0cd8186916b0e9c3d087a723c21bbc45a935b801e3ac29acd0b90f6a)))) (q (q (ReplayFast.packedGroup 6 0x18562f185e9019212f425d86dd0db21b5c1cc8395071e0e1c11e8c1b24ca189c2538ac10c2a2abc1f98693157e4ab4458831f153512ee06486dd0db2331425d895f0dfa18f451246fd897603249df8c950dae1b74313844b16be33143148255085e136431ec23d18251366020801b045a1db438580ab015217cc1af85b104fa11ac42786328977032466480c9198a1a7c4eb8cca824b150409243f98fe6186a1fac0b10c2201020bac05b017d032606492a307ea0fe40ba839b07320e3c125844b0976178c1c79289011d12ee2f18399071e26fc94481a784960232064d2a307ea14bc0ba839b085e03244c3838f070e1364191878904aa12ec1cc838f049e17b404980e30bc6069c399863d17de1bf458a473387320e3c1278bc316221bf612088748c7b005c39944d982ea0e6c95180c9130e17a42ed8399071e0e1c191824f0c7a112c2218b4316ae2d9c5b98b090a020c5426c8241140118f636b86dd0c521b6c36b86670566261c0ba839b09764a8c12a844b0df90fd60ba839b254610bc06489870db61b5c2f485db0802001c24d84430f12140412a866709760acc4f7893a873701742af840082eb4a8c31e844b0bda178c95183f301da10b41fa80c90736176c1c381d30ea6060404081748c7b4a8c21780c9130e1b7436d86d70c7a199c15984bb134e4a2c12a89ef93de2a1c5da49ef84621db43858017015606b45438bd4934f18f449dc6db0dae199c15992a308961e2412a86fd950e2d4231ed3bf0192176c95183f30bd2178c28084c709250aa64da89a7021a232a064d2a301d604044c3847f0dba1b642f685e30bb60e641c78387063e0aa4004805d00b6015c1fa83f909764a2c0e880e32502069c0648b1913fa282449d8a03132216042d1868102be0d7c37e42a981d617a42f184c7071e0e1c4c3831f0dba1b6c36c8399072a12642af83f309760aa412593cb13fe27bc5028a0713fa282431e861119994f2e1c783990496178c58c9289011a112c4df53c98092181402553c78496021a9e2c6a906b14ab61cc8395071e0e1c669823d18452c66956823d04822c62642ccc3081a3212939c1d9067201a493953b589921222656c6d90dae32b2911d22307d932b634986950a5e0bf49124c8d854a07aa61ccc8d0bee30e232dc65b07d931d68f983f1196e31d49da8cac93d347bc1d2426d8dba1b5c1cc838704da112c31349d7871e0e1c4f489d706394f0e2638496a7830a7496453bf8dba1b5c2218626a77b083c11981e88eeb1dd411853bb90761dc29dcc2fd0d294ede3ae81e8a76b48543d284a7074a4ece3468482a763103c59d41298252073a373c6e7045d18d631a88430e894ebe4fd8742a75b01640bf8077016d4eae3fd8772a75314f42445365a6ca1f3a427c84f10114e9e29e8a72a74b08ec3aa81e8a747478411853a186222a921bdc1dd0fda1fac37b872b01ae0dec0a5539f8b0e15aa9cec36d03a1011e02382f902b14e6e291851b07814e662b080ed09314e5e05f80b90502039a9cac013003a34a296ac25525a94e4e09c804ea7231e741f6538f87920f129c6c7090f7d4e2e95f9278a71347849ae5387881a0e9c1f7849d0a5e12629c2c2b304154e0e913822ea70309541598a86a6ff1584076849aa6fb0394045537b802e2be29bcc6e90e6e059a9bbc059030d4dd6061881ea6e7003c57c4b2996522c9c1ce4be997d22f941ce47c5886a1f14319526184ce49829b8d22704594dbe2538644a6db0aec147536b89f204c29adc413081a387253cc4a7145b29e43d0879d07da10bc51683c6a6b3129c7b15353800247bc204534f9da20f3c6795237a46e15129a0c233045d4cb600986eea4e349c435f52db8f3a0fba95dc2bf262547e644992d897f7062c0384bcd8a5e121a53cc3a107920f14516c4c914f1207e120806e8fd31214346c3c909920f1232dd32d0f7d119e516820c87a30c3c543427b89e24a641e2846f103d02461e8827b0122119c07680eb0be640c47e490ab1e920af418790b9219a0a4c20684b50cb5119e048846707a209ec34646c58bfe18aa346c6470be642e420687e9093a1a343628bad893614bc577caef07dd1a36206868d0ee622d63d283a68d1b1a346a8822304120954116823104824b6c70689db20611a362068aef07da10bc1f7852f074e1e9c3c3868d116a40c2577c7b523de0e9a3f4c4990a5e15841f790310f761efc90086f10d1b4b6c1188255041a0acc9ac4411802a4d6a204c40d074d024623383d104f6191c54192630d1a024424e87e915de10341d393570f421e7420883ed093610bc26f92a30786323c12a823105fa1a642c88409168f0e3435b4aef950630146038f47103e132426f84f1091610247e3859100221a64375934105fa1dcc12a8230903f0f1424d83db0aad1fa624e8d4f081a0e9c3d0879d08220fb424d842f09e20f0c69083c9191e2114134801719dd1a3607680eb0d1a207c20687e915de2c5e0088af98dca21143ce91f895df3f447e28fad096a0c3c14f83a70edf1dbc14847e99e8a3c6c3f48f3094ff0a4c4a1d2010dd1207e8178fc721521fa697082bd0f6f0c3c9aa468d9a9e356469b8d211a9a342420682bd061e12d4149865b8ede0e9a048c64708ce0f449318a8325a609ec1f28499092e14bc2a684c909be13c4211894314fe10341f793570f6e) (q (ReplayFast.packedGroup 6 0x14097895b020a2c3a61cc1e103be247c0f2886d000602dc4a48099160d308638086e285ef087c5a1805085df0bdc177820a805b1c743d286eb01fa00b41d24c1b8a821222609c059038229d4074817f0b1a06a2607c3df0785094673381ad1e610936126838b04a1302e00d84312611140e13e846b0c6505e61768519029205e406b44ff8a06175c27f4c07880e102c3f54bef8b8e074a5eac019001e358a5e1c541090d2ed6291851b07892e7627483c6971f12145b9d21d07492dbe0298265016e0da41064b6780b611141ff4b5f88960ffa164c2c904192d6e26a848496af12d41d280fd16a31c7c3d34b4385e6082a59bc3710b8e0742598c34106492cb62538a7a964316e434886ca956b0f0c1e385b515692c6620783a2962b17049ce4b118b2e06a239dc73b0f7d2c26134820c885713dc0994427885617842134add879e0e8a560c13b00752ace29e8ab2957f157424d4ab784460822503c691140d2ad628e85f095670fc4926848895630da409685c103a52abe2e285c70c592a6e25a83a495271c7c3ea4a7b946e0e9a524c405074d28de90e8486946b0c7c0bf4a2b8bee30a2514c5c10399289e28d8a258b7a0c9a510c6c30cc9287e2ae8400943b10341f64a1b80a6036c00586fd01120d1c9444a1780b61002509c66119c5283e07584f3092d282e2c292bf247e1ab418a8196940f16fc5034a09817a02ec2e0812d06d201640e74a0786d6198c365406d804a01b2295c52b05f60562502c52b02a9280627b83c693ff29240a349f78482207c654822c93df16242c7849893d7023c044828301c9279602b842107fd275e00b870b24da02ac961811c84f70884162820a8083010413d49c780824d32412c0411049155e02085568e2f010497d45f180821c5a0c2c04103090e760209282864f01042f8432580820e72157c32506fe0c9a156c2af07120ab24dfc8930749269e3af81e8932f02c44ea499182be25ba4c3ca35146e1a0451949798f4a206a4afc1ed128b4774243493b8f0e0a42498d2c50749243e120822c916f16c41af928491674b8439281169163129c41b484f856620ae2648bc68f1349bc35f475392f2271c0ae8a928e6703b42b081808dbb27f449e815d13251b6e48b899702c2264236cc09b0132196a36bc0db009517b63a98a6a88cf095423345e9878e1e8421793908bc70bb428c846b04fa19dc31989fb105d176e1f8842f276a0f1a1fac83923c208bc30b86888733002c39f4395862a08c21c7c13b12010e1e15c828e861b1e941d24303847a2cfa136c4f705a102c6551815d1309010613680b10dae1b6418186951986010465d86dd0db6199c159862904aa316c1888a86808302c413686d70db20c0c34a8cc319661b6c1cc838f196e303c125869f047a01043248a28860709b436e86d70c4e02c418180b113ca1b5c36c86930a5e0bf436e862904aa189c21785ed0bb60e3c1c3809308aa08c43b98c750ac20c72181cb5b08a24b7461c427789e2126a136c0b10bda178c21186d70dba189c217862904aa32b413686db0db20e5432d83ed14264ab43df88b70de22acc55b823104ee0c0c18687330f12002c97592e9121e22cc0ed82ed25f10e5636b86dd0c4e10bc3148255195a02c442786d70dba189c217862904aa1b642f485e3072a0e3c1fa8c7d199a20ac2638b9d056212d453788b714e10fd636b86dd0c4e10bc3148255071e0e6412586d9072a10341fa8c07190222dc11e8b8f05620a944fb48978a860c54912484f990a334a399c2fd11621cca3c4c0b10bc6176c498927f0ad51d4e30989f08e671b645098ab10d06225a136c6dd0dae18a412a8627085e32b4399838f0732094c05885ed0bc610a436b86dd0c4e10bc36d86d9072a0e1c3a9878919a6308c59b824707da2844507826d0f691e2605885ed0bc610a450986dd0dae18a412a8627085e22dc05885ed0bc610a41c7839904a61b6458c8a108ea71b5c36e8627085e333460d8c811662091c1f687b50eaa47bc0f483a307924b5a3a8c2410cb51cce1cc8395071e0e1c399841316421034399cc7d081e2cb237ec00b14f51b363aa81ea8d4718ec31c92c88c9714fc243463da4ea1faa30ac3c90749136625383a4899f480414744bba3ea0fba058c95f01611196202808c81634efc058426d8c7603263aa81ec8163032436e86db0dae02c4314826d0c7a328c23284bb0ca6193451544bb993a08f460544658bb617a406486dd0dae02c4314826d0c7a13e464e84bb0bc631c425e8ca11816129c11e8a1681631b7436b8629019209b431e861501620324136863d047a17cc61040b18bb617a4064826d0c7a13e412a84d909761b7436b8627089610bc3258ab509a6135426784cb16de006c116876d0ee61dac38587390ffe02a405586cd0162186c23286a28d9b032455a86d90dae184423586a314260fcc34989450d3e3352351cadd0db21b5c366835f0d82215c3a88657037616142bb86a302d24ee466e464b8dae1b7431386d9143a288430a861114160fcc3498a1b0d0227aa30ac5f3199d136636e86d70c521b6436e8615144a1b6c514804101921b5c2f485db04aa09b431e84f9143e192c313844b16de10bc26c46158dba1b5c31485e30bd2032425e84bb0db2176c136861518fa3334253863d09f22ad455e463d8db61b5c2f485db144d) (ReplayFast.packedGroup 6 0x16c40bf85cf115d03560f281df10f6078c42f81e110da07541c2815d113e173c45785b1037e003c06a876705d2085419a81470d231cac946468f8e961d3491f872b03320de40a345cf8cc62c821b9c37306ea27fc0cc432383ca077c43d81e110da0604456815f16f1064e1c98027071a0e141cb8b7f00162b940658b8b0326084c5c2820f0412095410a81e503be21ec0f1885f020604fc00280d115ae078443681d50c6222a42bf86e50ece478419a81e703321bcc1be83530451064e0f281df10f6078c42f8103032503460f281df10f6078c42f81311156041c5ba40cb804e002c0688ae5019600bc012838d07260e5c1c28b7f01aa2e2a0c9c38d07260e5c1c28b7f01ab07940f08001108a1d54202871103d1032e01380d100162b9400281df03c2078c46088cd0196057c48381930afe03520c9cb8b03be078c48183a50c621e9c09886ef00222dd206ac0d11716032c0ad81e303be23340f088c102be057447e80d5120e064c191868f0eea242442586f30f190c8e0f181e11182077c46680cb02b6057447e838d070a0c8a0c9c393071a17940f184a705622e64472855d0c7e1ad448440d583c6241c0ef88cd03c223042ee85e50ad619fc348868f121624242d8835f0f1a1e2439e40cb83c6078446080d1000a000c0ef8b79030203542bf80ca81ab078c0ef88cd1716240c1d2863123de04c44828b7502220002065c1df03c2001400180d116f20604065856107260e342f281e301aa0ac435a88e50c7e242206ac0d103c6078446081930e861bdc3a087d90e7a4b44065847f16f2077c4668005000612e42e485cf126a06f41bb80d4926b077c0f081810abe2e5c29781e3119a025404d87cc8197000c00281e103be03445bc817f0302078c4608b8b0bd617742f28b99097e240c2bf84a703261bcc4258775019615923bac67f0d1e2424112c33b0d55032e06881e303c2230401385eb0bca12fc481857f032648fc5cc8b8b093e000c00281df16f205fc17e81810a5e233456b800b15ca07542b18ba7044a026406587750b621e5a112c1df000603440f28b39089602e2068c0d103c6078446085eb0bca089407b84c7120523561c68385063d08961c9838d03c608923b3c0010eaa07940f0884503da1014388c2330119089615388e481a3009c0058005000623540688af7004a04ec5db822505363132112c1e303be04bc159930b189903460018005004e002c46a8225129203c449a81df07260e34068809512a50346017827905d20344388876703f208624a9c2a7133d25260018005004e002c112802f11aa0e4c0f0838d12a62bca49ac1e503c21bbc00088450f4e1d5420283a5011a03d411981ec844b23541c981df03c20e5c0f18c9d11f2247c49a822512920814097895b020a2ba40128000929307840ef891f11aa0e4c0f2838d016e252404c8b4d12a70a9c14d895291ab0e4c0f281df03c20e5c0f18aed027600bc5d5812f12e6247c49a8225040a02dc46a894892e7078c0ef8aed02762eac097802f072607941cb80f10ec227844cf8225040a02dc51788d581322d123b0c393071a0a9a013c39303ca077c0f0838d072e0e1458f80270ec221ec48f88d518ea2c2a3b0cb0b000a009c3b08103161e07840f28b3310da2c740f181df025e0acc4b982930f0a1e9458f80f307492cce00281e303be009c3b08103161e04bc00181e5012a00945838adf017202dc0288205163617dc2288b2292e700140f181df004e1d840818b0f025e04c458f800303ca078417e8ca902fe21b461c8b1311aa058c49a8975040a2c2c3188b1b12e617dc2548b2309e22c9a3b0c027163e0e4c0f281e1071a0e5c1c28b0b0ec232a443688d5184a00023b0cb0b004e2c7c0f281e10ec221b465080f3163a237c18687848ec32c2c0138b1f07260e341cb8385190a23545998b1b18fa316c15982030ec2309647c8c249667009c46a8b0b163e0e4c0f2838d072e0e140f18b3315be01446128c9d1872081462d4b339616009c6388ca11286237c58e48f9a3de1d541d280f503d5237e078828c91ab07940f1820f005e014456f4027963e00140f281df03c2078c42f88c1119a31f46508c85163a23e446f820500a2235456f802719522ccc1668b0f262213241e28b2309aa2c9c24b849d26aa1e8c1d24b3383c6078446081df119a32a465088f9163a3254297800507260e1459982d3026213249088b2709e217cc5914ca9800a000c0ef81e105fa05740bf8b1299470cd419c8ad2994331f400281df03c60acc0978b0f19464c646504ca383be078c08781091199328600281e303be0acc0978b0f163e0e4c1c68397070a30945858c9d119a325408989050c62240c07b91ea993b03cc0788930937f12744df4c85800607940ef8c8498fb07940f18c7d00a20032318c5eb0bca18c264ac1e303be2334002800303c20604483815f1625320627982d098fb2c6c00281df03c62c2c63e82b3025e2c3c15c8b1c98fb083c00181e503be078c63e885f119a3204642c255013202dc5834c81963e0e4c1c68397070a309464082030bee007459185f5161e0f1427b8b3299031d943b087a50eaa0e9407b81ea98fb083c58f8393071a0e5c1c28c7581e603c44988c2498e3008c1c981e503c20e5c0f1886d118200bc49a8c3918b608141124c5b83c6078446081df123e))) (q (ReplayFast.packedGroup 6 0x14ec0ef864903c20d0c1bb8351069e0d544cc89a902ae081431089d106f61a0416b85348b4f0e4c1c282d085af07940ef887f0c4a272416b872d13f6140a16bc1e503be21fc2348031072607541c2869102924af408085a705ae198c4e7434381a6057429d81e503be21fc06781d503c20e342f2834304e209f44cc89d10c16188c31089c11392055c34d84690b5a1ad435f868115510d0e069815d0a7607940ef887f065e19240ea928d06fa1cac3c8869113820d0c30689d28687034c0ae81df0c92079443f81d50a760cbc946872b06fa1e4434889c10c162744546884d071a179435b80d3065e057406781df03c21a044ea87130d5618ec30989a506861b6a348c03108d2052c0c680d88a77077c36a86d313a218244e945358c0a270226dc061085910d601782790d22052a069c1e101a626141bdc5e5168d034e0ef81e112520d4c0f288730c921a7419880d313060bb428c837b0d2e10d4138827d129e18844c044358d3a1a5c17686d103c2079443981df125207545468a970f9220543bb87ed247a260430f862112f6253c2d7809b086a17dc12e437b83c2077c06785dd070a33441bd86cb02ae077c0f089290b621b440f2887303aa136c4c0827d08d62a341ac88330d4e19e226dc1df03c224a42d886d103ca21cc0ea86bf10a6215c42c9275151a19e413886a7129e195c311845f12f50dee36881e103ca21cc06781df03aa191c33b8827106649bc546827104fa253c4c086210d76055a069c69d0c92034c34b80cf19a207840f2887303be0dec4c086110c261d4c4a084db160a00c401789750c1a24da26dc1e50bde17940f184db0c1a48bc02444db83ca0e341cb81e3135a012a1bdc1e103ca21cc0f186090c0e24dc154c051005e2c12069c5eb072619f40ef81e11252192406781e30cbe19744ae8135020a1b0c5e440cf8bba077c0f0838503c619fc06986cb06f6197c32e8135019e0aa4189864909b605744bf895d02262ec226dc1df03c604d44d489cf021a2ec2154c1df03c604d42f2838d0cfe1ad44db8aa3153a29dc0898bc10d3e2f12067c67f0bba0e1436586470bca0e3435a81df03aa078c29a85410a7620c446289870da2033c0af88cb055226d428687eb0fbe136a067c6d103be078c09a81e503aa078448e886b12b2259c08282e106ae143426d8bc10fc21f7435292b1152e1e5406781489063077c0f0899686f7034c2f2838d0cfe1ad40ef81e106f620c44cbc16302c21a1449748318cfe17741c286cb0c8e07940f0896d1062232c0af886b08d6117c4b5861f12c520c641888c4932307940ef887904fa26e24b6c1df03c226ec0af896c930f077c0f08990919707940ef887908d6117c4dc861f136523160ef81e103c622fc0af88ca906314ec29a81d50c79051e3a2818d028d0dee33f85dd070a034c36586470bca0e3435a831506f51fb60f281e110e6140c22f89810c3e25ea340c15d0b0a2752324c1df03c2078c467815d118918f636982ed0a3218f433b437b83ca077c0ea81e103c626dc4538aa312d2240455086d10b0a0bb428c8677105e20c44fd8503153e187c54c85af08be195a069c5e5071a19fc35a81e503be07540f081e302ae1b3c4cb8681136e229c5518969120216c42c2864904fa09e41388a9f13ce261c304860b0c462a845478a990a3200c4234809b0fda0dec37b818d01a519260f089690bca0e3433f86b51546161419d81df136e16c41af81e31202079445386cf03aa2e1454688590d822ed454f86491542181c54784690a2e0d625dac1d5151a20540f28503114d2e160ef89b70b62078c48081e5114e1b3c0ea82e905da279c5508609153e11ac3068633151e204c28b86568dbf035c37b86de932f077c0f086870d06265a340c1df03c21a044c8c99113792dfe5f08b1308262fb2599c4d3268d2c865da832695af03dc1d34ad1872e0e340f081e5278d2a162fb8eaa945f17dc1118eaa944f0f0c1e383c909922e3a128c2511e3527fe4ff8f51095243024ffc4a709563d1a4f0c3df255525ce11d81e892b716d427d495383b6075c26a811880d707640ee806a825b04b42e081ce8b4f14242d385d29293038c54280e4927308f41174935859a2c22485c3c508de0f1a484d21f03d9241e29085270925241660d854124cd240e200846d080523f6374871b240203fc0b0829091a71efc1f848cd800a000c950406d80da03ea460c7a3242622b22e3c5c70d9522be23689ef0936289c24c48ad8952121a455c4ef078d22a611d920b03da227e38d875a90f7002c8f1486d83ca07841c685ef0bca0e5c21181a690bf07840f188d701e624e23ecc29b0952485a136c39303be0e140f1812f04da04c23c6c2fd05211e26005804a8eeb17dc6214767853a1a7c3e9474d83ca077c05c45138a263242388c1e503be111405c46f996ba157c5a046f3841e0122347c69f096a0a9432245cf88860ffa289c55f17b90dce5ee83cf15d50cd61f980b886472b441484215879e009a0c9c29b0521035614d88d281a3077c0f180eb0df1032e1c9838d072e0e1459484a9163d009e2f581e503c217940f180cb10da217c01380f3098e22a2013c1e503be032c43d81e310be07844368027001600140018393071a0e5c1c28ae515ae2e2c5bf80d1064618c40c988a916ea15fc289812f06e61a3c06a81bb16f2) (q (ReplayFast.packedGroup 6 0x55c02881e103062fe45f681b58d3e2fc20bcc9b913a21a144ec41578d3605e40ef838d0bca1e640ab81b383be187c1bd89ca82f301440ef81e103061e6434d842f03ca077c0bc8621017a2d041bd8881013a266a067c0bd019d05e62f2838d03be055e35b89d8828f014c3a640d384aa02da058c1e103be02c41bd892e819f02745a040b183be0784494891d0306014434e86850d322fe2028c1e503be078406780b101a6058c0b0886500a224ac13e846b028e05e40ab8355036905e60a381e10162034c0b181e503be05844328051125611ac36a81d5071a17940d985031026195c2bb8178836707840ef81e31172143428c8927086a24b20a3c1e10162034c0b0816303be0e342f28147066205e635b892e828f034c058816302c2077c0f085a302ae1684491862512320d440f188b90b3e249c21a892d05da0794432805112560366235827d03aa48f2028c0b101a605840b181df03c201442d185a102ae187c49140518162034c0b18161028e03640ef81e106f624bc19885770da2079443281e31172033c2f5839303aa195c42586ab02f2247c01881b3125a182433e8051160a1b0c34b41b383be07842f585e50c72131c492417983be07841bd892f07260e34303892d0c760ac448d414783be078c0f088b90a2e146448f86071259036606981df0162058c0b081e106f624bc19886d103ca21940f188b9019e07542e5845f08d2248c48f861f0c46181c0ab8919125a0d5413882ed24e1034e06981df0162231406c896d0a320bb40f0891d0af2033c1bd8987067606c431d8761133903660a381df01a602c40f081b701b206cc2cf85a3136a10d40ab414783be034c1c685e50da205e206cc1df01a602c44628517135e094c303899103be26e40db81e510f218344c6802f01b21e440a3425383be079443c81e1123a17bc2f2806100ca10b44d841b783be079443c846b08d226e430389ae836702c40ef81e101a624742bc81e510f223140ea86570f2e174c425923f257a4ac40d989b90c12181c4c689af04f20ba434841b38162077c0f080d3123a15e446280cf071a17bc2f286b7130e1c4c30889b10ec2267426d92f282f31adc4de40d383ca0784058815f10d606cc4b5846b04fa077c0bc815701a6169406781b58d7e4c0442a41b383be07840bc81570d9e034c0f280b102be21ac2d288c5019e078c1bd86bf130e1a5c429885710b215dc6689275036625b43048607055224ca0d9c1e503c221ac0ea82ed0a3219e432b86a908be2a344b182710c46251a0bcc0d303ca0784058815f10d6169406785eb0726077c0ea817912d6188430f837b128e258c05e81b3130e09c404c845f16c62dc436886c316da19f45b4896d0ce219cc9e2417983c202c40af88c5019e17ac1c981df03c605e44b68343086a256409a810517921b0c33e417983ca07840af886b08d609f436a85a5118a075428c8179036707841c685e50aee1adc4b741798cae051e409863281a707940f080b102be21ac46280cf03be0ddc1af81b3035e0d6c1ab8157128e2564310834312d625b42358179004a00bc37589330eca08141018c4b0d86169a058c1df03c2034c4db8147153e02c41af835b02ae188451940b183c2034c4b481df136e051c54f837b01620cec2c281e31202094c550851905da0b5c0f288a7019e07540da81570b621afc42b88590cae2a3422f82711532188c51941b583ca229c0ef89b703aa188430f8a33153209c42d7845f06b106c697b8678828f078c069890104a62a8416b81e112d2079445381df136e07541c685e50a7609f428c82ed06760dd40db81b503620df43c892e3028d0dd619d858508d609f428c82ed06b2174c0d981af257a1d140c684b284a70b5c06981e3120207844b481e5114e077c4db80cf0bd60e4c0ea838d0bca094c17482e113ce29dc3048343153e055c23586b70cfa18340588647151e161428b88b685af034c0ef89b703c20e342f286d10a75094e06985d10b920b5c0f1890103c225a40f288a703be26dc06781d5071a17941cb837d24f21e441ba92bf151e14d44f3802f0d6e02c430385850e262a7c235861301b2280c03082528a6b034c2e885c905ae14d22e8c1df136e07841af835702ae0d0c53b45c983c2034c4b481df136e0e342f2833b0a771adc058453583c624040f0896903ca229c0ea837d06ea18345474375a5c61e4428b869085af0794453827904fa279c3048a9e81a7033c0f281df03aa078432480d302ba0cbc43f82d70b92174428685170a32273c4e089d306ea10d40ab85350a762a3413c827d131e182c4e8453b83be0ba4306898e8a6b17ac1c988590d7a191c33e44358bd60e4c32e867c86eb077c0f0834f06aa26a41a1815685af077c069815d03ca21fc1978649019e0e4c0f0838d05ae263c017827905d20dd40ab843513a211ac29a866b01e20ac44d2453583be07841c6839700c2018c12986da886b07940ef887f03aa187c31089c9017a266422f880d06a22b5436f43758c920ba40f281df02ba21fc13c802f065e07543678355086a2a341be818d10b21e4406c85cb0d7d0b5e0ef80d302ba079443f8649019e07540f0838d0bca14ec16b837505c20bb44d489d30c122744235834302ae14d43238661139e16a435e88570cae1adc34045358bd6338a1a1c5eb0cbe338a16bc0d302ba) (ReplayFast.packedGroup 6 0x3ac475c8eb7109a3ad427787130bd1214e1ef83c4909b129c20487a10f3a28742178a011cfe00749a9484b881a007457c48479dfe12d473848338a7e47fa418c7bf07dd209e3c287a5271e0e92406c01d0ddd1fb600e89430fcf0a741c346cd8d9a1df2262ced5053a13141588e8905720a3c57087850efa1e943f887e7074d13161e483df1262084c67c44c3898a177c26147eb854a1d543f892930fcf185c9b745e9881a17a420447918f22197c54285f70fcd1e2e76b86bb0f151b7e764823d1d8a103420486df0f421b0c3f98ecf0d3e18723f3cec91d8a1c4420487a70f461e1c3fc87e71d9e1b0c75f829d0c8a190c34e866f0d2a199c17e82b305191f9e3478e688dbf3b14764823d08121e848f0879d045a1b7c50e47e18ff21d6a3c8c5f71d951d9e76a840d1db11d4e744840d1d191d1e29e86b588121034339d2db0f41197e33987470d6a1d4c3b387910cbe1a44778844314023a2c35d82b915c1197e35a8791053a1f7c32f8f0b0f923c123efcef91de61f2618887448f233bd432f8f068ecf3b5c32f8ed28ea73b0c32f8ec68e8f19cc2fb87468e9f0c3c3a5c94324051d1e7558ecb1d7e3b1c14e86911d9e0c447648745847a242449c472b856619a2389c4b51ccd1c4625a8e688d231b0c35346738e261c4436186a50a5e158c39586730d22129c76d8ef51d4a110c500830f0c5a3a3c12a82b9150d1a4602b8691090e1f2c3ea91ef0f0e0e9c20283ff08863bd474e830f24051c4638980570e2219cc3a284a71db63bd478a844314020c447478f0d0572303c11e829319fe4814995474580ae1d14348c0571da6110c50083ff0d22101456d46739d72129c33947458e8a14bc2008403080a110c1d38ef51df23bcc3d1829d0d3e1fe49b74745890e1f2c8f783a7080a0ffc2218ef51df21d9c77946739d62110c50086910ce51c4e38986c30bee1cae7558ecb1d7e129c14e8ec90d4a08f4297895e8e27015c2fb87119d563b2c75f8ecf094e0a7418886fb8522485c376c7850a5e1e9452484008d4b015c35284008cdb0a4c34582b30d7219b236fc42f0db7095431646d988420c9a36bc56900491afe14e86bd8626150490b46bb847a3c1235aceb10cbe3ad2357ce73096a3c1a353c0570aba287c352c42112f91a4600e86111d0d19ce02b86728d030ffc20184050a5e29ea33cc7f30f4119ce7588eb90886129c201852f0b9119c62218c0e8cd7129c2548e768cc31bbc3ea8bc28cbf110c45546498a5e051231ecec30c77110c1ff8633956a100a30fc4a70c0d18462218a268c0f007c2e9c4d5266d174607f92930b97062c119808e8b931f4424342dd8d9e0b72154c1db0551055e0ed81568b8f0d8416945a7865e282a2d1c1d7116d15de2c192728adf01544e3456d83b618f22a2c33b0df514ee00f89528a6b002c36b43098a320c22112c5850449136e00d8bd484ef03ac13b44b38b0a1c4a096c3690259117e02d871086e30dc42e3443586e22fba214c51f14250bee17d8a04808f14a4023437d85f205521bbc47101c50dd61d38405083636dc0da84091d650dce0f5829d053639da1acc56f0baa15b21aac26104190d4e166820c84e709cc319434388e2039444e80e286130bb433b42d7908e1cac0a442b189ee0f12154c51905da4bba129c5850d5d093e9058719000106f60ae895683770a743768484836f077c0f18005026106d602b840083671b0c34d418384aa02f2069c4310f99031e277849a8163112c201405180c62582012c1df03c2060c0288bed018e0e341cb824b03660184012805103be07840c180b10bd617740f281e310b6221c448886706a616940698579065e065c33f873d25a21f8c0dd85450202041c23f888f0d361b0c27e41b3804a01440ef81e103062fb40f2838d0bde17941cb8b13049e09040d9842916fe22220d9c1df03c2060c0288025072e0e341278bed162609040f288871122034c33f8867065e15e405885a503c6216c1c983e50a8e1f9c3a3819501e20aac44240d383ca0e342f286b517f21a1444a402580a2077c0f0818317da00940698be1028a015c589841b17b10516202840081a72fb42068bd8804b077c0f0818300a22fb401280c7847a2f2a012c05103be07840c180b103ca17bc2f28025018e2f8421486d901a62d02063c1df03c2060c02880b1018e016c067c44b0e99031e5a08099012a4dc2062cbd90bd617bc1b983e3004d009602881df03c2060c0588bed15b207541c6839703c6069c589824f127a236450689fd0af216941a9832f004a2f84067867f142e151c5a087e70fca03140638747151a1e5c0a28194819f0e342f286b517f21a14508402595b2075436c81bd0e961d3c968923f0dee0654012845f019e1e5411681430ed6035c3ff827d0c3500961f6865b0f6a1efc13887ff0dde186c012846b01ad069e0f281e102f30e341cb81a681a7014c3a6842f01a6196a0abc2ed0a324a3a06cd3af032902c6058837b0d3102c60ef81e1030601445fc8bed036a077c0f0818300a22fe42f2838d0d6a055c05889d5137a1a1c19789df02f203641848bd281b3077c0f280d9110105e60f181df11a20b8417689ab06862772067c25503ca077c21780ce82af01440ef81e1030607941c685e502ae1ad45fc8179036e27544de88810d0e277c310861f0366033c4cd41b783be))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc955848707922dca3f5c6110fd63bfc44a8e7711133b6c14d8f0d0f17102420687a70f164b223f5c611112a130c4a387eb11121e9c3d1875f0f0e484c3fc81eb0c86083c10582b3090a0a3c3268e83123a3b72444c947074e0e943b387530792213448e82c3078a19f42648a6d037639d4787864f178d1fae4a387eb0f4e1e8c3af878724261fe40f581ed090a191410782330992082c1e282b30bfa0a3c2f68ed88fd71fac4444947853a0a9473547eb854a0e9c1d283c9078a132424287cb0e321fac07e800b1283088c9c9493d853a188a3f5c719054a03f43f5813b19f924de16689338416180c334492b946e0e923c5c7870a0904f61f48895027a3c144958efb08121e9c3af878b1e0d24be35d9292925b4bd4322492b9de23c142f98f091e0e39cc26182a50f161d743ad87a50ff224ac34789011e1524ae77883a7074a10141e483af079e06d45338cfb12b6002c1118521009d249e29f830f242d247e3618666914f14fc1f7482f8eba1e14311c50503d516763d1921316b513fe20281b50a5e121c3e987cb0c2e03220ddc29d090a06ec3e5875523de07b430b83a685f71e9490a88a6827b0fa444a84c3027a0bec7388e6f1cea17cc2048e790f4e1e8c3af921316b6398c1668e6b0416083c1b942fb85f63bfc77a89251e190bee15282fb09fe3bbc7798ed3081a2424964877d0a0b083c9c2828e89ff0a942f988ab0ebe1e1c646820f04160acc166850485f70a9417d8eef1de63a1c20692d912122cec3d3877d0e3e03f4769810d051d0bee15288ab0ebe4a4c11984ff11561c7c07f818b01fa17cc59d8485080a160c3e5808d23de1fc41d28643075611842b68a630b3a11c422a413d87d2225409e82fb1cee39bc73a8e6b0be60a7473c89010f9239ea17dc2fb1dea3b6c2f988ab05363c4c3af82cd263207aa17dc05703de0a9417d862323de24241d283af1de5188e3be87cb090e14bc2008405074e4b243d1820f0ff2082c32182b3059a1934282c28f1db90bee1528b3b090a10143e581b50e321d548f787f10fd614bc07f80fd191a4a4c1d2936f0c862d945b08ed9006a0ba413a833924322f1c1a78792827b015c09e8e6f1cc6135424287cb23de0e9c1d2840507920f3c1ff82fb19d104f602b84c3027a3bd474784d51676121420287cb07fe47bc1d283c9079e33fc17dc00b04460824027862305f6183a09ec2a5027a1324282882f09fe3a1c76989090efa0a3c159810d0cd20bec4754909a3de1fac1d3482f9de6135474645058a0a3a1c26b8ef68a0b17cc26a8e9089ff22ac1dd86ee827b0a941f28b3b090a299c20287cb09fe06d438c91ef0fe21fac323895b01fe03f41d286431de63a342828583027a0f2c33b841d0f8620ba44ac895123e3acc75a8eb91cce130c4848ead053e0b0c426891d1d6e3aec33e840d14da193459d49099d72399c75b840d167613244844925881a47e41dd8b3a923f2d1402b863b1129247615882cd26792466111804e921339fc73383c510a60f6c6778153027623ac14f8eac912b22547584901859a234636188cb841622e63018666912b3ad42618eb9112a22e473348c58d861a9245cc5f31d7622ac3c38ead116f0a7c533828f075e0acc52b86010cd122ae3ea87a7114f12141d783a4912b132424287cb23de0e941e483cf19de28bc649488588e2022a435c3cf074921361ed84e707891c463c38a22898b161c2c7840087d313141f4871110a9209e37787d50ff918f6541832687d31314413863d109a21ac44283e90bea2d2445388951d01229e7628ec9081a10243d087a70f3a1bbc1f68011085e303c67843e987d23b3244ad29901d613c413b88878876113424b858716410fa67808f0f081a10243d087a70f3a2034748929904ee10bc29783e8910b221444385f509923b2c1e283c9074a1e8c3fc888f054a39a2448c53f07e1223e3268642910f22142648f131d9a3c044298f0f1a02103410992c9054a39e2442c8850bea221a444ce71081239d2443cec51d8e12143e591ef08123b22442cf011e1212143e591ef08123c3a435cec30bea3bda31ec84d098a18f443587118bea1c42440cb69096a2ce2439cef5096a39ba388c7111d9521ae4338b6d1e263bdc43984a708863c244f284e909be0c9a31ec84d098a18f443584c90bea21ca43fc29d26d921ce433805716da3bdc22189e508060f041ed85fd064e16e4313486b8c7a21cc2fa886700ae2db47898ef7088627942018f0f0aaa1574193886b1e2d21ce02b85f51dee3c24221840307fe14bc2028835090518f602b8b490c7921ae35984df27361a7c55e484d898a2132433c0570872107c1ff4857827200ea42acf13096a39e2426c5f7108f17cc7664827898a3aac3c8c5f51d751cae2178c0e8cbf157450f88af080513163c8865f109a13144238827096a3b2c77a8f0d081a1caa413ce691cea1034737872b847a209c36fc0010dd61d543b98856898b131439586df10aa219c7828ef309de214c67e8013042600043aa8c8d1ce921567778efd1df608f42778854898b19ac2624827a6ae07fc11644c5898a1cae7658eff10ce3c32262c6df098a219c7798ed9053a1fb474684f70562209c300872b051d219e20487a10f4e47843af8857847a08b40f981e8898b3bbc2628efc90ab214c67c8213271e0f5a426ceab1d66) (q (ReplayFast.packedGroup 6 0x2212275c4eb092616e42db86650bf6189a4c6c32709c219ec2498a210ad50e461b1888100ae0e441a4898d0db206d41ff854b086e0c9a36cc41f0db126362208b9c872319ac1b1849d072212642a584970b6a220438984e110ce0c9a4bfc20d260a082248dc2230415188676d84b51cd50e461b180eb01da1d9c02b8881093a1c4c13d8873092615742aa854b06f6219c193867b0cd21994159891b0412189431083ff0c1e10141e483a30f4e1e1c14783909237181411181510a5921ce02b849109c21004210897e8e2721542f988728d5f33a425a8cfe8cd71c4c75c43638cd61aba1b0c36106c506f64c681bd123605844d241bd82c606f24c6c95114a2057c4ce498787ba0f124c2c33f2511260e07584f106e92606187829092ff015c4bdc403120628924bad25b063a0d8e1b1820c92db0a3c08680fc86d7099c106836b0c5925ae2ea85d7098d25a62f085e7098d259e361869292c7087c105495f8f4e0e92476ca4f133a041c47146358b7607322b8c5711346041447646179d060c3c73e45cf85e605522b8c113021a23222acc8eb020e26821c8c95f1db50dd624b85cf0935072e0a988ea827b074c21a836d0cce180c103404387d2010c09e8375116a072c3d3875f0f0e0d242ac8753041e0824105876703da08cc30b83911216108c2c7858909250e461a48ce306ce13c416983910dc20f0c60783d90ae203944f78597000e0014043461784661d9c1048349116a185c1e38853121618d4046892f8502039231ac1850926164c263461784660d241058ce304120d9c27882d307221b841e18c0f0bfa0f642b880e5011a164c2cc8a6f14be29ac44d86170c691d9e4a38e7705363b6a370c3bf0dc11d4e0f58373128e3b6a2e7c587098d15662ac841f0842131c2b883c707e6124a2b8c4f109d20c9c5b68b69167a4ce45a6455980ae173a1a4c4df07b60f120e5c8b5074e0e9420283c9078a0f0c27884430ece1d4c49782bd03963c342048efe83970f244a3896308ae0d242ac81cb0c8a03f40018571027200d448c8cfc925f3c3c2048f008397251c4b18457069215640e5864501fa00242b88035001633f2465c33d011922d627783c5078e180430286650bd3189410443759d722d147338eb706ea3aec756829f12b23acc20485e90f4e13c43c3931d1cfd22563d383a691130c3c11846a7847a4ad22e5c23d256d168e1d986ea80870fa409e88950d4e010c73b88891dfd010e35383e9008604f22b8c28f15a61e1430b88b4808722544a38043125e15c43c58eef0b0317cc78045719da6133e2f98edc88af07ac1a1c4cf0eb5072e00380050ab2258c07f85cb15a5010e4a38043080a0e9c96487a7041e1d7c3c3820b0566251c4b1828f12ba3b62021d2d304f6251c1a1800700aa232c323894705660b2c16681cb0ae21b0c1a486450c861a74337866509c2010c34986d10cfe1534499838d0916155c52f88eb134229c422b85810a32168a1a4c81b103a1e943c3834892c30d2c1ce869492671adc92d86948ae3072c1598947055e15c424c849b004a146c19284c70b22164c499834c8ae3259c2b885d50bbe17842c3815508aa297c24b88eb1342298c21484590b5e15b4536437b8b161aca1a1c94706860dec465c20b041e180c0f592c90cd2199c3aa876709e61b0c3ef8753003e00021bdd2d304f60b2c46586c30d261a6c1bd8b3091970b2c15989471196002424c849b0016146c2758ab1098e21b42f08593064a03942b7808d1267258473a8e7b0f9239aa465c947000a03b42ac896301fe062c04481e5064a258407f87498316023a2acc71b0e3a1e8c3c28349874e0a3c3b34343a5a609ec4a389330012002c2ac86c310da232c16583250d860d2434a839d067a0d0a1a4c34906960d0e04687490686490a2acc94712664b4c13d8559041608341078603259224c433486670ece122c31287df0756298a2acc94705960b342ac89639cea39ac3c58e708ab30acc004800b128e15641ce8963064a2d645b1878b1699258e19e808d055e03943a483430a9e179c31384c7140e125a2acc559064a49f42f281e103be05fc2b5455992c615640cd81d302fd258e4a3896112c602342c689678ad6175c2da93c292c7002c03b80e5069a1784359496184660d245fb895f92be3b62499c0ed01d612442478a5f14ce1d9c3a9893305660b2c14781cb0f0a268438e87a5020e0e9407e83af1cdd1a9e09e88950d4e3bd473b85f31e263c343488f151db6252614d87c88d4f0fa409e889500ae251c4a4892f12c21a9c2ae8a1f080610143129249259125264a3886725a61a444b08e751db23c4418882910f0a1df438e87a50eaa03fc07e83a7074a0dcc949818b027210141e4820f046625240464961928e258420283a70f4e1e8c3af87f90c8a257434f8e7a92c306d41cd854b0d66257c3a28311061e3aa24afc2af1d323b7c34f831514a9257611e9292925f3bcc2f98f0e912b3ac42f98ebb1d6e0dd61ba8eac8fd7103420493530f420ee49c843759d72399c14f83751d6610243d387a30f0e1fe414786450c860acc34f866f123e3af21bace671d720a7c3488ebd0d3e191440d881d0f4a1e1c1ba82910abe0c4c74a413d87d204f43f588951e0e39cc4ae8efb1e0a10243d3875f125d25765ae895980ae18ea4abc7a712a71d7c3c38622929f) (ReplayFast.packedGroup 6 0x184224427b89aa4a920bbc061007205dc13d83e10d22277a13dc0610072047c7578cf51dd2251c00a8e6d1da211fc255827b01d2053474d417780c200e47578ee9128e3b9c76887c91dd902160028007036a0ffc042847101ca27ac1c5817711c92666166820a91fb1d740f64085800a001c47e808b01120d1c0424373800e2d7a08fc007023e0dcc06d88fd120e02c244fc2a50956227a499c29f01f9241e00383f302f602e247ec005000e06d40bb808886e70184224811f01da03a413dc06107c200e44998ed11dd239b474284ab09aa2d6c5e39215057209ec760411f80c2047c1b9844980723b8208fc00701b6266c08f80ef13b2078c47e84030892241c36c48fd87e626621b9c9dd00c20f840758373007239b21f0c06100723b921b9c9330ece0ab403080ef00723b44742801f1d362d4c7748ee706e6127447e83e1092621cc4efc5f31dd50f867738b531dd215542ae83f30db23bb41bd83e10d3e29741d58a6491fb001c0da8a1f0a5e3bb4189846f052215c63c3883e86e73a6c742800513ca10844ef88fd091a131c4b585230a4e07340278571041e0a3c902837291fb23f453449df9dce3ba42ae89de93cb3b9c7748007036a287c4efc48f1dda0dec34f8a6e93bb018423f80ef023e00e4736806108fe03bc08f8039126611fc077811f0ece3b447748e9b09563b9c0a680211d82088c10582b3047a2fda0a6c6ef11fa1f54243411f800e036c4cd89d903c6047c0a680b908921b624ecc0052791266e06d8005000e06d44cd8a1a8ce714fc206867325b127568ee8c8c913f03f444f8c8c93a700ac07e49b9a3763e4c4dc8d9a93a30f3c54d49cb803e1354413459d879e129c2ce49c9879e12a42cec59d0749271e4bc85d50bb2108c50d437d81b600141be49c1896a47324dcd013054a04ec8be89b7879e2d5a4d9c53f0b9126c629f84ab0b9126be25489ad8dde22aa4d5c13b09560a945ad8a9301f914d61de86ef0f550df629a837d009909fe06d8005000e09fc37e49a9854a12d407e89a596a20e9a4d1c4b515b52666003899887f30fe43d0499f862a4e0a4cec015003e34b24cdc58d0111266606d89790b7602e24bcc00712f1265e1078c6a932312ac0da852f090e1f2c38c87550ba3001400382a50ba1263e25384a91f192636254896093074abc184497981b647b405c836d86da073a4bac4a912b52586225895b800e1a02499c06100723aba45ac4ab0c0d0216944808511692396944807d116b16340da48858a3612fa42ac5d50bbe13ea3f4c0870116165c94447df89f6256c2de84028eaf16dc9cf4753a4061df43c0875523c207ac55d82308e5f48a41e34713a5e21d72370cc0f0446082410584290dc11b3611e86b183da1d74357c7a5242a1a8e3f483a48cd713c41e2465d8f4a47cc9c3443780ae1b64193843707fd18f60098639881a2be2310c40307fe16d42c485688c1f110436c45f1800a0f7c02745b9847a479a2a6c1e103ca021a288c20f0d9914164bc868e89d7146c2634221803e1baa103c221040d11be34f868888db07b41f4c61d07231fcc3ac436b83f21bba19ed20f090900e61568038865317dc77840438bee3ac201cc3e90072010a08ac30f0f0e1bbc08a829284f71d9c3ae87850a0a1d4a10ec943052106c61e7884483431bbc42287bf07560fb20c2c30f047a2cfc1598aa48073220424e8363007222d41a48983043a06841e283c71216214c2498497030a03942db8007000a17c404441a180720d8c45a834913060874440849d09d2498c0d084990362153c31e41b186c6127431089830cd61d9c42a888115061264412832701ca0abc4f7858d011a08cc1258ad307120af4327867d0c2e294a0d0c363007222d427492630cd60d244c1821d0ece2204003800501da12440d88a29150606820dec30f0e89068619380e5034206f4043833d12e906860d0859704964df201cc3910cd61c4c310876706c6127401c8499092e16d444083290bc2153c2c5854d0b1a11540d8827b055e4b4c1b58325069a08cc0f6875b24022602194c621093a0d8c01c849709e613843b384990b6a2204193832907324e6435781530fbe1acc1e784f30b6a09ec969863708da04f410586030c0a23944cf8a5b1476297408286391d1d11b615982cb0cc62b4c19286270466066c397847101190ca624e83630072125c24c8621110213842da83270ad61d9c46882b30cc610a4147877d0eaa1d4c10786370c4e11bc30740398e260d8c07681b10c421d9c0758005000e220424e84eb039a00e42f084550652124c2c68589011e27ac1198223270a2b4a194c0ed092211b4194447d8cc61a6c349834124b511b613d92d306d61b0c19286b10d250ca613d82af037a4b4c1b581a1064906c673284b51d4900e624e836301da22042758005000e263401c84930ad609ec9698637248a1b0c92189330e5e11c44b0808880730d8c24880ed0c6e00e436192610d361a4c1a0831c807318dc9698363092203ac13d85e702aa18843b380ed000a22043ef86b3055e00e4202846d08ea11cc1b5862700960c94331865d0d5e0ca410583cf041e296452d8a5d1476292c2b9851105c61a8c34281b0807318dc3108767000a001c2dc820b041a083c3018605044607ac33386af0eae18941e780150e0200e423e45b98566198c56986270466))) (q (ReplayFast.packedGroup 6 0x419c3a287c9047a0bf4836846d0aba1e623b7cf812182463c43986c48d4f06c4043807f075246241b990bd230e101414e87450f9208f417e830f231a11b483285630f310e1e14f8980836301fc043801b0dd61d740d880ed0f0a0e1c2e5829f05220c3c53e902e8b973d1c3a78f36870f021c56a90c08363462485e9187053a4c92043c5cb070e03ac04383a9023e0dcc49584050d4e268c0d88d7a8d4f06c468645cb870e021c00d86e90e361bac3b9875d0dca03b400385cb0d4e12d456d8405036a287c2e8852f216e42c4816831507e91a9e8b290b3047a4c8c0f4822d157643ea2e5c01b0dd61dcc3ae8f731e8a3dc411e932303d208b455d8a98870f0e1c043807f0752047c1b9915f215e3dbc6bb8405054a12d41e785cb22b90e1e03f8087070e006c375875d215e3dbc949823d22b90e1e533875d0ee6437c8e6823d264607a41168abb224d05de003816b02ca14bc0a28ad6810f0ea40438373023e10140bb80ed01d60e1c3538a85096a0a7c55883a7061e1dba542cf1b1a12007c0d846a7853a1a9c00a801f1a3e06f469746a7853a1d3c4d18d071e7e1a9c56e438790e60e1c0d88d58870f21cc1c3829b108a479c1e7823d1b5521ce00a801f1a610e1e0d88d1882ef0ea40438373080a047c0bb807f070e21cc2fb8a4b213d21ce14e8a9f0f4e1e944178a850ddd0e1e4cd8da484a329747cf4087957a21cc07680eb168e006c3758785010e0294187829305220a7c7a182b91e350296798902b1f5a0a7c1c3408780361ba438d86e50e6a1bac3c287730dc61c2c37787a7012600140038941061e0a4c14882b3053e0834128825502ca08a404380a49283001479884b5053e0e9407e894115612d1e00d829d16621bbc37591e70f4e1d743c28239046a07ac901828f05be0d3c18785f71e662f3c5e889d10f252cc614e801b16431bac417494187922502439cabd01d603b400d800715aa306481c8fd1061e299c0d686e50f0a1cd4410816b21d614bc43984010926101498f4ad581d603b456a801b0dd61e14590830f05260a4414d8f2b05723d8a590c5f720952b56076801b0dd61dcc5348f41061e08bc11e8fa4957b01fc55e801b15aa2cc414f85f716412cc614f84b514ce1e1440d8a690522191417e830f06221a7481a90e30ac61a62590d09f23ce2b6611e912495ab3d3414e91e7047a3e7255ec01b21be3e7c14d91e7047a4732558cfad0d2234da043c0c1031608cc0434a9980363d5c54c909695530a6c0f64aa18bee427a54fc3a715ba12d468a4a9d880a174254cc4b514ce2a4e56d86e90eba101438d85d0951f158c2014a8d853607aa542c021002a359a4a3c021128d24ae00a892a94fb3cdc362906694ef083c060804c94e31dcc3c28a6f88ce08c2535c23d15cd26ae3b9822e8d8b0a6c2dc45e38ee64c8a09ec01b00423b02042c30f127501fe042813d0d8a17cc2fb80e900fe42fc8c784ab054a419c89f910723221af4480919280ff03a415689ab095601fc861902f2152426414f89010d7a431203fc4ab08fe130c4c882a509fe08f44f881ed00fe1d743ac875b11361c743f987f901fa186c2f1864294a741b41879144935743048a09069120f0c3c14d87448d8b17cc2fb8f591f063d1c16683031efd04f6362808508fe0ea4003813d02ee0dcc077844b080605ec4838563017e036c13489ab1f8e3fa47ff8949200926ae04285f714a642644d58d60827b1b14042801b027a3f1c375875d1ffe2574800413d80361b14042813d0fa22d6c255918e94d30a6c4174a6780361baa09ec5f700361b14042813d213208f48848a65854a479a09ec01b0d8a021409e91e90fbd22de4ff86068fbf42a44ae9140827b024c11085f309aa1b14042847f0752001c3ae878514ba430c15684c313fe430445b829f178e1f7c29088eb056604142eb813d1341297614d932493bb0ae414946c593ba0ea40bb85f7010a001c22584030d8a14bc7ec8a5b89aa295600f92a494a717dc04291091497112c36249dd94962772482c3131209293e18792030f0624e2525c01b010a3dfc7a38f6914930a742dc49dd810a3e024d6c7e50e5102ae00d86ee810b0ea44ee80850952006c4d64085949202ac0da852f0752277400d80930bee17cc37787d5090e129c0428f2b1f52284c7b14a4989aa02ac0da852f0752277400d92a4946f3c7c0748f34945f08f4512c30f045d02ae1d489dd0156101400d89ff15b5284e111899894230c3c506c2231417082c9c08208940f3c6c502c0e91e6114ee09c811a815702ac29d47e39e5603a47a0453b803626bc202801b0a760ebc422453b8be617dc2028837094e3cac7d28f631f5206e61668302815710141f284d5106e127c59d85f7003621141e583ab08fe0404077815b09aa006c37786e90faa1c945ad853b094e3d8c5d08fa51ee608f437786e50dc64a943ea91e1015612140dc84a30f2a1f8c2a38311045d280e162820c81571c2c93680aa936f26dc81640ab81564b5408e49eb9e7e03a479449e7827203f24eec17708961b144ee45fb8bf628824f2c4a712b527762fb895b12ea4d624dbc0e91f89266e00a81b08d8b09a43628c6a928f007c7ef492b803e3492472d0b3096a3d12348c13b136d0dce1b981768377129c0dd4449894e24aa025c04b00920f241078a7c87230e4430d417782ee) (q (ReplayFast.packedGroup 6 0xecc9a249b98a7e493c325c4a70c95269620d8983934a482a48cc983032d1a46002907b01d63edc79d8691096a35041d280fd0bee0f2409c89192089239603f80051f2626e425a83a501fa17dc1e481391232446a13ccf97014b1bbc043c7a70f7e10341f683ab074501fe03f80872152029403f827901d6021c00f8fc6814b09e4375878500fe03b404390c11e8e0e1c817407f814a09e4075808700fe38247e2801f216223945c240a584f203ac04380a50036008400a801f1cfe3f0c6908a9f844631aa052c07f010e09e407686eb0f0a0bd43b980010e321c0c37787a701d602941878a9f05220a7c3ef8f4e953f3d445e690e49283090403840a5a072250405242f59bee373c1878e1505af0a7c148427985ea021c85e808705ea42bc13c82d7002a008404382f5206a427c5088d5485af0b5c04382f50dd61dcc13c90af206a43744a3c30f0fbf0904117427985ae09e404382f50fbe106c86e47df81d23d347e684b5003e2b6a16bc08705ea01fc7084279810e0bd486f408785ea01fc043827905ae31d43ef80ed01d63ec478f82a5115212d47f447df80fe0bd404382d718ea09e46428f6f054a22a4247c4b522790b5e13c808700fe0a7416b80ed01d6123c11d8c4315a607b401082b30eb64804901830f167e3eba247c29d1bc60c3c3a28a9e85af09e414e82f505ae123c11d8c4315a607b4159875b2402480c1878b3f0042251c074904685af09e414e808705ea01fc3ef823b18862b4c0f680150eba1d6c38e87a524021fe4901830f062231f425a8c9101fe03f41d2864505c20f3416b84b28fbf0a746f780e91c020c3c3a28e5484f3021c13c87df18e303ac7f94b57a66a01c23efc2f522be09e604382f504f208ec3ef80ed01d62d5c0f6875b24020a441878fbc96af0a6c79547df84761f7c0f6875b24020a441878aa695af40740749082954f407c07490848fbf0a6c7cf4279810e0bd403f8c70810f01fc00f808714ee1f7c043801f00fe2a9c11d8c43054a09e47b84aa7800a1bbc37586e90f4e1d7438d8dd3096a27441528c8d01fa0e94670820f02722a9a3efc087003e01fc3ef8a7796ae38aa3efc087003e1f7c11d8c4322ca09e637287050dd61d7437787a714ee106c13c47df810e01fc71a427995ae01c2043c01f00fe021c14e82791886123c076829d18861d3c6fe448f85ea01fc71e4279810e0a7400f807f000e1d3c62187df01da0ab46e684b519261e941d3840508020934701848f04f1324e14e8785105e1f9c6fc4c438476479a3efc087053a0bd403f82ad0986376c25a8e55049a09e611e89f0810f007c03f808718861f7a043c01f1926088413c823b0ee6021c0768a25211509e611d91e7052e09e2649c07f0fbf08843ae87de810f0bd4110875d010d3246123841b07664ada642cfef01d2415a63ecf2701d23cf263ace3101d6379a638ce5701d637ca5abcf69000244fc8a0875516ad316e2e281ce98971d545464c439f020a6c8c78c25848e479a553c3c9009d29de00091ef0dca1c14002841b048e211456e806f03d20f2453b8d0c8ba737ec0768e3085eb11fc17a8aa72152174c553847f05ea01fc6124c39845a2aec7ab4c259c563fa40748f6920a2450415284ab1151174e00f8c2513fe174a612c01f154e01fc2fb8c2504761b9400091e723c21d54116897304aa083c1049109054a3d62612ce41116a37525f7c2a522c92fb611d8b3e97c308ec9494bd58952129c7b94bcd831a090420d8070957b0b3459f4aa788fe0bd4553807f157a2db25dac4a716b5093e152824e974341640748ff0973b3fcc074905a970b106c56d4aa7954e2dfe2548b6d91562d865a886ee96af091c9494aa79ee63dc4253841b154d0bee38c877c85eb2d5c17a82fb00fe42fc120824d16c12d96110830f13552d8626189ff055a43047a3829f13e12d5e17d89ff15622d461dd83b3171d0bd617d807f1c1601fc70a89e5094e112c6db801b15610b3e17a82ce968f106c4224ad58952129c7d24abd8952129c6ef4aa7954e20da558c00715b61bbc20287d5179a1002553c3bb15b52a7e8118fbb1be22a6614e8a85861e29f611d832290e7481414845cb8536377a17dc873061e01fc0038a7d0e0e1e9490a86eb07760ecc24484850a5e100420283a305f608ec038818d0b963e0217dd34b05f529f63ae87730f0a08bc901823b0fbd27ce561897290e717dc03f8007102a1e9490a887301d21bac1dd83b3090a12242978401080a0e8c9a44873a42a1e9403f83a9000e0934156887304761bac11083bb0766122429784011206101421683a310aa400414e89f290e7485417d82511baa21cc6f442fb9bbe0bec720487389562d6a17dc4a905f520563ae8773102a08ec116897303da0954107829d053608247b148158eba1f7c14e882f03da08f471247df9bbe297472e427990061d742fb82788f330a7441742798dde00043d3870304f11dbe225862a84f3091c20d81e90c360e8c56e806f04f22a9c10c87691029094625382fa836312a44554087a1be09448e6407f80fe021c07581b11fd2007c375875d1ed21f7c89f407f80fe021c0d8913c8d4f095455b45cb9e8e480c3c08f7f23c224e21b9c16b0e721e120d8c6a701d603b40d8808707520dcc08f84050ede172c00a801f1a4d172e2e5829f0f320c3c10e4799a05e) (ReplayFast.packedGroup 6 0xf6c27283c4930f091c586463389ca261a0d0cb67088a18ca052d0af01d63f1203fc07f014a0684858407f814a2a7403f81a11921338e7f480eb2279328e7eb8c6b1d0532467f880eb22b901fe0528a9d034244fc67181a11fe203a482c9165034201fc8aa84a919212a760528a9d034244fa54ecca3003e029467181a122ca12d48ae80ed20b2093c374800115b638cc38d87551539338e0d08f70994702946514cd389523e92651c1a122ca187c89f4c398956121a052c0a5034201fc8568ca3136e3f140758c39215d328e03f80a5034242b400f8f45216642a420689a2987342cc85489b1881a26e2469c4310156234a1ddc365039d02960d0807f1946029489d8c3906123fa4075913d1ed226c41dd83b9254d30e60d08ca3014a4502184cfe901d24142052c3091872103405289b90342337425a84090f4e1d7c4ae40a583420294642cc8501da03ac7d840a5894e2d440524c3980fe0c240d08fed01d6454c5b6c4a716d90c2618481a119a631c411e840d034214fc41983ef00421ed43df875523de1bc40f492d9187131c6638915e99bb3dbc0758f1e99a706845ce4ca38342328c669801f19ab16e41528f6899a7334c651cca3034201fc184801f047a479c1528f6c99a706848a04cd19ede03b479a4ca3803e0292599d15f01da416a184c1a100fe455a16bc2d701da03ac7d642d7a06a03a47e641a186120b5c0d08b33179b42f40758fc69667007c18482d7034242f4076902f1e8e0c3c8608a07853e087245bc4050df90c2616b81a1116e1b141848f470bee42645bd90c1077626c245bc2d7116d1b167e380e9205d0c2616b81a100fe42ea16bc30905ae1b140d08fff01d6461a414c0ed01d23ff2184c30905360b5c36281a100fe20a4255917f1ffe249c074906690530b5c5034309979a0b5e36281a105ae0c2441480e9149e22d2414c30905ae1b140d08ffd149e03b445a4579949e31f21d8c43107e10c2616b8a4f06120b5c14e86c503420ec4074904100421b7a1d8ccd11fb10c2616b8a4f05ae11fc14e86c50342334c2558a69055a130c38e921501fe2ccc24284870af20c2452b83b10dd50c26534871d01fe03f4300860514da082c18482b310522fdc651923f048e065a1dac7fd076a0fc2669cf3701d23c82668c0210b710b5e16b81a10bee442216bc2d7199b08f464ecba317ed22d683280eb1f651b16362801f0342463c3a781a10d8a22d48c380ed20cd22d664e86c5034222d48c74c9d8d8a2f360d08f7e940f06848c749afa6360a32492c255262924667af80ed1e651b16362829d003e16e240ac30f144a1e0e3c192028d8b0b5c00f86c48fd718bc92142d783423e02128c7af0fb5068612881a121ca0b5c7a784b516da328216bc2510342439400f82d7096a26bc64e8c9485af09440d08f4e84f3434c0758fca84a309e4187825105ae1fac14f82910f0a1df438e87a50fe220523f5c2d704a2068403f90d7124a106686f80eb1fa10b5e13c8251034201fc16b8f4b081a26e465b42d783423d4213cc251034201fc13c82d7096a1fac17acfcb01d240ca16bc27904a2068403f90d7207203b407489251f9909e612881a1140d094600f827904a20c3c374920105ae094400f86e924021bbc3d387bf16ca09040ad8101034201fc86b840d143a302c56e842f034201fc17a8d59138e3ae2128c27904a2007c0d0807f083212d49a983aa8833437c07690388757434c0769032861b0c441184279803e068403f80a51e95094600f81a100fe135413c825109522cec5ad9353083610643e590d70be61c643f8829f01fe03f49b786430d52246213cc4d5034201fc187927b21ae129c5ad87cf0faa17dc8f0878704620a4c12a82b3041a4272128c07f1e9610347a884a716b61f3c3e5879d23de28741d583a0834301fc128827903422f346668ccf061e12d43a792030f0a0ecc1864ccfa39a03ac8114ccd80fe094413c81a1179a2b5a665d01501d646e25e6c23d14ba1d743ac87550f4a47cc8f08a251992103450e8bcd0001332666480ed01d63eda664d07b01d2404a4c0c1d903b603e240ac4b513a20e9432180fd0be60f34176830925ca05220d0c279053608843c2898103411a467018d430dfa3a8a0d0c01f04f20a6c34891e7047a000438c82210f0a1d7412888e5096a1f9c0d08a9d102923968e680ed21151a4600f807f0d222394662c74f23812396348825100fe41f407691b88d2309e414d810104a201fc11e8a5d16ca1d7438e87a5198623940768690998741fc07691ba84f3094403f827911fa31f41878cb3047a103411792550ee61e943758bcd875a0e8a47ecf9301d63c923f1cf9301da3cea13cc01f04a209e4654874f1f4909e600f80a5047a094403f8f97053a1d3c0f6875d0e3a1e9434880ed1f2509465bf807f04f209444f58fa5094e0a744938f9484a308f43f1829d04a223f23f1c07f1f2e10340528bcd0a7e1f8a13cc2790c3e3e9213cc4d5003e01fc0dd827899770c3c9c14cb79e3603ac7a64cb39f3a03ac7944cad81da3d32654cf9d01da3cfa56bcad701da03ac7dd4ca1a1ba03ac7e74c9d853e007c3778221000220743c287190c8a190c147829101fe03f415e831306124b042594c95a1ba03b481b4c93a42a20ba648cb51136131f663a8c7d01d63c6263ac15b01da31f25e6c3ef0f6a)))) (q (q (ReplayFast.packedGroup 6 0x1cac35d8ea108362b848f392b7021226a23a0c13b01f91cae1f08dc2889f1eb43a043dd8fda293c14e85b900fe00441ee90431a7e088c11e936904150f7614e810d00fe03b48888f89105e297425a82a18e3a1d6c9008898840b0a7400b85b8839f1cac1509164809b001406d8b6f039e0814026804907ba173a0e7c0db000e47b405b844f039d1d269788ae685431d24150801d0c7223943a442a18e921cac7b988e5047a103457c92f100221d743b9880303d207b4117822d0dbe48ec17282a106a209bc613879291cb1cac6fd91568e9349c4395c72b0e920ae400e86eb0f0a23947d2829b25870c3c1464749a5861d2489652c582b604b2696c71b01f91d26395815b1a5a1d24961812d1cea312e187829b0522282c3be820f18954b0e3958d2d0e9206144838e6924de3e5c20692f10ee628ba6f4c40d25e11d2600b81ad00021b8c3aa8de91f4a0a6c546820f23c637ec88f91e704660014003830f18862be428a8e25080a1d226f4c01700021d5452e8de8a3c7082c10482b323c537a695e8dfb1bd23d72696cd2d0e554b063758a689a5b01fc7c6829b061e1d148d64c9189922cce22183c6887b113c21e832691cb1b948f08a2e8e5704343958d2d16660434472807f20ea0ae4648840d257a3d04752829b051e1e143d283a319870f2460b4c9180fe41d40868cc3000e3242696c10d0e562394696801d081a01fc0768af9234d34b6395810d166603b4086807f000a001c15c91a71a5a2fdc11982471986395c2a6863a9a5b03b40868f9e8e571cac825810d01da449a395cd2d021a01fc47292c120ea4af439552c1821a239459980ed199a3e7a95ec40d26f534b6086807f000e330c696810d00fe001c07691a7198e18ea95bc0ed1f2649bc73952b587924aaa2c5c58b0acd1cee1f7873b02d50dce1b98292a563407c534528b880a1a42933c29f1131258629f8960931b14fc37789618faa1efc967427f8a7e4cec456410da4ce4a2c4b0810d08fe0404077898d144e47d438f8787145a1bbc202840f002209fc95a889905364ac244cc0fd02120a3a13fc005000e39d46ee8d1704fe036c44c52b588a23b62958c4511d6d499e086807f2196452c03f810d1f16263c9458ef312c20014003829b12da10142078e4924ce007400891131b2620bc06d871d0112062c07f528ba516005c08686ef15aa47d2957c32709eb13d4956c44d078d4a2e086807f002e432c933c6eb0f0a043403f8f8b22960a6c5348ac5051d2ac62b1840092c325845589267255a4a2c52452ad821a3bf2933c95b0952499a953c4a724092ac65588ac912c12ac6558928b821a129c8e04ab192c226344adc44312b5263625484a7021a3e924b0cab112c201fc086919c92c32634086807f12c23bca558c10d00fe46744c68ab0958b0ae4889498d894e043403f91ac8dbf08f4562410d931a103436f92d90f4e1d7c254810d00fe28b48a6895d21552636945810d131a3b5436f807f2547451c950c4a914914a3e2549204a5174a2c36f84a915914a2e00b898d0dbe12a403f91f9218e0004484919ea50b0044677528384824a0620d818d16ae0e9a8efc7d50f4e2b6c1d28405079210041e2852f23bd26366fd86df021a01fc8559281131a3b4a940c23d00fe005c6f490f30bc71bac2f1527d803a2b6a93dc3f9074d49ce2548f1910361a3a938c07f2299229e206853f114e1ed43dd91ef24264ecc1d0526f800e2a72933c47f000e129c1b18b9f0341493e2068a2c9e7b103479e4a7994123b5221bc60f0ab6154421b46dfa49e103408686df14f23dca932cdfb2159498e3708852a49f043492792619bf63db292dc2e50f25493e03f924d9f1a129c03f8f491f0e3c6411e875d0ee607a4116820f03e609541048f5aa47b00e46dd522f944e110c7b65229802e2112564c7f723e91b7e03f8f6a821b043420686df095225b414d829f00fe28b48664a4988a2289a3bcc7790e852826540845104d22c246358a09008a0f0a395c12d1d491b7e524810d081a29e47a8872b003a1b7a395cf51021a10345248f63047a2be4564801107da1cac68c4a49821a01fc5248f491f1a007425385cd0f163d6a524c07f1e9229247c6521d82d648660898292a41f1cdc0b551e384aa275a80ad2ab00220f7c6b54f3d914e4aac3da83c9268925b659d83a70f4e1c7c3c3896c9bbf0acc1e8460f8806183c2004975835a49a2086c975094e01fc6ef829f202a043480f878510360a3c9b782b3057a0ae434f8f3d213a436c46890d8821b04348635015894e256c22184a712b64054253810c9cf3040473c4a9d88be06824baca9d12ea478c86b52058dde47d63ea87a70d45478e54e84a90219407e25486ae821b0a6c11e8a5d17ee1d7438e921501fa0434242501580fe40542258eb0a02b12a45584975a02a407c2218974a03f01fc866501589523c647d8c75d14b9377e7d88ddf1e952ac600b8ab09bbf01fc0038dde9f63129c03f81bb09923cf43d28f19074a0f241e28f869e7b0a74794c75d26493c6600387a5242a3bde1d38649090d39e60ad80ee825b001c54082691612114409680be9bf7001400384430c760ffc2f285ef15a210b26f4c23d1bd137de2fe92429bd3005c5814ddf9e922df431d4dcd89924a9254eca9d1f2d34b683a8c9197e218ea54ec00700fe3e345cf863a89cb) (q (ReplayFast.packedGroup 6 0x37ec665461189521842370c2ed029210743e1872c829b37ec0a641fba44e48aa0a6c04d029a23f41878f97094e47d490286f10f0e08c41498255056607ec1068f5c84f30804375414d809a09e41d5875f0de21e1c0a686e10de70c3c53746e194ba42720a6c3ab0f0e1bc425486e1053e4bf4100814c8dc328bc86b4279920e09e209ac2cd09ee04d415845d39f3e03ac79545d185fa0a4a09ac20b008e04d2249c0190ddd048e06d8853024627621d5c4a923e905de4a192fc821b0ae4985404d809a01fc1d58f4909260eac026810d195a174c798830f02ee0ae42fa85d11ea61a4473345d3875601340868f4c8ba309640d6922b13ae1db2249c3ab009a3d121d5c177003a0134086807f07564324076903121560c3c1eec2b914fd0eae0bb849305720074026810d0dd61e141ee849302ee0ae400e86eb0f0a4bf4026810d0c72437c2e88dfb075517463c28773061e4d849158dfb21b21a447594493809a42c40bb801d009a18e493243dd8d8e32520e7c7850d8d068612c873082ef013403f81a11e9206840268f4f034201347a18177077e498c68441a1809a01fc0d090cb009a068403f84932199068602681a121420684026810d039e32541ee85d31d6d073e0d0804d216106860bb81cf01da0134080840d2666124427781a12056425c85282d5061e0af404882af2536429a0d0c177081a4ccc1df8639009a06842e845d3839e03b409645d18dc235620d0c1a10dc23532249c17707ca073c076810100fe12d49a982a1002e00440d0842f20a63b4c6b989c7250638b2102c4ef2665068625a84090f4e1c7c1024177809a01fc003817709262df47a48e6703423d2a249c177039e013403f84931d56426c937909c8927013403f8007092617448558a9d1d591746076804d00fe37ec818830f219a013403f829f0522282c111878524123542249c0ed009a01fc863812d1d6505de0bb81ce87bb06b400b86e90e4a1bac3c28773061e08c428a8255041a0acc46f811682ef005c026810d02ee1fdc37586e50f4e1e1439a83dd075642b40d6830f104205ac86c852f09de0f1424983c9093a0e921eecdfb02ef005c076804d00fe431c8188f4921560c3c0d687f70dd61b943d387850e6a05dc148424f80ca2552102c78724cd073e026810d039e081484f804d021a4374026810d049e0efe008863886fb48cc30d424fa4c63552102c1cf009a04340038c110c76434a0e7c04d021a01fc86441679bd229aa08fc6eb1525042609d8d2d25c1029e12c808b847a08b2026c1cf02120814026801d02ce013400e808b023e04241ee8af9081a3dc2026c08b023e029c102815b0212073c0808005000e013412782a5096a059c00885d3247a4b1470d8d5f01b617442028a1b011217542ef858d0b2625e41be83bf0925174e20789828ba312d4152800513524b2409c86f2849f0814045811f021239ac9628f56809b022c08f820502b604240e7810107ba0a9425a81670022093c76a90f51aea22a4717804d04162cfc1078233116e4b22127c00724de2d3431d4167896a093c25a82a5000a1bac377800115b61d743d38719080a32341d280fd0ba2083c1e481390276059a1eece6b24de3db2045c11f040a04240e780170fee1e9c04585d307ba4af47b845d380021c64375875d000a0a9425a824f191a2b6c1d280fd041e084c20283c9027217440b3c04f19c1022e00b82050dca1cd492386eb0eba1b8c0d6811f0212001400381671eae478c10781e90466174c4b98dd301164dea2e9c16707bb047c084926082cf005c10280010e321bac3ae86e30fee1e9c0d6811f0212073c00282a5096a32341d280fd041e0f2409c813b23c6013c6af411f840a04240e7807f1ed6059c0e7810900fe3dac25a85cd040a056c080801700223b4c6b988a91c5a047c4e39147085e452c150ca1d23e210220b3c4b500fe093c56d86eb000238b4202875d0e321742053ce790409023e11d840f25e21d743b989f281171014045808f0182062c05383e702cd081608481cf021a081400e82a119a10816086810919a2073c150801100fe081419680ed207e498c69d432da1ee498c6bb42a1896a0a94375800123ce2b6c3ae8719080a03fc2e880690ba5081682980ed229104260e787ed0212073c10282a1053a04343a7801700220cb4395830f24061e143be871d0f4a1fc41ee8ec8865b1cac8924109839e1fb40e7820505420cb43d680ed02124122348c4ef150104260088017053a20bc38e87a5113212d407f80fd074e04242028ae1046601a434848999a0e282473247ad840a043489281cf065a081414e810d105e1c743d28ca9096a03fc07e83a711320424202877d15c21d5403485d11ca91d4e3af878712790cb614e810d0dd600048f3875d0f0a206c417871903d60a441479339123209d419682b7096a03f432286430da2055a150c2a10ea600743a7475380fe444c150872b853a0c3c3a9459b841e282a1eecf61187e35a425a8853181e03fc1d386450922137c246818b080a1a742cd843c8543043403f82a101da41ca150c07f234908160e787ed039e08140768a4f07ba0a741508f288d7712d43a042a1a41237ec6f48d4124c64112102c1cf149e073c14e8f2907ba08146f4829d021a1f8c88d8a5d096a29a411e82a1160508160e7820507ba0a7408683e524de) (ReplayFast.packedGroup 6 0x1d7c3c38a8d051e07d437749c792760eaa4dbc1fd0525269600989b28daf4ad436b499180320c440fd4983801e35ba224c54108911b5e2538b730c950c861c285e5071a0c8436b498181d202d235ec29f0d7925e61e489e892db003c69a46fb89521bec1c1c53d085e0e0a4adc2131a910e461c881e88ceb2a2c33a491983d207c411649098f4a29aa483c2cd01dd23964108017128504d63d387bf0269047e15e811e86870d0c54648df94ba37a43ae48c18a820c5460d811102d5229e22283c691333e840758f2c900f005c0d6876d8eda1ba23e1c23d159517b600e82b90bd91eb614e87c884f308f4517830f0ee609e4552460b802e06b490786e8839f114463581cf0c160f0a3b6c72502390cf626b833d1041184625486108e574b6429e88c08a931b040df854910b11bee2548a268dc3114478046cd894e2e1235ac7f70fa919ce2fa91588c230a7c4b6460f8a860fba2f6c31314fd178e3b9922a8b87482453845a78bea3e62102c40d040914b62fa90f489ff1144607441fa242013615c801d00990f86403882085eb1114607410f82d6043c14942e98b2a10b2170c0111581073e22882690c5504d66318a1c816b04d41a980b5140217149ce418f881a4cca08fcfbf05724132026c6eb039d00ae03f802b023e3e2c03f804d0056047c0c7924d023e01fc170802b009a063c0748f3913623e32170c07f0056013408f8f22831f3c8c0758f88823f00ac03f811f031e0b84074907285c301fc026802b2016063e03f804d0056047c0c784a905c203a4829903114ba1d743d28f1905d10b8603f804d0056047c0c784a91fd63f2452e875d0f4a3c6417042e9a5b241ba170d2d9200d0aa62b181b2831f063c07480eb20e1063e7da80ed2011047e015804d00fe047c7f58c5101d64524254914d09860ab48a590ab029a0a944849147134a1f2c4f292731e3238b4456848522a21d7440d899109fe14bc26492930c8a190c20f842113521a94119866f0272170c2f685fd0a59047e015804d00fe047c075818f235a12d414f91a5061e249c370418f920e03ac015807f219a0a7c25a90c9031e0c3c00386fa83230a7c866418fa19219cc863414d8a7e1ad208fc02b009a01fc8058fc9149e4032015c04d029a00ac51b814d00563dc40a6804d005633747b98bd5136248ba015c02b029a01345d0814d009a00ac64284a908fe0aa415684c3173a0a9448487cb0756407c242875f10361324949936f078a08cc2fe85ec80570aa408f802b05ea0eac3af86f10dbd00ae08f84a905c203ac0ad82a9029a01348b282a50bc60ab426183ab203e481438f881b01fe03f4905936f0c8606440c782e9005614640a48729257e169c3568a4d0cfe0aba17ac11f09520b84154814d000e1cac1f0926f05ea184415289090bc626943e5884d115a07e42978c290c1e386a308cedb003243ea1f0c4a90552053487a91571212178c0fc8000816b280409a80b506a50cb627b8a80824708f4176411f85c203ac154814d22be457425a82a5109a0ab426189a51c62047c09190f7065a0b0c931802d02b21d74475802b1919048e075801900260f840918d768bc70aa464684198ebe0eaa17ac0070dde477a176c0190bc5047e25a811e85c305340268ff1029a01345d8800705c20aa40a6804d02b603bc23f8c71054a12d4206863913524b2409c802b041e17c469242e18c763fb2154c2a9029a3d12154c14d009a26dc026814d014a12a4513842f055209fc85642a9809a053430880a4829b053415482e101d23cfc15482e1029a2814074804d18fa0bb47a042e1809a053415489eb05c201340a682a918fa3cac176c4a7053a1b32170c04d1e360aa60a682ed05360bd425483ab203e1c7c3af87871036260407f80fd151a07b4148828f065e0b8413a834f055203a47d8908b0c8619145f086d30b4e49e2154c2ed05360bd41d5878705220a3c1a7875f151a07b413a84a90e3e03f407f832f203e206c0268a5d20464814321802b0da60aa217ac14d009a2b5c1768419055a12d414d814d009a001c17a80e901d621345f284c314ba08f43e4875d13e242243d2824d081210dc66442f588320bb425a82f508121e9c3af8a5c85eb053402682f5199110660a6804d154e03b40758fbc85eb001c221863b08062ea42af8bbe85db053402682ed09520eac80f87871036106414f92fd0c860acc33782f51f9e03a42e9864f20750bd617684a9249e0bd22e9c4f70cd10bd617684a9144e0534026844305e91066026814d207203a47e842ed829a013416b414d829a10642e9829d05da15e6253892685db0bb40268cb30ba61064176804d0af1174e20c82ed029a174c4d88f4e8ba70bb40268cb688330bb40a684191e7a3e92231c30f0a7e2dec26483c7085e205c96a9224883301342e942ed829a013403f830f083212d414f82910f0a1df438e87a5005a1fc407e83a7074a0bb4321441988c6013420c829b037a333a20cc463009a10646504463829a12a4513842f04fd0bb6203851905da0f5423181488833053402684190e5712a4453414d8e561eb4253895b0eda05347ca4085853a02148fa47ad829a3e943b6c14d061e1cac25483ab144e1e1c148829b08864352370c4b5053e0a443c2877d0e3a1e9401687f1241603f407f83a5074e190c0c8851708c21b82395c04d029a))) (q (ReplayFast.packedGroup 6 0x107c6ff457d85fa06ac0c442a9a0620f742fa82fd0622433c15490d0883f007420f4579805600222b6d3bd0df9107e00087550dca4784382823b188625cc035822d045e0a5c14c826f03e60d4461b8792867b12a479c430784b22a1a17bc58b0d29090e2f990d8822b045466589cb05ee090c30384a91f310bde12181151396007c26a82f704421bbc30383070ee61eac2538d9d061e0f3c1de842f04621b0c36d43079396007c26a8607254a129c2a091c88487090c08a82f70c3e0cf41838d58867b007c26a83cf0dde4a9442287ab0a5e10141de842f07f50c1e0c28daa85ef284412142f58be64292175c30f05221e048f08a248487045430384a9094e01347b1411584860454175926305ee2a7465b82f508c6367217bc4d7057a201c65b82f519fd090e1758243060e0bac08a824302020cf42b68011083e0bdc75d87531e2515b623186ef1436471a20fc4631b3d0bde60783df0446082448d80b306ce0bdc169433d84860bac3388a9d1e261afc68043078fee47d41d584a71f510bae17584d7057a201c1838cb705ea3652183c11504460c1c17ac4a705e90c1e6358ef485d7090c08a91b305d60c3c375878505220a7c7c742eb8022365c111820b1f1e0acc2b642dfa3d24caa08ac2eb05be129c121894f022a0bd420f4115894e0bd4253804d022a10145b38ac91d990bae16f84a704860bac17ac30f06790bae026911685bf090c18382df05ea0bac5d042f589ae0af44038cb7009a35ac17a8eca85d70074175911e860f090c8d985f522290b7e026913284870b7c12183070e5e498c0f785791362289a2bccf3d1b550c1e12183070af2432c4d890cc860f14fc183457985be090c50885791b290c06104820b04aa377a16fc24305be1b5c29f82eb104e13244298301060f0c3c51b4301809a35aa175c01d20290b7e12182df190a129c4d9801d21350b7e29f82df094e192c14e89b30f96485c08680110eaa1fc41838301186a30dc0f581ed0c860bac13a879285bf445400e898f1365090e12182df0afa1884331926321ae354c35fc4a700224812331c6210cc51a9612c83d08cc7435c84e82b90c8e15b47a5465395064aba310c6210ea606148e046218c42021625380848c43013488f457d84860b7c8cf919d149e431a16fc2df0886490c2fe83c285bf1b0c2be84a705be432c1878115080a106c70680570d4a0ffc297844b24d206b401c457d8afa46b486687c3056623422becc850afa293c02691128afb013484d4115874e20dc08a87a685bf0b7c527874f002e3bca16fc05b061e0a7490b86ed24050ade3ea87a71ded090e323857d0c42468c65e8cc121b647248e2829d094e194c3ae878503da07ac3f3828f048a090c16f87ef056e4a32310c6bf088618841e383c30c0a17f410586630c4d1afe8da90d1149e46c2329d215090a132442992091b41188631084a70ca5188623f815b0c42229c3ea830f0d7d229e221848509920f1a35fc78705260ae43fb8ece8ca7013489a457d8afa3c6c4ba86528afb15f422186bf07860f1c30284c91a9115f618985410c8e15f44538f1917860ae425391ad0f8643324bacb73120b12a42538f968ca70c4c32984a707ba447a329ca490ca51afe607847f02b6188418985410ca639e40d6890502d6132439a8e650f022772329c313178625d43ea878705260ae475586bf1d9515f60f783130a822b1425390cd0ca61d743b98785107a17e4148868910821b7c2be4ac586262f0c4ba87d50f0e0a4c1598b091d621afc77a48a782021f3c3ea88390f0e0a4c15c8ac508de4452310c05b088a18844534f1ba18e1afc8cf4e79894e39e278cd09b0d7e44524bac3130a8225d273cc3130a8228dc67f4e65894e44544298a371ad535269c28124953b016c54e4d2d89a62e3a683c5f321f9338600c8e8699bb14bc4564c93992622b2668c7d50f4e129c77b4ccf847a2d92665c01f174133262f990b4996f00445d04cb38dd629aa656c5f7208932a628d86688c230b2c132820c8adb12a414f8bc70c224bf426887850efa1c743d287f101fe03f41d286430b0611842b64ca1803a0ae44f8422b957608aa64ac5f322dd2d4600f8a6e91832d444d94779889620d2329d2150e72230437541998ef206622b8c6590ca615c41494c85809a4452562cac520152f965f2829298fb0c4c90d4c718a82468a631c5f5205530fe14280e4985314f44564c1184aa0e522b8c5710d152f9632a868a93e30a6c985485f90be27c25d8d2090f092e8626b82bd0dd24a943929201023a058c4104b9d862223925b9cbc3242a1bca3a9c4a70ea647d241ac4a907fe100c202852f10692dbe2fa8e5e9607003c9024835906a22b2573c0110276046a56bc5670049170e18885c294170a6c288410d803a0432288c311141614441484acb86220f72560c2b9154f0a6c14787870755072e08080230276072a549c1ad02d52a2e2078af894ff1e1c0874a6f8dd61bca534c01d002e3b221eec01d07b91bce3c287730de528de008935d0dd24a9439a920124391cbe29f872e944f118c6b443838706289a50dc4a723e928162078a2c93d714f44f4c6ef254a1efc96349e5803a4a9225dc40f047612ea397c011254a4d74264872e8d47129c35149d9862229fa3eec4b5237515e614e857889bb1f7426e46bf894e1afa4ebc29b0756) (q (ReplayFast.packedGroup 6 0x47cc591846507dd033e1c683850aba009418e8b271469017e013803101a2302407581e303be04bc159847f071a0e1418f802500be144c3e18c9880bf017c642800305a1017e013803101a203ac0ef81e300be04bc15980ce82bb016451a40cf83ca077c64c80cf16aa09a405b8c0900b21f0c5ee40cf95f6003c4a18b9325fa327a02fc03101d60e4c0ef838503c6248c098402796fa00c406880eb03be078c02f8003036e28dc09784f30566009c5628c8515fa324414d930b00362d645a98b6311021e2a013c2b30bd617bc2af80cf00c2002c3c483e30f0a168c01340cf8aba157c159800308fe1e243c287390dd6006c067852f0df22c1c59c8c7d16e1017e5be803101d617740ef838d0bca0e140f182d100be04c409784f3056600244ba831f02ba17741c685e518264b7c2b542d1806203ac1c981e503be0e140f1812f009204c41118c8080bf00c45be855d01d60e4c0ef838503c621b43188a0f025e0acc168800900be09a4104820f15fa0d0c5d28b9701222e6a02fc03116fa15842ae805e8c6300c45be80eb03be078c318813096fb00c407584990bd617942634b27871a0e1402e831c95fb307c606809118290d0e14d8342946f00c4075839303be0e140f181b7124732040974789851e0a4c17e80250aba1dd414d8ba706262de23bac393071a0e5c1c28c2306262f2a0aec15d0dd61e141478c91053617cc60f415d802a006c571403182ba00c22e4c21323d505760ae807f02ba1dd43c485c903be078c09782cd0bee2e0a2e8d2a50dd614bc3c285d100491dd62e4815d0eea213e0ef81e3059a01fc09745c982ba0ea403f84c18bd617740ef81e326d509b65c5829b1809057601885eb0bca13042e48b9304da2de45cf838d07260aac5be829d02ba129c5c5426d973e03a41368b7d0ea62e2a2e4c5c9124603a401881df03c6213c0978131056613241478785242a12142548c7e909f03a43c4c1df03c604bc42781308b930e341c982ab0bca17ac260803103ca077c3c48bdd17e20a7c255889b13420e341c28083063a117c0128b410a5e02542e4478980621e24491c29f05363062441c52f146d1e261c68393055617942f584c102ba12a42558c7e82bb077c0f089551342057c0ae92168063077c0f180310566220c097403198ee17ac1c981e503c20e342f281e3198e12f45cc82ab25fa0a7c25a878512aa226c47587a5074e0e9403283c900622c9c3c48afc86430c840ef81e1071a0e14638831f00ba05fa190c5dd0641222e01a80fc910700ac63b4751882609643a8486f996a2e5c4d18c7290d307940ef886f111621a403488770146220a434c1e503be078443480a310c9222e0ef81e100ce026c032891690df21bc032892290df07940f0888b00d221ba657c059030132462f98ba498cf17cc6334c8591aa28d4638494d81d20602491c1df03c2253404c892298b703ac62d4c718bba0e342f28385063e159401240838bba0e342f28385010528d60ef81e1071a0e1407687331469316e2ee838d0bca0e140748082986f4eac1164c35805a1d7246ac5dd0bca15ac46a4ad784460122041c31d15ad01d6041807497934a4c25a92b3074d2e8600982de96cf4e240904b05963a2c3c589830f0c15235646a802495932c149048bc884970e341cb824a958b07940ef8269016d2ac629782fd00492a3e2f585dd03be0e342f78385004a15bc18e4a37863a0092025c1e503c6012a2edd21523e6176a160c2c10ced289e2078aee8a431484293849693bb0a1407349ad862a0c4481649858a361644193497580aa015c2b5494f86d204cc0e647e58fca41bc638919a8fcb1f948d5854320e11f9629f853d20f1151e3cb87e50a8d23e61f38cae82db05b4004428385060922468c33f06391ec63d885e18bc206a235bc1d10b3317544c2447b8b321ada144c47b051122d600c86ea914f4864952488592864d8235ec4ab0d79099e13382c886fb0df411648598bea472a414c829106f20dc29f8541230920de8c6854322f920a683690650a7a418a397c72f207a40d429e90328e5f49ac2a1854121a5151688e910308363882262c4c50e5d03de07b8544904f1fb4882910909563d623f6c7ed26b23d7a3f6c4b50952449a3bdc0b718b602ea3b1c77b10b10a2614480e280771bfc10988f90075139e2738159025d1cbe28d897a8dfb161c24588848ddb161c28d85b5064d1b6e20783ee8daf129c5c746bf8b6e0c9a329c5410c150f0611d82ec8553112c340414b8bee194c0a581150551052e0a5801d0781194e0a58003093e1fb400e83c11dea112c201852f07fe10144c78a7a893f0ae400e849e8783000c1e0414b83de17dc0a5403980c200e216ec5a905b9139627286528cc700149d64621905222d22a2c6d10a89187e02e8ab08b17017454744a380164c820a5c14b0022128c2c581150782017437791f50b4b129c81c43c18886100c1ff852f080a0f022c5c11509460aa22bcc2fd03110f06952884509920f241e044a38296084c15c801124120f743ae87652656089c101449f8dc604343b182590406079c176441f8bea433a0a5c1150af2017402b814b208619c469c414b822a052c81886711a6d052e08683dd07ca045414b829b083e0c44648801d0dd21c9437787d5057204549529311090a0474251849f0b4a151c4d6814a883f) (ReplayFast.packedGroup 6 0x92c04680f5097a15ac1878b1c8ad70bf40ef81e1081e1b740178011003e08ec350856b15d91a86017801d17fd15ae5048c0881eb07940f0824b011a00bc0f18b25181a08ec032810301e912f60f281e104960234017801d097a2c6c207808904762ffa25ec455158a07940f0824b011a00bc00884bd15be2bb4207823b011112f600181e503c62b5a22ac02f002e2d8c0178017003a2d245a2801f16aa059c5ac43e38022005c5714321847e2c1a16ec01123cd0aae2a1860a847f016c5af4237835a2d4a07ac0f510b502f60f281df0dde48b43df825507e210bc05e406583ca077c0f08993122e019443b41d5814648b2044c02f03be078c11788d9132602243b9415d881e4c22087c23b26ce25ca07ac1e103c622ec03288d8819303243da40d1802e06b49bc40c58dde3342044c1030dd5020e21787cc80a317ac1c9838d0bca0e1418f80830556131c0288089018a07840f1867101a22fc45cf818d12ca22fc07a895081a319c406882dd16f103460f081d5174e063425a8964818b078463f8bd917160a7c338818d12a10226028808303ca07840448c7f163e2f640468233102a3012044c05111aa17ac2f284c7071a0e4c1558083070a0c7c11f80d100b6117c0448237165d022611f85eb0bca131c01381e503c202341278089046603140ae8671021e2b2211fc1e503c22de45858ba7011a0c44119810e81a323541c68393055600bc1c2831f004a14bc01381e503c2034402b808d049e08cc0ae920915922bac188810e82bb1d743b9815d17e2048466b415d853e12d49498775149903460138b05160d01462f585e5098e0e341c982ab010603441908385063e00942ee81df03c205fc10a815d12ea01445858b2f163e08de1f18b3483ab00bc01283dd0a5e078c3c5810f0f12182c36886a1046e1a2c0ea87390dd605a40b5810300d223fa0eac02f03aa1dcc3c28231241a0d7415a898881e312745774083989a3194068838d070a0c7c01285eb0726179415584c7170e12d4078823f042a020c62b840f163908fe2f585e5098e0e341c982ab170e313463284b501e231a41c2831f17a620fc18a856a81a300ac1c6839301a20aac1c2831f004a1244076802f03be078c6268c7f171619c414f88ec81a30e341c2831f0bd60e4c2f284bd01a20aac0158c7f190631dc5c58311095608fa1f1c31105bb12d411fc29f149903460158c4c80a3092c01780250a5e01446418cbf16e2103c3fb883080a307940f0831101a22d4c5ac840f13fa014445040d1862200bc012852f0bba07542f780170dd61b943b98785107a1e741178231241a2084148868b046e08fc12a82dd01a20b441f18cb909de1152427d2d52419043e01780250a5e04843b987710e724804087483f91aa00bc0f281e118d22c745e98057011a093c1198b6715e5043e08786ea901f1ce490d478b8d121e2641e883f0e7229fc3754671861e0c445fc456b83ca0784451806512c9025607680948a2708ec11644c18a5e3732127c00b15a100be0138bc5071a00bc1c982aa842b077c0f0805d042a060204ac1df03c219c2025c067127d00be0138bab004e012c587802f0f1617ac0f085e516ea131c152824f0ad5012e0178095080a009c3c58bb703ca078402b808d16ea012c1198bab15d20a9461a9292812b009c5db8bbd081a2f02017c78b004e2edc1d387a7004e2dd43c585eb0bca131c2b5802f167a077c37780950a262eaa017c78b004e17ac2f785e5005e01845ba84c7101e03c4212884f0f121302078c1e103c6297c4bb80f1121913064078027176e1e2c5df802b14f614bc260484f804e2edc3c5802f101e0e9c3d3871f16ea2ea490582a51755203e0138bb7005e106c5e0478b804e2edc25a8b74805f009c5878b7517560a940138b750bd617942638bb7096a15ac02981e503c2078c475824b15a20234005840517562ba401792c88f1303b42af84c08df32f8411d93668ce3157c02e81808c63092c93b456b83ca07840f1889b10e203c44314513854a268225dc02717b22d4c3058bb6809707940f0800b011100c62029308804f009c01884bb18b6012c5478b1c809712ec62d8031004a0e341c2804b063a13060ef81e1195d012e2f285ef09760184212824b18b600c4012802703ca077c0f0838d070a0c7462b8c4d18062d340c0929d081e08ec001804a897700c401281df03c20e341c2831d164e2532232c6e90e6e486a1f1c1e503be28c44da809911490b460f281df03c221a440782d113da018c4a542d1813202744e140d18a5e0fbc1f8842f10d100c6013803101d208540688c4c842b157c2b1832081a3009c01880e901062c7429781df03c6315c20783ef0f76484c09884c901a20852025c04b15e5034601380d109e6319c628421598be2e1c2548482836f020c62b8b1d0a5e077c0f0817f05fa12ec60140838a5e07940ef81e1071a0e1402a817f146a0c7c62f8563170e092c62b84a9011a1014577405f8bd617bc1d4805e8063009c0188c4d0106009c628802b0982213c5154083804e31340188c5f0056020c29781df03c6117c0988b4d099212243ea86ef001e19c4579405f87c60852018c02701a2314407581df03c604c42798c66804f07940ef81e103c600c407580d1004e04bc1598c0900be033c644824b16fa14bc2b08bdd061e0a4c55287850476)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41142fa9080864f43842fa909e864b422418890568643001c05d431d90ce15440a342d184ee13c4081426d8c4a22e2012c0251309093e01284c4849700944bd4249804a1bb211bc02509c90856012843c83cb009421b41e3804a197a0f0c0250db1077e012895883ab009431d41c5804a2ad20dbc025115d01060128040834f00944124183804a155a0bcc0250e2d051e0128326820f00941924105894e4942081c025110e0f1a07cc4f3126d02c602d80b081eb01640e2939681e7002c93f40cf804a161c25f84ef12161afc1e340cb838223ec04ac13101130bcc0ac40659a06303c77c40518f0a2082025c4ef26fd00c637787bf03aa0fc2017c43107d9009e929811c804b009c01882150049009e0158026804b0144017803100960e341c2831d07860fcc01240518062012c017845f004e10141e483df00a2211202fc73125aa201a017c0310096009c1258405005e17bc2f2842d00c2015c127854d00ca007c02f8adb15ca12d4580406597262bec0328c0880d304ec970871b01f10196013804b080a00bc09d805f1352327a028c3e3005d00c62f785e50846012a013c027009600bc2f785e5003e004400b8c6d15ee2d4c22f824b084a002c029854c804f009c2978025071a0e14018842f00a201942c5831e80cb012c2f585dd03ca077c0f085ef0bca1094125856f000a49da028c04b0bde17942118bd9006210bc013852f0806015c02d8051163d00c62f285ef009610b40188c7300ae009c297802505fa07940ef81e10dca4784034806517b20604002934124ed01a6225814680cb00c463986e523c2009c297802505fa00bc5a981ad268231e402b802f03be078c2a6800b1716301457b813b047a231a018c0310095009e0178065163e009c5a98053009601a4125854d00162bdc0088147085e31cc20280ca80d3019458f802716a6014c058802716a6019458f8053009607940ef8334804f01a40138c77012a2f6404984bb05fa00942ae8c4d0626320a034c02f002e012c20291ff18e501960138c7700ca31b42f285ef00960184212809517b2117c02840658bca17bc0258061084a00bc00f86eb0ee6009c63b809517b2012c0f281df071a0e14626831d019e19c40128c8309760fcc0c1839480c70a748f340278bca17bc025802700c210940328b53004e17942f7804b00c21094031802f002e11fc01282fd011201a4626405180a22d4a05ec23b16190196017845f14b631b2013c5eb0bba077c2f78b1f017a019412580f3000a009c2b78bd881e700bc0f281e124ee15345ec8053046d009e58f802f017a01940d68b5300a6009c639804b080a07940ef800b01722bdc2178011019747f41f540bd8bca012c0138c73163e11fc20285dd03be07842b38055189a02f40bf82fd07de1eec900826d052102f60f281e1000a18c2032c47f0111009e58f806508fe009c044c1e103be24a40f188cf0bd617945c584bf01e62732013cc4d005e009c5a9801700ca009417e80698dd61e14453402780ca009417e847f005e009c2f585dd03be078c22f8c6d09f6135448889cf020a4844626406580960fcc032814716a50196025806387e600bc00b92a5099213541e38c6c80a3018c028404b8496012a031c18d1715014601780170dd21cdc07a404b8096069c58f805118fe012c62685eb0bca1d845c584c7053e217a028c04b04763012025c02f071a0e5c031806100d2012c0d6824900c9012e028804b019e0144025861f005e01a400b8393071a0e5c1c28be90dde1f540448b7909521212044c02f099213545998bdc80d30144025861f005e0e4c1c68397070a01a45a0805b08be285c50f8bdd0a5e296c5f4406980a2012c017808900b6033c0348b5c811301440258a1f011208fc5ae408980960ffc221804b005e022426a823f16a9022602584010a5e018c01781e503be29545aa84890f9e478405b82550a263022034c1151699018e028804b034e0c840178393071a0e5c1c287f70faa018c297855d165222b45854063804a2c9c200404b83ca0784025806300d205e4589406980c617ac1c981e503c20e342f28397070a092c0468b25161601a459484bf01962cac01781df03c610348fc890d02062712034c0510bd61794263939880c7018c207841b1961018e0258051005e0b44125808900c601940818107020a1bbc4d187bf17e2077c0f080590e6601a401585d1036e0602034c74d085e0fb4655406580d20192031c1e103c6018c4614089849600bc0ef81e116f22e5c02c8733173200ac0c0817f0a5e0bf45398089017a044403442d188aa092c01780170dca4784000870305a232c4120822d103e026403242d1849600bc00b86ef0f7e0fb41f7842f0a5e0b44012825505fa48b222acb390d4200bc125845500c62d14081823b00c9018e0f281e311b2018c43046a1805e077c0f081e31242230c081845593462da207ac1ad02ca2ac4068406983ca077c0f080691242018c43e406983ca077c0f0806900ce2192025c24b08aa03d435085eb0bca131c0f281e1172e32d4437818d096a012c43846a18dde1efc0ad838d070a220c36d456b8a5e1b6a25ec40f15b5115607a81e503c21154125808d164a07940f0808d02b60e341c284bd160e220c05e44bd82b600bc1c683851106182a22ac1e503c20c3c125808d163903d60f281e108aa) (ReplayFast.packedGroup 6 0x2bc0ec88bd03ba21740eb88c900f60dfc1c583470696235c47a807d05120ddc07188f111d2176423a861303a2239c0b988ef07fa23e203ec16d03b222f403d834b02e2238c05781dd10ba075c464807d0336239c59b939d0b7623dc34b85c511de06943438cbd07ce23a20b6c1d9117a01ec1a388d702e2071c471407b83ba21740ec88bd015e01ec0b688dd02e2238c11387b111ad05b62f086ca80f7076445e81dd10ba075c464807b00ee05b446b817111c602bc0ec88bd03ae232494485d5273a071e11388dc82e302bc0ec88bd03ae23240b883650d6d02be0ee885d03b222f405788d700f60d1c14140af83ba21740eb88c9015e23740e3822711c5071e0e381d71192076445e81710b320eea0e3c1dd10ba075c46480af11ba076445e81c1038e089c46888e28b0b0b3409b455b86ba161201bc011006d047e08f8936819703a406540f58bb203d201dc0130075047e080811e86bf12ac488421f81d6087a18ec55b063906fe1af81be8bcf11a42f3404181d60102291c0ed0d810b4607582d088f3148c3ab404588f2011461f4037827600da18bc23d0eba1dcc0f481ed045e08b4172826f053a0a8c1a883168663103411e8aef081214c43d087a723c21fcc3af822f045a18740f481ed06a209bc19886ab05ca4e2a27dc2bd2215092627d824881c311e40704959800e09a405f49578be6442a4a8c2472655253e209853d23fd24a6494823b047a37124a6c3cf0f112486187922c8b63106c4fb41bf8b6206fa0abc6d302ad0c1e15c83068b7f16f42df443f8172114c21f448f91aa12ac24744338b4210ca2e6c191229a173485545cb8896162a2dbc9210b9616dc704494b8bee39222eec5dd047608f46ee49458122355a3e3d25902d510ce21985750f8d24fe2fa8fd6926f3ebc15d8fbe8323064414d829d1f1906460c88f488f2b0a6c7cc44dd89ba1e5221fc43f028d24b67638e971d7e3a0408a8ec0890324b414842cb8dde1eac3df848111550b1616582c5020d24be2ae83fa925336dc1208eb6924737fc7258e2d1c92293c70649218b960a7c14e8dce922f1e9490a86a28a9b048418a854c92232514949490d881a041247fc7b50e06207a3bdc05301b61dea476c0150dd50db605c836d01751e0e123841325cd1b3e25584a71e4116a62d486cf250d028e1ad80a28af711842bd878291b33abc1098cf491ab3dbc7b984a71ed1233e7a68f9f053a3dba2e5ce150b9638d22f3c02904e2025c06b44fb8bb2179c27d48cd81ca02cc142820891970fec12483c6917f13dc45f48c780b6078a461c40d23ee0fba450c69f11411e3607f818b0f1a061a416c69d2426480436189670d2a14bc17e882d090d0fae1d18b6b07d522fe0758b33043d22ee1e78015077a0fc4264852f074a127424a48b98e4a046219fc76114ea06a619f81a8915f157c05848a7853a4c2a226c1330a5619a221dc44d087511c602e81d4816711c40594037984200da390c1db03ae007c26a86e324da046237fc6ff0e4122966a0840d1a85228e27b8b32876b14fc8f99215076914ee936853a859317cc6cf426584ca0b22450c1ad1379226e1889362910f3b9c77580911dc5220e8439083012241ea2ddc5bb273922060d584c9026d21f602981c101d221f40838179262d21f6029826301ba02da240c3bd09020fc243bc00510e313bc314486f89de0dd20f2c05703c921b6328864290d3015c0f148658a4a32a2431c525144121864ab8a9a8e830a6c31142fb851e0bec3a0485f8122361a42dc41b04821872028d20900a1138624c84970a9613840a348518312060419f8b109087106c56e40b3816624ba41fc29d04762b4a41ec75d03d5074e0c081d3030d20c6315836f0c4d03c624b852f01e11f16864829d234d1b062af86c109351d8e3b1901909e246823b1c4ef09e6401a360c55f00ba093c24c46298206126a178c55d09310a1e14382f1020d15263618628814716c405185488b0b1b043b1825c88bb11743e2433b8b0a0cec0cb46cb8502038a1b7c36f0d9520962fb90728feb004c3c5c2bb26151e26281884307e5094e19d82528f07143c1cf87f48eeb0c448bd41d386ca074a3b0c8cd0a151d5e2c78473028d1d3619f88ca87e711ac1f947338e62432c1208e0c8e6308f411d8e488e2f4804909883b0522121c31f86888ddb2a0c1a4814709d24ab236cc24110a21afe342822e8d4311c44ee412f838204ba2dfc5bf0c4d19c680b8fcb053a3fb232fcff51fa60a74814463b847a196a30cc23d0c3118c61ed8146887710ec0a345ef84764dc22f5c94f03a117967aa829f21d917767a782411b9d17464ff90bd21be12d47a645b7854a374a2b7cf410536416a2abcf970536455a2a6c7730e7205a2293c54d0a4e2b544e0454da30e463c2558f7e8a4f3dfc56a8f9c89cb139414d8bee89cb3dc414e8fa4898b3ddc14e8faa886711641f38432897f0f7c15844bb8476389222fc783045d115600e8116887b44fc207915483eb07d48f3443785fa061a212c2fd0d31108e2fb8e0c87e709f406b43e38f4e1d7c3d091e1072f08ec4f940d1831a0342044c131026e149c0444385847607b210fd29904ee13c4020884d0b6e0e14485854f028d086e10d821f020d0e4e1c68d4d1ab20a7c684438d871a35ec1528d0c871b0a7414d8d18870b125c3ab849a866b)) (q (ReplayFast.packedGroup 6 0xb6e096802b0bea4aac4b083df265a362c406832d1a4d0b3e4ea8c3885130864096826d805601fc85c896125564cb41ef8d4e8217042c07e412d851249bc015812d01d209b489d412d851249bc01580ef025a440c2fa9183065a09b2144c02b00fe05cc85c4283800a05ba0b9c0ef016705cc08080b284db00147fd4173805601fc0028ff8825700ac07780051d0a3abc7738ee901d2293c74d40ef805605cc015914100560a0c23f807f2272123c077826d090a1324485884d025509b6015816f1da21f543778019027e43c2095c26d01aa0a94156847f091e130c015828320a204ac03f9139000e30e45e1852f0a7e451489d81e5088210047158147031a165c4aa428388fe09b40b7807f005644e40ad80e906120354261848f055a0a9414184850992135c1e291430c0213243328669086a156429485ce850700ac0b78ed102b61ad4184412b88fe09b409580d50986123c15682a514c504ae23f848f005605bc768807f22720f1c26484850faa04ac0ad87f7061104ae015816f1da201fc89c83c709921214909847f04da035426182ad01de0a9409586e901422682136c02b2151094699d8c38848b06cc9228a2106360b3a0b7c02b215200ac8a0802b048a0354152813f21e20c2400e816e848b0914015807f227249bc89d813f21e2258495583df265a35c2122c02b02e704fc8788ce3003a00ac8a0802b1ed242a4152816f8b7244fa09fc02b00fe001c0b7815b027e42e493181d5025a353c85d8eaf001e1bbc4b090bd179a09b4854413f82de0354015813f02e606bc12280b2835f44fc0d79140848b001c0ea802b053606f4231917e82e704fc0b9816e827f0354002813f005601fc89c413f80560014931813e82df0354015807f043205bc002824501da450489c848f054a498c0848d70848b00ac828416f81aa086401583090c420a6c059847f055a254c26187d5048a03a44c082c3109a419c834906b0cfa12ac2428a6d0ca205ba122c0d50536254c40e87d500563ffc80086cf18721914297869d0d3e1d142129004843300ac3628005215106be25582a5047a4a4c1af875d0eb21c748f080ff02c208ba0b9c02b19c602cc0a0c14102e603ac527918682e700ac6718155949e3ffa0a0d18905a2400209fd13f228235c411e82a505b904a629e87cc8237180451040d581aa00ac0028f7f1f023d1c7908a4f01d23cda06ac02b1ed102ce015807f1ff245d48bb80e901650016015807f025203b4136800522ea45dc059ca4f20c10016094826d01da00ac08d86010c0a0f7c09f8005099213bc10c829d04a200449854005805604a4136811b07be18041ed810102a60ab406a80051b1246547c08219053604ec32688f2800b0354015812904da046c1ef86010c0a04fc1ed810102a60ab414e800505aa2384521810b26150016015812902361804302813f04da288c3be875507be2b8411980d5078e03b40808005000e082c104836701660b4c1c487e902822f8471f8a4f1bf905067bf82471ba903561e3802b025209b408d83df0c02181409f83db0202054c15680ed0cca17a4015814102aa36247c0813b042603520aac02b053a115c1098d3d053a00ac22b821302e5050601591072082293c884413f85660ae415e820b2462442a08dc12904da03b401583c5099213bc0aa821902360af48358a4f2321046e094826d00560f1426484ef02aa086414e848d09220ab4076847f14461dfc93682831efe343c79b8b8d1712004408d811d15c2115c09f8141006a06bc13a824524f2296452b87d70ae612da141ca230efe49b40158ae704a305cc69e42199b1246547c0801102760af414d882282ab04a41e2848d092213bc26f826d055a11fc080802b24c60b5410c8283004600ac03f829d1482291451d81550a1e15cc25b825107a5086615c84fa82ab0a7401183c509920404015807f14460d0c5fb8a4114761dfc1078275095e49b42f883d3027205543d9811b05b61da400e821884db00ac03f90b921823d1c136909905724bf43c28289078a13bc17bc5f521850a261ef92091a9d09b601590c11e8e0a7c03f90b924c6353c008826d078a181410582b3261509b609d8011099213bc86182bd0e464bf20eecdfb217504a601581dd02520acc15c9099041a01fc85c820b0c0a0f0c15e826d21850776144812905720acc015807f03ba246c8808853099200ac884829d220e08f441391fb03d9077609482bd05720acc015807f05ee45d488381dd23210bde09482b9056600ac17b830322110bde14e802b05ee358400885b885ef0a74105820d041e09540f5875923c2022a144c129057a0ae4159802b00fe45cc882918b03bb082c10686030c0a199c31283c2825300ac09481dd230e05b48c441dd825200ac03f81dc850700ac03f91771f02498c429829b06864424264828f041e00743bf853b0be1077614181dd231e13946c38f7f09560bea141c1dd231e45d47bf882b10a5077611e8bf715c23e020e3c2fd034b14bc0d941a383aa45fa0b9cd89149e361a0b8c017261505be834816d847a2b82094c02b217a04a46a790c11e8e174414f82fa825300ac860807f2172214c2648bc71e8d038e27a86c305ee06ca057c54b028d01f6273813680f70da4094407383ae07740ec88c910ba22f4057807b02de01cc0d1837f071607442ec80e280f7) (q (ReplayFast.packedGroup 6 0x8441c58ce710a6377472482a5029200842698e5f0dd61e1440d86430cde19a41598a231c650e2e72e82811caa129c70982130bee39241e283c912620a7471942119be217dc72484f716dd052625382a5167608645c78aab0422084c23087cb0e321fc407f80fd26de160c28b81490e521cb491f87c10f5e0cec20e88c107a90a062fb804e815b0aec352404f9be20b4472440498006013c02480ad05021c521bfc019004236fa1bcc05d01da078a1bbc4870f9625e491c4367800a21c21a5c561018d0cde2f98e5e85c7190c1a782c185c60b02173c08d080e301c3cb9275257e0cdc33b837905ce1ab432243378c86190419b86ac811b1b443698640806f08ac8e080691e1a00dc8d6801b0862463c1a586ef011a089e8e6808f85960e7c455408d845647040348f0d006e46b4218801b21ca463c3e686ef0f4e1efc3d58a670f0a1d74047912d011a397400288bb1b560e64845836704aa083410482b3041e07a4113839686cf1b8c38589f92459023e1bb8037811a39740348f0d045647040028037001e005c00c8dab204644b407982d12116459423191cc806f0d9c6d5808f011a3974872918f22ca1bbc7d283ab0536473401b838a86cf0d9c89686a7011a397400280f306fe422a1b3c08d1cba01a4786800506ce36ac079908b04b20dfe4909164811f08ac8e0918f25e21dcc1bf908b011e08c4187916486ff023472e822b238201a4786918f000a03cc1bf408f811e089c11591c100d23c348c78af9002e027c811873b05a214fc8e6408f84564704872918f011e1d24896408f845647040348f0d231e4d5c991408d845647048c7840f00d23c34046912d0032023c57c91ac811f08ac8e0918f081e0d2a046d18f04564704046840f011d0e5e149916486ff4dcc6d5408fa2ca4394047875d151a3e921a5c22b238201a46058f0c811b083c10482550119023e11591c1231e00143d291f3074e127404791ad07d614bc24c83ba811f01a45338f0c811b08ac8e0918f081e01a478690e50476144c32d877308624bc48d6406987fa44b47d2808f0f0a1d741a54037802210148f3810900d208cc1cf818b006e0304046434b86fe4392047c08f1b5643948c78fa52412408c8b2829b0dd600b400a84a9069646b2047c3fd225a08ac8e090e5231e001443d8e5d081e023c8d683970f4a47cc37583a3075b0eb41f643978eba1dcc1cb43fd845647048c780050882004c0108dab235a21ec72e840f25e20ff2220c22b2382463c00283671b5621ec72e840f0dde2b6c7d287bf093a12a48e684198ad612621fec7730eba43944b981f30a250f9e20c8a8c87a7103c389897287170b44811437f8e8245921b3d0e504263e9487280010eaa2a348b2434b85a24732115c22b1b5600141a58e5d06cb002c57f434b86ce0dfc8458365204645941c58f0d003646b416891cd06963e921c5c37f2116459418790e5045636ac1e98fa526861d6a1b2c017003e0d921bfc37f231e017429191cd086a3e921b3d0e518860e2c8b2422ba1ca0d9c1f3805700ba397484582df225a459411d830f00021b943aa91e1045625ca16fc23b05bd0f9e1fe8f0d07ce46b47d2837f231e11041d591cc88830d9c002852305a218a484590230992077221ac4a9056d0f9e1b3837f0f4e1eac8c7800507cd0ff61b3837f0f4e1eac8c78005153a016c8d683e7879e0e8c1d28405093a0ffc21783bd0992125c1ddccd323990dfe8b283bb1e1a1d7c1e9837f1b550f4e872800510f639747d2823b15510eee3c3875f21ca1bbc00c912d22ca188c1c5c29b1f490dfe1b386ee86ef17dc8d64367801e00541b2cf0d153a46b21a5d18f0952439414d88a8868f0014186c6e50dde1e7417dc7a7270d0be602c80be80db1c7c0c6806d0ddd086e10d820885bb17bc55d897285b73f3481a860b1d690b66209818d128107760d6813b11724b820a8c1dd02a10a2629e85db0ee61e14427830c827f111c0a3412d827e0074096413f827e3a040098cea827f006400b813e84db007400c8e88843332348ee9346839b28a40e685c5078d077617c8b42835f068c8b1854322a5068e29f854122b505560078b20827f003c691412d802e0044678412b85760d0a077c00f258103561a5847a81670af4403400581de001406a80b301d600ac80040d5816603bc075847f005600143108155179902ce096812b005602cc8c490bd230e08f406a8017000a29947b440d599c6205431040b38166086409f812d025600ac06a81a3047a0bb47ec80e92081068e83380e91ffd035600280ee8167068c015807f01aa077485c80b3035d077601580d5027e07740d7826d21310776096812b00560c3c4b086f10f0e48ac1c39108834700ac00381dd01aa03bc18780b305361d140d141dd805601fc0ee90b885070c3c5494173853621cc546416f861a0c4416c4141885e2562096c13f025a05bc0159098825b03bc0b7802b050604b482080e902e504b60b7807f00560a0c880812d028203541878961053624ea141c0d5161231ac159820f068505ce0028fd882df05bc015817305062f320b9c0ef02de05060b9802b000a0504310416f851205cc144847f00560b6c16e80d5098612ac15285f505f603a40b782ad000a305c1ef86051a4e084c4f142fba0d6305c19683df1f66042469e42dd805641a407482832001) (ReplayFast.packedGroup 6 0x11c404d8443078613242978065153a03840968489191e1f3c12a91e1091a3ffc71f8f7f1dce034483340e18982026a032c47101362ccc03284c9153a059495284890faa078473e8e951b6a110407041e1802e00646f18fad08823eba0b2c4430a5e0fec221809b1666101403284c9153a22c46078e051a8a40e475289872115038600b801d1d2d03062a080c080cb026c23f806d08862a7403283fb0c6a2ccc2da856907f614bc26480c10b1a122412687d50dde038417e81651e22372c494841b0db9059600b80191faa37d42208fe681c31f5437787cf23c21cd40b58231045e027c49440c1862a306c48987cf0d724784608862c80cb026c0368443153a0ea420283c316660f242648c0f00ca112418a8c1b066e12cc9b2406580ca48a47ea8d35204e261c6fa40659d2601947888f151b960044366409b8136110c070816501820fec1e183c9080a2a74607812d10890596221812185b60f0a060c44301c2100c1e183c900ba015c04d815f00da0ea409088a302ca18bc06041218886038420183c307920fec20280570136057c54e81e107461e941f18a6b1ca903061908121018208ec1929083239a0c5437c8f9c86434374708837d04820c82192c41b0641048672d8e571caa380434f823d246a0482070c4430786038416dc8a30bfa0592070c1d500ba01b41578057049a057c59985b50ad2163422183c307ee14bc54e83a905b6303c07083251cb638c472b87ad1ca90c96060823b10ea0c5419242dba15e438c18882da86fb437420d8e1086df17d4784432187f20e8a0f0cfcd24523ad20b2c06d088618ac313832106dd057e0b284431bf60f1c1e184df06fa02bc24c409b813607840b2844302be0f0c1bec5d900da110c23b862b0c4e0f1c277836e82bf0df422192990f363ecc03690051bf62a7424a83fb09d2137c51482af05be40040a38fff0d3e165c2ca89bd12de057c55140af8aaa02ba1bec4430aaa152c0a384df078d078622181e107f601b41ff852f00ba015c8c3918d1c7a41941208315045e1dcc39c921b1ef90786202806d08862a740ea81df00ba461c772918d1c7a41941208315045e1dcc3839375181e36120b2c44307862ccc274848b08f20fea04dc09b00da110c0b283ff07f6015c2aa854b07862ccc28e84ef09ae11dc41841659666110c1e184e909be07842778101153a110c3cd8a29080a01b4239842d0b2a059416fca53062a0c44828416585be390c0b2919285bf0b7c773919111ca44fa16fc2df02ca36f216fc2af05be0596120816485bf37f44508e4082cb08bc3b987710e0e48040b282df20a2479471542df8522208414f919482cb3e0c4108f68813701b42218a9d230e026c201805700ba4194772918d1c7a06b418a8241045e1dcc39c8165031a3df214ac311060d07162fa918a8137110c0e2918700da110c54e83ff07f6015c02e852f20ca3b948c68e3d035a0c54120925e80fb0afc403406d953a110c6fd858b03be2ccc14a82f10786147454184d70aa20fec20285970b2a17544b384fd181e0f0c07083c9075217f434986990c56093459b82fd04aa01b403e83a30462120c04d87730ed6174438387550ffe07b430e863f1c823ba49738d888137120c04d837d04fa223203ed3a30f4101b626483c9009e149c01b807d07461e843d387a30e0a484c5558da3210601b47ce407d849a13241e490bf230e01f416f44d7828e10b42da83fa896f2d5c1d144b3848208ec87244af8bea4102248ced104b243c222ec21303d50e8670a84a71c15026e4ca888d143228542d7809b08b90b7e02784850f9647bc1d091071b0e3b9c85f801905bd12361168483848208f4705429588862a0c465858f085901f612a82c325a6099c083807d052a0d3417e838d0ece003c916407d962a132434c82fd00fa0acc3a28f7f231e2f1c89f4321888616fc1e340c1a356110c6078da90182473a0b0d3a50ed5030611d80c102c200cc8c6416188364632060c48d047608b412a80c10eba1242060c23b045e0bf411682550e0e47cc037807125ce03040c58f0b092212bc8df881907de10bc29781610642120a248c23b092112be11682550eb21fcc30d862f0edd123620991bf095e1d74987848c895f08ec1168255092325440f49249225512367858a9d11da46aa241d377211111ee14d8c4285bb47a416e444184761d7c563441d8a7a0c442b883110a7a4aa432a891280671dcc3b587070f4a1d5403783a3006607a219dc4b30dea0cea1fec53f2472120a1f5d0ad2066434c08a8fca8777443429e9104871717d472c43379be6371c3298e04850308f43734211800a18a20a4c4a71a59013e7198e130422339c0278e251cba0a74109845705720522027ce5d1c260a7459083371be20844673838b05fa397400780151b8a3924027830f050239547018e4f14ea14bc71f8377894e0dda19bce130422339c0088e5d053a0cdc159839f8416083c8f54337914e3972108c211073e3892108c211021a0cda1cfc211066e498c48d8e490566007c9854337873e37c493182231c92266419b439f9c4a05260a48e3e87170e7c4a1838a873f38fc1cf8e25003a05221cfc38b0efa1d547098211072f166c0f5438b9cba480c709428185fa0c3c1888e031cc2017430f856312060ba434c42119c260a7401b41499cba0a0472a84a71c26)))) (q (q (ReplayFast.packedGroup 6 0x1bb42528b171f591296015840d06920b0c27882af135a19f41428a950c9a2a421ecc7bd07e108560a383d90429128607384ed20750d7611793bb08dd09ee071902b0a3a038c82080e3205609ec33f8bd1179e039c82584a70b9e412213dc0e3205619fc5e88bcf01ce412422d904a840b004c2e4411f8a7a09ea071c0e3040a11fc073811f205e20a4828906d17ae0b7c834829d0e2e480c90b87bb0ee21e143c084a509420fc490a883906b90fe660783f910a5047e10280e3023e161c07384ad0c0614f430285e1121a17f2309c29d094e485a302ca01056210bc1e4832d07e21ed43df91ef09b2124c7524603a0be424c14e810d1f8213dc429895b096517f6201905907ba3eea2ecc7d12521161e23f80e70e5e40dc20681052071081608f820520ca40bc82885d90b0d17c614d828e8bb3087c2778fb310a60ae469e821306863cda102c0e3040a40d42cbd0890b2e420a1f4c24707d207a22cbd0850f5a415a102c0e3023e081408184ad8bee0c1e83c907320a61eb483a42e1879e0b82102c20501cd038e08f84ad0bb2419c2cb823d08fe41445d08d3d0b0e214c1ef84f7182e038c7d98e9b05fa0c1a2f5c23d1f75176608f84ad0b2e039c2ec867f0bee2f7c5ed907320ea17a625385ce8bb3047c073867f0c8e046c2f084a70bb20a84206823d085e1fac93d45e1a116212c7de45d9894e2fac7dd801d06ee49f400086ef0a6e14c48f787f10faa0b9c26c85090909173e20485bf8f4a0c5a2d4c56d0b4307e410084568adb47ac0fb930a894715b425145978b2e40ba2ccc40f24f9165e0738573206e103408d90391f5a129c93e44ad8b2e419481a90850a1e039c2cc9082823713dc08d82b088b7103418b87a523e610241d18a1d07de12b4258845b0b4248da2cccbe717c619fc6f483168b2f047c07385970b3220942c380e70bee1034002907520a60a740b2810d1f69166e5ef8bdb20ea197418b459986ce047a2cac23d04b21652081c4ef0056040c0634597a05e081681b82050ae51656045921f2655163e11e8ba08b0f17dc83045738bee40c21fdc01b07f515c614d85c88ad70a6c79c45298122422a08fc11f0a52156481d4569805604822acd095211a154682e87ad21211536206802e8a7717cc8184529823e17d4815851da09e412481f89491e65143e2fb907089fb00ac9c344fba5e237a494544f58be641c210ac2150789047e08f84f520ee17dc82644f5823e17d42f99042895f024482c436b847a269c090411f823e12bc81d904d20d64244253905d09660dac8fa44af895e039c08f8c630bea4124825840d094e40fc1d381bb0f4e1964388411f81ce047c826906b210e01048468fbf00560074186411f823e12ba276c091206d047e0738c6309da00ac2fa9047207e412c020811f14461e1c09044ed8bea4122273c09120cd1306099820f10ad0cd600a830386221d2a073d033066a418c260907d20fe039c7db82cd0605039e273906f01ce13540dd905489cf039c19a89170eba1e1449e9054898340cc840907d20fe17cc837833501ce245c535430386060cd2259c4a7053a1abc41e4495853a138219ad045066a40cc259906301ce00ac82a8f3b053612a45608aa707563edc159871f13ce10aa1cfc29b09524b320a4c3cf0291039e002907b073e130424d84970b0e25ac4b4939f01ce28821cfd0330982415483d84f31f6e1254837801f073e229c83f44c1892a130483744d796124e721cfd0330566415426b907f053a1254837891b1a8200541cf44d7892a32b48374215842a0f0a24ad055206641ec26b84ef210217d4822907f24c60a7424a8d4089af41ec4298d4120fe0a7483184d7210222fc7db84e1208a0f1443883c910c21f8a270c2130572115a26bd07b20fe214c6a0829d0bea41145408e9f001e135c9868fb689af4ab4540834910a6099c0e882f2898317cc84044b38bee41ba24ac4f11f6e0044986440197624832070c49d0a5e1232069c0d324c640c2069c22312360b347d68c6b1d2a005c8168ab704aa0acc81c8a8705fa26b481e86c303661a54297869d01c240d42ae80d3206503860708f3085d3100448182e8891b13c4075849486bb0c4429e93a9083a08c41f7868b06ba11642d444799f3217cc7c3421d8536087223bc5f31eb511d611d9382842b137c10a43bb84764e821c4c3bb22050e061c08389063d0a66369829d053219d2239c5f7227111c611e823b1c6511262fb9146887317dc85541318bd604c2127c499049e126a201c40306220c3c8474403a2d20c5482c43fb886214d21fcc4c9085e2aca179c4f101d602520acc15902a60bcc09b43f789c2155424c413f87f610e409f41c986260a42044c0eb09da0724044413781d6488204ac095026d0df66cf813b1f310cde0758088850b16242c7849481cf051c28f8525092d00f6142847500f200f407343219f163e4434f8f8c85f70bec187831522a10bee829831120f106360c6854c85b7405c6ce813b1f2d078657386ff05c1059650784f3093a2eb2090c7bf05f503c627780f1018d0386255829f0fa50346485863107890306221812100cb077c032406d89121ee457340658136110c036806501a2100c02e8b3309920fec2028a9d01c2030474d8dfd20ce09045868c0f1a7903867218eed232609045868c0f1b1903462218c0f1666) (q (ReplayFast.packedGroup 6 0x77c03285f700ae147c125801909261bac66887730455092e0608e9c80cb17dc03281df04962a742e590308497092c2c5842f00ba158c03284430b2e42e401587330af10c7601586c48553096400c922d0afa15aa125c1df00ca030481840658496172c032424b8bee01940ef8a9d20c20aa483a41d580b61de2032c5f704960c74210856303aa01947fc83dd05fa06cc29444218496077c210831d0496077c0a580651f690c76125831d0c42019489c46218b1610bc02e8563005601947698e2d047615e645a82590ad61dcc0d5857904510c76125831c88430194830431d83be0194829424b83be075428f861f0ac6162c217805d018203a4770856b035621420eac24b03be075402e80c10639075612584210b16187c2b1842f080a00ac42881ab0ad618840ea8dbe8c43075411d856b0b4b39bc254829b257115ae00c82590e1910860ef81d5063b15ac210424b83be0c74125451f81824182210cdff1d3a0064621431d80ba0304829424b83aa159a0efc5f7011a092c18e81df00b642e43bc8f48863b17dc04680c11c1a42e47a484a921961ccc940424b8bee16920dac057248a247c28f831d036a108412540a9885e02a2302c01300320d946774603818242e22d2c5a5011a165c2f1c8b5061e178a2ffc0c11c1916962fb85a48bfb10140da45a5811a16922f0c0572152031485945a5818242aa2cdc01919dd165e0608eb08b1f1d3c8c44589842632348ca456f85361e2a27dc5f3228502362fb80c1011908ae12c808b045510b614e820483e3101411f408d811a015c216800503e221ec29984e700260814377829d19a244e2273c4e71ae507c629c84fb03e114e68d6823d0a71159e8a5823d082d13ee02b802b19a213ec3774559894e1a02299d1ad0b1e36520f8d175047a07c227dc01309f502362168733011a14cc276c4ed227102363998ba102b614e40f8808d124514e61768ef48553016c25382a88a67016c2998cd10ebe1bbc0fc81e88a67016c22588351f19105e1768ed2815b02b48a641f185da3b82046c4a703e21f543d3881d1556121c1d384d9011a14e429984170836142464b92fe83e31d7c37886ef03d200640f8890f1de502b68d980ad1de914a62fa917889f700641b28cf689db09e48ba44e784f2364a250c2791de510b625080c109ce3bc4058823f0b12112c00291a5047a10b443d8ba11b2110b62168637248613b2273d1a70032139a276c5f52351139e00291a522920a742e48c251b220d9472344a18182001446384a1094b3bd47798a4f1da5128600288690e660bb21a0c74f22950cf61888596850f0a742b7411f802a134c95240d3803e047a028c55901a60cf402884a104f60d0449a8269050e2adc00f859a86830d0427d8286868326641118287002a006c67642878dde22ac253905b0b0e424a069c0d3067a1284028827b050e0d0427d86eb0dde22ac2538a6b21150d0607386c313320b341a982230cce09543049243085e12946a188a50c750a1e1d4847f0c221b0c584893504d231ac2a4862d0c120a1c2298a2110aa159c34983410365034e19e84a104f6039c0699036867b0144073852909ce41cc19e907889cf039c13d8051094213b4273452989ce0144250827b01ce13b48299073081a08f45358b3f23e60acc1f781c7154913d617e81b289db24742f081cf0a52005c3778af90756103479f44e7a06201440739037081a169451644a1894213b427385f320d5139e13d80e70be64234206899b1a8e088c5358c6b14ce3a9a12fc25f24ad129600a82cb879e0b2a250c05101ce13b425084a520f241dc20e9052867b0cf43a344a5a0ee039c04890728943014407384a1094912be00789e8894b41ac273906d083a41420aac29d02a9128602884af04f6039c27a84a1094a107407345e182ce3eea294c1671d4512be028827b01ce129425787530a5113b6028903b01ce40b4276841d2079165e00784d680a3014483290350bc2165a2f5c01f09ad1786073867f21062f9c5f1845b2109166e00a8d1e8b0f0c4426bc9d925aa48b2028c05109ae156613d905120ce40bc11e8c9d1e6d14ee14e8b2089f7007c00d8e7c89af039c13d84d701ce040c07c8005051a416427d875d0f0a24f4845451d8bfe152227dd07304423eea26bd037020640c4069c40d01a6266c69b44a182ce423a183c01706190a3632e8a6a80a30a3402884a1060e1562256c75d0f0a26bc0f543078be60c1a146c4a104f6039c146906502ce420a146c27b00a21284146909521224174201c29d0a210a3602884a1051a41b483390690f5a4142146c27b00a2128407384f50dda175426b81672116100c14e84fb051a4a643358785085e0f2425644d78566147410684d7026d13ee8478fbb0806208455289d90f0a08cc11d8011002e13ea28ec2b3057a17ac59f44f582ce41620b8c2bd02e112b63d291f301c30e9407083f080a30144256867f0942039c27a8bf317ea41ac846845b212113d6250805109ea17cc83044f589ea039a27ec00f061913d633f800509ea17cc2cd44f58be641ca256c4f5210d0146250827b01ce220c25284e724c60d2402084af0a520a7454186ed000a084441781a7030617543d291f3004a1a6427e82fd1f7601446a144a5a0d6059c84644a1a07640d429d827b205e498c69b80e7206e1034250903d2076) (ReplayFast.packedGroup 6 0x26c770806500fa014405686eb0eba06846de8055113a236467a932b23d608f414e918e834308ec1c3409b80ca01f402881e703de07d404d8013003a09b40d080f302c20dfa0d0ccfb034204b21bfcdc3034236ca136c01d002633dc74389db02c20dfa04dc1f500ca01f402880ad03ce026c033826d1ce507d6032807d00a202b40f3809b03ea01541ea8013082e22746744417840207e41a143d58ece15b20fac1f507aa004c00e816119be36cc42984c909ee36c46e482bb073d0f562b686eb053a1d746e3837d8bde07cc4b941f59b7e08ec20785a482c307fc0fc81610a25026e1be81f51df60d2c04d41f59dc607d46e08055113a33e40098ee3251e39c20fac23b1dfe0a7441f81f509650e1e7748ae105660ae415d8e851dd60ac430085d286fb17dc777428b8eba080e3d29215074e0e9424284870b3e15d428484610a8d079e0568259003222d4176922d0eca15b40f3828b04050dde7fc84f322f10b9e2fb917085b73de47be80411e410686278937e819f1b0c40081b2815b17dc067806500fa014433f80ad16962d3c7698ed91db6024476e834b1dae17a476840ad80ca01f402881a10ace048c8ae937f09de02b20d0c0cf0ace048c00c916504b217d48b3913f245a071c1bb40a7814e1dcc60780f3085e37a43a88e2a8297102c17340c78ac211240638672819f019476a806502464552054c083181d01f600285f70152019403e80cf0296084c009821f03421bac3ae826d05b62a3476842db8dd61d741868a8d1db109b6736830d1ce906867388e891daa0a6c270414b9cde084c00986eb0eba323477a40cf80fa02a403280cf19ee07bc67c821f19ea33f4096830c819f01f40548065019e3b847368ed10536043410f8e84819f033c03e80a900ca056c2528c0f043e10bc0a58ed91d1a328473a414b861a103411e801d0c2e4952067c07d0152019477780cf013504666d6830d1b1502b62fa916680fb17dc03e80190152019405686e90dd648043ae811905b6087c2fa826d0342052c18687e723290b6e00c8191040a36041868d9282330064375875d0dd248043928119043e09b41c381ad05721f9c16d845482333e1c6c78213191a467a056c07d01520194056811900321bac3ae80a900fa17d413681a1061a3e0c2c48d8a8343068401b426d89de21bc431849683433e9c0d08dac8453149433241a18426323208cc065015201f413680ada28e00642fa80ad035a1ba43928629099213bc1be8118815b087c7928d2b040a0a9480b407d834201f405480650159052e812830d200502b62fb80190dd61d743749201029602b406782290fce14e2114cf2314ba402a056c0190dd2480411483290fce132442980ac8453124c2fa900f200604d4812414b80321b948f086e92402056c10f8229014e052a1c3cf250ade40620d0c5f7034108a62798a0f06ea25ac29081308343006403e86e9240202a403281a105360e1c1ea80190dd24804067822887ab04348034387843e0e1c8cf407d8bee01f213bc40f1129033e06384ef0c66033c24b407d8152019403e426d803244e40b1c30d229501f603e8567181e10bc00c82590ad648b40b187cc80fb451c10f8853099213bc7f6807d22b106867c3821f181e3c9421781a0845717d46cf40a98bee02a20fdc5f322b106de29f88d2815306dc0548f051dae293c78341b78152006412c8921036d02a6054806503f608ac1368ed11dce293c774426d84da004c00e8277136202440c78e8f09ee3c4a13bc9e119f909b637788330faa10343258f0c84573bcc11e84a1082d07ee7778efd047a2e8467c885303f61bac3b98a251da907ee13684f7013502a60fd80a900ca00643758773014e33148aa41fb8032159c18781fa84534d843a791c6829746bc43f91ac815300644c6409b8bea3c02046c5c907a9019e14d856c80cb052c125814b03ca0014032814b03c60174046822b0ae501962fb8065061e02340a5855d01361bbc37586e304ee1e9c3b9870b0bfe165c12c80050452126424e83a7080a019c054892e86530ae44034277811a180a032c5f700c9026e00c801d1d6209dc73f4065811a019404d90aa855306d4870414b80ca023404d85f72191023604685cb029502360a5808d03cb0014463408d829602340328a9d0a1d052e0a581e50497001443441e580ca079404d832883cb019411585f703c908ae032809a83cb048c8d241b7824645720a5c1e50ac6162c30f81b7045601940a58ee4845701940a581e50ac6162c30f81b7078238f20a5c5f700ca079430f85630b1606dc0a5858b0ac610bc02e802b055106de07681b683cb023403285f703ca026c74e41e58782026c6ff41df8576229a0a5c09b1de101962fb822b00ca077c30f85630b160794222824b217242ac0a58fc883cb08ac301822b03be0794032858b085e158c02b802b0886052c1548e7e888708ac032802b0c0a17820f2c22b0c0608ac03280570b2e124c0f2842199a24332115c5f703be172c115424b8a1602043b0422b8456092c060917522723fe411e82b9267d092e060856702963a1c091900a845701940ef89db0c3e10140f2822b1dc236042ca91748457079411582130ace14e425393c0845733dc0918d9283cb21340f241df8456077c0608572845717dc0ef851f00ca08ac02b81df153a112c2ac90748457))) (q (ReplayFast.packedGroup 6 0xd2e7f481671fe10d0675f8fd721fe0cfe18a82aa806700cc06192631d7e005c7eb40c3818633cc00b8d248187003c0088e82806700cc93180ed01e6386c54590f08067030c0198d7101bf059c6bc40c39abe00ce01986ed05b629da019c03305b61bb2019c3e5084e0934019816725a63b6471980df253900ce2388ebf1c3643fc87c80c30f06103c019870710061b62061cebf1c36030c11d840f0db64e3403742db80aa03b42ea819d0a9e074a095c56102564e62115ce2d10f635ca10ac53f061e0f4440b892506e505862fa8ff482330d046ba4101a29203ac7f5403b800a00ea063c2210f09026e46a848f0952457a046c4e9042900ee2fb816100ca026c08c803b018e4e6424e937f0456023408083d705360b6c00e81090f1636041a58d8a85b7349c2169000820311fc080804105b60ddc6c0829b0fe9023608c9399093a056c1c3829b067e1684046438782324e6424e8387087e007437593530eba345c272845c887f3c8c1a585f51e590e1e020838684574e6424e856102b621ec27f812b04563de471d8ff9003a11ea115c22b05360cfc6f5801d01190cfe11d840f257108ae6eb85991e450586032809b023200ec06381610bee019404d8119018e4dfc264822b067e35c489c834b0082450c95d8fe8867f026c08c8065018e08ac9cc849d08fe056c33f833f252e0034030843f003a4d4c272808c887f2ecc5d78ff108b63fca19fd37f2732146c2b080590382142c3b0812b033a01dc21f422b9ed60d2c7ba80911ee105869cc849d0ac221ec27f812b0bee44e471685991fd5031e0b080c70bee0cfc14d937f089e13846c7834b0455113e2fa8762867f3e1c1a585a682c34e6424e856110f604ac0b084ff0bee39147c390070536007424b4161a2763fb4717801d170a4552095c7610b260cfa033c4a7257100ee0b0803b02560a2c033840b8426004c46791ea85170dfc68a412b807605846bb80699ede084c00991eb054a457a01dc161007604ac2fb80690232026c145806707af3de42fa8f8305cf11446fb8c168517026c6c08d0f05360434693884d019613dc22a412b82c200ec6b8801304263da4375875d191a4502034c119013601946c18f7b22760b9c14d821302560d0c270918305663fec27b88fa807717dc0b0828b013600ec2d4829d07262e8411e8068870f34440c882048077026c08c815b070e0f5c254840b00260004661803a881719fc57a8af11af2173c19843d79a1a2e8411e8f70870f35cc2e6820480cf004c033428b82c204640ad80650cfe0e1c14583d593ae344c10984b31f2d0a2e6c78f871916321c10984a905162a321c3c09b00ca451c6ba8f6d042612a48aa823d19860f5a0fac01d04d905862fb809b03ea058404d819706fe21ec7184161870e058427f8f88870f13fc8a441f583ea0df41c3837f013621ec27f8dd6870f026c1c3887b1c550e1e04d838702320f5400e80f31c5a379c1ef82b10bea38da1eac4a901361bac3778adb23f21d743d38405074a0f242518e32870f21ec6e9437f882e019a0b0c16108f50df60b0826d8dd61d741be41f58136046403285f703ea09b21a0c87b1c5d09b643d84ff1c8907d61c381f509fe466a0fac34103ea00747f684171e4907d60e081f50476016413681ed09521d7438e921501fe062c66e81808683310c0fac26d05360dfa0cbc87b1bb5023637786e923ce2b6c3d3871b0472102c20383a501fa03fc28b8197089e02320b1cbfb030d04662fb834103ea18a4277804102c6019402883d5023211545d08205047a139208cc1190026081418684e48233128400e8118894334942218d308233046418688851af1115642f8d8a83eb0d040b1806500a207d422a8d850026163c89e4455813607d4032805108aa004c60b83c90002081401d88ce88ab35dc2218da48683058c032805107aa115427684e700260d1c1a0853288ab07d4032805108aa45220b1c09b09fe058c03284ed00a1058e04d83d502c613fc032805103ea026c22a887b08861ccc51286f1024246b222ac443234d058e04d84ff07aa07d404d8163229221ec39984550242452a22ac75f0de224620b1c1632291112637787bf081e4d7c36d43d587aa112403281f500a2128422a874f0dd61dcc51791c08943363c109830f0502467224bd1e7048e4672224c3d500ca014404d84ff061e21ec722823b08be467a1eac065227601940fa83d5228e112422ac013003a366c0208d2a8893026c03281f5228e2a0c60b83c90dde1e9c1d2849d034e454a222ca810ec6404c19691bc87ab019404d837f89fe451a13cc30f0dd624843c289b683eb17dc1bf81f500ca014404d827907aa463c221c74f07fb0a742d043d584f20c3c29f8613235a2a044b084c90dde0804908437f8bee07d403280510136013413c837f233a2a0460b84c907920f543a786d70026360a1eacd9d202e004c1968885238d0e1e27f917086ff019402881f504f2026c27f919c83eb17dc032805101360e1c29f837f22723da42288c0f228207d46b8437f8a7e2f540a68a7b081e0dfc4d28d7886ff21ec6e98e2d09520dfa1c3cf6d254644ea1bfc3df10a613241fe426d89fe3e1a0fac213059d079e0158ed08137001404d41a199be20fc67f40ad83ee47aa04dc5f700ca01f402881e7013602b40098cf501e605846de40ad83ce) (q (ReplayFast.packedGroup 6 0x29c019803b015a17d41b38eba815b029c019803b06ce0bdc05380330032010401d80ad0066029c02083e50032001401d82110992038c02880e103ad038e3fb8329024242c2070c019068d02b61a38fce814f029c1f280ad01c2087c0818fe881c302b4053803302c219ac94c83c9085e17d48b389f5228502b6053803303de0f9405684ef10a6087c0968871078e03b4217805101f61bbc8138135200902b6053803301c20aec05682611d7502b601980e10576029c071803301c20acc0569299026e10bc0d5801903fa1c32056c0330032038415d80a70cbe02b2070c0a701c200cc3c880330bea09867488f131e1e13c4335829d10a60f246808eeb25da4acc22e40e18066029c07085f501c73f4c873866b25320f2421789f52185038601985f50066029c00c930b0dde197c14e87bf0f4e03848ca40a786ce0ad401980e305720afc85a916f1dba459c8a1833f0aa200ac05340e3856a00cc00e826101c63b744ec8f1681c7214c2648c0f085e00740f783e5100e038c07680f305e642d4053916685e74c2c37785b70f7e206427290e6856b00cc15a82b9057e459c019801d0c72450a15ac03308fe17d415a830105e6476c8ec8cd921de466466d844308b50c0685a8d7d0b2a459a179c01d13b10ad676e8f131a02125475d42618bea00ca10dc10704c2086a0e8c5c504ce074214cc3c50786137c21d42859032104c487809d103d09361a3914283af4e640b8849d097a013a0b8d399028f0b6c27540fb8a86245418987bb240220ec33640f1853605c2070c4f1078a4a641e4842f01c102962178914806700cc0789263008211fc0a380fb2162075c73f8d211f8e029427e41d7828e03ec8589263050a0d1c85440fb828e03ec126804103ae3fa2126c0411fe103ee931824d01f5075e015830d24c6010406140fb828e44fc0a38ed9028e498c1f28041002e1ba457c871b081e03ec0288d79042213240eb8f7081f74e642b080ed26fe12742748d791c6601547b881d30276062c07d4147a4c601040a382991cfe34847e78fc7001e0d1a14cc14724c6010414c816714d60bcc3754299a4c634bc74681552045051e93183e5028e0a14374920105320144187846712410a669318147050a03b40258299061a02448614299a6fe1324025814724c6355c87382bd26263d3a0a3d26307ca09340a38051061e0a649318cfd00221d2c01b4299802e09ee3a78036849b059c53586eb2412005c67a41478096498c27281471e1e36b40aa91d4828f0af4417930b2412005c67e40f1806601040788fd7006603c410884ef0532024487c40f1806601040a38fd91fc2103401580f101223f920a3c14707ca0ad413d836704990ad6019847f02b6012c33f82b5225e44cc6238c4908b6442a15ac2bd012229a4453912c828f428484c81471d550a66885912f028e3b32126c005049a442c89783071d99093615e824d052f201c2648210849b3b2c7648ec100722b841238db88493003c18141dd88b210ca0edc5ad0ab5075e00781dc839b122c124407383b601ca0d0c1d70e1d023626f808c82fb004445341478fee15a208bc23b009d00ce168803281cb13c40be403380660f940a3805103420734157811701ca3f5473f85870602003c1118d2081cb039475e8587060200441118cee81cb0c3c00b87f7055606b449087bf24c64b4c54180e510f202748748a1d2189045e0e68117049a3a4c288829b1cc50936126900502ce409a126c587067a0c0411182f302ce34ba08bc2af022e093477681671e21045e18780170dd606b437189210f0a1454936825504b6095c41081d90412083415988072586045c264850d052e0f1414c860d1375093619f85c30602088c288829b19d1068601983e5028e014418781a11d56429c1558fc283430c3c0d0812d10a6303c277842f049a3f9c7408fe50a86225c1ec809f0caa0dca126c0171d9e3b341f0891483430c3c372873503423f9c7408543006205aa0d0c6eb0ee628bc898833f1d91051e0198147049a0682142c0172509093612682851cfe003c9318d20850b005c008926319dd093612685871fa9093607688710b0e43bc15e85e5261506861d48eab214e3f0c6008bfd0622005c91686eb13b2096c12b87730f0a0ad415e822f05220ccc2fc8a96828f00cc0a3824d0342498c142896d1d250a16505828485e74d4469341a181da21c400b801124c61bb468082db057a0682142c4031e550936375875d0f0a161c0cfc62302b30a6c2624147806603b431484e909be2a0c0a382db09de05640cf8ecf1ece3f9c714801708f5067e188819f049a005c7f18de50476117a126ce691d961be46dc419f833e379423d8f1c833f2be44ec840f057a389a0acd10b1fb2442470e82bd107d00ce01983e5033e014433583c9049a04c62788853069203ac9568267026207440ac424da1fe150c87888c321f1067e01984f1068205f642984f112164a6446682c309e20d2407592d30876099c2a78285020e123415682f3033e16441a5800d049a00240be834c869701543a6818686834a64217866b079243c4997840d21f100ce0198ead1f8a42dc19f902d1d5a3f1400b90a90dda0b6c70490b3081e268c7a2403387ca00cc02883410696498c061434b86820d2c76f86ef0a860c5437287bf0c1e0fd476c434b86960cfc8a2816722d1) (ReplayFast.packedGroup 6 0x440a03ec025004e454c931911b21a6009401d91bf0bea46f42f684bf202501ce84f9127224a388c14e824701922062013c4ff004a009c03981af24c6278401290f701523b5a039c0ad004e498c4f0815b004a02cc397909f1d6a438c03980191f9a027c03e90e0816704c40a985430626057c50082b109ee10bc1e4818f07e202cc3da87bb23de1cdc900883b074a05a40e4920301ee1a220afc313004a057c76383dd1d15057e2a1802505563f7c054c0190151054e0128f0b0bc644aa098c0250262054c1b78ec682a70c4c2a18025181e10bc1f887cd0f760064900883b17ca44a2098c025225617d48e940ad804a009c41b926313c200948c68ee5227a441400c85f5231601cc7fe807d81062802039c2b90159009e4f08131004a214c60784c909ee10bc931807300fa42bc75a90dd1f9a427c20681ad002e0ae401383ec80fb0094039815b00fa44947ef92bd125904c64f080250262498c1934131804a01f4931912901224492039d105007642f2012c2d1004a1a4403940fb84c24272046c6a1016d01ce039808d02be45647fa813121fa00741269166811b01cc098893f0bea04c4039815f004a43d460b84ff079243c46af8011131643e2039c15f004a11fc1d48c1709fe0f24039808d01f611148018d330026262c81240fb811a01cc0af801d01f6054c56591ca82a700940af8c1707920234039801d057203ec4ec86ef233247643d392ec81f72a0c01d800521ce069c86c90c3093a4d4a046c5f500e7009460b83c909fe057c09880731fca44848858d6d00221bbc3d392ed225d01ce0af813100e63f747ec808d1fce0c447f0840d26ae08bc11e8fc2811b057c7ee80911fc101ce0128a81011a13fc5418c1708a20d2409882d501260af403982bd004a13fc07d815313b200446a587ad1ad1054e6b7817d214d04de2a183f50c1d01ce0c180050c02054c4f780e3055a291c03988e1147e291451e86d30a32077207dd135080235aa071c0e3053603ea09ac0ed26fe15849cc81870b2613aa098c1cf0049040e16981c3031103c611e8d7881cb088c6ae40b3881e47dc36d409f8626077a025c3431f3100ce3f0868e804b00cc06080250096027c07680b310e24562059c02500660304025852c813f030401990ad21ea00ec8ad8ed50032014412c82ba8097012c07280330182009476a804b215a3fb400b86ed05b60b74717404b806603040128ed5026203047f690ad008b005c020c6eb14d64552012c0250082011406080331d8a03b42fa88711e01011602080e50066030401283671e023b8c74482bd018200cc75980391dfe20fc6e04041806603040128051008205847628f0306260114075929910e217d43704045806603041ee8e88808303040288033004a3acc0229299008207447818eff026e0c4c14e82b308ae083c55c40458066030401283671e023acc74480c100660af43e18efc804b0304019804b004a3f2c075887121b201140728102808b00cc06080eb10e2436408180c10066010486d8051062613c486b83c507924a6485d81d1026e0acc14987850f4a2a6c7a54025808a03b443880330096009409a809f018202cc4c89120816702cc27883c50792011407680330096009409a809f01820c440eb40b38066012c02280ed004a04d404f8033018226447ee409f818208448914025804a0114019804b01ca0c4407840258096011407280330182406c9bf8561273213a480b81711bda08ec4b4845f004a1092022c04b018200cc02880b30626011404f84f101d60f1443883c903ae44848e380190e95075e0eb81df223e480c3c287a515363d720efc0191286481a0ebd181220600640ef409f9fba0064375878505220a6c79240458182014405983130cfe012c01982af01e213c494c83c503a204dc159920d150e1e1412a86eb0412027c04b804510f103c606092631a564c3c10f8f248167012c01980f1018204d480d80b3224603ac14e801910e21e2c8e541358182010409a40f18182014401980f103ae498c6d041d7818201049318d2a81e30c3c0608155261e02cc25680410ce102ce06091c88097030401980b303ae012c43b80c1006603c414b829505e50a5e0198877002e03041888b9d0dd61e5425640f1806621dc060829701e200ec42c429790ee005c060803305320a5a078c877006603c48914299857a005c985829d053603040198f9683af02cc060803303ae012e02590db01da03044388b9d21b1012e01980c1217615849cc804b093a43643fb88e50f4e0bf41d286990792164414c41d78166075c14a803b006603b406082118bea21c48e541d7816603b40eb88710066030410882f3973a4482108c0c10e7e2e7415a8e5083af03b40198871002e030410891230e7e075a108c0170182084489082978dd629ac8e14211a732158447282fd0d32164437640b38066030414b805104220d9c26480b321b10a5e0608051052e17b401d8017018200cc37587850fce472214bc0c100a200140198871052e005c375875d01820acc15e91210416083c5468f98857f0a6c0e442bb862a48b215ac23b167e0acc9d0426185363d7210fc29b0959075e16e8e5281e300ec89090f501e23d720b0cec500763aca09acfcb00763f72081c5f5213903ee14f90a281c7236c7a140e194220142056c1ad014f0c4c2a183728067))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc3d388ba840b17cc75d41f9862a1bbc4b841f589e60d4c0ee85bb0b0907ce2f990c283bf005437185350e02132416684c113310776279849a839b073428085c10301075e16684f30899074600d801f1cfd072e00d801519dd071615988808387489c3ef41af8be643ba0d3c015003e34820c7cf5321de40ec70b818f0a8211920c7d0ef062a40ea0c5cce9002e34120b8c38d0521054e1b0831e817b101405e4131801e4c3c9859337103621b2086c4ab111e4d1a022c10d016617d4098837f008a004c4f585f5002600ec57c840d23b101161f280451a3504c608685f5007602cc1f280451b16466400989ea821b054c09881710166043489b83110a7a1f647b2410d87ca01140c5841d021a3d9a0c5cd6d083a35ba0c1c4a7140905c6098815302e202cc0c1810d1ec9060e01283e5008a02cc261882701c60ab4357875d0f0a07ac147864f0cb229b45c7852b006a23aa0b8c3e5008a35b40488d6882a704c488580b3083a44340489106826304c405987532562059c7d2413182620f9402280b302a6073c0b88eeb083a3bb20bec53d095d05c619e815f81de3e120a9cd8b083a3632098c153026101ce11d807282a702cc1f28045004a057c14e89530faa20744b0805109860ab40a984ab268e190c264864d078a0f6c0e581552006032c775415f82a6327411e803682a73dfc0488f8282630f9402284548207016453a8102821b0a6c25483e707561c7c4e986ee81ef15942c6817e815b02b415840b3804a02cc85e8025016603dc84f90dd004a02cc1f280450c7a355207bc025016642f41f280451aaa43742068af9001e073c75a40b3816603dc012810d0536081488288df224904362058f5e81ef0f9402280250516359a059c0250166059c11e8c9d1ef902ce07b80251f3a03bc05940f787ca011401280f71b0903ee11d8c9c81ef0f94022802502ce368a059c1cf1e09009e00280b3010602a4856802701ce03cc7178083015208ec27f82ed1da902ce04180a924c643d2056d331140102a600280270106014405480f3015a214c60784c9085e03ec08680b310a6132407b40b3981e10bc42984c901650436704803b156638e207dcc0f085e07bc8548e2b007608ec8a2853d186e13fc24840f7a7623d12059c03b27622acc7bb40ad81e6009489e90af1c62103c11d92f10ee64c8c27f8ed68153020c054802b24c643c2054c02700a2020c07980a9141243c484b8e1b1eae08ec2078bc921f502a6013805101e6020c011926321e230ac6138ebf212e386c11d83d3081e4bc43ae877303da144c11782e504ae096c19587928107009c02280e7010602a485d802b01e6383c0568259116a1dcc48790d48153011401380e7010602a4059802b01e603dc2fa80fb10a613dc086831102620a6c4e341319bb207d4792410d80763e6c560901a81f713fc78040f780760f044c88e528167011404180a90166460c7bd8853099213dc7fd82b9178e4602059c5f5010502a601290d31f2617d48de885309ee3284809409f86221f7a041c083004e011407392632206427401580f31c4208ec7ae80fb09521ac2041c045004a498c88d4073974620fa022c0f700e60114041809f081e0df442984c9274e02ca04fc083004e011403980f7021a02a41bf809e8107009c022807301ee0434098840f10a6303c264842f07da4c243dd87bf24261bc4242803b03fe243c0414131807604c427f8db6826300ec6e784930755046627a8a86821b00ac05a40f7804a01cc015804501ee0464098840f02a6438c1888c0f085e488c12c810c82a7103c9ab851303e60f4a098c0251cb60c441ee8def10a613dc1c54119804a00ec7088c0f081e10bc1f687bf0926043627f8eb481ef009c05ac0f300a102ce7aa84a910a6303c264842f2651027e70c809f07be14f491c40a987f2378204fcdcf18523862041c4a91e9d01ce03980450106027c0548853181e132427b842f15663e146509004813f009485e8f7d10a60a6c27b810d1ff9020e0398045013e020c054c3f92189020e04f85f523323e0c607853d082e020a04fc025038901ce022803b00e600140798427217e001407980251c16104c8608f470ba20ab4261829f14bd025e11d822e808b009c00280450166498c04b887b013e4d6c05a935b000a410470e909900b2091c7ac829b03da1d743ad870723e6480403883ef0522062c2978436813f001404b887b013d025e00280a900a203cc9ad80b5012d03262a981b2812f0014760909901e638749ad80c91fb22804217863b10324c2404b88fe815302a402840c9802e1fdc92e80010f7e1dcc381828481670114013926300a202a400280b301e64d6c05ac025104e28b2059d10b0122107488640a9800a03cc04fc04f220e103c56a8a2c80fb1d741c2404587be00141e1842f00e603cc0224073804e0142022c02524c601ca013c07d004e011487a8023227600ac04f8ed5023242b401d915b062a09b40fc810e813f01f4013804521ea42b400c825900761bac8ad87730729011603e8027215a01f4013809f02b602d47f6804514f1027e013807d22b2498c296407d804e01f404f80a90bea4364013815b004a12fc1f540ad89fe3aca054c07d004e42ea04fc07d004e498c84e407d80fa0c3c13c8085840207fc543407d80fa027c042802724c6447a04fc02724c6) (q (ReplayFast.packedGroup 6 0x4aa426a831c812b2c241598095002206ac0a087cc834347cc53591668227044c28381a082f701ec00541758de228ba03dc269161202c4225817502f62abc03d41a3a37e02cc8b1419991da1bca0cbc311012d063e18a8541012607bc3798373154a0eec39c921506b608e411a8169178609742bf8198830306bc868416f851642ba0a8c311141904ee2f99160823b46ac1109020822343147e385c31a9d042e18881c281cb09a406ec0dd038202da06ec20d12fe0da405b40dba2f63fe42e18d80816f016417c80b70d420822005c1cf00150256008813b1165012e3a98d188017012c00580e4811b0a6c649400b807a012c04a808d0c8e002c02883590fca0abc17d80db01ba3e447b58b9517221bcc5bd873923e648540b4816b122a183c94885830b5e116428384dd022a3de206ec10b031a028c1159139095203744d982cd00223faa085d1510536249c254917a81b7468c7c380a3228d002e01e804b012a0234308815b00b224d41348b0914060acc088810b1f223dac79183110b860eec5528d111bae08cc10d800b01b64c0a085cc6b041e2c241598647012607bc085853d059e05448a6853d05360c4408e85f125524d8c3c084d1046a20e42ad868a82a30d0c7f5411182223e1a08ec29b02dd042e8a89011053617c498587850e3a45ec254810b073d04466459147200e0a6c2f887850efa1c743d292150eaa45c4254839f03da0e9c1d280ff099a11842bb859f11590256025809501cb43248d58f8922920a6c18882910efa1d544cb81ea812b012c01e809500a22c24159808d05f603947b58f87042a2a94029823b1bad0396025809505f60abc01e80510fca0d64134808d01ca06340518e2d228e014c89c827f095210bc544926881cb31ac1078b09056600f4025808d0686454204aca9f0129037618a88ad0f9e47845bb40a381260a6c4a486f30d7a0afc5288739242a1bac3c082ef054e0d140b4816b091220e4551825302221a2c42092d1037d023686890c70a7a2c24159805b80b642aa036cab71aa1016e188920d0f0a1e048f983ef07ea432a025c03d00b6023402580510c8e0d640728b0918d624d4159820f01460c5406e806d1ede3c9c2e18aa51a2a08ec0cb406d8a860c54157806d031a38c47f7887b02a20e3c6bb40a39f46458c810829b04421e14961406d8a860c542c382bf0de6007c3c0873923e6478441c816b122a0e54051868a80b7012c046803d00a201b458489350566047402d81250302272c78f41818a8206344e58de710f606a202dc54114b6016a08ec11d024a272c7fb411da2b63e6c80d80c7818e17c2036c0510c221cbc1348b09126a0acc08e806d13960ca47e2411da16e436c7ea84d516f5012e01e808d0096014407280f70302054c2a1887b0be604720c0c1530be6369c00a858722c104767d0818d1cb1039601e808d0e5e3d348718b0905660b4c81a90e3062a42bc906887b0f0a203c708404b807a02340728b0918d60144159820f023a012c29f81250be60602025c1fb061e0a4c3c292150096134c60d83431f35047658482b3023a04942f98f751afa00544d984a92285047608e830f05261e143758015059106068b78f75031a21ec71b4125876a1bca08fc30f09ad04760d19159023e35d2072c08d007a2c2415980e480db436c7a58fcb062a01b400f8d5308ca1dec70740e580a20394664821500a6205c5bd83b709a6063a072d0ad21b643642698124811b09a455b8c6b041e2c2415980e5007a025449a808d133a0474110875d0dc61c040c089d91ede35dc170913c83033e8c546916281bb3e4c1a19152811b31ac1078b09056609a44058059011a06040d4801f09aa1db40d582f9016e10bc06e83270f9906a60d48329067d06060f0831e811b2c241598c6b04d20164046818103520ca44958de7129e3fc20d4c3011e5e27c47fb41819fda0c1c18140f78be646f2046c01f09aa1db40d5808d05f10256134880b1612016401e809501ed047608e902082a717cc8e9411d8b0e3fba02dc05b1fd9032e18882b324224834297877f24da04740d5821f0702062204ac1c100b200f404a80cb14ea06a40c0819b02a50cfe7f48b7f1e3d0cce1888172865314f4906858725521e141db87fa83c30acc1948fed1eda35d489d84d5079e0782194c2b3060d0c9e297821e80b73fec02d8f24863f368480d918513923e6a183d20d0f0a1bac11080151a550c0e1808da120363e6c09d84d526210c0600a801f1a69039613480e521c62adc169cd55002a0b462c390ae80db135403640f785a20b4c2e3845306d203da072cb09056631ac1348ab7060624d40d386e901ca1c947a28d4d06023f12072c6eb0f0a48347aa80e51faa1354989430396120acc66481af241a17cc3c38f530362430a01ec03d25bd0c0626a8ae6831b08ec0c642f3a41229aa019c0332525016e14d8953036100f602d844b04d200f411f42dba2f61f248ba42d5a29246ac7c4894923490b4698382f8807b02ec01e8208843f06241ce81808197087c2b285d7019506a60e0805914ea06a40c040958baa177c27c8094852f0a5c2cd42c7a19e024486542ab81d607720ebc0eb03ad0a6602e8420852f003c0098eaa851702cc86941039e8612a484c40f781ee040a13cc0ed0abe093a126c2c7020d087e2da85650bbe13e2108c6ef0f56) (ReplayFast.packedGroup 6 0x3dc46bc83cf253d03d67f4836b1fe102960528e2b06d638ca052c0e5228a029489f40e58282110424e87bf083102fe04a800b000e03e400690a91f8a007c05bc30d216102965358281082647cc1f4868507dd02560058007001a292c8568a4b01f23fb400f8040801b001c006807b84d21474635400d84d22adc03d8007001a31ac1078b0905660c442f5920d0efa1d5400580f913b200545468d0480f709a455b800b000e003407c830118d6083c0ac91ea801b00141348ab7000e24d40d3811100ee24d40d3800d061a002a03bc58721d1003658482b31496436c18882930f0a292c49a82211f95001e002800b18d6083c1348025000e0034855816d227205ec8a5400d82da001c664826918d6083c2f9914302f6459a003c00b000e31ac1078b09056600340b68025058e0d0c22b829d004a3e32006c269156e003202dc30f0f86045c552400d98d6083c58482b302da0f94006805100b6115c14e87c3006d016e37985f30dd600546ad400d800e002c012937f27324a5c006851b00b214040e685c10b7a02e403b80f4800f05b41f2800b00f603b402880eb000e016c012847f014a42ac8a881011ed6150c0c68e2d04d22c2404a897f1ae60da453040a5953e05b41f2800b00f603b402880eb00b624ac37787bf04d22c244bf836912b2029464a407b80b6002c01280b7215609a46358ab7041e452c11e86e705fa0bec94b807b0cc6039205bc16d07ca016c1348c6b041e02dc0bc8051192a150c0bf8053026e10bc05f83710c5905fe18a84710dcd05e65848269016e202c12f816d00b6016403d821f05f214bc217813787e217cc0d040b79992016e09b8c6b041e2c24159805b0686016c00580251f1a02dc3d68f8a826f05b4635820f16120acc02d83e502f201443e18343026d05e61348ab7161231ac10782b300b6002c94b807b01ca198c17e8343050204de2f98fa6816f00947c8405b82da0f94005802500b603b4075805104d22c244bf82b306d22564217830f05261e148f989150301016e0b683e50016009458482b300b6002c0b68b09056609a44058ab704be016494b807b017e02dc10f8663085e14bc17e881080b7014418782930f0a1e048f981370be6016a09bd0ef026e439a02dd0d10a86016a0b6c00b004a292c0bc816d149631ac1078b090566002c012834308f105e60fd914682db292c00580250486431a005c1cf001505a68be80b32279031e11e861c80170014005403d847a2e02005c03d018e09a4635820f001642bc8a9913d02f64572005c00b04d2031c01e816902da466c0bc86c30c5a45cc8d2842f159d05e601e80c702da466c00591a9012246920b6c16916120acc134800b18d6031c01e8179126a1524361862d085e05b455b8609144213240bf8acf203a368c9898f9c82ff3ff409d918682db2c2415991b902da46ea0bcc169018e05e20bdc23d159e10343c7839082f331ac1078b0905660d0c2f98fa082d309a4063803d2192434c85e8ab721ba034c6aa4153949e116a0a0c44104ed04ee1108a6a824b08f45358b3f04420b3480940c7818e00f4005826918d6083c092813b2156452c048823d229e152489c862f081a0e4209dc12504d204ec0a0916516da44fa0a0cc6b041e050449a8223125632ca09dd0b1027642cc361862d085e42a425382a08283024411e914303d21d7c043413ba162024485a4125a28e4554856823d18d6083c13481e90eba23b455b8d74823b17cc8b340c7818e00f4005826918d61474635820f16120acc09282c706860472092d0c706863e1a08ecf8b01223e3a089c091219d037618c8179058a258a006c25f00b20704161826502f2041c0bf819b0019031e063803d001609a4635851d01ba014409280dd00a22c2415987c30be6470a06ec26900f62adc635820f16120acc1a18269016e03742f98fa714d633343758221002a3412069c40d133501ee134807a818f002c01e80c701a50376134880b04ce21f2069c269156e2c241598c6b0a3a00240698059002a1ba43db8050818f09a455b825f16120acc635851d01ba031c134880b02f201ec33140dd81ba031e063805081a7354c4a28d5a818f0c3c149878500061bac10a80151aa5029e2e6898f12a60ada051c29d12a6334203dc1c1260d002e0e78c6b041e002c05180a700f646ac8a4831101a501ee635820f16120acc03d80c7022624d408e8fef003e1bac535915c823b48343c2834323e61bac11083b911fa31d448a8fb8822731ac1078b09056604ec9068785068617cc1108898818f054c49a811d14d6473a053c00b00f6031c053805081b7007c15d40d382e63e22053c0a30016438c85790d316120acc90680a70f0a06ac8f980a512b1031e005815b0146432487182d7003e0b42051c1cf02f6002c015800701260504051917b18de44e43ba91710a7a031c02886f3042a2dcc39c91f3242a05ac0b483ef07e21ff42d583570afe116408940c7805645c48bd853d0eea03a47bc829b26c60a4453e82330f0a38ec8f980db116e0fba051c00b0056031c0ad883706b20abc16f8269161228cc15980a302b600ac48384fa814704948c280a3031d031e005802b161231ac028820f01d2031c89d914501a60c22063c2b303520ca47c280c7200906a68c283331ef505060bd800b0056001c85d90a92172431458482b3042a))) (q (ReplayFast.packedGroup 6 0x544025406b8622047c379873923e601aa011c04b007a010401a8f910536468c8d58ca7194a008c8bd84a912a602343ea87a70a6214dc24283a7074a101c28492fe8097012c02080be809700f40208f911416012a041c31114f9012e0778d98809346c46cc8f91047a2ab201ac03d0082012404180c3009600d41cc80b4806b029414e82db0622480c01a8781096a478449c8f8a816b02d483a40c38092030c068c00506c9030e01e80410092012c05fc0a5008200f414e82db05aa129c1888035853a480c240878506421a7c38e87a502e62a6c07e80351b2502966ca800f014902d63d69072814b46b4188823d2705020e01e80410092012c187819103921df43aa8396809746d48bd802b06ca05546cc4049809205440248041056a0cf46724049808200f4726804912360acc11d8bf71f210126020803d1c9a3664007847b1f21010602080490182012c76a4049808200f406080a5004a020c0249152814b00f402080c10106029405a800f13d61bbc8fa84a91ed902d601e80410182020c052800f0dde47d42548f76814b00f402080c10106009c06f8d74810700940b49145014a003c04140a5804e35c2041c9eb227501060128041010602cc0608efa8107010405280c1010602d49588ce90b8602fc48e8e62817f011473840b59dc633d402285c3123a3a12052c041004a00f478580a51dd90106012803d0182020c02080b501660cf46cd40b5807a0304020833d007a03040208083016a4ac405f80450b0e24740c540bf8106344a05ac2891b0501060418025034602d4020930f0eba1e140cf40b582be020c6c640a5a56239ea01fc3130a82306c01f829280834ac468e403f838a05aa01ec03d007e42ac75690a90182009c6a6800f216242b42068af9215900fe01e803f1da644e40529147016a4524020914a816b00fc01e8ed3227202948a3914b189e314c33f840d229a129c4dc85bf074d029605a9149229600141788869093a029471640b5a29a00ac05a8e2d00ae0d946b9800f018902d68a684a72296029620d83e3074d0106002828c807f00f401f804100973b440b38ed8808300fc1f28025007a01040b4804982ce4572020c03f07ca009c01e8041123a030c37586ef14d61f543d391650d4644fa020c03f007a0f94013804122d6450c0888d7c808300940488041001e4c3c377881b0faa1e9c024809b266e1a341d24049a2823da4152810c80830f940138d78807f00f406080271daa35d40078040807b001401f804b00924324758803d218e432c16389011f92005c051c30d2171012601f804b007a433486390cb058e42e4253840d020a14bc4b381b30d3a0bf40c88480807f012c01f8ef5053a2e0411e8ef2807f0014024803d009602d40288055113a012401e804b007e02940518d9302aa46b205ac30f141a0342052d19b233e4674527805107320292051c091014500fe024803d007e246c55b82b304aa0f4405a403f809600fc0f79175235a364c64d8c97094e0a74007874b02622e048f5830505fe1fbc11a821725190296052919e817b0d1c01b40a782ea0482051c23d14d62cfc987925d1b2e0b34694403f847a00fa035c16b01420fc2024c04b0092392c14e87331701012611d803f83222e0201ec04b007a3ac40028ef5007e36fc43480571de2028c770403f853a08ec0f6875d0e0e117c17e830f1d3a158c30f805d080a058a01ec005009600f4866803f10d2015c1b290c91aa2003c06290b8807f42e4706803f21920de4818830f21961ccc20d8a0d161a354201fce0d2172433401f8d5112360acc508903105321e1c0c8828e807f129c0078b85219500f601f804b007a0d94111891b156e0acc03581e3157e049c024406b86ca469c41f8e46807b01ac43487c5007a4692035c731022e01ac05e800f00c501ae6c883791a7d00fe025867f01ea00fc48d82b306ca04dc3e1883f009d00fe0a0829d06ca254c01f8e3b017e37fa01fc141053a0f9411d883f188607b415980170eba1c1c035803f00ba41845ef84a7040500fe105820f0012029c01f8f791ff204cc2648218828345dc83a805d014d04de18783651c9608ec0c8832281eb012c06880f5001e1bbc09b805702820a7466891e7047a45d20a0c05722ee263c15b413781ea055405e40f59a7e017407a40bd9b2a41d472580bd0c3d03460688d93001e09ea08bc30f01a2117c8d640f59b2a028c6c040d1949e28bc6ca930f0ee502fe02e8cd080970014012804b018202fc0598efa817f03447598eaf017e00e46db40d18ece2e0411e8f0d0ea63b9a025c0c10096009405980831b3603d40b7404b809603040128117001e050409b846300a201542e889e90dd61bbc2978a710faa0bf42428189030e13240ce83c70b8a034209bc6ef026d050600786eb0dde04dc00087bf0e061dcc0a08e0b050a42fa0a0c6ef15f247d420783a0826f42ec50d90d6822f020c33f8d4f1aa63564253891708c6493c50291f510361c7c684839301fe0cec9b7404b8182020c0258155261e04da025c04b0ea6045a09bca6b006d045e6c38ccd1a1d012e02592b11b1104462538b0281eb05548dd40bf9d5e009475a81831d71012e0128d0f00963452052c1551b1d0256060802680f7312c028400d800e01ec002800b000e03e40068095017e31ac10780a510f624ac07a813b227e) (q (ReplayFast.packedGroup 6 0x455c62a8c5922aa16fc06f40d58cfe008c00d815b0b16187c217840501aa0f3c1d1879f0f4a1ea41de85f301ea135462e8c6122be0c5c8ae40f581ea459c4808ff081eb24241d140d58b16111c2b1805d227e17cc11e9143157a259c00280d503a503be6ba805d04f235c46bb8b7f1a19033e00d916d047a01dc9c1868514b502f61628207020d01de3fb8a5b100a14bc0a280c6809f13543908b5b0af60fea01ec6d50da2186463d4035809e00f4018802300ee0a7405e85f3170208f406781d71e220c449018785006a1baa067cf17066a340205ec29d26fe4e642f98b81047a24a478781d7028d029636180a192ce16444be407799fe00540528f0c809f008c5988023007a013c00d84310dd617cc05e80a0809f008c00d86ef14ce1e9c3c2875d127a00f40278031004636748c0886b093a4e648e483110aae0a42035c50513a100f6011804f00ee01ac06780ef007a33ea077c06b019e2db401e8cf4819f33fc00a86ef1dd2021c786406b83de33e477f8efb00d63b8a03bc02300ee006c218853b0dde1efc1f68a670be60284206822681431f342979195019e06cc17e9383047a463a03bc023009e299c3c2875d127a006c37787a7230246ec6ce890510d5013e01885230062008c027807703de028407780f51e161eb478240f5894e01ac681831124061e1c45540ef9dda1eb477340a18ece028203bc61f080a017403b829d01de03d44cd8cfa81eb129c5b08cd081df158c67a8015188636f446289de80ef187c2028cff13363ba2027c023009e01dc14e801b23ce299c11e878524060c448c98b6d239d01ae1e7829d00d6129c2ce81490dae1e9c3d184cb0f0e1fe490182e3144501de0278023003600c43778a670f4e1e1406780ef10d601dc8e883110522064c4674077933610141e7805d005617cc25483ff00ee10bc79581df1f5103be53387851b5e0c440b840cf8f0a465c18881931f01013e01880230ac6187c20280cf009e231414e801b23ce08f42f9852715b64642027c29d0036310c8f3823d009d033e01b80230062187c202823d00361bbc8f387a705363e0456e838c81433c343e48f1480970c541ae4041908619e442d4031808200c469d8e990046006c37787a720b641444e88f3480630104011804b00623b5467980150dde1e9c9a78ed125da3b62018c04b0082008c01880a0818710c41e789f4806302ac53387bf0f4e03bc0618031019e45148b689d11eed033e21887a70f7e1eac067807f117644fa067c4310ee61efc11e808b045e287412a82fd019e13ea061c0ef14ce1dcc3ae80ab100a1e9c00d8c5522ae44ec4cd886b01864552077c0ab0f7e35d46b88431143a35e2050c0410096008c05a80a081bf455c8a9806b227502868aa81b722b9012e020802303de012c6798edb002a2d2c5a780010dca1d548f080a11db102963b385b88097012c020802301be029405587a7227e45944e88f7081bf02d401140a59af208f400d93830be60bf418a8d7d1afe15740d9404b8082008c0258cf31db63b5c9a78ed1002a0252025c0410046029489e804b1aed030e11e85b9011610540f482e5054618fc12b825b2481029605587a7014a02d489f806b22c902fe1e78094816b006c65940a59af62db46b840a1847a16e4117822d03d20b94151830b04de262204dc4311121025644984d88097012c05587a68097026c43540418046012c020805119da3a9404a8ea90f5a3a8a04ac015053a310c6da930b0be60acc0da8ea6811b076c0fc407b8be63c22020c04b004601ec537801f002a33ac07581f5008101ee03d801519fe293c67e407b80f61d3c3778cff0f4e0d8c435407b833233d2025c0230096006c00087550dd24804143862280ef266c3248a5a80d7129c435404b8046012653386f2806b088401a40418be6340201ec8ed0f3100d600a8cea806310c448a4023804600f40188035215605448684035804600c4855803d21a2354420885868063008c01e8025006242dc75690af0182009c856817d1a9900c604a8025004600c40128023007a3af48718d5d001e030486d8f55218a47e403b4031818205bc018833d05123aca018c2891aa5008e0258041004601247698035007a3dac01883991ae6003c98786ef0dd21d743d3871b227245342e68a9b096a222c6464031a28e454482982fb0a8600c40078d73156e095444b839501421f1a025c023008238b402491471ed608ec89c840f17924532024c04100463b4c01a847f1ed6012402586eb0eba01ac949914c80d708f48a5404b802e003c08083651ae5012602080231ed600f401a8e2d047601241cd8405229a2f2489c40499c5a3dac17d86f9229900c682982fb006100d601e8041004645248a88f6b006a01248a3913909521d1c8a54049a29201246b9805d227200ac25483651c5a110415b404980ba3b4c8a4800f0dde10d489c40358082008c7b5803d22923b4c8a890530a820bec01a9147006244e4254827f014249a2018c6e90062483a01ac541031a38b476980351ae60d940159138806b003c33084a92271008e020803d00463be45058e6e8047010401a803d00460124025807b00d60e6450582b51bad01ae028854300d501ee01e80411f2200f40208023009201ec1cc80fb1c9901ee01a807a809705448d14049808200f40248a0b1a2209247c640238046) (ReplayFast.packedGroup 6 0x22c028856100d601ea045c07f00361bbc37487bf0e6e01ec07c806b0a5e0ec41418fca80f7006c121830d0be6439a03bc055004600bc01c807f217610c42f990c301f23f1c035852f0ac20fc402887bb0e6e0a0a035c6c30142126202ac023005e00e403f801b06f221a402a807f157e0bc428d849d0aba0de400d8a6715b6101409f859112ce17cc379903a80ab42fc8178483197500e601c8023005e015486990bd0036017e37787bf0a9a437201cc05f004600bc02a807b00a201dc48d92d300d6284c16280390a5e2db452d8fd080f7017c011802f00aa04540358077142600d47e54077803600d46a980bf21ad01ae01a824280bf008c0178055217610c400d86eb0dde1dcc3c287bf0be6430c04d80510f9a14bc01c81b305fa0c6c118829304aa0acc1aa80bc80ab015402f90df003601ac81a861f080a268c7a6406b8036299c37787850f4e0c3c14982b31236355486e88430be60aa4708405f80d6017402f801b0be60314875406b80d62db481c406b80360454533878500ee01ac48d82b30d8d01ae2f9806a80ef24045b68fd080d7356c05f90ea80ab015481781f300bf158c02e88c505d2259a02ac01b14ce1e141878293056642fc65d85f3090606d4861404f8b0e436a01ec58721c500c62c3903c805f00c4011802f009e00f402f8ed100d63b5402a807701da0e640728dba80ef191c76a8edf03de3a6407c8543062a3a0c00f938305761f3411a808c80ab00bc02f805480d73b7c0f784cf00d6088c55b8a131946095406d406b8a463a6202fc03d009e00bc018806b00be0384076839900ee0a340728dc480ef3c0c15a8dc080bf3bb4188805f073236f40cb87712402064c736406b804600c4017803d00fe0d944948b81053a01da02dc23b179100f6027802f0062008c01e8ed100b601ac76a8005051a3b62035c3790aba01fc55f836508fa2fb46dd405b805e00f402ac4cf004500f6027803100b600f42b0806a807b00c4027805b00e603e401e802f004601440028055014e2d447464073800a0de42ae8abf08fa246a02dc031005e013c02d839912522cfc1598ae1193a39da02dc02f004600c402780e1000a0d941bc8929167e0acc2f9805b1d4d015677e8ccf1d11013e0178031004600f40278ed703ce01ec76f80551daa14f42f98a5b00e63b7202ac3651cd636ec22081b0809f013c01e802f0062008c03d805502a23c2a02ac02b0116246c96982b3011e284c02a832916da3c5202acf031d120ad400f84d51b820154065408f8116246c1598581065217cc78b407b809e00c401e802f0046023c03d8a131d1604ec782408fa5a6023c3618a1301ba1a6c2978b6d14b63a3a047c5f316da3c4a035c91b25a600e4162404f807a00bc011804f00d63b5a039ca131d05013e01e802f0062008c039808f1e16013c750408f81c2022e015836500ee0a742538953105e1f543d386eb25962aaa039c023006200bc01e80e100e62844750407380560d940458db500e63a92045c11516da17cc74789011e2501de78a82b51b8d00f6017803100463b4401e81511dd900f601e808b1dce01dc09d8e848117158c7368ee705361d1417e85f303663baa03bcee70372221a01ec03d1d35017e74d804f8626283201ec1851dcd00e618c81b2806b10c400d86ef011e302a017c039005e008c00d8031007a00d48aa843126121f3421e852f1c660e64028807f093613242f9805f22ce07d47f84039804602d4533875d0f0a24f401b402f805e00c4011803d007244f48ae9153047a10c45664039807a00e400d86ef0f7e32cc0279154807b00e40158365003602d416e8e32807344fc01ac23d14ce1dcc353822c805f008c0188035007200f400d8a670dde1d743c287bf127a00bc03b840d239901de5359186807b46e409280f68073006c37792c10f7e00e401e804f8862023c017403d99663e5201cc01b0be6299c3c2875d127a1bbc3df87d510061dcc9608039086200bc3e6853714d600f48c8804f044626647ff4039a2fe1a9c04540358062008c01a801b2582299c3ae87730f0a24f416e8f8100561b7c0798ddc806b008c0188a670ee6006c960803900560d9401a85dd158500e63798f36806b006c9608a670bba4eda018c031004600d403b803901864d3c76880a51dbe3b6420692ed0f4247843ce87f3047a0fbc35f80c6814b15849cc85f3014a3b72061c077006a008c76b8ed100d72dfc7354039806a01dc76a8031004633cc76880391dbe3b6476d806b1cd500e6768805d0ac617cc76e896700720ba203bc023003600d401880770862033c07680d50186084489f40c3806a008c03b80d50186006c66a914081ab006c6b88d79081a35ec4d18d0c819f10c400d80cf01aa44fc165915c81ab10c400d80c3227a17cc8a180d5228a14f41f891f314d5035611e8abd1fd2296c0e39382819f35c46bc8d77081a00bc3da91ef0812129c6bd4077806a00c401180ef00ee148c8ab913b22aa033c62c8c5502b619fc9cc849d0b7e21aa03bc023006200d407780d500ee455c89d9155019f456c0358f6c80ef01dc067915f22ba458c0358f6e819f033c5bf8f70819f01742f983cf019e037c07a890909b103d60dc916a81bf017400d80c51fe5033e2ce80ce80ef01748a2913f228244f434f823d00ee3fa455e84fa81ab056c011867f01aa)))) (q (q (ReplayFast.packedGroup 6 0x3f743c28291051e47d418782b30e3e1bbc07380fd001e04e406a80e081d7009488790f501d629744a481bd0eba448c07385f326fe448427980ee81e315144cd40ef84423f72075c26121e903a66199128802f005c00e80e19d8203bc76280e11d8e03a40758b6d1d8503be0708ec71d8203047618b7f1cd103ae07480e11d8e129c9278ec881d3000476580dd1e2a0216042806881c300c4764823d1d82037c7678e6900663b2a06fc02501ba03840008ec3027a000406e80e1004a3b0c00f8e8101be03a476240df8002037407080251d86007c74080df006a103476440df804a037400080de81d3023c42340e18002001406e80e11d8200f4762830d1d91038601280dd01bf211c76140dd807600c206dc4a90fb90356074812e819f079400040cb803e031c76140a18182004c05080271ab9028605080c1004e0232050c0130182009c6d080a11afe0cb402240679fb23f6c0128fdf1f863f840608fdd081a08f40338fe2818f006c00b8fda818b0e643bd4067853a019a05fc957220102f62f9913680f7260c7674069817e01ec05e80c1174208f48aa80bd017e01ec0348013007627a45d0853d047a45a2034c02500d101ee05e80c1004e02fc01d8d7f004a35dc03d853d0bea35f40628cf301e20bb2062c0250182009c6bb8a81065a13244f28d248187098c61740bf817a009401890af182e13fc1e48d4d21523d14254932d12bd02f62fb843900764544239914d229608f40198f6a809f013c6c94089941e13cc1558089066e07049cf40b7853e00ac25a83a7165a1e9c297871f0f0e1e3205ac00503c502a601080191de5029e2fa85f722f1029600c801319d1028e01093948143004c00e8d348137048438482d8812b1bf411484c6811f1574155408d8032004c681408b8a7a289a042c311010a0c444ec81fd2459021e48786f1024101fe29782aa80f7009c6ba4077818245f2039c365004d017e2fa80c123050156010801d19c1013e779887b1c9101262fa85f7235d010e2fb90ca805f07bc2fa802f219d000e0018134807f002c84f400d801a0002003c007000100e61f280a88017002c000403581d60592018c03100023aac01a8eb5004a010a01ac00100623aac021803500623abc0008eab00ca058475c84a7004e0a5c9a98eb6806b0ea401880011d563af47578e670b2e12a475992910faa4cb40138cee806300c401a8039219203040b74039806a000401c8f43007e040c84d80c12146425c013829f1a9604c408490a502363f0a01fc001007200d484d80c1213a429c29e8f43214612ac61c82510f9610bc8f783c30c2a426201cc035007e00e4866825900323d24249922d0bea1f5417e90cf034a30e201fc03900ca00fc86b90bb00324a9a01fc03900ca19fc00c8031000217444d988b50dde014440d87d5090e121429784c900920bdc01f86ef0f4e10243ea84870a6e121426c83a70a1217d460e814a8093046c122403f8bea43aa01cc035007200fc86690d10a7a42e40828041881a432a01fc039003200c42e885d921d2493c8624039806a00e485580c1215900e601a80391322436a01cc0c11322434201ac03100022a842fb800121322db48514031804a00d400090cb213600c403290c7000a006401c4031804a000401a90cb213600c423f90d121560c4414a922b00461dc407581dd107614bc23790cc807300940514035800200c400d803900fe00f42fb9099214200d484e403d8aba01aa01cc001006217dc85390a10072427403f8523214640ac34f8315212e00f47e18a0f093a038c240403d8a4640ac18a90a12132006c01e803f0a5e126424e8365170a381a01fc1ad249500f684c8d4b0c1601044cd852f0bfa381a01cc5f70036000484c90a1006b103485189a31e8500c6012802f083e426a017c5f705e9008e7e680251f910006011802f00623ab400090ad007200d400d807f016d0006018802f00463ab401a8001003600f485b8ab704aa148c15d902c8003008c01780311d5a00d401c8d4d007a42dc1e7801b0dca00044cd91ef080a0e941cd849d135a01fc24c90b10a5e0fd201ec55d00fe01ac6644039805e00c48544035805e00c485790a91d5a008c01a801b0dde1f542f990b514263f145da90b2806b42bc6a683cf00361bbc3d384d9216500c60178031007a0124011802f007e01fc01880391d6600d475b840d01220c3475d816503a101260a88ebc807f00bc0188eb5005e00c401a802316da3ae201ec02f006200e475980350046072c37780871d6d00e6017803100723af40a88031005e008c01c8ebd0396161a01cc031005e008c01c803d1d6a01cc102403d806a00c401780231cce12a43038e7f0062008c0178901040900e601a8031005e008c0e58cef079e00e475a855d00fe26fc24c4039806a008c018802f19de0f3c0e580951d7100d6018802f1d5d00c60178039006200d4011804900a200f400d90c521b610c401f839902ba386201fc0ed0422357201ec01b0b0d00c601a8523004600bc01c801b009200c201ac055005e00e4011803d003600d402f90d2806b006c01a804e807b008c01780550072006c01e801b00ee00fc02e80c50b0e43b201fc02b00361bbc53386e90faa1e1439b8b6d20723f4401f90ec80ef17443034055804600bc01c801b0b0e431201cc023005e00e402a807700fe) (q (ReplayFast.packedGroup 6 0x4284085807c8107007c073808300f60de42ae8b651bf211d417e81b301e5020e00f831108ea38944a48dd080d701ac068806680d701ac033824b00f6020c0708031049203b2041c06b00ce008c002801f016208fc076855f080a266c84c874f208101ae0118005003e019c125807b0622352c10e8d0a800b019c011802500d6015c0418011000a358a041c02500ce01ac125807b062211fc097805880d700940338e1f00d6009470f80252136009411d847519760c448218379223101ae012806707ca11fc00c807d0622016407b8a7c80cf0094033808321360094033808300d6387c11d802301da0a7441f845f1532226c15e82fd2086446408b911680d7020c0338023004a01ac6b18133011a1bac3c2810d223203b499c92030e9e445c17e9043022f15840d9410d81060094011808d0dd61e1408b406b8106019c011802524121e1408682bd222e01ac03d81178622480c076406b8046020c904877300ce00948898a2f00d6410a086d2090f0a288c07640838046007415c8067004a1bac3c2920d01064bf43f38f4881070094041803b2199020e01291b480cf17dc011802d003e019c85086ef0ad24262033c5f701da007c2f9829d0e96479c3a78311047a014401b806b225d008e03380230106054c08b408382a6020c0188083023e04320a9c00d0045020e52580230bee020c011823f080a3f642fb899b1a45047e2fb8023804a403401280670045020e0338083004a4034011d00708fe402c2918023149e3ed2041c00d00ce17dc7e1810d026601f46f2808305363c72086c067005a009400c85231f5e1d3c7f1407d805a079403d406780ce17dc03e8067001a3c7203ec02508fe054c08f829b00fa479c11e810c80fb11fc0a9811f00ce0034012807c82a717dc033c02508fe054c0338023007602148084153804a2ee45dd847f03de047c7fc8f230536403408687c902a5056e1888e60814717cc897407d8146007c010801902663f5c78e8fd91bca0a6c098807c82af29747ac415580d243c202ac069212d006600c805501c1054601280f4829b02148db414b804a3b4a0a4c7a10746051e1d986e4802f005c7b0402b895210340a6802b2085032e2f980cb22150016002889c809f0014027409b800a026a043c005010d00f6002803c81cb00140724145800a0fda09fc005049d04f60028afe827700141784075800a01d209bc005085504d600283748267001443d4121800a04ca004c005001103ce82685f30182410a065c99b1ad902f6002844880f7429c01bd10d00e6009488c80cb005a00dc7f3801f017a38a403d80e10dca1e742a69130817b00140398025223200dc7f3801f221a032c224802c806f001487f8135221a01cc0129119019600b405e8e29027603cc82786ef0e9e048401b40bda21a01cc0129119019600b42078035017904d603980252232032c0168d6f028e4432039d12b1ece44340398b7f223101ce886912b1ece12a4065802d00e604f2065c13f221a001485381351ade032c1b28e28826b429c0a28f668263103c3d291f30dd60eb458c40cb826e03b203dc00510f6051c6b74073800a01cc09a807b004a04c489540c7893e01a2046c055019501ee046807a80ef009403b405f80be029a026c04d00d1028e1d480a280330064063408d81ba02320a2c145028e00b20a2c14501c207c44cd4147879e00544c59130828b43fc987875d14ba44c20a0c005252904fe06091188277006c09d805301c104f65028e288277001400a889d1add04de898841b048e2f247b34135a21a3d9c012928f225504c69508f66825f08747ad4127a2a60a6c7c94125801a045208fcfc3001a008a08bc5f7005904560348fd68223019c7eb410d9fc2003480541059fde00947f54103a132441c0708431027a17cc885823d02521f349c181c722190406060802c81ff009405f40ad804a02cc87b4059807e009484d402b895203b41d387a70ebe00ac0708059016e43ca015c9a309b6031c4ed8e1f17c2426a00bc0ad1e3a009400b80ff1ba1005e206802b002e0efc685401790f6005c57c40ad9e8610347ab80ad008903fe7ac8f5f01da209c5b68a051eb503ee7b2802508ed028e05180fa81fb028c49590f281f7007c99340f79eb60a6c87940f580d243ca071cb6d01d9032611e80c90a7a0c442ed89aa819308f406482fd01c64d8a064c045047a03d429785db0eba1dcc52e8a251e663d9c064823681eb011401c83a901ea06cc3ae8d6f261e4824070832d00cd03d60228a5d03663d9a076d0a3225a03b488a80250182449c0169109004a1fb492740f184de0d44195925a81db03b489380f1221103b687d80ed225a148c07a904a81db43ec076904b225a03d611e80e305d503b62f99133005a44b46228c4101da44d4035912722121fb419840eda25a43ec07187c880d703b42b0806a81e32dfc7b140eb87661bba073c23d097500b6881909d01ce00b47ae40d5a13a009488780eb01a903be14e838481d7009c073d10f1eba43d488f84b5054a039c3d387a30e3e1d7c3c387f90be603f407f81eb03da0a441478643067209d41a7815681cf447c25a83a5223a0ebc0dd80eb223503560788d64819b090493d83a70f421c148f0881f25ce08b43ef80cd0a060d4451c402da1ea00b414f911e805b009488d80271aca43d42548109005a) (ReplayFast.packedGroup 6 0x10c400d801921e10036003800101da003401e807b003a1eb487880070002003401e807b01da00743d6823d00660134003801d047a0004006803d00f6148c0768057027e3ccc297804a803b00040768523000a038400380252226412400d874f21f1003601180490002001c01080ed005201ec1bc801d149e0032014c0070f5a0032010c00101da092c03d8021000e08f401980488043000407d4019800601fc3e6400980c6001e0188005800a001c01280090076008400c80851c990086004837d0009002600280690006002401280290086006485c90d10836019486380350041010e0028007004a108a014c005000e0094211800500d20c440048241274207f4100922c803317dc0024009800a00940218005000e01a4014823b00120a7400c4029800a001c012894a801301a401d8e5d0012475a00cc06900760ff422f8c4302b50016000800521f20004014807b000e0014001812b003100a60148001000a42840038e25004a444c88390f9032e04c43b940298002001485080071c4a00b403e80b10abe14bc824818d1ec10016003804d000e000400280291c0e039c22f80ec8053001404982410fbe4e0c3b9876b0e0e1e943aa87ff000200a40ab90988053090420d83a3103e186c0148788800b001c0018001061e0c44002801d800200946fc9041003a410a00cc001004a444c712910700324122026c00121e200360008e1b003a0542003c04f001a0004026802d000e04cc02c912f1ada034c88540598be6013e0068001009a00b4003802508fe444c879911700b2024411e807b01ee226a026c007004a17dc2fa90cf00760532024c00101fd008e00080250146444a00fc0011a0e0542006c0b100a6157c05a8007004a00342fb85cd05f601243a2802e801b014c05885550896157c11f813d00f20db443380af09c6030c05d826b016a0ab4040854b0d6601d4157834d020e053c09082b3000e02e40d584050a5e0f94099800100fa03cc18a837301960542003c2ad000e02c42af803d055e152c0298867028a025436480af10ca0dec2aa844b047e04f403a80c300f202041b6834d0499001e0998007011213cc922801f1441001e0008025000603f4375875d000201a402a90f91eae25740764001804a11fc00380f90006008c00082690c22031400690ab020a452c1798d728047003400380f90006009489c8025000e03e40018e2d0002292c8a380e52155008601290cb0226431a00fc4290cf604d200ec01d0032007c25884b50046243c01087de8047090420d87730ed61c1c3ff881f00e2216c30d85030d520362010c41b00460d4400e801f096a12c42fb82410836006440f807104e20cbc0ca873d0e861ddc37b89fb04ba140c9ba804d0649007e2fb824108360e9c93d80cd0f421e9c382801f103d007620d8241003a12dc0388705028d007600e841b0042216c40187a50b460e8a010c24108360084112884913361bdc02783a3064a2d1c3d0801b0e0a0fcc40f404f844a21244fd86f70836266c12083cb009a16c440f8707100609cc30d404d848201343b9876b14ce1ffc1f9861a809b090448785e70dd6200c281861a8043090420d804d103e0084192861b01d62012026c41b00471c140a44021883600841d18023009a1f7a011c41b00420e8c011804d8b461dca011c6830d0a106c01083a3079a243c4a6846b0da215fc0ec809d0132140c409865701560ebc2d9402184fa1e843d391e1121e1f7c04f835100d2140c40487770156097200ec24108360e9c93d87a10f4e1c148f087f3103e01c442d827d08d6007404f8069019a007e0558788803b089442486f70156266c06b40198be60034010801d000601a40128023009a007c00c807d01363c72026c023003a000c034807b00c22e141a3849d02760352011c00300d243e2010c01d004600840348cbb1242090411d825521d2439c2a484f30bf5008e00e806100f6008c06a807d0276023c06f849d225e006c5c24023881e00d489790fd0ad21bc44a3401d88fe0c5400e824108361f7c3b9876b0e0e1e943ff806f00e247941d183a710b6186c234857f079a1a7c13e84b926021f6a00ec01d004601a487c80f90239008e00685f7062a018485080e706460a6c7b0401d8006049418a801f133e11d412090b080130c441dd81f7021d0016095807a8007000c0068004800700240018005004600940008e0d026635447a4801116120acc0bb90cc8013000c01290b90012000c0028023004a033c86590c7017a021c008825500d900260018005004600940048311141a170c6a84009800600948684003800600940c84003800a00040128009047629f454282b5167e0bf41598ae120ea46d4001814080130094002800100460024725917702663654008801d0b0e46d200ec02503ca467c1a391ac801300140008023003a0acc105820d041e09540268053026600240f5875d0eb21d6c38e91e12402222490182fd0622013c0f2800300a1013e0128d990eea1aec7c8404d804a00040f587590eb647849008889240637fc17e83110282000c726401d800a00044cb8456800b008c033800500d6020c00e8025009a031c027826d1bfe22bc6df404f804a01842e680c7057200942708ad3047a013a041c025006202c42af804d206101ae2fb800580ce008c002806b003e0f9404180311c0e))) (q (ReplayFast.packedGroup 5 0x3e14d84a9203e24c43c2800e8023002406080270bea354c0188f4b21b22a0419683ab09923f2c39382b915cd003e0fb85f08013030400085f521a646f40138f93024e366c10984e108ae404c15982b1026e130c15680db008e278a003c00f000a001c060805f1ef6009c6c190bb0536084c27084571ff60acc09b91810272227a003c005000e021401c803b1b1a3e140508570800f17d40428019006100160008007001201ec00a801101820e240168027083a3584885800513d1005e3958100802b0054004807b000e030401686fb015900560038017020100260038009005a007c00b8007003e00540048027005a006c001924f1ad2428414d80450212046c088401f802a001c004802d21320324883401b8002209a00ac007001202b401640098182001e00080031eb64444880800720860024889802b005a017430f8405016e03b2004c00300f6426c00183111eb60a6c191823d2225001e001800701ee426a003c00100060c3c7ad9111220212a44938291005a1e143c3871d056e482c02b8e1e8007000400e85f7000e000c00a85f301da209c004829f140e1bac374930b02120c1440d871b0c8624cc0a182c08013000400e85f70011001e00e85f71eae000400e85f721ee00745bf81548007000400e85f70006342c6b38b7f1ac1000e000801d0bee000c07080071ebe00c4000801b01da2b645324007803a001c2fb801d0006007c081802c803f17dc00e8003186230b40708a6701a238740109098800700042fb8003003a00267ac80e31ebd001e2fb80e28007000400e80030bee001c8828001003a17dc0018007187a30ec004801f005a04c401f80218ee61d744b98385012e03c4289401f800208fc202803f00b603b2003c0090bee2dfc00380b10a5e4264076823b06bd001e00485f7000e43c2004c001026617dc6e88e2316fe3872001c01d0be617dc7b283a900062dfc004401d8002002a00cd0c305ce4312008c001220a01a4007c0b300ed003651384bd0a5e08040ff8118800f42640169107000e03b2004c0a7017d001e00080ef0eb60a7411d84130f5a11b44168072800b0ea4007801101c20cb4088400381d2000600085f70006001400080dd000e0094004814b1df2252473740098002001c0918003800a000406e8007004a02a400191b100d20c4410e8f8a800717dc000c00101da00640018001001a00b400280e1000e009411e801d0f5a002403d801b0122445a00ec003003d0066011800380020034016800501c200940019113003610c400c90f880070004006802d000a038400e840d0ad200d400187f702290076000800d005a001407080252202) (q (ReplayFast.packedGroup 3 0x1401d800700060dfc7c840098006001c85c80010006001c7a48031219200240ea90c6801300040018007219200147a484a900620f940048e0d00a604cc6a88013136601448668041016d00260008003000e43240028f49095200bc045800d21a1001e0028007001200e4059800f002a342400992a71ea100560188009254202ca007c00506fe00140038009007602cc00784a71f5600460428004801f0014003800f001202cc01c8a49025a15b40028007001200ec059838302b1003e2d4829d001e00240228a01085e00ec01c80b3065a02940948faa801f002402282b10792003c059400980220024060802707a9) (ReplayFast.packedGroup 2 0xe01a400e80030002002c00380548007000c00290f88007000c00281548007001400680370006002400b8f56801b000c6158c27001219fc0768101094e26c42e740098002001487b40038006000400580f5000f000400580110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40473 : (runProg 6 (evenMask 217) (s40473,get4 s40473 0) p40473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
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
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h85 h89 h114 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u116 (R u114 (R u113 Z2549 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2550 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2551 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2552 113) 114) 116)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s40473 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3813,(R (R Z7359 u98 98) u122 122),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u51 Z956 51),Z5458,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6351 u82 82),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u116 (R u114 Z2668 114) 116),Z6939,(R u116 (R u114 Z2668 114) 116),(R u116 (R u114 Z2668 114) 116)⟩⟩,⟨⟨Z291,Z4782,Z7466,Z291⟩,⟨(R u96 Z1235 96),Z5692,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R (R Z6560 u98 98) u122 122),Z2084,Z2084⟩,⟨Z3108,Z7055,Z3108,Z3108⟩⟩,⟨⟨Z512,Z5007,(R Z7588 u98 98),Z512⟩,⟨Z1472,(R Z6018 u122 122),Z1472,Z1472⟩,⟨Z2240,Z6746,Z2240,Z2240⟩,⟨Z3352,Z7150,Z3352,Z3352⟩⟩,⟨⟨Z666,Z5183,(R (R Z7745 u98 98) u122 122),Z666⟩,⟨(R u96 Z1644 96),(R Z6181 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R Z6839 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3557,(R (R (R Z7254 u74 74) u98 98) u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3853,Z7382,(R u1 Z104 1)⟩,⟨(R u116 Z1024 116),Z5498,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1959,(R Z6396 u82 82),Z1959,Z1959⟩,⟨(R u119 Z2822 119),Z6963,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z318,Z4850,(R (R Z7496 u82 82) u118 118),Z318⟩,⟨Z1324,Z5744,Z1324,Z1324⟩,⟨Z2139,(R Z6592 u122 122),Z2139,Z2139⟩,⟨Z3165,Z7075,Z3165,Z3165⟩⟩,⟨⟨Z541,Z5064,Z7610,Z541⟩,⟨(R Z1515 u89 89),(R Z6064 u98 98),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),(R Z6765 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3422,(R (R Z7178 u74 74) u98 98),Z3422,Z3422⟩⟩,⟨⟨Z717,Z5240,Z7774,Z717⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6223 u74 74) u122 122),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6862,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3635,(R Z7276 u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z184,Z3873,(R Z7413 u98 98),Z184⟩,⟨(R u21 Z1105 21),Z5591,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2014,(R Z6437 u122 122),Z2014,Z2014⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6998 u98 98) u122 122),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4911,(R (R (R Z7528 u82 82) u98 98) u122 122),Z353⟩,⟨Z1385,Z5848,Z1385,Z1385⟩,⟨(R (R Z2185 u74 74) u122 122),Z6627,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R Z3236 u55 55),(R Z7097 u98 98),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z574,Z5097,(R (R (R Z7694 u89 89) u98 98) u122 122),Z574⟩,⟨(R u96 Z1549 96),Z6110,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,Z6785,Z2314,Z2314⟩,⟨Z3454,(R (R Z7199 u74 74) u122 122),Z3454,Z3454⟩⟩,⟨⟨Z761,Z5272,(R (R Z7809 u118 118) u122 122),Z761⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6274 u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2434 112),Z6893,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3672,Z7306,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z4742,(R Z7444 u98 98),Z247⟩,⟨(R u119 Z1181 119),Z5624,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2041 48),(R Z6507 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3035,(R Z7030 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z401,Z4979,(R Z7550 u82 82),Z401⟩,⟨(R u32 Z1419 32),Z5956,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,(R Z6720 u89 89),Z2218,Z2218⟩,⟨Z3318,(R Z7128 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z628,Z5139,(R Z7716 u89 89),Z628⟩,⟨(R u96 Z1599 96),(R Z6149 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,(R Z6808 u98 98),Z2340,Z2340⟩,⟨Z3498,(R (R Z7222 u74 74) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5342,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1864 116),Z6318,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2478 112),(R Z6916 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3724,(R Z7327 u118 118),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3826,Z7363,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5462,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1927,(R Z6366 u82 82),Z1927,Z1927⟩,⟨(R u116 Z2672 116),(R (R Z6948 u82 82) u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z295,Z4804,Z7473,Z295⟩,⟨(R u96 Z1247 96),Z5705,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6570,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7060,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z520,Z5019,(R (R Z7594 u98 98) u122 122),Z520⟩,⟨Z1479,Z6032,Z1479,Z1479⟩,⟨(R u48 Z2247 48),(R (R Z6750 u74 74) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3380,Z7156,Z3380,Z3380⟩⟩,⟨⟨Z670,Z5189,(R (R Z7751 u98 98) u122 122),Z670⟩,⟨(R u96 Z1648 96),(R (R Z6193 u74 74) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R (R Z6845 u98 98) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3579,(R Z7258 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z148,Z3859,(R Z7395 u122 122),Z148⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5506,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1974 u118 118),(R Z6406 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6970,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z323 u5 5),Z4861,(R (R (R Z7512 u82 82) u89 89) u98 98),(R Z323 u5 5)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z5752,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z2145,Z6600,Z2145,Z2145⟩,⟨Z3176,Z7081,Z3176,Z3176⟩⟩,⟨⟨Z550,Z5068,Z7616,Z550⟩,⟨Z1519,Z6076,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z6770,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3433,(R (R Z7183 u74 74) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R Z723 u74 74),Z5253,Z7780,(R Z723 u74 74)⟩,⟨Z1765,Z6234,Z1765,Z1765⟩,⟨(R u48 Z2407 48),Z6868,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3644,(R (R Z7290 u74 74) u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3877,(R Z7418 u118 118),(R Z188 u67 67)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5597,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2018,Z6443,Z2018,Z2018⟩,⟨(R u51 Z3004 51),(R Z7004 u118 118),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z359,Z4924,(R Z7532 u82 82),Z359⟩,⟨Z1403,Z5862,Z1403,Z1403⟩,⟨Z2189,(R Z6644 u122 122),Z2189,Z2189⟩,⟨(R u119 Z3255 119),(R Z7102 u118 118),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z590,Z5105,(R Z7698 u89 89),Z590⟩,⟨(R u96 Z1560 96),Z6118,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2320,Z6792,Z2320,Z2320⟩,⟨Z3460,(R (R Z7206 u74 74) u82 82),Z3460,Z3460⟩⟩,⟨⟨Z768,Z5287,(R Z7816 u122 122),Z768⟩,⟨Z1818,Z6290,Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z6899,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3688,(R Z7311 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z267,Z4754,(R (R Z7450 u98 98) u122 122),Z267⟩,⟨(R u119 Z1193 119),Z5633,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2048 48),(R Z6530 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7040 u74 74),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4983,(R (R Z7560 u82 82) u118 118),(R u65 Z443 65)⟩,⟨(R u32 Z1430 32),Z5966,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,(R Z6731 u74 74),Z2226,Z2226⟩,⟨Z3323,(R (R Z7134 u98 98) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5143,(R (R Z7726 u89 89) u118 118),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R Z6158 u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,(R Z6813 u118 118),Z2344,Z2344⟩,⟨Z3515,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5414,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6324,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2482 112),(R Z6922 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3756,(R (R Z7343 u89 89) u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3830,Z7369,(R u1 Z90 1)⟩,⟨Z991,Z5479,Z991,Z991⟩,⟨Z1932,(R Z6374 u82 82),Z1932,Z1932⟩,⟨Z2748,(R Z6952 u82 82),Z2748,Z2748⟩⟩,⟨⟨Z299,Z4808,(R Z7486 u122 122),Z299⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5719,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2122,Z6574,Z2122,Z2122⟩,⟨Z3147,Z7066,Z3147,Z3147⟩⟩,⟨⟨Z530,Z5042,Z7598,Z530⟩,⟨(R u21 Z1484 21),Z6040,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2254 48),(R Z6755 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3394,(R Z7166 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z678,Z5211,(R (R Z7761 u98 98) u118 118),Z678⟩,⟨(R u96 Z1652 96),(R Z6197 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),Z6849,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3615,(R Z7264 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3863,(R Z7402 u82 82),Z159⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5536,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1990,(R Z6411 u98 98),Z1990,Z1990⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z6985 u89 89),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z335,Z4868,(R (R (R Z7517 u82 82) u89 89) u118 118),Z335⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z5809,(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨Z2153,(R Z6610 u118 118),Z2153,Z2153⟩,⟨Z3194,(R Z7086 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z560 u67 67),Z5072,(R Z7626 u118 118),(R Z560 u67 67)⟩,⟨(R u32 Z1523 32),(R Z6092 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,(R Z6776 u122 122),Z2300,Z2300⟩,⟨Z3439,(R (R Z7188 u74 74) u82 82),Z3439,Z3439⟩⟩,⟨⟨Z737,Z5259,(R Z7790 u118 118),Z737⟩,⟨Z1774,(R Z6250 u89 89),Z1774,Z1774⟩,⟨(R u48 Z2411 48),(R Z6884 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3658,(R Z7296 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3881,(R (R Z7434 u89 89) u98 98),(R Z192 u67 67)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5603,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u119 Z2022 119),(R Z6498 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3009,Z7014,Z3009,Z3009⟩⟩,⟨⟨Z374,Z4935,(R Z7538 u82 82),Z374⟩,⟨(R Z1408 u89 89),Z5871,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2202,(R Z6686 u118 118),Z2202,Z2202⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7118 u89 89) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z612 u74 74),Z5116,(R Z7704 u89 89),(R Z612 u74 74)⟩,⟨(R u32 Z1574 32),(R Z6128 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,(R Z6797 u82 82),Z2329,Z2329⟩,⟨Z3465,(R (R (R Z7212 u74 74) u82 82) u122 122),Z3465,Z3465⟩⟩,⟨⟨Z774,Z5303,(R Z7831 u122 122),Z774⟩,⟨Z1831,Z6299,Z1831,Z1831⟩,⟨(R u48 Z2466 48),(R Z6904 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3703,(R (R Z7317 u82 82) u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4761,Z7454,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5637,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R Z6536 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3055,(R Z7045 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z471,Z4987,(R (R Z7578 u89 89) u98 98),Z471⟩,⟨(R u96 Z1444 96),(R Z5985 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2230,Z6735,Z2230,Z2230⟩,⟨Z3328,Z7138,Z3328,Z3328⟩⟩,⟨⟨Z647,Z5147,(R Z7733 u98 98),Z647⟩,⟨(R u96 Z1608 96),Z6166,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,(R (R Z6829 u89 89) u98 98),Z2348,Z2348⟩,⟨Z3522,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z942,Z5436,Z942,Z942⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6338 u122 122),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R Z6927 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3760,(R (R Z7348 u89 89) u118 118),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3847,Z7375,(R u1 Z100 1)⟩,⟨(R Z1014 u52 52),Z5490,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1941,(R (R Z6390 u82 82) u122 122),Z1941,Z1941⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6958 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z308,Z4817,(R (R Z7491 u82 82) u98 98),Z308⟩,⟨Z1312,Z5727,Z1312,Z1312⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6582 u118 118),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7071 u89 89),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z534 u9 9),Z5059,Z7604,(R Z534 u9 9)⟩,⟨Z1502,(R Z6048 u82 82),Z1502,Z1502⟩,⟨(R u48 Z2261 48),(R (R Z6761 u74 74) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3412,(R Z7173 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z697,Z5230,(R Z7768 u98 98),Z697⟩,⟨(R u96 Z1656 96),(R Z6206 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),Z6855,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3619,(R Z7270 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3869,(R (R Z7408 u82 82) u122 122),(R Z164 u2 2)⟩,⟨(R u21 Z1100 21),Z5583,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u119 Z2006 119),Z6420,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2958,(R Z6991 u89 89),Z2958,Z2958⟩⟩,⟨⟨(R Z348 u67 67),Z4904,(R (R Z7522 u82 82) u98 98),(R Z348 u67 67)⟩,⟨Z1374,Z5816,Z1374,Z1374⟩,⟨Z2159,Z6622,Z2159,Z2159⟩,⟨Z3211,(R (R Z7092 u82 82) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z565,Z5089,(R (R Z7688 u89 89) u98 98),Z565⟩,⟨(R u32 Z1533 32),(R Z6102 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2308,Z6780,Z2308,Z2308⟩,⟨Z3447,(R Z7193 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z742,Z5264,(R Z7798 u118 118),Z742⟩,⟨(R u51 Z1784 51),Z6257,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2430 112),Z6888,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3665,Z7300,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3886,(R (R Z7439 u89 89) u118 118),(R u65 Z231 65)⟩,⟨(R u21 Z1160 21),Z5612,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2032 48),(R Z6503 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z3019 51),Z7020,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z379,Z4957,(R Z7544 u82 82),Z379⟩,⟨(R Z1412 u89 89),Z5895,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2209,Z6709,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7123 u89 89) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z617 u74 74),Z5127,(R Z7710 u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1579 32),Z6138,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2334,(R (R Z6803 u82 82) u122 122),Z2334,Z2334⟩,⟨Z3491,(R (R Z7217 u74 74) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5308,(R Z7848 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1850 116),(R Z6310 u98 98),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2474 112),(R Z6909 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3710,(R Z7322 u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z286,Z4773,Z7460,Z286⟩,⟨(R u32 Z1218 32),Z5671,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R (R Z6550 u98 98) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3078 u52 52),(R Z7051 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4992,(R (R Z7583 u89 89) u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),(R Z5992 u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,Z6740,Z2236,Z2236⟩,⟨Z3337,Z7144,Z3337,Z3337⟩⟩,⟨⟨Z652,Z5160,(R Z7739 u98 98),Z652⟩,⟨(R u32 Z1632 32),(R Z6174 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),(R (R Z6834 u89 89) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3540,(R (R Z7248 u74 74) u98 98),Z3540,Z3540⟩⟩,⟨⟨(R u51 Z946 51),Z5451,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1912,Z6346,Z1912,Z1912⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z6933,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,⟨Z3764,(R Z7353 u98 98),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R Z7360 u98 98),(R u65 Z20 65)⟩,⟨(R Z957 u17 17),Z5459,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6358 u82 82) u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u116 (R u114 Z2669 114) 116),(R Z6941 u118 118),(R u116 (R u114 Z2669 114) 116),(R u116 (R u114 Z2669 114) 116)⟩⟩,⟨⟨Z292,Z4799,(R Z7469 u118 118),Z292⟩,⟨(R u96 Z1241 96),Z5699,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6566 u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3109,(R Z7057 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z517,Z5014,(R Z7589 u98 98),Z517⟩,⟨(R u21 Z1475 21),(R Z6020 u122 122),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2241,Z6747,Z2241,Z2241⟩,⟨Z3372,Z7151,Z3372,Z3372⟩⟩,⟨⟨Z667,Z5184,(R Z7746 u98 98),Z667⟩,⟨(R u96 Z1645 96),(R Z6182 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R Z6840 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3559,(R (R Z7255 u74 74) u98 98),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R (R Z7389 u118 118) u122 122),Z141⟩,⟨(R u116 Z1025 116),Z5503,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6398 u82 82),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u119 Z2823 119),Z6964,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z320,Z4852,(R (R Z7498 u82 82) u122 122),Z320⟩,⟨Z1325,Z5745,Z1325,Z1325⟩,⟨Z2141,Z6596,Z2141,Z2141⟩,⟨Z3166,(R Z7077 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z542,Z5065,Z7611,Z542⟩,⟨(R Z1516 u85 85),Z6066,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2279 112),Z6766,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3424,(R Z7179 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R Z718 u74 74),Z5241,Z7775,(R Z718 u74 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6224 u74 74) u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R Z6864 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3637,(R Z7277 u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z185,Z3874,Z7414,Z185⟩,⟨Z1108,Z5592,Z1108,Z1108⟩,⟨(R u119 Z2015 119),(R Z6438 u122 122),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7000 u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4912,(R (R Z7529 u82 82) u98 98),Z354⟩,⟨Z1394,Z5849,Z1394,Z1394⟩,⟨(R (R (R Z2186 u74 74) u98 98) u122 122),Z6628,(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R Z2186 u74 74) u98 98) u122 122)⟩,⟨(R u119 Z3248 119),Z7098,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z580,Z5100,(R (R Z7695 u89 89) u98 98),Z580⟩,⟨(R u96 Z1556 96),Z6112,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,(R Z6788 u118 118),Z2315,Z2315⟩,⟨Z3455,(R (R Z7202 u74 74) u82 82),Z3455,Z3455⟩⟩,⟨⟨Z764,Z5277,(R Z7810 u118 118),Z764⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6276 u118 118),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2435 112),Z6894,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3675,(R Z7307 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z261,Z4744,(R Z7445 u98 98),Z261⟩,⟨(R u119 Z1184 119),Z5625,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2044 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3044,(R Z7037 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z403,Z4980,(R Z7551 u82 82),Z403⟩,⟨(R u32 Z1420 32),Z5958,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2219,(R Z6721 u98 98),Z2219,Z2219⟩,⟨Z3319,(R Z7129 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z634,Z5140,(R Z7717 u89 89),Z634⟩,⟨(R u96 Z1600 96),(R Z6150 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,Z6809,Z2341,Z2341⟩,⟨Z3500,(R (R Z7224 u74 74) u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5345,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1866 u98 98),Z6321,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2479 112),Z6917,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3733,(R Z7329 u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3827,(R Z7365 u118 118),(R u65 Z62 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5475,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1929,(R Z6368 u82 82),Z1929,Z1929⟩,⟨(R u116 Z2673 116),(R (R Z6949 u82 82) u98 98),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z296,Z4805,(R (R Z7480 u118 118) u122 122),Z296⟩,⟨Z1255,Z5706,Z1255,Z1255⟩,⟨Z2110,Z6571,Z2110,Z2110⟩,⟨(R (R Z3131 u53 53) u57 57),Z7061,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z521,Z5020,(R Z7595 u98 98),Z521⟩,⟨(R u21 Z1480 21),(R Z6034 u74 74),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2248 48),(R Z6751 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3384,Z7157,Z3384,Z3384⟩⟩,⟨⟨Z671,Z5192,(R Z7752 u98 98),Z671⟩,⟨(R u96 Z1649 96),(R (R Z6194 u74 74) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),(R Z6846 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3589,(R (R Z7260 u74 74) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z149,Z3860,(R Z7398 u82 82),Z149⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5507,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6407 u89 89),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z6982 u89 89) u98 98),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z326 u5 5),Z4862,(R (R Z7513 u82 82) u89 89),(R Z326 u5 5)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5785,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2146,Z6602,Z2146,Z2146⟩,⟨Z3181,(R Z7082 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z551,Z5069,Z7617,Z551⟩,⟨(R u32 Z1520 32),(R Z6082 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z6771,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3434,(R (R Z7185 u74 74) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z724,Z5256,Z7781,Z724⟩,⟨(R u51 Z1771 51),(R Z6238 u82 82),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2408 48),(R (R Z6875 u118 118) u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3651,(R (R Z7291 u74 74) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3878,(R Z7420 u122 122),(R Z189 u67 67)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5598,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u119 Z2019 119),Z6446,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3005,(R Z7006 u122 122),Z3005,Z3005⟩⟩,⟨⟨Z360,Z4926,(R (R Z7534 u82 82) u118 118),Z360⟩,⟨Z1404,Z5865,Z1404,Z1404⟩,⟨Z2191,Z6652,Z2191,Z2191⟩,⟨Z3260,(R Z7104 u122 122),Z3260,Z3260⟩⟩,⟨⟨Z591,Z5106,(R (R Z7700 u89 89) u118 118),Z591⟩,⟨(R u96 Z1561 96),(R Z6125 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,(R Z6793 u82 82),Z2326,Z2326⟩,⟨Z3462,(R (R Z7207 u74 74) u82 82),Z3462,Z3462⟩⟩,⟨⟨Z771,Z5290,Z7817,Z771⟩,⟨Z1819,(R Z6294 u82 82),Z1819,Z1819⟩,⟨(R u48 Z2458 48),Z6900,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3697,(R Z7312 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4757,(R Z7451 u98 98),(R (R Z268 u2 2) u5 5)⟩,⟨(R u119 Z1194 119),Z5634,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2050 48),(R Z6532 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3050 u115 115),(R (R Z7042 u74 74) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u65 Z447 65),Z4984,(R (R Z7564 u82 82) u122 122),(R u65 Z447 65)⟩,⟨(R u32 Z1431 32),Z5970,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z6732,Z2227,Z2227⟩,⟨Z3325,(R Z7135 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5144,(R (R Z7730 u89 89) u122 122),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),(R Z6160 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,(R Z6815 u122 122),Z2345,Z2345⟩,⟨Z3517,(R (R Z7239 u74 74) u89 89),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5417,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6329 u118 118),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2483 112),Z6923,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3757,(R Z7344 u89 89),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3831,Z7370,(R u1 Z91 1)⟩,⟨Z992,Z5480,Z992,Z992⟩,⟨Z1934,(R Z6376 u82 82),Z1934,Z1934⟩,⟨Z2749,(R (R Z6954 u82 82) u118 118),Z2749,Z2749⟩⟩,⟨⟨Z300,Z4810,(R Z7487 u122 122),Z300⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5720,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6575,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7067,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z531,Z5053,(R Z7600 u118 118),Z531⟩,⟨Z1485,Z6042,Z1485,Z1485⟩,⟨(R u48 Z2255 48),(R Z6756 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3395,(R Z7170 u122 122),Z3395,Z3395⟩⟩,⟨⟨Z693,Z5213,(R (R Z7762 u98 98) u118 118),Z693⟩,⟨(R u96 Z1653 96),(R Z6198 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),(R Z6851 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3616,(R Z7265 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z160,Z3864,(R Z7403 u82 82),Z160⟩,⟨Z1095,Z5537,Z1095,Z1095⟩,⟨(R Z2001 u55 55),(R Z6412 u98 98),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z6987 u89 89) u118 118),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z336,Z4874,(R (R (R Z7519 u82 82) u89 89) u122 122),Z336⟩,⟨Z1360,Z5812,Z1360,Z1360⟩,⟨Z2155,(R Z6612 u118 118),Z2155,Z2155⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7087 u82 82),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨(R Z562 u67 67),Z5077,(R Z7630 u122 122),(R Z562 u67 67)⟩,⟨(R u32 Z1530 32),Z6094,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2302,Z6777,Z2302,Z2302⟩,⟨Z3443,(R Z7189 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z738,Z5260,(R Z7794 u122 122),Z738⟩,⟨(R u51 Z1775 51),(R Z6251 u89 89),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2427,Z6885,Z2427,Z2427⟩,⟨Z3660,(R Z7297 u98 98),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3883,(R Z7435 u89 89),(R u65 Z221 65)⟩,⟨(R (R Z1147 u82 82) u118 118),Z5605,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u119 Z2023 119),(R Z6499 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u51 Z3016 51),Z7015,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z375,Z4939,(R Z7539 u82 82),Z375⟩,⟨(R Z1409 u89 89),Z5872,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2203,(R Z6688 u118 118),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7119 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z613 u74 74),Z5117,(R Z7705 u89 89),(R Z613 u74 74)⟩,⟨(R u32 Z1575 32),(R Z6130 u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2331,(R Z6798 u82 82),Z2331,Z2331⟩,⟨Z3467,(R (R Z7213 u74 74) u82 82),Z3467,Z3467⟩⟩,⟨⟨Z775,Z5304,Z7832,Z775⟩,⟨(R Z1842 u52 52),(R Z6306 u89 89),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u48 Z2471 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3704,(R Z7318 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z275,Z4763,(R Z7456 u118 118),Z275⟩,⟨(R u32 Z1210 32),Z5649,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),(R Z6538 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3056,(R Z7046 u74 74),Z3056,Z3056⟩⟩,⟨⟨Z472,Z4988,(R Z7579 u89 89),Z472⟩,⟨(R u96 Z1445 96),(R Z5986 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2231,(R Z6737 u89 89),Z2231,Z2231⟩,⟨Z3331,(R Z7140 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z648,Z5150,(R Z7734 u98 98),Z648⟩,⟨(R u32 Z1627 32),Z6168,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),(R Z6830 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3524,(R (R (R Z7245 u74 74) u89 89) u122 122),Z3524,Z3524⟩⟩,⟨⟨(R u51 Z943 51),Z5437,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1899,Z6341,Z1899,Z1899⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6929 u122 122),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3761,(R (R Z7350 u89 89) u122 122),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3848,Z7376,(R u1 Z101 1)⟩,⟨Z1021,Z5494,Z1021,Z1021⟩,⟨Z1943,(R (R Z6392 u82 82) u122 122),Z1943,Z1943⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6960 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4831,(R Z7492 u82 82),Z309⟩,⟨Z1315,Z5736,Z1315,Z1315⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6583 u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7072 u98 98),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z536 u9 9),Z5060,Z7605,(R Z536 u9 9)⟩,⟨Z1508,Z6050,Z1508,Z1508⟩,⟨(R u112 Z2269 112),(R Z6762 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3417,(R (R Z7174 u74 74) u82 82),Z3417,Z3417⟩⟩,⟨⟨Z705,Z5233,Z7769,Z705⟩,⟨(R u96 Z1657 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2399,Z6856,Z2399,Z2399⟩,⟨Z3620,(R Z7271 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3870,(R Z7409 u82 82),(R Z165 u2 2)⟩,⟨(R u21 Z1101 21),Z5588,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u119 Z2009 119),Z6421,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2959,(R Z6992 u98 98),Z2959,Z2959⟩⟩,⟨⟨(R Z349 u67 67),Z4906,(R (R Z7523 u82 82) u98 98),(R Z349 u67 67)⟩,⟨Z1375,Z5834,Z1375,Z1375⟩,⟨Z2162,Z6624,Z2162,Z2162⟩,⟨(R Z3233 u55 55),(R Z7093 u82 82),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z567,Z5091,(R (R Z7689 u89 89) u98 98),Z567⟩,⟨(R u32 Z1535 32),(R Z6104 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,(R Z6782 u89 89),Z2311,Z2311⟩,⟨Z3449,(R Z7194 u74 74),Z3449,Z3449⟩⟩,⟨⟨Z747,Z5265,(R Z7800 u122 122),Z747⟩,⟨(R u51 Z1785 51),Z6259,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2431 112),(R Z6890 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3666,(R Z7302 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4736,(R (R Z7441 u89 89) u122 122),(R u65 Z233 65)⟩,⟨(R u21 Z1162 21),Z5614,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2035 48),(R Z6504 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3022 u57 57),Z7021,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z380,Z4963,(R Z7545 u82 82),Z380⟩,⟨Z1413,Z5902,Z1413,Z1413⟩,⟨Z2212,Z6711,Z2212,Z2212⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7125 u89 89) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z618,Z5128,(R Z7711 u89 89),Z618⟩,⟨(R u32 Z1580 32),Z6140,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,(R Z6804 u82 82),Z2335,Z2335⟩,⟨Z3493,(R Z7218 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5309,(R Z7852 u122 122),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1852 116),Z6313,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2475 112),(R Z6910 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3712,Z7323,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z287,Z4774,Z7461,Z287⟩,⟨(R u32 Z1219 32),Z5677,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R (R Z6551 u98 98) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u116 Z3086 116),(R Z7052 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5001,(R (R Z7585 u89 89) u122 122),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5994,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2237,Z6741,Z2237,Z2237⟩,⟨Z3339,Z7145,Z3339,Z3339⟩⟩,⟨⟨Z657,Z5167,(R Z7740 u98 98),Z657⟩,⟨(R u32 Z1636 32),(R Z6176 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2359 48),(R (R Z6836 u89 89) u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3543,(R (R Z7249 u74 74) u98 98),Z3543,Z3543⟩⟩,⟨⟨Z953,Z5453,Z953,Z953⟩,⟨(R (R Z1918 u97 97) u117 117),Z6348,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u116 (R u114 Z2665 114) 116),(R Z6935 u89 89),(R u116 (R u114 Z2665 114) 116),(R u116 (R u114 Z2665 114) 116)⟩,⟨Z3784,(R Z7354 u98 98),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R Z7361 u98 98),(R u65 Z21 65)⟩,⟨Z967,Z5460,Z967,Z967⟩,⟨Z1924,(R (R Z6362 u82 82) u98 98),Z1924,Z1924⟩,⟨(R u116 (R u114 Z2670 114) 116),(R Z6943 u122 122),(R u116 (R u114 Z2670 114) 116),(R u116 (R u114 Z2670 114) 116)⟩⟩,⟨⟨Z293,Z4800,(R Z7471 u122 122),Z293⟩,⟨(R u96 Z1244 96),Z5702,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6568 u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R Z7058 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z518,Z5015,(R Z7590 u98 98),Z518⟩,⟨(R u21 Z1477 21),Z6026,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2242,(R Z6748 u74 74),Z2242,Z2242⟩,⟨Z3375,(R Z7153 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z668,Z5185,(R Z7747 u98 98),Z668⟩,⟨(R u96 Z1646 96),(R Z6184 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R Z6841 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3560,(R (R Z7256 u74 74) u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z146,Z3855,(R Z7390 u118 118),Z146⟩,⟨(R Z1036 u82 82),Z5504,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1972 u98 98),(R Z6400 u82 82),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u119 Z2833 119),(R Z6966 u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z321 u5 5),Z4853,(R Z7499 u82 82),(R Z321 u5 5)⟩,⟨Z1327,Z5746,Z1327,Z1327⟩,⟨Z2142,Z6597,Z2142,Z2142⟩,⟨Z3167,(R Z7079 u122 122),Z3167,Z3167⟩⟩,⟨⟨Z545,Z5066,(R Z7613 u118 118),Z545⟩,⟨(R (R Z1517 u85 85) u89 89),Z6070,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6768 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3427,(R Z7180 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R Z720 u74 74),Z5242,(R Z7777 u118 118),(R Z720 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6226 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z6866 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3639,(R (R (R Z7284 u74 74) u118 118) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z186,Z3875,Z7415,Z186⟩,⟨Z1113,Z5593,Z1113,Z1113⟩,⟨Z2016,(R Z6439 u122 122),Z2016,Z2016⟩,⟨(R (R Z2971 u50 50) u57 57),Z7001,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z4916,(R (R Z7530 u82 82) u98 98),Z356⟩,⟨Z1395,Z5852,Z1395,Z1395⟩,⟨(R (R (R Z2187 u74 74) u98 98) u122 122),(R Z6636 u118 118),(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R (R Z2187 u74 74) u98 98) u122 122)⟩,⟨(R u119 Z3251 119),Z7099,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z581,Z5101,(R (R Z7696 u89 89) u98 98),Z581⟩,⟨(R u96 Z1558 96),(R Z6114 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,(R Z6790 u122 122),Z2318,Z2318⟩,⟨Z3456,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z765,Z5278,(R Z7811 u118 118),Z765⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6282 u122 122),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2436 112),(R Z6896 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3680,(R (R Z7309 u82 82) u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z262,Z4751,(R Z7446 u98 98),Z262⟩,⟨Z1191,Z5630,Z1191,Z1191⟩,⟨(R u48 Z2045 48),(R (R Z6522 u89 89) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7038 u74 74),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z404,Z4981,(R (R (R Z7558 u82 82) u118 118) u122 122),Z404⟩,⟨(R u32 Z1424 32),(R Z5962 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2223,Z6722,Z2223,Z2223⟩,⟨Z3321,(R Z7130 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5141,(R (R (R Z7724 u89 89) u118 118) u122 122),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),(R Z6151 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,Z6810,Z2342,Z2342⟩,⟨Z3505,(R Z7225 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5362,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1871,Z6322,Z1871,Z1871⟩,⟨(R u112 Z2480 112),Z6919,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3735,Z7330,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3828,(R Z7367 u122 122),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5476,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1930,(R Z6370 u82 82),Z1930,Z1930⟩,⟨(R u116 Z2674 116),(R Z6950 u82 82),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z297,Z4806,(R Z7481 u118 118),Z297⟩,⟨(R (R Z1275 u9 9) u17 17),Z5707,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2113,Z6572,Z2113,Z2113⟩,⟨Z3134,(R Z7063 u118 118),Z3134,Z3134⟩⟩,⟨⟨Z522,Z5022,(R Z7596 u98 98),Z522⟩,⟨(R u21 Z1481 21),(R Z6036 u74 74),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2249 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3385,(R (R Z7164 u118 118) u122 122),Z3385,Z3385⟩⟩,⟨⟨Z676,Z5197,(R Z7753 u98 98),Z676⟩,⟨(R u96 Z1650 96),(R (R Z6195 u74 74) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),(R Z6847 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3613,(R (R Z7262 u74 74) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z150,Z3861,(R (R Z7400 u82 82) u89 89),Z150⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5508,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6409 u98 98),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z6983 u89 89),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z329,Z4863,(R (R Z7514 u82 82) u89 89),Z329⟩,⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),Z5788,(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,⟨Z2150,Z6604,Z2150,Z2150⟩,⟨Z3182,(R (R Z7084 u82 82) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z557,Z5070,(R (R Z7624 u118 118) u122 122),Z557⟩,⟨(R u32 Z1521 32),(R Z6084 u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,Z6772,Z2292,Z2292⟩,⟨Z3436,(R Z7186 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z735,Z5257,(R (R Z7788 u118 118) u122 122),Z735⟩,⟨Z1772,(R Z6240 u82 82),Z1772,Z1772⟩,⟨(R u48 Z2409 48),(R Z6876 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3654,(R Z7293 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3879,Z7421,(R Z190 u67 67)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5601,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u119 Z2020 119),(R (R Z6494 u89 89) u98 98),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u51 Z3007 51),Z7008,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z365,Z4927,(R (R Z7536 u82 82) u122 122),Z365⟩,⟨Z1406,Z5868,Z1406,Z1406⟩,⟨Z2193,(R (R Z6680 u118 118) u122 122),Z2193,Z2193⟩,⟨Z3264,Z7105,Z3264,Z3264⟩⟩,⟨⟨Z600,Z5107,(R (R Z7702 u89 89) u122 122),Z600⟩,⟨Z1570,(R Z6126 u89 89),Z1570,Z1570⟩,⟨Z2327,(R (R Z6795 u82 82) u89 89),Z2327,Z2327⟩,⟨Z3463,(R (R Z7208 u74 74) u82 82),Z3463,Z3463⟩⟩,⟨⟨Z772,Z5293,(R (R Z7824 u118 118) u122 122),Z772⟩,⟨Z1820,(R Z6296 u82 82),Z1820,Z1820⟩,⟨(R u48 Z2462 48),(R Z6902 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3699,(R Z7313 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4758,(R Z7452 u98 98),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1195 u85 85),Z5635,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2058 112),(R Z6534 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7043 u74 74) u98 98),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4985,(R (R Z7565 u82 82) u122 122),(R u65 Z450 65)⟩,⟨(R u32 Z1432 32),(R Z5974 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,Z6733,Z2228,Z2228⟩,⟨Z3326,(R Z7136 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z645,Z5145,(R (R Z7731 u89 89) u122 122),Z645⟩,⟨(R u96 Z1606 96),Z6162,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2346,Z6816,Z2346,Z2346⟩,⟨Z3519,(R (R Z7240 u74 74) u89 89),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5422,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6330 u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2484 112),Z6924,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3758,(R Z7345 u89 89),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3832,(R Z7372 u118 118),(R u1 Z92 1)⟩,⟨Z1001,Z5481,Z1001,Z1001⟩,⟨Z1936,(R (R Z6382 u82 82) u118 118),Z1936,Z1936⟩,⟨Z2750,(R (R Z6956 u82 82) u122 122),Z2750,Z2750⟩⟩,⟨⟨Z305,Z4811,Z7488,Z305⟩,⟨Z1307,Z5722,Z1307,Z1307⟩,⟨(R Z2131 u97 97),Z6576,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7068 u82 82),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z532,Z5056,(R Z7602 u122 122),Z532⟩,⟨(R u21 Z1486 21),Z6044,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2259 48),(R Z6757 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3397,(R Z7171 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z694,Z5215,(R (R Z7766 u98 98) u122 122),Z694⟩,⟨(R u96 Z1654 96),(R Z6199 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),(R Z6853 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3617,(R (R Z7267 u74 74) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z161,Z3866,(R Z7404 u82 82),Z161⟩,⟨(R u21 Z1096 21),Z5540,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2002 u55 55),Z6413,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2866 u52 52),(R (R Z6989 u89 89) u122 122),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z346,Z4900,(R (R Z7520 u82 82) u89 89),Z346⟩,⟨Z1363,Z5813,Z1363,Z1363⟩,⟨Z2156,(R Z6618 u122 122),Z2156,Z2156⟩,⟨(R Z3207 u122 122),(R Z7088 u82 82),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z563 u67 67),Z5078,(R Z7631 u122 122),(R Z563 u67 67)⟩,⟨(R u32 Z1531 32),Z6098,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,Z6778,Z2305,Z2305⟩,⟨Z3445,(R (R Z7191 u74 74) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z739,Z5262,(R Z7795 u122 122),Z739⟩,⟨(R u51 Z1782 51),(R Z6252 u89 89),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2428 112),Z6886,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3661,Z7298,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3884,(R Z7436 u89 89),(R u65 Z225 65)⟩,⟨Z1148,Z5606,Z1148,Z1148⟩,⟨Z2025,(R Z6501 u89 89),Z2025,Z2025⟩,⟨(R u51 Z3017 51),(R Z7017 u118 118),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z377,Z4942,(R (R Z7541 u82 82) u118 118),Z377⟩,⟨(R Z1410 u89 89),Z5883,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2204,(R Z6704 u122 122),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7120 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z614 u74 74),Z5120,(R (R Z7707 u89 89) u118 118),(R Z614 u74 74)⟩,⟨(R u32 Z1576 32),Z6134,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,(R Z6799 u82 82),Z2332,Z2332⟩,⟨Z3488,(R (R Z7214 u74 74) u82 82),Z3488,Z3488⟩⟩,⟨⟨Z777,Z5305,(R (R Z7846 u118 118) u122 122),Z777⟩,⟨(R Z1843 u52 52),(R Z6308 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2472 112),(R (R Z6907 u74 74) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3706,(R Z7319 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z283,Z4767,(R Z7458 u122 122),Z283⟩,⟨(R u32 Z1212 32),Z5652,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R Z6540 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3075,(R (R Z7048 u74 74) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z475,Z4989,(R Z7580 u89 89),Z475⟩,⟨(R u96 Z1446 96),(R Z5987 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,(R Z6738 u98 98),Z2232,Z2232⟩,⟨Z3333,(R Z7142 u122 122),Z3333,Z3333⟩⟩,⟨⟨Z650,Z5152,(R (R Z7736 u98 98) u118 118),Z650⟩,⟨(R u32 Z1628 32),(R Z6170 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),(R Z6831 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3525,(R (R Z7246 u74 74) u89 89),Z3525,Z3525⟩⟩,⟨⟨Z944,Z5440,Z944,Z944⟩,⟨Z1901,Z6343,Z1901,Z1901⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6931,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3762,(R Z7351 u89 89),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3849,(R Z7378 u118 118),(R u1 Z102 1)⟩,⟨(R u116 Z1022 116),Z5495,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1948,(R Z6393 u82 82),Z1948,Z1948⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6961 u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z4848,(R Z7493 u82 82),Z310⟩,⟨Z1316,Z5738,Z1316,Z1316⟩,⟨Z2136,(R Z6584 u118 118),Z2136,Z2136⟩,⟨Z3158,Z7073,Z3158,Z3158⟩⟩,⟨⟨(R Z538 u9 9),Z5062,(R Z7607 u118 118),(R Z538 u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6058 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6763 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3418,(R Z7175 u74 74),Z3418,Z3418⟩⟩,⟨⟨Z706,Z5236,(R Z7771 u118 118),Z706⟩,⟨(R u96 Z1658 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R Z6860 u122 122),Z2401,Z2401⟩,⟨Z3632,(R (R Z7273 u74 74) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z179,Z3871,(R Z7410 u82 82),Z179⟩,⟨(R u21 Z1102 21),Z5589,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2010,Z6423,Z2010,Z2010⟩,⟨Z2962,(R Z6994 u98 98),Z2962,Z2962⟩⟩,⟨⟨(R Z351 u67 67),Z4908,(R (R Z7524 u82 82) u98 98),(R Z351 u67 67)⟩,⟨Z1376,Z5841,Z1376,Z1376⟩,⟨(R (R Z2183 u98 98) u122 122),Z6625,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3234,(R Z7094 u82 82),Z3234,Z3234⟩⟩,⟨⟨Z568,Z5093,(R (R Z7690 u89 89) u98 98),Z568⟩,⟨(R u96 Z1547 96),Z6106,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,(R Z6783 u98 98),Z2312,Z2312⟩,⟨Z3451,(R Z7195 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z748,Z5266,Z7801,Z748⟩,⟨(R Z1787 u33 33),Z6262,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2432 112),(R Z6891 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3668,(R Z7304 u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4738,(R Z7442 u89 89),(R u65 Z238 65)⟩,⟨(R Z1173 u55 55),Z5615,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2038 48),(R Z6505 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3031,(R (R Z7028 u118 118) u122 122),Z3031,Z3031⟩⟩,⟨⟨Z382,Z4966,(R (R Z7547 u82 82) u118 118),Z382⟩,⟨(R u32 Z1414 32),Z5946,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2214,Z6712,Z2214,Z2214⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7126 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z621,Z5133,(R (R Z7713 u89 89) u118 118),Z621⟩,⟨(R u32 Z1581 32),Z6142,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,(R Z6805 u82 82),Z2338,Z2338⟩,⟨Z3495,(R Z7219 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5310,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,Z6314,Z1853,Z1853⟩,⟨(R u112 Z2476 112),(R (R Z6912 u74 74) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3716,Z7324,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z288,Z4775,(R Z7463 u118 118),Z288⟩,⟨(R u32 Z1221 32),Z5679,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2079,(R (R Z6552 u98 98) u118 118),Z2079,Z2079⟩,⟨(R Z3101 u122 122),Z7053,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5002,(R Z7586 u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨Z1466,Z6002,Z1466,Z1466⟩,⟨Z2238,(R Z6743 u118 118),Z2238,Z2238⟩,⟨Z3341,(R Z7147 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z658,Z5170,(R Z7741 u98 98),Z658⟩,⟨(R u32 Z1642 32),(R (R Z6178 u74 74) u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),(R Z6837 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3553,(R (R Z7250 u74 74) u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u51 Z954 51),Z5455,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1919 u97 97),(R Z6349 u82 82),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 (R u114 Z2666 114) 116),(R Z6936 u98 98),(R u116 (R u114 Z2666 114) 116),(R u116 (R u114 Z2666 114) 116)⟩,⟨Z3787,(R Z7355 u98 98),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3823,Z7362,(R u65 Z28 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5461,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1925,(R (R Z6364 u82 82) u98 98),Z1925,Z1925⟩,⟨(R u116 Z2671 116),(R Z6946 u82 82),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z294,Z4802,Z7472,Z294⟩,⟨(R u96 Z1245 96),Z5704,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6569,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3121,Z7059,Z3121,Z3121⟩⟩,⟨⟨Z519,Z5016,(R (R Z7592 u98 98) u118 118),Z519⟩,⟨Z1478,Z6030,Z1478,Z1478⟩,⟨(R u48 Z2243 48),(R Z6749 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3378,(R Z7155 u122 122),Z3378,Z3378⟩⟩,⟨⟨Z669,Z5186,(R (R Z7749 u98 98) u118 118),Z669⟩,⟨(R u96 Z1647 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R (R Z6843 u98 98) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3561,(R Z7257 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z147,Z3858,(R Z7391 u118 118),Z147⟩,⟨(R u21 Z1044 21),Z5505,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6405 u89 89),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6969,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z322 u5 5),Z4854,(R Z7500 u82 82),(R Z322 u5 5)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5749,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2144,Z6599,Z2144,Z2144⟩,⟨Z3175,Z7080,Z3175,Z3175⟩⟩,⟨⟨Z548,Z5067,(R Z7615 u122 122),Z548⟩,⟨(R (R Z1518 u85 85) u89 89),Z6074,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R Z6769 u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3430,(R Z7181 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z721,Z5247,(R Z7779 u122 122),Z721⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6230 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6867,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3641,(R (R Z7285 u74 74) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z187,Z3876,Z7416,Z187⟩,⟨Z1114,Z5595,Z1114,Z1114⟩,⟨(R u119 Z2017 119),Z6441,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2999,Z7002,Z2999,Z2999⟩⟩,⟨⟨Z357,Z4922,(R Z7531 u82 82),Z357⟩,⟨Z1396,Z5859,Z1396,Z1396⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R Z6642 u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,⟨(R u119 Z3252 119),Z7100,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z588,Z5104,(R Z7697 u89 89),Z588⟩,⟨(R u96 Z1559 96),(R Z6116 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,Z6791,Z2319,Z2319⟩,⟨Z3458,(R (R (R Z7205 u74 74) u82 82) u98 98),Z3458,Z3458⟩⟩,⟨⟨Z767,Z5280,(R Z7815 u122 122),Z767⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6284 u122 122),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2437 112),(R Z6898 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3684,(R (R Z7310 u82 82) u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z263,Z4753,(R (R Z7448 u98 98) u118 118),Z263⟩,⟨(R u119 Z1192 119),Z5632,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2047 48),(R Z6526 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7039 u74 74) u82 82),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z405,Z4982,(R (R Z7559 u82 82) u118 118),Z405⟩,⟨(R u32 Z1426 32),(R Z5964 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2224,(R Z6726 u118 118),Z2224,Z2224⟩,⟨Z3322,(R (R Z7132 u98 98) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5142,(R (R Z7725 u89 89) u118 118),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R Z6152 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,Z6811,Z2343,Z2343⟩,⟨Z3510,(R Z7226 u74 74),Z3510,Z3510⟩⟩,⟨⟨Z894,Z5368,Z894,Z894⟩,⟨Z1873,Z6323,Z1873,Z1873⟩,⟨(R u112 Z2481 112),(R Z6921 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3741,Z7331,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3829,Z7368,(R u1 Z89 1)⟩,⟨Z989,Z5478,Z989,Z989⟩,⟨Z1931,(R Z6372 u82 82),Z1931,Z1931⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6951 u82 82),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z298,Z4807,(R Z7482 u118 118),Z298⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5712,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2116,Z6573,Z2116,Z2116⟩,⟨Z3141,(R Z7065 u122 122),Z3141,Z3141⟩⟩,⟨⟨Z529,Z5027,Z7597,Z529⟩,⟨(R u21 Z1483 21),Z6038,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2253 48),(R (R Z6754 u74 74) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3392,(R Z7165 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z677,Z5203,(R (R (R Z7760 u98 98) u118 118) u122 122),Z677⟩,⟨(R u96 Z1651 96),(R (R Z6196 u74 74) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),Z6848,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3614,(R Z7263 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,Z3862,(R (R Z7401 u82 82) u98 98),Z158⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5511,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1977,(R Z6410 u98 98),Z1977,Z1977⟩,⟨Z2840,(R Z6984 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z334,Z4867,(R (R Z7515 u82 82) u89 89),Z334⟩,⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),Z5800,(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,⟨Z2152,(R Z6609 u118 118),Z2152,Z2152⟩,⟨Z3184,(R (R Z7085 u82 82) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R Z559 u67 67),Z5071,(R Z7625 u118 118),(R Z559 u67 67)⟩,⟨(R u32 Z1522 32),(R Z6090 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6774 u118 118),Z2295,Z2295⟩,⟨Z3437,(R Z7187 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z736,Z5258,(R Z7789 u118 118),Z736⟩,⟨(R u51 Z1773 51),(R Z6249 u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2410 48),(R Z6882 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3656,Z7294,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3880,Z7422,(R Z191 u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5602,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2021,(R Z6497 u89 89),Z2021,Z2021⟩,⟨(R u51 Z3008 51),(R Z7011 u118 118),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z372,Z4932,(R Z7537 u82 82),Z372⟩,⟨(R Z1407 u89 89),Z5870,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2200,(R Z6684 u118 118),Z2200,Z2200⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7106,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z601,Z5110,(R Z7703 u89 89),Z601⟩,⟨(R u32 Z1573 32),(R Z6127 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,(R (R Z6796 u82 82) u98 98),Z2328,Z2328⟩,⟨Z3464,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z773,Z5298,(R Z7826 u118 118),Z773⟩,⟨Z1822,Z6297,Z1822,Z1822⟩,⟨(R u48 Z2465 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3701,(R (R Z7315 u82 82) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4760,Z7453,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5636,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),(R Z6535 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R Z7044 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4986,(R Z7566 u82 82),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1440 96),(R Z5976 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,(R Z6734 u82 82),Z2229,Z2229⟩,⟨Z3327,Z7137,Z3327,Z3327⟩⟩,⟨⟨Z646,Z5146,(R Z7732 u89 89),Z646⟩,⟨(R u96 Z1607 96),Z6164,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2347,Z6817,Z2347,Z2347⟩,⟨Z3521,(R (R Z7241 u74 74) u89 89),Z3521,Z3521⟩⟩,⟨⟨Z936,Z5432,Z936,Z936⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6332 u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),Z6925,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3759,(R Z7346 u89 89),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3842,(R Z7374 u122 122),(R u1 Z99 1)⟩,⟨Z1003,Z5488,Z1003,Z1003⟩,⟨Z1937,(R (R Z6384 u82 82) u118 118),Z1937,Z1937⟩,⟨Z2754,(R Z6957 u82 82),Z2754,Z2754⟩⟩,⟨⟨Z306,Z4812,(R (R Z7490 u82 82) u89 89),Z306⟩,⟨Z1309,Z5723,Z1309,Z1309⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6581 u118 118),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R Z3155 u117 117),Z7069,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z533 u9 9),Z5058,Z7603,(R Z533 u9 9)⟩,⟨Z1489,(R Z6046 u82 82),Z1489,Z1489⟩,⟨(R u48 Z2260 48),(R (R Z6759 u74 74) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3399,Z7172,Z3399,Z3399⟩⟩,⟨⟨Z695,Z5217,(R (R Z7767 u98 98) u122 122),Z695⟩,⟨(R u96 Z1655 96),(R Z6202 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),Z6854,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3618,(R (R Z7269 u74 74) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3868,(R (R Z7406 u82 82) u118 118),(R Z163 u2 2)⟩,⟨(R u21 Z1098 21),Z5541,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2004,Z6415,Z2004,Z2004⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z6990 u89 89),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4903,(R (R Z7521 u82 82) u89 89),(R Z347 u67 67)⟩,⟨Z1372,Z5814,Z1372,Z1372⟩,⟨Z2158,(R Z6620 u122 122),Z2158,Z2158⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R Z7090 u82 82) u118 118),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R Z564 u67 67),Z5083,Z7632,(R Z564 u67 67)⟩,⟨(R u32 Z1532 32),Z6100,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2306,(R Z6779 u82 82),Z2306,Z2306⟩,⟨Z3446,(R (R Z7192 u74 74) u98 98),Z3446,Z3446⟩⟩,⟨⟨Z740,Z5263,Z7796,Z740⟩,⟨Z1783,(R Z6254 u98 98),Z1783,Z1783⟩,⟨(R u112 Z2429 112),(R Z6887 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3663,Z7299,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3885,(R Z7437 u89 89),(R u65 Z227 65)⟩,⟨(R u21 Z1151 21),Z5610,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2030,(R Z6502 u89 89),Z2030,Z2030⟩,⟨Z3018,(R Z7019 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z378,Z4953,(R (R Z7543 u82 82) u122 122),Z378⟩,⟨Z1411,(R Z5887 u74 74),Z1411,Z1411⟩,⟨Z2205,(R Z6706 u122 122),Z2205,Z2205⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7121 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z616,Z5122,(R (R Z7709 u89 89) u122 122),Z616⟩,⟨(R u32 Z1578 32),Z6136,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,(R (R Z6801 u82 82) u118 118),Z2333,Z2333⟩,⟨Z3489,(R (R Z7216 u74 74) u89 89),Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5306,(R (R Z7847 u118 118) u122 122),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1844 u52 52),(R Z6309 u98 98),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2473 112),(R Z6908 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3708,(R Z7321 u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z284,Z4769,Z7459,Z284⟩,⟨(R u32 Z1216 32),Z5658,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),(R Z6542 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3077 u52 52),(R (R Z7050 u74 74) u122 122),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z478,Z4990,(R Z7581 u89 89),Z478⟩,⟨(R u96 Z1450 96),(R Z5990 u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2235,Z6739,Z2235,Z2235⟩,⟨Z3335,Z7143,Z3335,Z3335⟩⟩,⟨⟨Z651,Z5158,(R (R Z7738 u98 98) u122 122),Z651⟩,⟨(R u32 Z1629 32),(R Z6172 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),(R Z6832 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3536,(R (R Z7247 u74 74) u89 89),Z3536,Z3536⟩⟩,⟨⟨(R u51 Z945 51),Z5441,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1906,Z6344,Z1906,Z1906⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6932 u82 82),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3763,(R Z7352 u89 89),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3852,(R Z7380 u122 122),(R u1 Z103 1)⟩,⟨Z1023,Z5497,Z1023,Z1023⟩,⟨Z1954,(R Z6394 u82 82),Z1954,Z1954⟩,⟨(R u119 Z2821 119),Z6962,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z317,Z4849,(R Z7494 u82 82),Z317⟩,⟨Z1317,Z5743,Z1317,Z1317⟩,⟨Z2138,(R Z6590 u122 122),Z2138,Z2138⟩,⟨Z3163,Z7074,Z3163,Z3163⟩⟩,⟨⟨Z539,Z5063,(R Z7609 u122 122),Z539⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6062 u98 98),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z6764,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3420,(R (R Z7177 u74 74) u89 89),Z3420,Z3420⟩⟩,⟨⟨Z707,Z5237,(R Z7773 u122 122),Z707⟩,⟨Z1723,(R (R Z6222 u74 74) u122 122),Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z6861,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3633,(R (R Z7275 u74 74) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z181,Z3872,(R Z7412 u89 89),Z181⟩,⟨(R u21 Z1103 21),Z5590,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u119 Z2013 119),(R Z6430 u118 118),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2965,(R (R Z6996 u98 98) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u67 67),Z4910,(R (R (R Z7526 u82 82) u98 98) u118 118),(R Z352 u67 67)⟩,⟨Z1380,Z5845,Z1380,Z1380⟩,⟨(R (R Z2184 u74 74) u98 98),Z6626,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z3235 u55 55),(R Z7096 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z573,Z5095,(R (R (R Z7692 u89 89) u98 98) u118 118),Z573⟩,⟨(R u96 Z1548 96),Z6108,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,Z6784,Z2313,Z2313⟩,⟨Z3452,(R (R Z7197 u74 74) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z749,Z5267,Z7802,Z749⟩,⟨Z1796,Z6266,Z1796,Z1796⟩,⟨(R u112 Z2433 112),Z6892,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3670,Z7305,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4741,(R Z7443 u89 89),(R Z244 u85 85)⟩,⟨Z1180,Z5618,Z1180,Z1180⟩,⟨(R u48 Z2039 48),(R Z6506 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R Z7029 u118 118),Z3032,Z3032⟩⟩,⟨⟨Z400,Z4969,(R (R Z7549 u82 82) u122 122),Z400⟩,⟨(R u32 Z1418 32),Z5954,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2217,Z6713,Z2217,Z2217⟩,⟨Z3317,(R Z7127 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z622,Z5137,(R (R Z7715 u89 89) u122 122),Z622⟩,⟨(R u32 Z1582 32),Z6144,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,(R Z6807 u89 89),Z2339,Z2339⟩,⟨Z3496,(R Z7220 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5312,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1854 116),Z6315,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2477 112),(R (R Z6914 u74 74) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3719,Z7325,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z289,Z4779,(R Z7465 u122 122),Z289⟩,⟨(R u96 Z1229 96),Z5690,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,(R (R Z6558 u98 98) u122 122),Z2083,Z2083⟩,⟨Z3105,(R Z7054 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5003,(R Z7587 u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R u21 Z1471 21),(R Z6012 u118 118),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2239,(R Z6745 u122 122),Z2239,Z2239⟩,⟨Z3351,(R Z7149 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z665,Z5178,(R (R Z7743 u98 98) u118 118),Z665⟩,⟨(R u96 Z1643 96),(R (R Z6180 u74 74) u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),(R Z6838 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3555,(R (R (R Z7252 u74 74) u98 98) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u51 Z955 51),Z5457,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6350 u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u116 (R u114 Z2667 114) 116),Z6937,(R u116 (R u114 Z2667 114) 116),(R u116 (R u114 Z2667 114) 116)⟩,⟨Z3810,(R (R Z7357 u98 98) u118 118),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40473 ok40473)
