import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379517376979811090472) (lf 57349) (lf 57349)) (node (lf 11879686313) (lf 738668412133474318) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 13153894450) (lf 48934106488855) (lf 48934106488855)) (lf 3424553)) (node (node (lf 112711552868493) (lf 9371900865823608832078) (lf 112711552868493) (lf 112711552868493)) (node (lf 12684992669) (lf 747678909923115028) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1126010965704917042) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 963870386419851410) (lf 7305604282303086018568) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 99135754527527676485877768) (lf 129752439291926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507192107241) (lf 6715317487938654404632)) (node (node (lf 12080971941) (lf 675616913275142156) (lf 12080971941) (lf 12080971941)) (node (lf 100949364644900102929465358) (lf 1125984577426210842) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105597) (lf 7895981168451274506268))) (node (node (node (lf 1006706695) (lf 7896161319033439420456) (lf 1006706695) (lf 1006706695)) (node (lf 12685058213) (lf 891790796242960398) (lf 12685058213) (lf 12685058213)) (node (lf 5973401673) (lf 137452107808836) (lf 5973401673) (lf 5973401673)) (lf 3227973)) (node (node (lf 927828394321764490) (lf 13154394180) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819226783) (lf 1062930883168059412) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 891820486278299716) (lf 1810641) (lf 1810641)) (lf 3473789)) (node (node (lf 1269787) (lf 127552476479496) (lf 1269787) (lf 1269787)) (node (lf 8560226109437932765320) (lf 7453376400973216923670) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1666398940255895602) (lf 8855193843688383250456)) (node (node (lf 57727112224777) (lf 111060070252556) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448841) (lf 11006820388) (lf 5436448841) (lf 5436448841)) (lf 3547567) (lf 7822338307344378200092))) (node (node (node (lf 79791760605864921497911300) (lf 7822320302841473335342) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101167352037526) (lf 9224281842053018107918) (lf 101167352037526) (lf 101167352037526)) (node (lf 1794139) (lf 130855977467986) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 10403094675) (lf 7748263089678137262088) (lf 10403094675) (lf 10403094675)) (node (lf 1515697) (lf 909808496508747796) (lf 1515697) (lf 1515697)) (node (lf 16175145129) (lf 945866980341727306) (lf 16175145129) (lf 16175145129)) (lf 7895891089861657165840)) (node (node (lf 85837127663781805736230924) (lf 882780301674709000) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 51132458688581) (lf 90170288537626) (lf 51132458688581) (lf 51132458688581)) (lf 16711884985) (lf 9298059816646293913624)) (node (node (lf 11068532865974057410572) (lf 882782500697964556) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1728595) (lf 1125990074984349732) (lf 1728595) (lf 1728595)) (lf 3490065) (lf 9372080982320913285148))) (node (node (node (lf 13624254603) (lf 9298113876334496874550) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 8559964871516177481748) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 1044942872669356082) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178857)) (node (node (lf 954862087250813074) (lf 7453151213295266594824) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 47834058006599) (lf 7748371183765775745046) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574799) (lf 1126030756914577518) (lf 69826572574799) (lf 69826572574799)) (lf 7379481334988652527632)) (node (node (lf 855771900802187406) (lf 1125974681821560840) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 130306155323533) (lf 909811792090644506) (lf 130306155323533) (lf 130306155323533)) (lf 16980599005) (lf 7379409283991684235292)) (node (node (lf 97318524477583) (lf 666610818095415310) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311307530389) (lf 1071947978161668134) (lf 119311307530389) (lf 119311307530389)) (lf 3391773) (lf 7822320294045380313118)))) (node (node (node (node (lf 1204363) (lf 9297978760649094119464) (lf 1204363) (lf 1204363)) (node (lf 16174686377) (lf 747675611388231694) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 15570108466) (lf 52232641372183) (lf 52232641372183)) (lf 3277107)) (node (node (lf 918828891648401546) (lf 9371909876321398472788) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228309039) (lf 111060607123476) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 115456640434226) (lf 6376054863) (lf 6376054863)) (lf 3252619)) (node (node (lf 84628054252200188107210760) (lf 738665109035188232) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 110514274869385) (lf 882787994900512790) (lf 110514274869385) (lf 110514274869385)) (lf 132507057856689) (lf 8855139800492854706200)) (node (node (lf 1324083581899038726) (lf 675616917838544908) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 114912858300559) (lf 7305658340891777351716) (lf 114912858300559) (lf 114912858300559)) (lf 3195139) (lf 8855220867485170778140))) (node (node (node (lf 1543626759) (lf 8855401018067335692328) (lf 1543626759) (lf 1543626759)) (node (lf 1499191) (lf 1071934784022134798) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 129755660517446) (lf 5973385241) (lf 5973385241)) (lf 3211591)) (node (node (lf 1187857) (lf 966689) (lf 1187857) (lf 1187857)) (node (lf 466993) (lf 7453367392674450538516) (lf 466993) (lf 466993)) (node (lf 1908935) (lf 945863681806843972) (lf 1908935) (lf 1908935)) (lf 3383707)) (node (node (lf 10404369013426366930954) (lf 137448081276936) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1486237360290627659) (lf 891795197510860822) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16913465524) (lf 7600842268271616311320)) (node (node (lf 92919941079177) (lf 130851279847436) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 945846087204618276) (lf 7583965201) (lf 7583965201)) (lf 3293449) (lf 8855364982673246896156))) (node (node (node (lf 109962438246537) (lf 8855364992568851546158) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639543) (lf 8707908115977032499214) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 130857453863016) (lf 67626072629275) (lf 67626072629275)) (lf 3539285)) (node (node (lf 14161240211) (lf 5534662808028219293704) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 1062930883839623188) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 1126010965705277514) (lf 1941613) (lf 1941613)) (lf 7600761199080276983824)) (node (node (lf 8117288054694580748428) (lf 8781541966586139164680) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59928551661581) (lf 747682208457998362) (lf 59928551661581) (lf 59928551661581)) (lf 140204713140443) (lf 9298086838244058185752)) (node (node (lf 103915460010125) (lf 1044912087283597324) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953392339) (lf 111061815083046) (lf 120410953392339) (lf 120410953392339)) (lf 3277077) (lf 7600815249972386922526))) (node (node (node (lf 909811796654784651) (lf 8855365006862502707272) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 104466222637210) (lf 693635709831168020) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241820749) (lf 1126007667169984562) (lf 6241820749) (lf 6241820749)) (lf 3178861)) (node (node (lf 47830836387863) (lf 5682272789415183171592) (lf 47830836387863) (lf 47830836387863)) (node (lf 1468220762757849094) (lf 7231871356900223533078) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1648379043718479918) (lf 9297978747454954586128)) (node (node (lf 270353) (lf 639588116256112652) (lf 270353) (lf 270353)) (node (lf 8707854109071898132676) (lf 1071941381091901466) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69827243729007) (lf 8855148809891132719132)) (node (node (lf 1071961176664227982) (lf 7231799294908138962958) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 8560172046994641551398) (lf 14295916741) (lf 14295916741)) (lf 3522847) (lf 9371846796239801221150)))) (node (node (node (node (lf 2483101701) (lf 7896107275837910876200) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 111060204470286) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 16778215474) (lf 119311441748167) (lf 119311441748167)) (lf 3350935)) (node (node (lf 43432789811215) (lf 9372081028500401651824) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341871) (lf 130851816718356) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 127551268519986) (lf 6375989279) (lf 6375989279)) (lf 3506553)) (node (node (lf 119307280507017) (lf 7231871349203642138632) (lf 119307280507017) (lf 119307280507017)) (node (lf 128107132035269) (lf 1044917583901769750) (lf 128107132035269) (lf 128107132035269)) (lf 9445818464106941382832) (lf 7600770210677578252312)) (node (node (lf 1384489) (lf 7231862344203410636812) (lf 1384489) (lf 1384489)) (node (lf 1071971074416656582) (lf 11006263332) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3260675) (lf 7896026204447548293148))) (node (node (node (lf 4764917767) (lf 9372026945722454507560) (lf 4764917767) (lf 4764917767)) (node (lf 65424633258007) (lf 7748515294555805351950) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885015) (lf 115462277578826) (lf 16711885015) (lf 16711885015)) (lf 3342663)) (node (node (lf 79724190736521) (lf 130852689199214) (lf 79724190736521) (lf 79724190736521)) (node (lf 96718788214909369626001440) (lf 9224254823753788719124) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1630375) (lf 8560199086184591867974) (lf 1630375) (lf 1630375)) (lf 3539327)) (node (node (lf 120407060603019) (lf 945830694041829384) (lf 120407060603019) (lf 120407060603019)) (node (lf 1486237360290619402) (lf 9224281846451064619030) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 8121147447) (lf 7600878297068635340824)) (node (node (lf 128105521160357) (lf 891789696731332620) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448465) (lf 7453367401470543560740) (lf 14027448465) (lf 14027448465)) (lf 3293453) (lf 8855392004271011168284))) (node (node (node (lf 1006739467) (lf 9298113871936450363438) (lf 1006739467) (lf 1006739467)) (node (lf 12416639129) (lf 1125977980356444174) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 15838658668) (lf 121510733439131) (lf 121510733439131)) (lf 3318163)) (node (node (lf 10182836931263069331460) (lf 639585917232857096) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1459212463588810756) (lf 84672461881366) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1639371844329504812) (lf 1126015363751788626) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 6198817656675055681552)) (node (node (lf 1302559) (lf 8781559980984648679432) (lf 1302559) (lf 1302559)) (node (lf 121509793849541) (lf 115459056353306) (lf 121509793849541) (lf 121509793849541)) (lf 138555311210682) (lf 9298113859841822457880)) (node (node (lf 846773498580074636) (lf 81373390077966) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117661972979858) (lf 11141038118) (lf 117661972979858) (lf 117661972979858)) (lf 3277079) (lf 9297915704756752678942))) (node (node (node (lf 42334217674763) (lf 9298113886230101524552) (lf 42334217674763) (lf 42334217674763)) (node (lf 8389107741) (lf 738671706104954900) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1062958370958917682) (lf 6241755165) (lf 6241755165)) (lf 3211631)) (node (node (lf 10256777044238889312262) (lf 7231799291609604079624) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 14430101703) (lf 8781397859094644441110) (lf 14430101703) (lf 14430101703)) (lf 16175194287) (lf 8855337954478412857360)) (node (node (lf 1319057) (lf 6051198665889813790732) (lf 1319057) (lf 1319057)) (node (lf 8707854107422429315212) (lf 8560181047596826542106) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140204578824383) (lf 7379454319987958022172)) (node (node (lf 7583703087) (lf 675618017350172686) (lf 7583703087) (lf 7583703087)) (node (lf 119311307415701) (lf 891803993603883046) (lf 119311307415701) (lf 119311307415701)) (lf 3309861) (lf 9298113863140357341214)))) (node (node (node (node (lf 4630618117) (lf 7896134297435675148328) (lf 4630618117) (lf 4630618117)) (node (lf 31339638464533) (lf 130851414065166) (lf 31339638464533) (lf 31339638464533)) (node (lf 118761685926086) (lf 127556503011396) (lf 118761685926086) (lf 118761685926086)) (lf 3522881)) (node (node (lf 81605370723237347941498886) (lf 409633) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819325087) (lf 891794094777843732) (lf 12819325087) (lf 12819325087)) (node (lf 778273) (lf 130849803452466) (lf 778273) (lf 778273)) (lf 3375485)) (node (node (lf 7969714099905612644488) (lf 9127215112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 128106595131529) (lf 1125982378402398230) (lf 128106595131529) (lf 128106595131529)) (lf 974899) (lf 6420223625954293252120)) (node (node (lf 57727112241189) (lf 747674511876603916) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 115459727441956) (lf 1712209) (lf 1712209)) (lf 3326211) (lf 7822320292945868685340))) (node (node (node (lf 40133852274697) (lf 7896161321232462676012) (lf 40133852274697) (lf 40133852274697)) (node (lf 93696104730989123407757334) (lf 891790799464349710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 13556957258) (lf 14564368537) (lf 14564368537)) (lf 3244363)) (node (node (lf 114908697043081) (lf 6051162634893771505672) (lf 114908697043081) (lf 114908697043081)) (node (lf 2105535) (lf 891794097999233044) (lf 2105535) (lf 2105535)) (node (lf 1621361844068098088) (lf 1044943973120802886) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 6715299469142098378768)) (node (node (lf 8043492070650799079562) (lf 74774709944328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 113263389532298) (lf 9224416954439885979670) (lf 113263389532298) (lf 113263389532298)) (lf 69826975031351) (lf 7600959361861928157208)) (node (node (lf 8560118005452542083208) (lf 1071933684510507020) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16174948553) (lf 8781559996377811468324) (lf 16174948553) (lf 16174948553)) (lf 3293455) (lf 9298122869240100470812))) (node (node (node (lf 5033287691) (lf 7822347328837284118582) (lf 5033287691) (lf 5033287691)) (node (lf 16711622837) (lf 7231799298206673846292) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 16778215542) (lf 120410684874907) (lf 120410684874907)) (lf 3473761)) (node (node (lf 117108525703317) (lf 6124985639985762959368) (lf 117108525703317) (lf 117108525703317)) (node (lf 13691846853) (lf 693636813906198550) (lf 13691846853) (lf 13691846853)) (node (lf 138554573168844) (lf 1071984262582747240) (lf 138554573168844) (lf 138554573168844)) (lf 7600815242275805528080)) (node (node (lf 86441664369572614550765582) (lf 945830696458010632) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 121509793849485) (lf 10335731738) (lf 121509793849485) (lf 121509793849485)) (lf 14020102025499227422780) (lf 9298239960631389061144)) (node (node (lf 1062952877763625100) (lf 7453151216593801478158) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 46734814781461) (lf 909818389160411174) (lf 46734814781461) (lf 46734814781461)) (lf 3424537) (lf 7379517371482252951582))) (node (node (node (lf 95117487743115) (lf 9298113888429124780108) (lf 95117487743115) (lf 95117487743115)) (node (lf 16980091067) (lf 91269397528596) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 945866977925742642) (lf 16980353243) (lf 16980353243)) (lf 3342703)) (node (node (lf 819742003801809042) (lf 675614718815289352) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 57729259987013) (lf 108861718052886) (lf 57729259987013) (lf 57729259987013)) (lf 62129856913457) (lf 9298113855443775946768)) (node (node (lf 1315079681447600132) (lf 7748299120674179547148) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 43435743043599) (lf 945840592062660634) (lf 43435743043599) (lf 43435743043599)) (lf 1056893) (lf 9297915703657241051164)) (node (node (lf 7583703057) (lf 693632411296284686) (lf 7583703057) (lf 7583703057)) (node (lf 14832803989) (lf 1044926380934758438) (lf 14832803989) (lf 14832803989)) (lf 3227943) (lf 7379481348182792060968))))) (node (node (node (node (node (lf 90117) (lf 7822239234749645635624) (lf 90117) (lf 90117)) (node (lf 11879686289) (lf 747675606824828942) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 13288128562) (lf 65426781003847) (lf 65426781003847)) (lf 3522857)) (node (node (lf 112711552966797) (lf 9298239990318203011150) (lf 112711552966797) (lf 112711552966797)) (node (lf 16980091053) (lf 9932521492) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1044950569250865202) (lf 16980353229) (lf 16980353229)) (lf 3506545)) (node (node (lf 1253401) (lf 8559982879317617229832) (lf 1253401) (lf 1253401)) (node (lf 114912455614661) (lf 130851950936086) (lf 114912455614661) (lf 114912455614661)) (lf 132507192107217) (lf 7600761203478323494936)) (node (node (lf 12081004709) (lf 7231799293808627335180) (lf 12081004709) (lf 12081004709)) (node (lf 100949364644900102929432590) (lf 91270471270436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105593) (lf 7600842270470639566876))) (node (node (node (lf 1543577607) (lf 8855392010868080934952) (lf 1543577607) (lf 1543577607)) (node (lf 12685058197) (lf 909805195020877838) (lf 12685058197) (lf 12685058197)) (node (lf 5973401625) (lf 111063962566726) (lf 5973401625) (lf 5973401625)) (lf 3293509)) (node (node (lf 927837190414786698) (lf 14093533217) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 17114325167) (lf 1071938082557018132) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 7748542345840383574084) (lf 1777873) (lf 1777873)) (lf 3506557)) (node (node (lf 50029859676187) (lf 129751499767816) (lf 50029859676187) (lf 50029859676187)) (node (lf 8560262138234951729288) (lf 7748524306153106620438) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16711852213) (lf 9297915701458217795608)) (node (node (lf 89464347826477860678582280) (lf 115458116829196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965261) (lf 137449960325156) (lf 7583965261) (lf 7583965261)) (lf 3178761) (lf 9298077833243826683932))) (node (node (node (lf 79791760605869319544422404) (lf 8855337970971087274030) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 104465886920854) (lf 8560235084195285319694) (lf 104465886920854) (lf 104465886920854)) (node (lf 51133398212635) (lf 14093828178) (lf 51133398212635) (lf 51133398212635)) (lf 3424597)) (node (node (lf 14161191059) (lf 630578722541502472) (lf 14161191059) (lf 14161191059)) (node (lf 2105529) (lf 8560235087493820203028) (lf 2105529) (lf 2105529)) (node (lf 16712016073) (lf 1044946172144058442) (lf 16712016073) (lf 16712016073)) (lf 9297843639466133225488)) (node (node (lf 86322065875085) (lf 9224254817156718952456) (lf 86322065875085) (lf 86322065875085)) (node (lf 59928551710789) (lf 91269800181786) (lf 59928551710789) (lf 59928551710789)) (lf 1153058409375531192) (lf 7822347312344609701912)) (node (node (lf 97318390243469) (lf 9224254819355742208012) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033618231379) (lf 11140481062) (lf 50033618231379) (lf 50033618231379)) (lf 3522833) (lf 6420223629252828135454))) (node (node (node (lf 10403045515) (lf 9298239977124063477814) (lf 10403045515) (lf 10403045515)) (node (lf 33539064487963) (lf 675621315885056020) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126020867820175514) (lf 1062957271447273522) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3211625)) (node (node (lf 954862087519248530) (lf 7748299118475156291592) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1468220762757857351) (lf 738672810179985430) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 62129856700463) (lf 8855220860888101011472)) (node (node (lf 270367) (lf 5534662810227242549260) (lf 270367) (lf 270367)) (node (lf 121509793800333) (lf 945840589646479386) (lf 121509793800333) (lf 121509793800333)) (lf 16980598973) (lf 7600770212876601507868)) (node (node (lf 105015105872015) (lf 5682272792713718054926) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510330785989) (lf 91267384360998) (lf 121510330785989) (lf 121510330785989)) (lf 3490077) (lf 7896107270340352737310)))) (node (node (node (node (lf 1196170) (lf 9371765736944066543656) (lf 1196170) (lf 1196170)) (node (lf 16174686353) (lf 9529868302) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 15838576690) (lf 65426780905495) (lf 65426780905495)) (lf 3309875)) (node (node (lf 918828892453707914) (lf 9298239993616737894484) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228309023) (lf 115458653700116) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1126015363751493682) (lf 8523604055) (lf 8523604055)) (lf 3375481)) (node (node (lf 84628054252200188107194376) (lf 7231862342004387381256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 114912455614601) (lf 891795194289471510) (lf 114912455614601) (lf 114912455614601)) (lf 9445818464107210014928) (lf 6198817661073102192664)) (node (node (lf 1324087979945549830) (lf 84671790792716) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 114912858267791) (lf 7453232293481722200100) (lf 114912858267791) (lf 114912858267791)) (lf 3219847) (lf 9297942725255005323292))) (node (node (node (lf 2617368583) (lf 9298122875837170237480) (lf 2617368583) (lf 2617368583)) (node (lf 31339772796951) (lf 78073244827662) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973286937) (lf 130855172161606) (lf 5973286937) (lf 5973286937)) (lf 3227975)) (node (node (lf 9346855575561) (lf 1319030) (lf 9346855575561) (lf 9346855575561)) (node (lf 1056825) (lf 7748515297854340235284) (lf 1056825) (lf 1056825)) (node (lf 1908903) (lf 1071964471373447236) (lf 1908903) (lf 1908903)) (lf 3408255)) (node (node (lf 10404369013426501148682) (lf 882780298319118344) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12175256455500821782538) (lf 7748542320551616135190) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16644735156) (lf 8855220865286147522584)) (node (node (lf 97318121808009) (lf 9396207628) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448525) (lf 1071946878650040356) (lf 14027448525) (lf 14027448525)) (lf 3326217) (lf 9298086840443081441308))) (node (node (node (lf 109962438312073) (lf 9298086850338686091310) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825541145) (lf 1044913186795225102) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 15570223208) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359063)) (node (node (lf 945840594210685075) (lf 6051171642093026263048) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 46734412161093) (lf 1071938083094380564) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722466349) (lf 1044950570190569554) (lf 62129722466349) (lf 62129722466349)) (lf 7822122127965194256400)) (node (node (lf 8117414157133615939732) (lf 891787500929466376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912724082885) (lf 10335174682) (lf 114912724082885) (lf 114912724082885)) (lf 140204578660539) (lf 9371873814539030609944)) (node (node (lf 130304812884133) (lf 1071933685047869452) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410819158163) (lf 127554489745446) (lf 120410819158163) (lf 120410819158163)) (lf 3293461) (lf 7822176178857304195102))) (node (node (node (lf 1155085) (lf 9298086864632337252424) (lf 1155085) (lf 1155085)) (node (lf 4094074925) (lf 693635714394570772) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 909835981346619442) (lf 8389369941) (lf 8389369941)) (lf 3244397)) (node (node (lf 47832447000599) (lf 6124994647185017716744) (lf 47832447000599) (lf 47832447000599)) (node (lf 118211393167559) (lf 7305658333195195957270) (lf 118211393167559) (lf 118211393167559)) (lf 1648386740299874350) (lf 7600959357463881646096)) (node (node (lf 1319071) (lf 7453124193896525578252) (lf 1319071) (lf 1319071)) (node (lf 8117504253868195217548) (lf 84670314594330) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 115457138711704186634616894) (lf 9297870667660967264284)) (node (node (lf 1450033) (lf 7305586271203111387150) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 882796794349125670) (lf 117112149942421) (lf 117112149942421)) (lf 3178789) (lf 7822347315643144585246)))) (node (node (node (node (lf 4630585349) (lf 8855337967672552390696) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579221) (lf 115458251046926) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 108864805060676) (lf 119311441748119) (lf 119311441748119)) (lf 3375425)) (node (node (lf 43433863553039) (lf 675618011645919246) (lf 43433863553039) (lf 43433863553039)) (node (lf 8523341855) (lf 9933078548) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1126027458379579442) (lf 8523603999) (lf 8523603999)) (lf 3539321)) (node (node (lf 119307280490633) (lf 7305658325498614562824) (lf 119307280490633) (lf 119307280490633)) (node (lf 114912455598217) (lf 1062931982679687190) (lf 114912455598217) (lf 114912455598217)) (lf 9445818463007429755056) (lf 7822131139562495524888)) (node (node (lf 26940786663461) (lf 7453223273088327909388) (lf 26940786663461) (lf 26940786663461)) (node (lf 936862535504150670) (lf 107763145932836) (lf 936862535504150670) (lf 936862535504150670)) (lf 3285391) (lf 8855256896282189807644))) (node (node (node (lf 4765048839) (lf 9372080988917983051816) (lf 4765048839) (lf 4765048839)) (node (lf 34638307581975) (lf 8560172033800502018062) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 127556905664586) (lf 14564384921) (lf 14564384921)) (lf 3490121)) (node (node (lf 97316511015053) (lf 5239505895649074839560) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564861) (lf 7453376399873705295892) (lf 1564861) (lf 1564861)) (node (lf 130857454583974) (lf 909835984299442246) (lf 130857454583974) (lf 130857454583974)) (lf 5756068777307456864272)) (node (node (lf 120409073885339) (lf 1044909887320375304) (lf 120409073885339) (lf 120409073885339)) (node (lf 120410416455883) (lf 8560235088593331830806) (lf 120410416455883) (lf 120410416455883)) (lf 8523800663) (lf 8855256894083166552088)) (node (node (lf 128104447385737) (lf 909804095509250060) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432137) (lf 8560172045895129923620) (lf 14027432137) (lf 14027432137)) (lf 3326221) (lf 9298113862040845713436))) (node (node (node (lf 1812045835) (lf 9298122879135705120814) (lf 1812045835) (lf 1812045835)) (node (lf 16711622839) (lf 6124994653782087483412) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 137454792163436) (lf 138003542139083) (lf 138003542139083)) (lf 3375457)) (node (node (lf 10182981059645284720644) (lf 7748272096877392019464) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1459212463857246212) (lf 693636809342795798) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1639378441399271468) (lf 8781713156148537688168) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 7379409277394614468624)) (node (node (lf 17044242358287) (lf 909801899438981128) (lf 17044242358287) (lf 17044242358287)) (node (lf 130305886871749) (lf 127553684439066) (lf 130305886871749) (lf 130305886871749)) (lf 139654822838458) (lf 8855401009271242670104)) (node (node (lf 1062952877965025444) (lf 666610813532012558) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 119860996235410) (lf 137450094542886) (lf 119860996235410) (lf 119860996235410)) (lf 3293463) (lf 6420241643651337650206))) (node (node (node (lf 24740957921293) (lf 8855401035659521736776) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107381) (lf 7231862348601457147924) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 1071965570347876402) (lf 8389369885) (lf 8389369885)) (lf 3244399)) (node (node (lf 10256777044239291965446) (lf 7305586267904576503816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 117661570236615) (lf 747680009434742806) (lf 117661570236615) (lf 117661570236615)) (lf 17114718415) (lf 9298059812248247402512)) (node (node (lf 1351717) (lf 81373255860236) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 891797396534116378) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140754603163838) (lf 7600815248872875294748)) (node (node (lf 7583703085) (lf 9224047654872394416142) (lf 7583703085) (lf 7583703085)) (node (lf 14564368533) (lf 909818392113397798) (lf 14564368533) (lf 14564368533)) (lf 3326245) (lf 9298122870339612098590)))) (node (node (node (node (lf 2483200005) (lf 8855364989270316662824) (lf 2483200005) (lf 2483200005)) (node (lf 101716973625493) (lf 9530425358) (lf 101716973625493) (lf 101716973625493)) (node (lf 118761685827734) (lf 129755526299716) (lf 118761685827734) (lf 118761685827734)) (lf 3547567)) (node (node (lf 81605370723245044522893318) (lf 1318962) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 17114325179) (lf 909808493555761172) (lf 17114325179) (lf 17114325179)) (node (lf 663585) (lf 1126030756914511922) (lf 663585) (lf 663585)) (lf 3391869)) (node (node (lf 7969822190145161576596) (lf 107761266884616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 128107132035209) (lf 7305793441184017317910) (lf 128107132035209) (lf 128107132035209)) (lf 1007699) (lf 6715371531134182948888)) (node (node (lf 26940786663433) (lf 9395650572) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465225) (lf 127554355527716) (lf 5436465225) (lf 5436465225)) (lf 3350935) (lf 7896107269240841109532))) (node (node (node (lf 40134926016521) (lf 9298122878036193493036) (lf 40134926016521) (lf 40134926016521)) (node (lf 101717107859607) (lf 7748542316153569624078) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 137452510462026) (lf 16711885001) (lf 16711885001)) (lf 3293515)) (node (node (lf 7674638256168252850316) (lf 76974940848136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548473) (lf 7748542319452104507412) (lf 1548473) (lf 1548473)) (node (lf 1621357445551554600) (lf 1071965570885075014) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 7379382255796850196496)) (node (node (lf 1286173) (lf 1125974681821003784) (lf 1286173) (lf 1286173)) (node (lf 119860459298954) (lf 1062931983351250966) (lf 119860459298954) (lf 119860459298954)) (lf 2039929) (lf 7822320290746845429784)) (node (node (lf 8560118009301034123400) (lf 76973733199884) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027399313) (lf 909817292601770020) (lf 14027399313) (lf 14027399313)) (lf 3375377) (lf 9371909845535072895004))) (node (node (node (lf 5033385995) (lf 9298086854736732602422) (lf 5033385995) (lf 5033385995)) (node (lf 12416524441) (lf 7305586274501646270484) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855771) (lf 891820483057057842) (lf 138003407855771) (lf 138003407855771)) (lf 3490145)) (node (node (lf 117110136316053) (lf 81372987424776) (lf 117110136316053) (lf 117110136316053)) (node (lf 14228717765) (lf 6125057705276382412822) (lf 14228717765) (lf 14228717765)) (node (lf 138554573168812) (lf 1126027458379694184) (lf 138554573168812) (lf 138554573168812)) (lf 7895963147455695224848)) (node (node (lf 87421577519247) (lf 8781695088973470040072) (lf 87421577519247) (lf 87421577519247)) (node (lf 130305886871693) (lf 137449289236506) (lf 130305886871693) (lf 130305886871693)) (lf 114852675792889672121417788) (lf 9372080980121890029592)) (node (node (lf 61027123585063) (lf 7748299121773691174926) (lf 61027123585063) (lf 61027123585063)) (node (lf 12544200349672429731860) (lf 945847186716246054) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3522841) (lf 7600878300367170224158))) (node (node (node (lf 112709673787531) (lf 7896161339924160348238) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685058221) (lf 747678905359712276) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 1044946171204288562) (lf 14832853149) (lf 14832853149)) (lf 3375473)) (node (node (lf 963857191877664914) (lf 6125012661583527231496) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 40136939708425) (lf 111060741341206) (lf 40136939708425) (lf 40136939708425)) (lf 111225898279995991998988336) (lf 9298122862643030704144)) (node (node (lf 99517413531813) (lf 666609718583787532) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028197556239) (lf 8707908122574102265882) (lf 61028197556239) (lf 61028197556239)) (lf 1056889) (lf 9371702679952213475356)) (node (node (lf 11879702701) (lf 693632415859687438) (lf 11879702701) (lf 11879702701)) (node (lf 14295802005) (lf 1062940779444273190) (lf 14295802005) (lf 14295802005)) (lf 3260711) (lf 7822203205952626606120))))) (node (node (node (node (node (lf 90119) (lf 7896026211044618059816) (lf 90119) (lf 90119)) (node (lf 16174686381) (lf 7453232281387094294542) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 13556596786) (lf 47834326425623) (lf 47834326425623)) (lf 3457325)) (node (node (lf 774704907479523466) (lf 8855401042256591503444) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1564735) (lf 107762072190996) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1062964968028782642) (lf 14832738461) (lf 14832738461)) (lf 3539313)) (node (node (lf 13745439023113) (lf 6125057697579801018376) (lf 13745439023113) (lf 13745439023113)) (node (lf 119310502125765) (lf 10067296278) (lf 119310502125765) (lf 119310502125765)) (lf 132507192107185) (lf 7822122132363240767512)) (node (node (lf 1368103) (lf 7748308127873434304524) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 747687701452734500) (lf 114912858300615) (lf 114912858300615)) (lf 2105585) (lf 7822203199355556839452))) (node (node (node (lf 2617319431) (lf 9298113868637915480104) (lf 2617319431) (lf 2617319431)) (node (lf 12148056213) (lf 945833992576712718) (lf 12148056213) (lf 12148056213)) (node (lf 5973385289) (lf 115462009143366) (lf 5973385289) (lf 5973385289)) (lf 3342661)) (node (node (lf 927837191354318991) (lf 14093918290) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325151) (lf 81371779710996) (lf 17114325151) (lf 17114325151)) (node (lf 1153042465383121056) (lf 909834884787814468) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3539325)) (node (node (lf 32437539397643) (lf 130851011411976) (lf 32437539397643) (lf 32437539397643)) (node (lf 8560262142083443769480) (lf 8560181045397803286550) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16980287669) (lf 7895981166252251250712)) (node (node (lf 89464347826477860678565896) (lf 127552744914956) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965257) (lf 882795691481907236) (lf 7583965257) (lf 7583965257)) (lf 3211529) (lf 7822347314543632957468))) (node (node (node (lf 92369178460297) (lf 9298059828740921819182) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825655849) (lf 8781596013080202592270) (lf 3825655849) (lf 3825655849)) (node (lf 52232909840411) (lf 137453047332946) (lf 52232909840411) (lf 52232909840411)) (lf 3473749)) (node (node (lf 10403111059) (lf 9224002615577585745928) (lf 10403111059) (lf 10403111059)) (node (lf 2105521) (lf 945837293527777300) (lf 2105521) (lf 2105521)) (node (lf 136905372803273) (lf 8781713139655863271498) (lf 136905372803273) (lf 136905372803273)) (lf 6198808649475800924176)) (node (node (lf 103914386137229) (lf 7453376393276635529224) (lf 103914386137229) (lf 103914386137229)) (node (lf 42336231399437) (lf 747682203894595610) (lf 42336231399437) (lf 42336231399437)) (lf 2056315) (lf 7896134288639582126104)) (node (node (lf 130304007577765) (lf 891789699952721932) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 107763280150566) (lf 6107603027) (lf 6107603027)) (lf 3178773) (lf 6715371534432717832222))) (node (node (node (lf 13624270987) (lf 9372062982216054931510) (lf 13624270987) (lf 13624270987)) (node (lf 138001394393243) (lf 6125012668180596998164) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869909) (lf 1071964470836232242) (lf 6241869909) (lf 6241869909)) (lf 3228009)) (node (node (lf 1237015) (lf 8781316786604770230280) (lf 1237015) (lf 1237015)) (node (lf 1468216364308684806) (lf 91269531746326) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 69826438094895) (lf 9297942718657935556624)) (node (node (lf 270365) (lf 6051171644292049518604) (lf 270365) (lf 270365)) (node (lf 130305886822541) (lf 1044919782925025306) (lf 130305886822541) (lf 130305886822541)) (lf 9445872513899808129212) (lf 7822131141761518780444)) (node (node (lf 131404458745999) (lf 6124994650483552600078) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804051) (lf 1125991174495420454) (lf 14832804051) (lf 14832804051)) (lf 3359007) (lf 8855337962174994251806)))) (node (node (node (node (lf 872488965) (lf 7600959370658021179432) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 107761669537806) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 15972810802) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3359031)) (node (node (lf 1171471) (lf 9298239994716249522262) (lf 1171471) (lf 1171471)) (node (lf 8523341879) (lf 127553281785876) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1062977062656868402) (lf 6376054815) (lf 6376054815)) (lf 3449251)) (node (node (lf 84122774184073) (lf 91268592222216) (lf 84122774184073) (lf 84122774184073)) (node (lf 119310502125705) (lf 909809593067388950) (lf 119310502125705) (lf 119310502125705)) (lf 9445818464107210014896) (lf 6420178589958019465240)) (node (node (lf 1324087980348203014) (lf 693631311784656908) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 113813078204559) (lf 8781397866791225835556) (lf 113813078204559) (lf 113813078204559)) (lf 3227907) (lf 7600878299267658596380))) (node (node (node (lf 4764852231) (lf 9371909852132142661672) (lf 4764852231) (lf 4764852231)) (node (lf 30239992635415) (lf 1125977980355887118) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 13288521798) (lf 14564384981) (lf 14564384981)) (lf 3260743)) (node (node (lf 82209907429036952849072136) (lf 2105462) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 401441) (lf 8781532965983954173972) (lf 401441) (lf 401441)) (node (lf 1958087) (lf 1126007667170394180) (lf 1958087) (lf 1958087)) (lf 3473791)) (node (node (lf 87421711769739) (lf 891787497708077064) (lf 87421711769739) (lf 87421711769739)) (node (lf 1486230763086635018) (lf 8560199059796312801302) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16913170612) (lf 9297942723055982067736)) (node (node (lf 128104984289445) (lf 137448349712396) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448521) (lf 90167872733220) (lf 14027448521) (lf 14027448521)) (lf 3178765) (lf 9371873816738053865500))) (node (node (node (lf 900812294652559497) (lf 7896161322331974303790) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639157) (lf 1071934784559497230) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 137454523727976) (lf 121510733439179) (lf 121510733439179)) (lf 3424599)) (node (node (lf 1220629) (lf 6124958618387998687240) (lf 1220629) (lf 1220629)) (node (lf 11953868503918762827780) (lf 1125981278891327508) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1639378441600868428) (lf 1062964968700084306) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 8855139796094808195088)) (node (node (lf 8117414157133615939724) (lf 7748542312855034740744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 130306155323595) (lf 107762474844186) (lf 130306155323595) (lf 130306155323595)) (lf 139654890217690) (lf 7896161310237346398232)) (node (node (lf 130303739076749) (lf 1125976880844816396) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410953375891) (lf 129753513033766) (lf 120410953375891) (lf 120410953375891)) (lf 3162391) (lf 7895963155152276619294))) (node (node (node (lf 24740152582155) (lf 7896161336625625464904) (lf 24740152582155) (lf 24740152582155)) (node (lf 4094009373) (lf 6125057704176870785044) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 945864778902454322) (lf 6241820701) (lf 6241820701)) (lf 3309933)) (node (node (lf 47832447049751) (lf 82472499068936) (lf 47832447049751) (lf 47832447049751)) (node (lf 13893181639) (lf 7453232285785140805654) (lf 13893181639) (lf 13893181639)) (lf 17114734831) (lf 7822320286348798918672)) (node (node (lf 1319069) (lf 639588120819515404) (lf 1319069) (lf 1319069)) (node (lf 8707800064226900869260) (lf 1125984577425653786) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 115457138711704186097745982) (lf 9371657643955939688476)) (node (node (lf 3288719405) (lf 7453160223793056235534) (lf 3288719405) (lf 3288719405)) (node (lf 14295916693) (lf 8707755006783841157158) (lf 14295916693) (lf 14295916693)) (lf 3195173) (lf 7896161313535881281566)))) (node (node (node (node (lf 1409392645) (lf 9298059825442386935848) (lf 1409392645) (lf 1409392645)) (node (lf 33538661834773) (lf 127552879132686) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441649815) (lf 111063828348996) (lf 119311441649815) (lf 119311441649815)) (lf 3408193)) (node (node (lf 43433863667727) (lf 675618018088370190) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819325111) (lf 137448886583316) (lf 12819325111) (lf 12819325111)) (node (lf 778333) (lf 1071986461069115442) (lf 778333) (lf 778333)) (lf 3187075)) (node (node (lf 119309428007049) (lf 8781397851398063046664) (lf 119309428007049) (lf 119309428007049)) (node (lf 128107668906181) (lf 1071939182068645910) (lf 128107668906181) (lf 128107668906181)) (lf 1007735) (lf 9297870665461944008728)) (node (node (lf 31338833174565) (lf 91268860657676) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071971074416623758) (lf 108862657576996) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3293443) (lf 9297978754052024352796))) (node (node (node (lf 1122313) (lf 8043564137036567134252) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 882783600209592334) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 129755928952906) (lf 14564368585) (lf 14564368585)) (lf 3162443)) (node (node (lf 114908697059469) (lf 5460866824533992112136) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564857) (lf 7748524305053594992660) (lf 1564857) (lf 1564857)) (node (lf 1908841) (lf 945864781318471750) (lf 1908841) (lf 1908841)) (lf 5829855753602429288464)) (node (node (lf 120409073901723) (lf 1062924286098292744) (lf 120409073901723) (lf 120409073901723)) (node (lf 120410282221707) (lf 945838393039405078) (lf 120410282221707) (lf 120410282221707)) (lf 8523800631) (lf 9297978751853001097240)) (node (node (lf 8560118009301034123428) (lf 945832893065084940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948557) (lf 882795694837497892) (lf 16174948557) (lf 16174948557)) (lf 3211535) (lf 9371900838335818137628))) (node (node (node (lf 5033271307) (lf 9298239972726016966702) (lf 5033271307) (lf 5033271307)) (node (lf 12416622761) (lf 82473304375316) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139035) (lf 15972876398) (lf 138003542139035) (lf 138003542139035)) (lf 3408225)) (node (node (lf 10182981059645553156100) (lf 639585921796259848) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 117111747322053) (lf 7748326147769501958166) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507057627309) (lf 1062977063327989864) (lf 132507057627309) (lf 132507057627309)) (lf 6420223621556246741008)) (node (node (lf 34636696870935) (lf 8560235080896750436360) (lf 34636696870935) (lf 34636696870935)) (node (lf 112713566560397) (lf 129752707727386) (lf 112713566560397) (lf 112713566560397)) (lf 2072701) (lf 9298122867041077215256)) (node (node (lf 1062946280693858444) (lf 7231790287708884205582) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119861130453138) (lf 882796790993535014) (lf 119861130453138) (lf 119861130453138)) (lf 3326231) (lf 6715398556030482104350))) (node (node (node (lf 81000834017446539126980612) (lf 9298122893429356281928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685107373) (lf 7453223277486374420500) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 108859570569266) (lf 14832853205) (lf 14832853205)) (lf 3285391)) (node (node (lf 118208171548823) (lf 7453160220494521352200) (lf 118208171548823) (lf 118208171548823)) (node (lf 1646665) (lf 10066739222) (lf 1646665) (lf 1646665)) (lf 1144046262788145326) (lf 9298086833846011674640)) (node (node (lf 1315075283132653572) (lf 666609714020384780) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1695823) (lf 8707773014585280905242) (lf 1695823) (lf 1695823)) (lf 140754603065534) (lf 7822176177757792567324)) (node (node (lf 3288670225) (lf 6125012664882062114830) (lf 3288670225) (lf 3288670225)) (node (lf 14832804037) (lf 945847189132427302) (lf 14832804037) (lf 14832804037)) (lf 3162407) (lf 9298239963929923944478)))) (node (node (node (node (lf 4630683653) (lf 9298086847040151207976) (lf 4630683653) (lf 4630683653)) (node (lf 12416622757) (lf 137448483930126) (lf 12416622757) (lf 12416622757)) (node (lf 1777753) (lf 130855037943876) (lf 1777753) (lf 1777753)) (lf 3178821)) (node (node (lf 87420906365067) (lf 1056818) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819292319) (lf 945837291111596052) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 137447141720114) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3416479)) (node (node (lf 7969822190145161576584) (lf 111059801817096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 128107668906121) (lf 7748515298953851863062) (lf 128107668906121) (lf 128107668906121)) (lf 1007667) (lf 7600815246673852039192)) (node (node (lf 31338833174537) (lf 107761535320076) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965263) (lf 129753378816036) (lf 7583965263) (lf 7583965263)) (lf 3482023) (lf 8855337961075482624028))) (node (node (node (lf 40134926082057) (lf 7379517380278345973806) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015642742935) (lf 8560199055398266290190) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 127557442535506) (lf 14564270233) (lf 14564270233)) (lf 3342667)) (node (node (lf 7674638256168252833928) (lf 630578717978099720) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548465) (lf 8560199058696801173524) (lf 1548465) (lf 1548465)) (node (lf 1621361843598065704) (lf 1126008766682021958) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 7600743184681767469072)) (node (node (lf 15944730714125) (lf 7748515291257270468616) (lf 15944730714125) (lf 15944730714125)) (node (lf 119860593516682) (lf 1071939182606008342) (lf 119860593516682) (lf 119860593516682)) (lf 13872528070710259286072) (lf 7896107267041817853976)) (node (node (lf 1417261) (lf 1125976880844259340) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 945846089620799524) (lf 16174948497) (lf 16174948497)) (lf 3440913) (lf 9298239962830412316700))) (node (node (node (lf 9597722763) (lf 7896161326730020814902) (lf 9597722763) (lf 9597722763)) (node (lf 16711622825) (lf 7453160227091591118868) (lf 16711622825) (lf 16711622825)) (node (lf 138003407790235) (lf 909834881834975282) (lf 138003407790235) (lf 138003407790235)) (lf 3514795)) (node (node (lf 810733705035423890) (lf 666607514997129224) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 14228750533) (lf 738672805616582678) (lf 14228750533) (lf 14228750533)) (node (lf 138554371571884) (lf 1071986461606002796) (lf 138554371571884) (lf 138554371571884)) (lf 8855193839290336739344)) (node (node (lf 720663361889681550) (lf 1044909888260341768) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 130306155323589) (lf 882790193923768346) (lf 130306155323589) (lf 130306155323589)) (lf 14020102025498287898684) (lf 6346391615862070296604)) (node (node (lf 61026049777679) (lf 8559955861018387841038) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530437) (lf 1044926379994791974) (lf 119311307530437) (lf 119311307530437)) (lf 3244315) (lf 9297978755151535980574))) (node (node (node (lf 95118293049483) (lf 8855392031758801862734) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685058205) (lf 7231871355800711905300) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1071967769371164722) (lf 14832804045) (lf 14832804045)) (lf 3408241)) (node (node (lf 963870386017198226) (lf 84671522357256) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 57729259986953) (lf 115458787917846) (lf 57729259986953) (lf 57729259986953)) (lf 111225898279995991730552880) (lf 9298239956233342550032)) (node (node (lf 98967590600869) (lf 9224038646573628030988) (lf 98967590600869) (lf 98967590600869)) (node (lf 61028197523471) (lf 1044919783864991770) (lf 61028197523471) (lf 61028197523471)) (lf 1056881) (lf 6420241642551826022428)) (node (node (lf 11879702673) (lf 738668407570071566) (lf 11879702673) (lf 11879702673)) (node (lf 8117540287063797563540) (lf 1071947978699030566) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3309863) (lf 9297942731852075089960))))) (node (node (node (node (node (lf 141837671120900) (lf 8855256902879259574312) (lf 141837671120900) (lf 141837671120900)) (node (lf 11879653521) (lf 8781397854696597929998) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003799) (lf 14093533234) (lf 65426781003799) (lf 65426781003799)) (lf 3457327)) (node (node (lf 918820095555379338) (lf 9298122900026426048596) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228341807) (lf 108861583835156) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 1071972167417741362) (lf 6376087639) (lf 6376087639)) (lf 3539315)) (node (node (lf 84628054252200188107210772) (lf 90169080578056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 128106595147973) (lf 137449020801046) (lf 128106595147973) (lf 128106595147973)) (lf 132507057856721) (lf 7895909108658213191704)) (node (node (lf 30239724216359) (lf 8559964867118130970636) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967755) (lf 7231871364596804927524) (lf 131405666967755) (lf 131405666967755)) (lf 3162371) (lf 7895990175650529263644))) (node (node (node (lf 4764803079) (lf 9371900844932887904296) (lf 4764803079) (lf 4764803079)) (node (lf 846777897163456660) (lf 1044913185855258638) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8120901717) (lf 127556637229126) (lf 8120901717) (lf 8120901717)) (lf 3162439)) (node (node (lf 927837191354310794) (lf 15972966510) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 516129) (lf 1125981278890770452) (lf 516129) (lf 516129)) (node (lf 1958121) (lf 8781596042767016542276) (lf 1958121) (lf 1958121)) (lf 3359103)) (node (node (lf 50031738724379) (lf 9127772168) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663051) (lf 8781541974282720559126) (lf 1663051) (lf 1663051)) (lf 16913465556) (lf 7379481339386699038744)) (node (node (lf 101716168335525) (lf 129751768203276) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416017) (lf 909817289648783396) (lf 5436416017) (lf 5436416017)) (lf 3260681) (lf 7896134290838605381660))) (node (node (node (lf 109961364504713) (lf 7822347324439237607470) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825655833) (lf 945833994992893966) (lf 3825655833) (lf 3825655833)) (node (lf 50033349713947) (lf 129757942218856) (lf 50033349713947) (lf 50033349713947)) (lf 3490133)) (node (node (lf 14161207443) (lf 5460875831733246869512) (lf 14161207443) (lf 14161207443)) (node (lf 9445588753034933305504) (lf 1044916485330108436) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1117024664621220008) (lf 1071967769908330570) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 7379400270195359711248)) (node (node (lf 6936696433977169445004) (lf 8560181037701221892104) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 59928551710733) (lf 7305658335394219212826) (lf 59928551710733) (lf 59928551710733)) (lf 8523833435) (lf 8855364980474223640600)) (node (node (lf 130304007577741) (lf 945832895481266188) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 108862791794726) (lf 6107619411) (lf 6107619411)) (lf 3195157) (lf 7379454321087469649950))) (node (node (node (lf 13624369291) (lf 7822347338732888768584) (lf 13624369291) (lf 13624369291)) (node (lf 138001528610971) (lf 84672327663636) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869901) (lf 107760058925106) (lf 6241869901) (lf 6241869901)) (lf 3309929)) (node (node (lf 30238650343447) (lf 666607519560531976) (lf 30238650343447) (lf 30238650343447)) (node (lf 1468220762355195910) (lf 747680004871340054) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1648386740367253582) (lf 7379517363785671557136)) (node (node (lf 270361) (lf 78074720927756) (lf 270361) (lf 270361)) (node (lf 130306960629901) (lf 1062934181702942746) (lf 130306960629901) (lf 130306960629901)) (lf 2089087) (lf 7895918118056491204636)) (node (node (lf 1071953480082833550) (lf 675618012786769934) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330785941) (lf 7453367402570055188518) (lf 121510330785941) (lf 121510330785941)) (lf 3490079) (lf 9298059819944828796958)))) (node (node (node (node (lf 1409359877) (lf 7822320299542938452008) (lf 1409359877) (lf 1409359877)) (node (lf 1378133375436881971) (lf 108861181181966) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 103367511432038939215151126) (lf 966706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522871)) (node (node (lf 25840603766799) (lf 9372081014206750490710) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243487) (lf 129752305074196) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 1071984262045827122) (lf 8523604047) (lf 8523604047)) (lf 3473785)) (node (node (lf 119307280507029) (lf 747672308289945608) (lf 119307280507029) (lf 119307280507029)) (node (lf 128106595147913) (lf 945838390623223830) (lf 128106595147913) (lf 128106595147913)) (lf 9445818464107209818288) (lf 7379409281792660979736)) (node (node (lf 100067236446375) (lf 90169349013516) (lf 100067236446375) (lf 100067236446375)) (node (lf 131405532717199) (lf 747687706016137252) (lf 131405532717199) (lf 131405532717199)) (lf 3252619) (lf 7822239228152575868956))) (node (node (node (lf 2617434119) (lf 9298239969427482083368) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258023) (lf 7305793436785970806798) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384969) (lf 137452242026566) (lf 14564384969) (lf 14564384969)) (lf 3293511)) (node (node (lf 82209907429036952849055752) (lf 130852689133618) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1056817) (lf 882786898744475668) (lf 1056817) (lf 1056817)) (node (lf 1958055) (lf 7748542346939895201862) (lf 1958055) (lf 1958055)) (lf 3506559)) (node (node (lf 120407060603027) (lf 909801896485994504) (lf 120407060603027) (lf 120407060603027)) (node (lf 1486237360156401674) (lf 909809596020375574) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 8121147479) (lf 7379517368183718068248)) (node (node (lf 101716168319113) (lf 882782497342373900) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948559) (lf 1125990074983792676) (lf 16174948559) (lf 16174948559)) (lf 3244301) (lf 7896161312436369653788))) (node (node (node (lf 1138699) (lf 8855392014166615818286) (lf 1138699) (lf 1138699)) (node (lf 12416639145) (lf 9224443971639603740686) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 130857722298476) (lf 138003542139091) (lf 138003542139091)) (lf 3359067)) (node (node (lf 46731190542357) (lf 78074452492296) (lf 46731190542357) (lf 46731190542357)) (node (lf 1459208065542299652) (lf 6125012669280108625942) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1639378441600868396) (lf 1071972167954841682) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 9297861653864642740240)) (node (node (lf 8117414157133615890572) (lf 8560199052099731406856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912724082829) (lf 108861986488346) (lf 114912724082829) (lf 114912724082829)) (lf 139654890217658) (lf 8855392002071987912728)) (node (node (lf 130304812884109) (lf 5534689832924518449166) (lf 130304812884109) (lf 130304812884109)) (node (lf 119861130461395) (lf 130853024677926) (lf 119861130461395) (lf 119861130461395)) (lf 3211543) (lf 8855193846986918133790))) (node (node (node (lf 42332338626571) (lf 8855392028460266979400) (lf 42332338626571) (lf 42332338626571)) (node (lf 8389107757) (lf 90169885884436) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1044943972181000242) (lf 8389369933) (lf 8389369933)) (lf 3342701)) (node (node (lf 10256632915856673923078) (lf 675614714251886600) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14430052551) (lf 7748380190965030502422) (lf 14430052551) (lf 14430052551)) (lf 16175194319) (lf 7896107262643771342864)) (node (node (lf 1319065) (lf 5534689831825006821388) (lf 1319065) (lf 1319065)) (node (lf 8707854109071898132620) (lf 882790197279359002) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 115457138711701987074490430) (lf 6715371533333206204444)) (node (node (lf 3288719401) (lf 8781325797102559870990) (lf 3288719401) (lf 3288719401)) (node (lf 14564368581) (lf 8781541983078813581350) (lf 14564368581) (lf 14564368581)) (lf 3227941) (lf 8855392005370522796062)))) (node (node (node (node (lf 2483134469) (lf 7822347321140702724136) (lf 2483134469) (lf 2483134469)) (node (lf 29140480991253) (lf 129751902421006) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 115461874925636) (lf 118211661586583) (lf 118211661586583)) (lf 3473729)) (node (node (lf 81605370651179753903570950) (lf 882787998994300950) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12819325103) (lf 882786895388885012) (lf 12819325103) (lf 12819325103)) (node (lf 778329) (lf 129750291808306) (lf 778329) (lf 778329)) (lf 3219847)) (node (node (lf 6789122479188201341064) (lf 747672312853348360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 119310502109321) (lf 82471291338774) (lf 119310502109321) (lf 119310502109321)) (lf 974931) (lf 9371657641756916432920)) (node (node (lf 22542605918217) (lf 747674507313201164) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071970524325265550) (lf 111061680865316) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3318163) (lf 7600959364060951412764))) (node (node (node (lf 22541666230281) (lf 7822347323339725979692) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407855638) (lf 7748524301755060109326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 130855440597066) (lf 16711885013) (lf 16711885013)) (lf 3195211)) (node (node (lf 114908697059465) (lf 5534653800828964536328) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564849) (lf 8781541973183208931348) (lf 1564849) (lf 1564849)) (node (lf 62129453998121) (lf 8781695123058330501190) (lf 62129453998121) (lf 62129453998121)) (lf 6420151563962208682000)) (node (node (lf 120409073868947) (lf 1071931485487251464) (lf 120409073868947) (lf 120409073868947)) (node (lf 119860593524939) (lf 1044917584841736214) (lf 119860593524939) (lf 119860593524939)) (lf 7986667575) (lf 9371765728147973521432)) (node (node (lf 8560081976655523119240) (lf 1062926485121548300) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027432081) (lf 7748542328248197529636) (lf 14027432081) (lf 14027432081)) (lf 3244303) (lf 8855401011470265925660))) (node (node (node (lf 1812062219) (lf 7896107283534492270646) (lf 1812062219) (lf 1812062219)) (node (lf 12416622745) (lf 675621311321653268) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 137454926381166) (lf 138003407855819) (lf 138003407855819)) (lf 3440993)) (node (node (lf 99516339626131) (lf 5534689829625983565832) (lf 99516339626131) (lf 99516339626131)) (node (lf 116561924391109) (lf 8559982887014198624278) (lf 116561924391109) (lf 116561924391109)) (node (lf 139104127393965) (lf 9224435013918372233320) (lf 139104127393965) (lf 139104127393965)) (lf 7379454313390888255504)) (node (node (lf 34636696870927) (lf 8781596009781667708936) (lf 34636696870927) (lf 34636696870927)) (node (lf 130306960629963) (lf 130852219371546) (lf 130306960629963) (lf 130306960629963)) (lf 14020102025499227553884) (lf 9371909843336049639448)) (node (node (lf 1062952877965025420) (lf 7305577264003856629774) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1744981) (lf 891803990382493734) (lf 1744981) (lf 1744981)) (lf 3408153) (lf 7379481342685233922078))) (node (node (node (lf 81000834017453136196747268) (lf 9298239987019668127816) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12685107357) (lf 738671710668357652) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 1126008766681628722) (lf 14832853197) (lf 14832853197)) (lf 3309935)) (node (node (lf 100615985488019) (lf 7748308125674411048968) (lf 100615985488019) (lf 100615985488019)) (node (lf 44535120453701) (lf 107762206408726) (lf 44535120453701) (lf 44535120453701)) (lf 62129856946281) (lf 8855391997673941401616)) (node (node (lf 1315079681179164676) (lf 7231790286609372577804) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 61028197556295) (lf 909811795043631130) (lf 61028197556295) (lf 61028197556295)) (lf 1056895) (lf 7895963154052764991516)) (node (node (lf 7583703081) (lf 84671925010446) (lf 7583703081) (lf 7583703081)) (node (lf 121510330671253) (lf 8781695105466144456742) (lf 121510330671253) (lf 121510330671253)) (lf 3211559) (lf 6715398561528040243240)))) (node (node (node (node (lf 4630814725) (lf 9371873823335123632168) (lf 4630814725) (lf 4630814725)) (node (lf 103915996881045) (lf 882783596854001678) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 13154304068) (lf 5973401685) (lf 5973401685)) (lf 3195205)) (node (node (lf 96217938911371) (lf 2105394) (lf 96217938911371) (lf 96217938911371)) (node (lf 17114325175) (lf 1044916484390141972) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 8560181070686570725444) (lf 1810649) (lf 1810649)) (lf 3441021)) (node (node (lf 7969822190145161560200) (lf 115457848393736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560262142083443769540) (lf 882787998256103446) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 679987) (lf 7895963151853741735960)) (node (node (lf 57727112241161) (lf 108861046964236) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 130852890460196) (lf 5436465169) (lf 5436465169)) (lf 3514795) (lf 9298059818845317169180))) (node (node (node (lf 79791760533807327459983364) (lf 7600959373956556062766) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 104465954168998) (lf 909805197973864462) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711884953) (lf 129756465823826) (lf 16711884953) (lf 16711884953)) (lf 3359055)) (node (node (lf 10134659219) (lf 7231754255613330292744) (lf 10134659219) (lf 10134659219)) (node (lf 2105533) (lf 8781559987581718446100) (lf 2105533) (lf 2105533)) (node (lf 16712081641) (lf 8560235117180634153034) (lf 16712081641) (lf 16712081641)) (lf 7822104113566684741648)) (node (node (lf 85837127663781805736280084) (lf 8560172030501967134728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1679437) (lf 1125982378402955286) (lf 1679437) (lf 1679437)) (lf 16712016089) (lf 8855337958876459368472)) (node (node (lf 59926403915789) (lf 7453367388276404027404) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855378520966094717072) (lf 1071946879187402788) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3457297) (lf 9372026939125384740892))) (node (node (node (lf 10403029131) (lf 8855392018564662329398) (lf 10403029131) (lf 10403029131)) (node (lf 16711622809) (lf 7748308132271480815636) (lf 16711622809) (lf 16711622809)) (node (lf 1126020867820241098) (lf 945863679390810162) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3539297)) (node (node (lf 954848893111279762) (lf 7231790284410349322248) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1630279) (lf 7453223278585886048278) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1126029657402949740) (lf 1957999) (lf 1957999)) (lf 9297915697060171284496)) (node (node (lf 855771900802187414) (lf 1071931486024613896) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 114912724033677) (lf 891797393312727066) (lf 114912724033677) (lf 114912724033677)) (lf 16980599021) (lf 6715326497336932417564)) (node (node (lf 11142328850567662002190) (lf 8781316789903305113614) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14564368595) (lf 1062940778772709414) (lf 14564368595) (lf 14564368595)) (lf 3277083) (lf 7600959365160463040542))) (node (node (node (lf 112710479093899) (lf 9298113889528636407886) (lf 112710479093899) (lf 112710479093899)) (node (lf 16980091061) (lf 7305658332095684329492) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 111058593857586) (lf 16980353237) (lf 16980353237)) (lf 3457393)) (node (node (lf 963870386419859607) (lf 7231817306008113594376) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 57729259970569) (lf 127553416003606) (lf 57729259970569) (lf 57729259970569)) (lf 111225898279994892218925104) (lf 5829873772398985314328)) (node (node (lf 11544101029) (lf 82472767504396) (lf 11544101029) (lf 11544101029)) (node (lf 100949364644900102929465414) (lf 1062934182374506522) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2105599) (lf 7600833263271384809500)) (node (node (lf 16174686383) (lf 8781388847497343172622) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 1125991174495977510) (lf 1761367) (lf 1761367)) (lf 3326247) (lf 9371729708147047514152))))))
set_option maxRecDepth 524288 in
private def p21916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfc16c46898b06339c1734681805a1a02343c34706591a061bc82e88ceb13ec335c67f093905060b281408cc700c46d4457f8afe360a09fc165027d198638687288cbb019c6d246598852363a32bc5791b0919462be8d788c67017c323456b8aee15aa2b6c5770ad914f62bd853c815f05a405744ff8afa13fa085c167021504260b381088ab315e42ac455d8af215722abc5790aad156e2bc855a89f715f427d46118cba18ca2f3c65d0bcd161630885848bab18442ea45b38c2216ca2d5c6110b55174e32885d28b9719442e545b18ca216c22d4c6510b51181e34086068c0b1a04302464d8d1a1932321c68d0c85177e33a85de8b9319d42e446558d1219aa2d7c6890b5d194e34b86628b4b1a5c2d246178d2a1982290c6870a41127632c849c8b33195c24e45898caa12722c3c65309390ac630b82b0800f161c00345858b32001a2c1c589000d02b60b480ac82b3058c0ac43a5874a3632191c171064516060b88d888a2315f434d416d82da356a16ac3b305a902f60b880bc829705b40a540bb82e202ea0a4c16d0291051e0b68146829b05b40a6415f82d6057a287c5850a2114362c2850e8a171614286416f8b0a142a08fc16f023d04660b78118823705bc08d45758afe15d22a1c5830a8505760b5815c82c305ac0b045738afe15ca2b2c5810ac9354623d8d588cbf0a046a846018d1a180230cc2b1093a197c30c46138c260ac230dc2b10c3618620adc15b0141334602e80b10111322e6458db1193a147c6684db18a3614746444c8b8a2e146428a8c8a83d307745e341e783ce0adc0f445b780ae16da6d7c3d71b5517b667385ec8bff00cc2ff4d01805a34022c8c591000d36b66b482e49b57007c16845b98ca216e26d4c40b05d1369e0cf818a9b4b116419e4da3803e0b4a6d0c5f70c3d367e02d8449066136760c68595800e16542fe4d93802e05d2339c0331b2515a62b486890ce613aa6cdc0c502b604026ccc0310816365e1748629800e18a434b85888ce31a5c3384d9586ea0cc26c9cd2903193646114818c9a1b0be416745b782a600a404d80071a1a16da6c7c165019e092c0854d8d8afa07dc25b84fe8647080c05d43218642128c1914d8b876611dc25244fd8afa13f26c4c3bb0175053e0b6814e9b0f080c0eb4d8584e2156a6c1c2a50ae935ce21783ad094934f624e8d7302b116fe0618d3c820f12742df81068bff17fc0c54d8186aa01840434d7f81921aa22f1c6830b8319742e0414188e605042f1855c9afb0c2416c413f88e609c42ae813f0bc71a8c32e85e28bd3031c67245a18b4217a22ebc1670bad35ee06286a980be002a2ecc68d0bb1191e060800a8b7b176434685bc8b3f167c323460f8b42183a306c6a90c1935e60f884fe9aef0194005414184e205026bac0c307a135ce2f286528b7f176434686568b3b16742df4d718cf6179635485e49ac7358c32145d78216175c0a04d6f835206026b2c10d017e03f234ec31905b1170e2d085c28bc30b3c6b281748baf178434e85d68cff167433f46038b42180a6b6c067001535ae1738d6985a2359e30e86268d3707e41d484fe8be71a7434d4179803e0b4c31285f302f134b6696818a9acb17c4311c6510c45358e346869e8bb716842ed4d6182f606d26afc0590659349e2fa85a38d2a168a2ffc5ff1a4e0b9a6aec0c900c6002a6adc47b026205326acc27d02da035c097814a8d4f1a9c35486989aaf0f442304d55856a09a2386c09301221c3241fc27304d10e4e1d687df07261294199843505b90b5616a847d06d5144e2c285128fbf11d423b82dc8e531c4404787288c2b18541584393875a0e4c25247d78fbe024c04887d68fbf1f7c047883e9a9f353c1584d5382862a4a1c9c3050725202e02f80848cbf168432f47f790160a443fb4d5182da1214041814c8cb7167c32d849c9a9f184c6a6c6a90d4d352e19984608b9f1a5c2e74d49840209ec0bd81d0822f05bc08b489f86f20b922e8c89f11360b1a2c9c5d10b2618b41734d4787d20f4a08ec16f023916d62da86970c6d351604d8d3f0c55350e04d8d418bf234fe34485b68adf15dc245856e9a7b0fb41e9458b8c52162c31b832c9a6f030c69b4d3b895a31522c7c5b70b1e17e40c44d398aee15ba69bc3eb07a5193e24e864f0d52194a325c6a90c9534d633d863f8d5218fa334c6950cd134ce11281829a6317ec697c6750ba1348669082e48c5f19443174d0f9a1e0cc22c6c58d000d34b62f585f48bbb0054094c129000e34342ee4597800e16562cb85949a5733f4172459b8b3617fa694c5ff05d2349e2cd86309a4b1a5c2da4d23882e0402690c62f0ca217f231cc6890c71347e00f81788be7166c2f94d1d86aa0b7268dc053027a005403b4cef800e33bc0bc45c58d2a1712094c13d02513466019818a9a2f00ac0ee818c9a2b0be41724d13827a005406a45eb8d2a17aa2d6c6950b59182633a86089a230cbc687c0070c723436344858c9a1702c402e80a29a13007c0ba4d0799f20b3a31dc6510c75341602d83309a070ddc680c33119ff0ba467ecce70c6d33ee19782d319f318d430ec6950c3933de1f482dc99eb00bc11a818a99e705dc678c00719df17ac34a858699db006c02d81bf068e04f403b4ceb80ba002a674c34305a5339e34b862899cb105c1ea45f78d2e17da671c37705d1) (ReplayFast.packedGroup 6 0x1841c3834f0671104e20983d09db7115c72d8ed99d360cf276bc05b0d113b561ac84a49d8f39bc19e469580b21a5230cc5770c3119ae2be866a8ceb05a433a4e9580b23a52712c02f1c49175601885d48b0306a42c04e678606399a6c6c0591b19050613881409d830eac76341f183e23b02749c24f1d253b4e05f800a9a2b00b468a413f8af204fa27dc3a909f506e61fd82da836f06e416081b69b270c546c94ed18066062232bc4730cad053e140814e82d701940b54e4f84be393a2b9c29b0ae5135e24184d69d9f004c17f82d09d9b002c02380c1018a3b2e12d811a9d930be42e84ec7875a0b62339c37d03ba19ca762c40b05cd3b0e0e6817e9d83138c27e4ebf803236d22aec4730ab919ae1d4866b0a213af6030833a9c7f0e3c19e44fb83f213ea33ac1f9075219d2326c06106b60cea306c1b302fd16662498e3e846f183411b440f8b321934207458b9d5e00cc31882e485c70ddc16d82dd05ea0cfc2c582e288f711ec0a54ebb8872047a75cc47b02993ade2538574829f020c0a74eb5840602f2759c0570b090fd61f783f509493ac61a9833a9d5f00cc2c24e6586f607747324119823210cc21c83ce9d5b09ec1134eab8002054c0774ea986760eac19e4ea78abe1542752c47706dd0ebe27783af0a1d39d60098e749d4700841bd8d0e9d4318f41984e9f87ae038a74ec30505b53a6e1d58df507aa39741e94d9387ba0b6a0b8c1bf1b2505ae0b8816b071a028274cc5a3000d3a5e0e6818283b3011402583bb064507560ea82bd03b13a5601683791b2d3a4e12681809a2b0df468a4e9183f20ea427e45bd8b7a02b2747c08f051e0562746c29902c1072e1aa82d8838b072c0e282c69d17070c0e482c69d1301941c683389d0f03246034e85871e0ce22c0c58104ae06022c0c0450b0238d273ece7d1d073a0c1bd837d18d53a0e63e837918e53a06152816088f311e42b24e7f8aca14b273eca2914420ddc51145738a9615ca73dc43b086e0b6a6dbc3451b6e0b4a0a7c485029d39e60d483709cef39dc0204c6198de0bec630437182fe09ec0c0436d86e212841b64e778b56189273ac2fb059d39ce08280429ce3115c1ea4e6f885e362a736c37b066139ae31086391abd39a623b836a9ccf0d4418284a49ccb0cc42da809a9cc70be425d82e51cc318bc3334e5f89ba136c1da850e82df0ee40b745d581e60ba42ea86309cbb10b42524e5b88ae0cea72cc299026a057a712c22d1c49395e02e80b119a2021c140814a9cab10c42a14e5386a60ce226bc28309ae1592728c43f04be047a727c43f0235393622b833b00120f4a725c47b09020f4a6fac47708fa0f4a15cc2b91be9375615c8dd49bc30ae46f04dd185723742132c2b904c9362e15c8d8a9ae70ae46b9439385720e4a252c2b909490b1e15c82c69c93044471d4e47805a0b92722c33f06ea0ce2721c4bb1b4a1342720c38d067938fe149856c9c7b34bc077461989260a4c30c475f8ece039c38347018ebe03a438041398192116c09c4e3b8162011a71cc40b046a17fa71bc7cd1032024436d415b80c6056a456c1bd09a1174600f82ce80bf017c0a1808a858b050c06080e2858701841aa8338857f0de40168d2b1abd0ae616282c3057e0ae445685190ba138d60d4804a9c6706640c44e31835205fa2f0c01f0bc137ae0c88dea9c5f054c04d4e2d8332371a715c1dd00560622714c0570b2d03de07b815e9c4f17cc2c4469b80a21a6a712c5950315388e33f86ac9c4301841ad83389c3f0be41678e1d9ace0b92129c2530a8512760b4849d0b3216742ec80ad0552042a70dc149029a09f40704e1988ea118a70bc2a102c1385606383d09c27116c06483d29c2318a41724e0f83fa02f2706c025005e23ca705c377065918562f986149c130d0c169832f1c0f0f5c22083d29c0b04f403b85af0b19380e04980ac9c03031c58a4dff87ae0f426bcc0231af137f61eb83ce9bf7116c06483d49b4b06f46d24df984d2154a6fbc15f014d37d613d81fb058d37ce1da85129be30d1c1a189ae9bdf10e408d4ded840a14326f5c21103011a5601686949b8f00bc0c5490385f6240a203c4071b8d37a66a7856c836306c46f3c21d0301379618c82da9bc70f5c1e94de187a60f442088dd09bbf33c40ba4ddd8a9e0a7c2ba41d383a6021a34ac3790d29376e19f82d684870f3c1ff82db05ea36ea120c243056a090234ac69505c93766221861883a70a040e945678aaa159c2a64dd787d20b6a6dacdb505a50f9e06183e707a5375606183eb1aea0f4c16b8411060637426e9c44107fe0f526e8c44f094929f600d8a7c9b9f36d41674dcd8046003c2c84dcb876a14326e4c4f70975371e11a802f01e516ce2d986249b8b08d4017818c9b870c2416d4729832e1ca26e0c3ab05b136fe01388ea85c70ddc1714dbd88820cc26ddc03305cd36e6086804a9b6f33e41964db58c3a001a6d9c0150b2d36c6220832e9b530bf41734da5832205fa480c2ff1201363e0d4817c9b1b00b41bc8cff06593626082800f004603c469785909b0b00842cb426584ca36120d3c21d034e06026c2c267058d360e1b182dc9af3003c2cb4d5b8686004c1674d5980620b9a394c01102e91c3601185968d370084055800d0b1a16bc03a4607821a037a158c60705611a5e03180c500151a56196868d85ea)) (q (ReplayFast.packedGroup 6 0x19bc6704a51818e12c4064801d001213dc528833f18b2139e22b833d06ea0bc41e783d709cd294672d8e8906722ffc59f8b811eae2942337c457067a3aa417883cf07be3f4a267c4cf180e19bc267853a94ef2a9c28a8aa48a77030c54144cf8cde146426783430a763f3c25684b117ea2b1466780bf044a34cc27b8b35030206f4116819109a23f946e348ad9ed22a2a29dc519177a030c53b44cf8a3222b466044b98cd212e4267853b0aaa14a2456c51901862b02337c8ad1a763674337805b1ed519be25884ad003a36946438343019232645b48be11c0219bc01782350b06373c2fb84b71b8d369625884f7180e03245a580c7181e2bd41a1801d178619be01782351dc2160c33785f709a236946e35001962e145458c4fff97ca14545f14ffd96d614545b64c9b9932145464d4d9d915a2e4269dcc05115b14647f48fd5115a3ff255ac02f045a3672456c519156a016c1a1801d096214645828d3b17a213dc0178e250b0a064433788ad02fd3ff66218ffb8a3203245ac4ab5818e310a115c22b0a79296e52d80bf018e2ad252dcb230186296a7fcc51919693eee0cc802b1f753fde28c8b049feb031c5824ff39606031c6204ff18a322cba7f7c02b1d653c2e28f8f0a9fdb147c7f5c51919813fa628c8ba09fcf077404d4f5786ea3d5a7f2c6690be93f8e51280c913f13f865c28519171d3ec628c8bba940314645004ef386c23bca5bacfb116e93f7e02d8c049fbb0bfc7394fdb80b630d27ecc51918a1337e28e851919bd2b2628c8ac89faf14645fd4fd58a3230e27e9c4a51ba20f941e74fd18a32286a7e7c0c31f9b14645494fcb83423d2a7e4c51917e5282628c8a089f8f14645264fc58a3a2f4a7e1c51d15293f0628c8ac09f7f14646164fbd80ae3eee2ca8e2a9f730e2c2524ccd8a3233327dbcb4b1f6b14645ac4fb396be2dce28c8b7294d329a428c8ac49d9b3b340244fb180b62d527d7c45d06753eb628b8c7e8b6706fc029801d069204f42d982d29f570d240288db49f5300bc6da45df8bbe2d7a7d3c51714553e9628b8c749bbf00bc6ef4fa38a2e2a4a2efc0c1153104ae2ef812a9f430d3c19d4f9f845a345a7cec1bf0d35010e01882fd020a067c0214f9b893e128c1b48e569f33317c0618a969f2f067c0c44f9598f2030c54d4c839612031c62f416f8a1605bc105820900912c4658880c719053c9e58680c718f13a8602d83791e4e3a827c9cb0d017e2a6a54fcc8301862a7a6efc1991bbd2d8e5b180c9018e2b4a7c8c0c7180d3dd67ba80c70186295a7c7c0c916953dae7438b4a9a030de46804a699ed603240618a689f0f3e3c0638f869f1f2bf40618a5495872b0c06380c314c13e3657b80c7182d3e2e7c58c168af715f42bd84b89f17030c5424ac3966602fc5614cf999f234327c4c16502ce03427c3c0bf151534ae695832c9f0b00b475983790c7a357a7c1c63d1c153e0617c8c32976f007c00c899294eb29d40618bb69efb00647be4f7f80aa36d27bec2f91b9d3dee28f8a8a9ef3147c7a64f7794e626424b8c01912e13d560a98f549eeb2c3c05f8a9c8b6716cc03b4b63961e03145b14f73936a031c4c04f719e5a06647b7c5f50bd63d2a7b6c1bf19dd3dae54e80c116c53da60608b509c0b014c7024a73802e00545394a598a2e2a924b8c01d12e1263e02985849307263c00c8b9292df25bc00c801514b125be4c1801d12dd3d9e7b38019002a2ac27b3c9c3003a25f27b2c2050a25176e2ed86a49ec7068c30186849ec30d246864f5f80a2165a7adcc5f01863d6a6a2c02d1a8a0b927aec40b046217527adcba500362a5a7acc37d1eaf07742db4ef987ae3be27aac40b01e53d4e00f801d14d929be00e8a6e9ea3117419e4f4f8a32249a7a6c51918853d2e00d821702ed3d265b18f478a322de270ec2fb1c393d1628c8cca9e33009c78c4f439e3e3d066218f3f8a32301a79ec0271b9d3cce72d84571e653cee10b8cee9e73007453b4f378a3232a279ac01b155d3cce19f833d1b6a0dd41eb8d9707fe0f3a798c2f90c6218941728e451d913cbe1ef83ce824f0df46cb40d5824e0352714c02d1c513cb61168e2c9e5708b468c44079a62101a794c0b100893c9e0168eb282fb06bc10d817c9e4b015c7084f2383323462790cb15017e2a8a78fc51f1e3b145c6074e1d9c3a39d278dc5190a3a2f0278cc03111dd38067008c869e2f147c78ac51718cd39861728e611b913c160138f048bc30bfc0d085e08bdf17bc2684a358a3228d2789c51914953c3e7878f118a3214745284f0f945a14545154f0d944a3c2e28c8a469e13145c28f8a2a9e0f0fc418b82d69e0302c47804f0585f60b92781c4471dc23a82780ce3b1d973b2c0244eff89420e4277ec43d00893bee17c8e1d1d913be617d8dac9a1700246854567880a00c417444e785a6187c31086710caa139c2b384cc9a1702c468580a105430a840af4ef787b20be400e82d11ace10146ac443d822e046c21e80489deb0214044848502953bce1b384a49de3016c4fb4eef8286037a776c2f91dad3bae12b843302393ba62d485f08c33058c30c45ef8caa17ba045cd5101153b5e0188ed684ef04cc13b4ed5852a0b1a1a7c34f1da909de13b814a9dcf3aa42524ee58c4a0b420e7c1cf038e0b1a771c47508fa0cea770c05b0b093b7e17c8dba9dbb) (q (ReplayFast.packedGroup 6 0x14c6d94d059d32010238cc37b1a091b563fc86d500721c62836c7fd103a02543e8437387d20dca835c01d0b0941a66eb836aa0cf007c0bb5065867e33ea2c7c58f013122ae1bb8d2a90af0c1c16d45ff83220bd42ff47e38fc6215c07487d88fc703ac07387e29137226c28c88aaa0c7003c7674e47807a00ec35b46298c52391a80ac2d905ea162a44fc02d113d3d7e1be82e88e5300943944e63807a1afa1fbc10f07e6037a1f8c3f107ee129272ac2010375388e73d854291530be46b548a3868a33ea27ec4330235126e2a18e55086e0f4223fc47f0a9910ce219843907a1126621c9062890310b423f84a481fb0a7407e815c860303f40af42ad85c20c02153c49b055a0a9c24c84e109fa388c2b6414780c2002a096c12d02c104c62408146825f04c4097800a8d1f03241e84605805640542cdc02b1ebd14c645185171151132e18481b887cb226428c88a88493018476941f387ca0f4a0e0c0330332007c17c8efb1cc6132c1728dad0c4e18c42f586170b3605dc25e818b04d60924213858b00e2070434785310a7907060f986050381132e77d84cb1cc53b560cf82fd1c71349e1268ed497b727240cf8d2717b5120606e80e109020532831c0db0235418612b80f8a0bf127c20d46b1877a143a307c60f0d614176240814aa0b714b4293843b20b309642a15057820a003c069505587d20f4276cced90675397623a8e5ca093412416d505380aa0d141975051853a08fa827cbc3209b14645e8504b9cde0d446b9833ca0930b7473783d2a08f30740ee8bc4a08b145c4d5504380a22cfa820c1dd181940fe0a8809aa07b08940c04fdb8952312a021c00f0085340602c8d009f4301847d04f6180323d82335c1690cd519d62be86749ccb0164732416b80ca05aa69dc00f1a75326e7fe8c9a96eb3f6c5ba4581858216020a0c579028129ce00c8a729de3016477841f1873a07c27d7c0671f5d3d460338f50a07702c4024503980ae2852141c2010506075a13ac27504d140de2af854c9d9f067c7124da19b423b3a81ac19920451ca66788728a06706cc0c050318abe1372817c31d1c91369e28f8da6811700240454f0380b60ddc781502d805627aa815cb0b017e2a62814c4d909da1532813c55f09b53e9628f8fa4a01f058c0b380ee8beb17d44dd498f8032263a772ceaf1dc93a8e0d98ec29ce717f47154dc78abe13624d9c05900a226ca250c4a11cad34162238d049b4f145c807408b8c9a0d6c0e6808b1d2d336e2af854f1cbe0adc2ba4bdb803a2f6a5b6c51920212cfe2ca8d16967b157c7398ea69633157c2964a6b82a607743ea4a4b845e345a516c023020a03c24e4c0251b4d22c602d805714751c36009870c8beb064476144e780b23a8a25cc0090972007c4e484a91e8603242738a4b14d6145458c802f046a22c46498b6d0332062c2fe86230b2e17d402b8a2c9163139c53580090972007c4e48f4314962c6411a802f019212a422b88b1067a187c312838d0bee16146e38199144e015c5b24b19895212c42568be117ba409c7ff4a6b981e292e2738f43018612a44e484b9003e002428e8519163229ac5258fc31ee2336a525c02f0952007c22b88b1067a187c312838d0bee3acc7968a4a963312a425884ad17f22ff48138bfe89cf3d0c06383c1095212b44e484b9003e002459e8e0116222c5c27b851509ce2c6259ec4a9095a147428c8b3f167a2cdc813c4f709cd4096579851915cd408e6968174a043015c7dd501fa02e301a809c51918b13fd628c8b2f15823dc46614fc99f922f624e4c9c9180a3f544e4cf43019212e400f901f139212a45a5805b16fa00bc2c185f7181e404c6044b7d818e2bd24e4d01f06863d0c06184b9003e146425684a914d6016c7fa802f1c4a373c2c68583032206640cb82f50b5e17dc66c8ac712ba33b47cf8049139202c45254a6b818e03241e08ad914d63dc45be501f89622f0c80ec51909622f4280dcf43018e2bd47a19019818e3fda2f7c5ef02e9405e7bc8f1ca02b17f40c548b188ae396c19e833f1161133e11884cea02708d471648ad915a030c0648a6694d7404c06180c914d5404e5bc80c11589404680880c3018e298a808cb35017e2b12763c0570052054c76385908257015c014815302561642807caa5017e2c5a806c51719313b1e69780f29c87147c6064d3989ee390a2d0cd3902b21684358416b82d60e347638e88a01727e45b582351a2d12e678f84b8a013147c7d645618a3225621fec52b0a5215841fe50079fd631e2290c61b0a41401646e851911cd400e28c8b3c9ffb146428e8ce09fcb146459b4b819ffa146428e8b80897312e42548c0909523f7628c8c4a9f9f146428e8c589ed314645be4f579902145463f4e738a9a369614d85749b3b120c1b94d3b804639ca5fac22103052f6e0118fdc975314b42938b4984b23952458c2d305e237f2457ce550a5517d6004838d1d120cf419f83cd059e0bd417944cf95b208b45a444b9915e12b425c8c870a32333a25cc4b1115e133c27b8f4d17522f6c7ba8a9d191208d41128d33030206f40c88dc70bea185c25c48af8186133c337cfcd1505133e26788b1180d133e45884cf001212b45fa88af0cde326a5fac01d001213dc5de84e79cb60cfc2734bbd981e294628a8c109163133c7a6851d0a3200242568a511162) (ReplayFast.packedGroup 6 0xa6c16385050ae921e64aa893f0332244221cc31705b610e4023480f83ba350a405c457066d0fc61a98e5305ba0b641d683f08933095c24c47b59ba20f3a045c0610116002a3d9c02705f60ddc70847a3844a038a3d0cf5314fa2e1a3c7c0271cea004c73b4737845a2f6a38bc00f20e919ce0d9831920f9050e0a1880a8c9708bc0c5460f894e416a2c3c40b046a19ca2a3c54709d5156e08680468543396c22b833f067a0dd470f40a181420a84051445f8012421209dc0111b0901de2d6861d00ee0b4c09d8e9e88471cdc0768716881b203c40b878f10410dfe1cd82e10912059c2bc84230b0e17cc31f864b0ab60dfc2068545064e0f0422f42398a720a3412380eb0ade183c11c456f8a7215ba1bfc2e107360dfa3c7c2e116351c4e3c787af0a721ed2238c16302ce1c4a237c16902ca1b2a234c46908de11ac23687a288df11a43d0847310f111a6234846f08e21eca1c1c28f07052ece10481b4964b2c9452b4b8d83de00dc701495592162ecc0cf8b868fff3c7c4aa47f78aee37a2245c4890916207a12fc43f04be150a144c7f7051a0a243ff43019b364124180495b92b6398c376495b807600dc39d491592b62e3448a495b832e06644ad456f851a15ba149c2930ad535666868d671ab133fe67f832a87170e2c18182f2a18b0d2c25250c38a3e247a860c2c3039634741d683f4a17f06640bb4d5985f23562762c0311d8942f60328edaa1770f8c25245dd80a6177276fc1cd06c240c26b4c2f91ad23b7a7d5c0191f553e262238ea09bff0e2419c45c79bfe0b9a07cc10d01f100fe0b38169001e3e2401f85a50b8d42e623e84a48b9b168c2e6416d850205b2457d0b9120e002446f8013213622ba84fc0091a6608941f6807d01c522be255909f115e24c284fc51912b222be11281a707da22bc84f470b8e16427a483c013003e241a85cc013217242ec49880130ac142ee009909aa173237c802c0c300153cf628b88c29cdb3d3c48c48df803a004c80248b591be007400c80131169237e73688df001a25da736c015001e22fa720c0591cd904a602980330251358e0328e408a270bec79e450d8a26129c28645598ab2358c1ed442382ce108a693c2731a4d3ba61d584a49a5b018476d4b7185fa34ea1f0c3e10825240e1bd83451abd184e309818880833ba4020490192020be4481490192022dc21ddc10d077505de69681768777012c02283bb063d419e0cc822f1a5a419a6ffc3ff1bfe0b42845c343057d39161bb83431c3d188e317862305ca39141674f6387d6384a748c51d0a3232b270dcb2f082e32ca69ac3ed1c252fde70d80de8e173bac06f4613812601022f1c45707a5057e152815e8b43122c385442b84e215dc0b282b7050a184c30d8d4d0d4a15b432b84df09921432083c16708da033c08343a5874a00ec25b8f628707124c04a84e50b4107c60f88095051e2fda145c39d09c607c469a838282b30a2c2488158821300e4123842b021116f61f182dc893b00940cb822f1edd0abe74885e321150aae24e82ab055e042e2de810a9eff00647bf50b787da35d22aec2710ab942d6247839b0cb5389e0b284731c4e195a859c31505b542c629f84a4873f058c1cf80912157124469e480584be10fc08e47c588fa42aa38dc05d19a20a04043470b8a7215aa073c70b01ce1c7c076871a81cf039c07488048e171f3438580eb0f89422e1d4908aa15f2e5461481bf133d17be1398297058d0d1e00b81bf068e13dc2f74d7187ba1292078c235081603c245cc013003222e22c7c37d03ba163a5fbcd7102b12e365fb81a1171942b6118822d122d42ae1d984a4a15324e428b8930a14f24ac17c892c98c33184852c2fd05fe316a851c3b709492c96116822f14c52c6e58d8b2505fe23ca579caeb15e6100c57750a197d614645ea509f87da0f427b7cf6f031503f607e816088a7114c19d509d803e33a284dc51f1231426601780eea12f141459e4b41a1262d0284ac51f1889424e4c581bf16a9424601d80aea11f127c2a1508d986a0d1460d442388461622845c1f90159045e12b81169b83030c1f5889a8263002408680dd00fa0a040984d43805637140a98d4288eb11d41ee8fb9094a0e4c6e0411f81f6040421c811ea11302fc08680faa10f0c4416c508587d2226a187c30f0091420e7848a129137226c1e850498012028a768cd291da1226e44d904887e3226c1f8448191361202773c89b1dcd3b6644d8ed89a4f226c693504b9136412a779c89b1de53f4e44d8fd29f73226c7dc4fa191363e8276dc89b1db50d3e44d834e839f226c0e743f591360fd2745c89b1d15071644d81c49cdf226c7374e9b91363a6a733c89b1ccd0ae644d82b89bab226c6ea4de1913637826e8c89b1ba1099644d82649b17226c6c54d73913635ca1c9c89b0725129644d84a4858f226c163508186060d2c16c4e5d913601941798e5d067941fe0168e1e9c7f019471f507d82fe060416c82db09aa36de29184c68c5300b4314425180aa36da08fc251023d0bb644d80c70612105c17982ed05b637d41d583dd09490bb617682d89b2b163431c8d948ebf1d7c3c8507b9ce2115c004833ca0f30de46af507787f6379283ac1051b9a17240685073867e36d2688c1bd206111262248d109d0b0194742507186ea3662837c02d0b2d1a1e02a86869b67)))) (q (q (ReplayFast.packedGroup 6 0xb1c03282a5014d03a60b3865f0216179c07484af0afd020e58c855f0a4e096403982db0946127c041836b0536073a085c1670cbe179c07482a502be3a0411f830081d3025443786ed10da219c43888410fc215f423980e8812b11b406780950de221cc43b886910861f942bc80e9851e03a41cf40958afa042c37086eb0da60e7414780950dde059c24480e91a79042e0fb824b006e1f5c1d4810a8bcf1b1c3ce87970f361e7c3cc85738752142624484f089f71d0406788708667168427d86d7102a2044409880d08e60cca27dc5090ae60e9c2bc855d1c4e1a8433f84fb1052122440d45098db61b6428486de8b431dcc3b886c50eea1ddc3bc8489073605a42154573904a20ac40e882f08da0cca237c4890bcd115636680cf0ded0cd632b80cf11150cce244867484df1b0435986bd0d76142436140df8abe416c58c85271692097c12c854309b209bc2a8833301072c64039827b0abe149c12c82db08de073404182271aea037c060845484df09b414d84f30ae909b62af8527163209642a184a3093e416c5a484d900e640dc2b9826d066a0ccc834826e866b2c642af852704b201cc26c85430a9e416c2b985a10669179e1cd84f0866b2c642af852704b201cc26c8b490a86127c2a7903720b615cc136825f04f60b1c693829901fe074416d822508de41ec19a80cb0015168615b82748ae740dc2af854f163201cc293825908ba099416d81c708dd04ce099865e84db0d6c21f8d7508c107e60fc826c8ad715ac41088030f9603b42b9456b8b1215ac35586af0be6179c238882b10121f44836881d01da05622c4c82d1066207c418877b083e15e41ce8e268ae7209c3e587fb0706205a2b7cf1f1475023e3b186c9011e1e0a278c41f085513be2128e2688e311ac2ab442b8af211ac215446f893e128c1b544558aa2423c230443f84f60734113442b8b1217cc2ab442388ee2cf21d2c0ed03e10dfe7798d4884e70a8c15c426d848a061c1d242698abe081413282c70aa2153c2b8845504d2128c283854284d342c428742678abe153c81b8477026a1182111c6610d7a1ad404a86b681d71d7c38080ed01d61bfa039cf1f00e504de3fb826c80e7157c26d8527097e01cc2a885730a9d01ce2af852709b612fc12f807307fe088c6ba8b19044a09cc2af852709b612fc81883b504b208442648545026e0adc14d82670532143c1d790370c1e12bc256854308ee06e4230835b1d720a541ff80ff05222c3c5708b33166a2bbc5918b1d0066419a09bcb1904e6157c29384db04b20b1c2828b3d026e09a2148c41d0876108a137c4771a95088e8188b190abe149c26d847108ee09dc2a5827304c212fc03983ff076a096410884c90a8a089c111841d087e10ec73d829109be141427784af095a13c41638d2704ca0a6407f817f032206ec237845707a20dac685806b08464094137856f06fe10aa2b7c7310f1a216c42c80cf02810dfe1bf851913cd0dfe015818b0bf618241078b0d06f22c2a137c285164a0dfc0b1848d04de10ac1178b0d16160de44f3442b96522cbc1bc89f084df0a1421587ab0f5a1c0c3bf87830af215bc123826f03da353a215c42b0e921d2c32b86a70add10ae067824710fe2204423883703da10aa1bfc37f0e221d8c06787ea86ff16843b2876b0eda1d7437f876108d614e4137837e8b4316843f880cf0e29168624485790cae389c34c839b1a9a16843f44423884603b407587110e1e1bfc284871488471c042f7848d01d2108c39787310e6a15dc1cd8e268bdf1f6c3ec87dd0a1312241cd85791c4d11be23b844108c2032c1ad8d770a1217bc6548ac5003a11ba2f7c40b0baf1464636450995e62c8c52f898515aa25bc094446f948e2cd40958b78852311dc1da850f04123b0c1b5845d14f9088e58c855f0a4e136c25f905880e740c42af84db076a149c58c847108ee1294818855f09b60ed42938b190a7e01cc15e82730a1e13b42a740739632157c29384db044611c42af8527086210ec21f853f083a40c423b84db076a2c6412c84c90a8a15cc2a7827700e60b1c1d78d270bde143c14c84df08de221c4448839109a21b43a687af10f621743f6827103da11cc148446f8fee1fcc13687b90f761e6c38387810f0e1e9c3c8876704de07b4148c39b048e1862136c165019e1cf43ab87550e8a15dc2ab90b50d4501ce0f5820903fe082c23787f7052221d441d875510561bec3dc824b007a01cc13680cf0bad0a462bc85570d3e1a8435286430b3a0f6c28487070f021ddc3c3816704de092c30d82910f751426067873d0e4a1b0438f8073074e4242237c88708de222441c8821109a1d343d7857904de092c14886150cad11c612c90371d4e0a6c1399097058d088e2af84db0a4e2c6412c822308e2107449f90371d4e0a6c16385090a8524fe238841d2062157c26d83b5111f11dc25244719632089411180cd2062157c26d83b50a4e09642648545127e11dc252853f087e10c46ba85730a9e04dc2308a7d06b6137c257850509e23ae45d982c7050a0a6423887f30fef11b423587b88fe716641ed4471909a11c444387ed111220843a6883903de09bc249824b0fed1666320859f1a9a1a8c2ab87f30b32223a53ec50f056e09a209bc1370266037a2b9c55f09b615cc2768cda927f2c64111855f09b6149c12c90371d4e) (q (ReplayFast.packedGroup 6 0x61c0fa81ef08aa1ada0cec0491ca104d614c813502c1061e1238187039e1e220c3c245030e06743db87a90f7e1c242728238833b067434f86010346256c06787530eb21d1c244829e848f1ccc42f80cf0f2504fe58c855f0a4e0964039808f019a10fc26c80830a7e041c77490a3094e12a46d29037111e0d3420c8e13079a04fc0fcc1c51d59073e42780cf0e55067619a855d0eb105062be826503360594341867d0be61574145828909f60a34067846d216a1d6a09fc0e905320294034800a82670a2432b86990d42179433f819b027d03d60a0819d0f3e1b3c3de878b03f21e52047c083094e2cf4047855f0a4e2c6412c807304f61364041853f020e3ba407490a30956129c0af84c30952042406f84b509921514447854b02660e6420c841b0782384c07281cf04da0a2c144846d048e03d414683db0c9219142e1867f03361bf442a8b8d0eb10a3621484250e81091e0528246851321c444588610df207e4428424782ca11b414681f7048e1a0c2cf83db084a211414486f2851b1fd443b86fd10aa22441478091084a15dc855426d81ca132423986570d321a7c35085e50c8619fc0f5819b027e0f6c24b84250de2210c74787e4827f21f43f7885f027e1bda0f5c29904e9073e07281cf01ea0a6474682c7011a07ac13287a90f7a1efc3ce86cd0f621c242478425007611ac155426589fe19ec341867d1a9a17042f9826d08e20994145426d8d96256c05642658f821e54146848f09c215b20e7c0a50282067414586cf0f7a0a243c5419d8aae11c424a87b10f4a1e140f8876482831a6435085e50cfe05040cdc1f709fd05063d487930ed21b3409fc09102b1023e2af85271632096403984d9010614fc08380e9214612ac253815f0986042425a84c90a8a09b414a8399069a0d8459e81cf0a9604cc047813f0e2611c4350867f028209940f584ff0f7e1e4c29c87b6828311846ab8d75018e012440280eb14a904fe2af84d90a4e020c29f81071dd22c6412c80732146129c14a834d167a09b42bc84c30956042406f84c90a8a05941388657027e1a9409084611aea3ab402481c511b60a1453c819d0336186a047c55f09b2149c041853f020e3ba458c825900e6428c25381cf014a2cf4255815f098612a408480df067e06f4264814117a2023c09f812108c2355c1e08d7520222b2c55289e10d3601248568a6a811f02940478a39196632ec0ee837b0f05023e05282a5198e29341bc808e854b00cc1528a3f06ee015445586c90f521e340fc8782828305044e58999138a25b4152c1dd06fa1e0a14fc1650af2389c278842110dd09b62af85270106136429f8107094a13242af84d90a4e020c29f81071dd22c64039810901be130c12c84ab094e057c074828b095212d41cc834d167a073c2a580a504ce223442a88630fea224407685390705099e0fb826d09fe1a0c30882670513138c0498289055e281c112819713fd0a2e435885b10961bd40fc88828513138c04989de84db1bcc37d86e90dca0b840c384e317dd099e4288853108a107c01d82ac848f0e7427f41098a7e157c1bf84d8820f129c21140df8abe149c041853f096a136458c807304f60964264854501be12a425384ab0986057c211826d0a9e40dc0748133111e0e641db841b01ca099c07a8299058e07ac0848289104a20cc40a88090ef21c8c2bb8425048e20742478106851311c42ae877482131a7c35085d90cfe13fc40987210dba0424403426d896a13242a2857f04e61064252841b1c260e641db80e50cbe099e133849504da19f42f98557103a12443e8426d84da124436c8511103509b63e786510f85099e1338773101a1b6440d8817103a11cc212866a84cf09b4133882f0ffa07c43e8426d8f961fec0f8882284cf05a4238842b0d3210942f287c70ff23a3c36b40df8106157c29384c301be157c58c852704b2020c25584a702be12d426c8073099215140e7829507320edc133827302d209b440c87cd102220844158491053d09b61368489091a1f22136c26d09e2207441788150ffa41b4170828a84db200c3e587fb102e0e94411416982c605a43684267852a0e641338083094e073c2af8b190a4e0964255815f096a136403984c90a8a153c074813305120a94245856b04da15e415385390ede20042778802854f162441342a5903220b44088821105620a4153848f053f109421542958106129c2af84d9084642c4293426d906614e440442678106080e2538b3c839f157c26c857f0a9e40dc1338e151cb1057e6ee8295047d03a614b82b881bf020c2af85270a7e136405dc34d06ae1292041c55f09b22c64039827b0a4e096426485450a86097c5a4905b09461074136827301be020c1ad907b1ea2197c05d80e91a92168419984df0afe15d415b829f03a203fc073822514aa25fc09e8ad0821723a445b813d11ad03a632f8191009a03a40af8167007a042c0e782a5040612241cd842b06021bf2101c7a90406220a180c167091210ac3de885508da033c04982aa854b1edc44682038cb2176c32b41cf8dee1ec4445888510fa0e9c2bc81ce821700f4085415f8322013413783a702be1c143a787510e9a1d0c2be81cf8912389a0afc3a702d2057c3ac87530a121d1a0afc03b021712dc3ff40e98cbe03a4137873b0e821cf439f873902d215ca05dc2030176) (ReplayFast.packedGroup 6 0x28405e8e0f056e37da1cdc35121890e660328dfe870716f4252437f9d1211dc6b1436b871a0d2c179841509490d961f4803886b718f4312832f078a33a21abc4051a010d3603384591db10cd60088728855721e44aa82ab03422fa2199c029005e27d2180cccd19090b8611a8ec6857337cc7b282bd1de90abe1578017001a242a157c991002222fa156c51f16a10aae0cb8954855304ac16742a79e2e305a152c2af09a10a8e11082c6853f02c438d417580a202ac0ba4299809e33ca096c3ff1ce1037602c8596812b00b402c8094813b04342ad804b040e02740da82b504aa04b406e418b841a062a14bc06701923b6a14ad0551a8e0a4e1ff84411a010a460ee8f9f051f3504136428d825e0eea145c2fb1c210a26081804c8293392c0a442858b1a161431c86251c1109de1be866284e70ddc33141cb80620be470840a5801234740e58ee3014909c65d08519172109be007890484db015c0148e2e84cf004400b88bc84cb099c017826484cf099c4f280251191099e015802904cd09a6017802b13d9099e01088ea84cb00a401188cc84c3008c770425f8a322dda129c51916fd07fe0ff850a84a3146460f424b8332006c6788f4a848f00542c842458a322dba11cc5191949088e78a8c5e83df009411781ee820f08b408342019b9a172482b40378daa391c37080370e4d07f68238a0c83f71c2c07141f9889a12920fbc3d7007107d6294852d086e094a0f8c057142507be008819702ed03de14e80f683a707ec0fe8ef483a300c47aa41598056410a039c15900e5073e17d878e834b05cc48a41a380ae203a0cec0130a25061e0138e1c82eb00cc2c740f1805e03c20b4d0a5214d059e1c68e5c82cb00cc70e415981ca133a0a7c01904a1050605f83f6827f00ac73240e7819a039a09bc493052504ce0138da8825f030c1f0412b803e22e2094c4350f8904261b281cd02123a5a085c1d50402074a084c2dd0a4a1372083c23117d503fe0128f9681eb3f4450540ed86fa0de466240eb932e14644cc40e7803600747bb40df837e313a041c55f010503660198ed0819f15346d28550815b082c35840a5886a129204ac3791c21024e2f681748123036423d82bb1bdd023e0c88f6e80e72b3c1178ad8807b0164602403b9ba20f5201cc55f0a4e01cc01d8205007212fc1d74039963201cc01d82050abe149c12c827b058e02446938299053640dc134803d00720ef425f850f0a86097c5a484af093e3584047843f00963ad201ec55f0a4e00ec262905a807301cc01d84d505ae2c6413d855f0a4e096410282c701220a6c81b844104c2020c13484c90a8a00f405280ad012a12bc256854304be2d246b0849f083a039c02680ff011e05a4206843f04ee25bc2d0810b0daa00e40678e3720da024c23786d6819f273c4f5896313ca04a44f14039901a1b6401c871c815b157c29384bf007502462af854f0ae20242041c2a3052e153a01ec0730076135458c827b0abe149c12c8205058e09a42648545012a137c28085710a9e40dc13084af0a86097c5a4849f083a03fc047843f04ee11a401e895b015a0a440418599026e3e8c1ed40ad815a1104572819f004a261c2ee8ad6815b29840cf8a52807b06442af8527007602542808b1900e609ec12c8205058e15c412f804d04d2150c24f90371692153c04784d505ae10fc45a827701fe12b42208261015a002424d803d11f2235c47888f702160f6438940ad80e62c6413d855f0a4e096401d8205058e02542b8854f04d214042a1849f206e2d24047819104be013426a82d7087e22d407f80a5095a11041308339007a23d446488e91d4223ca01ec1910a4e097c02680a5007a235428c88d0812b01cc01d8b190abe149c12c8205012312fc28784a30a8500f60c8804d044604ac3f1803d120223fa047c27b044a35d40e88e2108c100f601e87e2810709ec0758d511d7201f4005403b963201cc2af852704b213242a284d9010612d429f81071dd2042406f84a9094e12ac261815f011e153c2bf82730aea129485182850732025420c841b0782384c072865f01ea04cc0b28091019a033c0ce8223015a050432b82a9048a1a8401d86b8815b0a2c38a8759027e1cb2048c46d015a0a2c07683db0c8219142f2867f03361fd4431815901221bf2076c497084a1f9c43b81f1108902b62368165028209c432b82450ab21a6424b84250bca1b9c3ec8e8f107902562af8b190a4e096404184ab094e057c26c81070a7e023c25285510732153c2ba82b7050a01cc13d8ee904e6428c779857f098612a408480df096a13242a28095033a08940e84095814a04bc0568167049603b40a0828b05120a34067809504ce00f437e8301111905062bc82710cae1a84352867f0c36066c0f781f50dc503b607580f4815b088c05680ec825f04bc32f40ad815a07d401d86a108e2157438240ed85161c543ac87350eaa1cb4076813f892207c2056c26f0d82107c35f408f8abe2c64293825900e6023c066813f053607e201dc59d0cfe02b40cd803b0e7d04fe09f8b190abe149c12c8073011e033426c80830a7e041c77490a30956129c0af84c30212037c25a9037033a05041cc84a4828303340a7825901d209ec2648545030e07dc0cd81410d0a19f404686030be604d4111824b044e05cc0d2895b007a00dc23886f2830f))) (q (ReplayFast.packedGroup 6 0x3024623854d842e3db21c3c3870a6f266c279c51913550e1e04881231e3e014c00b80650066165c2fe84f30066305c1c38457029113ce029801700ca00cc7998f40870f30646008f2d04962bdc7698a84867707dc547428985ea0a22096c4571cb60dcc1214091825a0cec09184f30a9a02440198387133626944d184571a6e092c4b94387802e0244757863105be061429b8457048612cc1b983dd070d153604880331802144c0da8c1889e7048c0969045002e13cc0cc80330122145c0c58c0e88fb15444d1412d825a03d20bac517137504b619d8123025a153423e84a702ea154622b81e88a9b048c19d812d08fa024484d84a70276390a23ec69d1bca3c7c23e8373134511f600b84a706e6301c621852f18810dce1a5847d06a60dca096c0911802144c28f84a7182e00cc0c281fd183a2ad41be8f8d025a365a0bac91f032e05d2299c0090a6505d64d181751881152e00f8033032e3c1417d86128a87332c170c40b05c101de03b8cee8a73129c667433b86763c7c0918091003e14dc22b80330a66002406382a1067a312c8388afe8a6f268c6038c43142630f411781990c0914ce73885e307fe0f5c299433b867603d2299cd970a6636d219dcf1f0246007c048906f0bfa0b24253850908ae0cec0048148867700cc73885e307fe0f5c6cb833b0a670dd419f880a8a13301c6218a4b188113ce28f8c0884f309e46244077842201da26fc1f71b69105604080a08733105408880fa82473c7c091416786fe0e3474481671cce0bca085cfc7145102960cc802b2042165c62a8c0d0bfa192a048c05300ae259a044c35507320292026c35505ae01846c080890122042c026439386aa0b0c75e839305b111fe2538cba875f32ec28c8c728757129c615439f944224b402b813a8247048c7a042ab803e3d6a13cc05708e5071e2af903109b2071c1d741238246115c2f48d63095212b40c285bf03d209e47d082c10012013c73885e308de0bbc1eb84a505e20cdc19f83b7087e099445a81850b0a160c31285f71b4607f415581888583115c13c833d1d520bc47e9427988223cba091c4570b7e07a40918d2d018e0b04284827918e62adc5938f71196d09e622b81e902463af4030833d0b7e048427985530a9a0d3c13c83df079e10c42958d55044d0b0622b81e902463af41ac80611d520cf4326834f04ab16fc1ef853f079e149c2958d730ac6089c16082550a1a131a19dc057005636d20f4c39f0571048e22b81850246002419e8149096613cc2a69037067505262538b3d067615442a6829b1d6d048e22b85bf030a39c42f183d7085a048c26f8c2b070e02ec6098c29133e16cc543412388ae16fc09081491db642f40c284a703ce30ac0f48b3d024615fc7468552870f115c405838709e611fa0eac3ab08361ed2091c1d50245137e26f84b28a5f08bc0ac413b832e04ec7394513803e005c4ce4123a15e1df441a81230fa514462eb8cb48a13137c28443c786ee365c1e38d0e8a1306142594501888217a227fc3ed007113ee0638cea89e30fa46e1410fa0aa043c6a344ef8b7e043c85b44e586ee12da271c4d908824192270c0551315135617d84c489a300cc01388fa899f0cfc67b414587f606e416e814185ea0cfc695410f87fe1104681407f83720fec05f800b01c20b741d98325093e043c0a08bf7028a01fa1adc34306b5133676486210c720ddc70580051df513166d682e507ae18ac1e986391b79130e6738f04896f365c6e98d0e84030f5c10043e7889e0f9a24bc2f91d89125600881a1004233ca1f7c2db07de3c02249c2fd06ee3982248ceaf1f0506d60cc818b8b2e33cc2fe818a813b06d404e448f87d241546a383a708c512361a19078891715a42fc448985fe00946e7430985ea40ea14ec02b01b9093e1a28ebe81c3043476980bf07f60b7430380e104fa01fa11fc309040d01ee03d855a84370df40ee80d8836b156c0da8db8840f156c6dc821b036b081c12781b48437002c04ec09d01f105f600e8ee482633594844829d047e086c098817c890b0bec6d540e9835238c4074818e88f70f5c6b540f1820a03c2239c02b167d11c66d089c884bf097c5b0446f889e07ca235c2f921150e9618b83a488d30fa467b82db067e0bd445541cb803a072a230c2f51bad115629b85330a5e219219dc33b1d52367221fcecb008d0eae1d590b880ff121403f814c886f1954266442988522f8a21ac217150110ae0cc8c4a885314745ff44238a3a2c1a20fc0331a52346220ec21707da299a07dc0fd01f503fe01982fd1a4203fa180cf1f09720c0220cca8b00362e62206c05b20d50c0e063841705e60c0c85d83d087ef0fbc68e4387866e0e1c25243e3871212921edc0a519d50e0e1ed838283d301940f48a0e87c3031c69143db87ba0c1416b4383a1020e0a1e6c0c7023d0f1623e8d7084b309ec2a182bb04b239fa13dc52b04f6149a13fc4d70aca09fc0c1427b84fe15920ebc27b03ad0ae61f483ce841737cc10582b8877b0ecc18f4205840a131a175c3bd08220e6c1c282eb21760b5a1dec411073642040fc8336877703241a6416b846205aa1d3cba9090633da1b5c3e31b0505ae51685cd1a75059e84080651ac60e34744816b02ce1174161836b1b8602f21d2c31309490c1e1838dd684eb0a6c13a439f88be33dc8258dd6817b) (q (ReplayFast.packedGroup 6 0xc3e1878f4081ff30f46038179188503660cc80331c6603fc06c85fd123e0ffc2dc903f21110c3e784804d014a3e2480440a5861e0294786430f809a0294458830f0056301c0da8c3c861f22c46128c31058600ac2c18d2503ba0dec09d8fbd0132247c0c8825581520c3a052c0a51e11080e0269008814b01341018fa504aa015c01585850c7a1c6402b84ad014a312218ec519198509566199021095a30da101c4a91f4905e60cc864a82b33eec63d8a4b1985052628c8cc680ef01dc00341239446044e28c8a3e822304ec63e40cd87ae023e01c8c3e80cf115c0048e5b067a0dcc1a883cf1ae60b6a026c271022611747a88faf02220cfc033838d06ea03340268f1f184a00cc09181f106aa1a5c60b8afd1df6061c1168c3d123e33ac058831d115a023c024412380ce044c7a8838d08ba3ebc0888f1f184a00cc1c480cd00ca268c00b8123182e3ac461f8697037e2bf41169035204630f40cb83f51bca247a091c06702263d441c6845d1f5e044478f8c2500660cfc1ba806505923bec0bc41138246019c08984571ac638fc0c2841f03e1048e0898067217a019422b8ea91cb603340268f1f0246031c4568ad1169a3dc41e2839b21662d4a091c0670226115c6b18e3f030a0b2425980650291044e066804d0559033678f80cd0405019e02680671e8634b406481230226048c7a180671a5a013406480611cb60d5412280671e860ccc0ac81231a5a013422b80c900c2396c19e8375067e007c83f8f691e86019c0308e5b06b2115c12a8ee686670184160415982463d0c0338d2d009a03245b9412380ce01847a18e5b06aa34b406484570c9a013478f818516c63f8c5b38b5d05560ccc25c8b5f05422d942538b690b0e2daa033cf1f00ce033422e8f511f5e04447a640cd88ba3d447d78111180d019e02680671e3e080c7a3845703d22d32033cf1f0592007c09180cd1ea23ebc22e80670222284c60389a315fa08b42cd85fd1c5a05e2088c0c91d3503360268f1f019a00cc10181111e8d044e28c89fa8223007c4c589f700a214cc79940cd8246007c026811115a2044c4c580cd13ed0446091801f009a2634569811113f2166c2fe900a8247007c78f8123006605647a88faf08ba019c0628375067e3a6c70f82c902f3052461e4159809a3c7c101815916a2115c06383d307ae262c20e8b4116aa0d240bc41598406048c00f804d1e3e3d1c22b80c707aa0f4c1ff83d71ad205645a94203809a2d2a0acc4570405048e78f8123018a11747a88faf1d36007c5098c25134612b46208159095230f20acc0511f75048e78f804d0246031c7a4412396a22d3c22b8ce482272d3c2568b5682232d7c2568b68819b08b40ac4091803e005c4d7404d830a048c16f8091019a07c4229847d012203340f88f1f02460484026811107ee305a088c06102223b4c1f180330226247c17d86230bfa30f47968afc822701847698033024233ac089834f1a163ca417a83750322188c2f88d09038230f2088c06100660f6c60b856900c2048467580cb1c92044417a8f290c4606442b243e387c60f6c79b43e380c200cc1f88ed307c615840cb82fb0c4617f47958afc87e30184019812107e215a62b0819705f6188c2b2c5f11e962a2a23ec091019a07c409182df030a407c229c4571c7e107e259825580c2115c19e864d0946127c12a43f199d640bc065404d803e006c008804d07b62aaa1f1c31d069f044c71d4249846a102c20f41f180c207c41a7833883e301841f1834f08a503360668f1f01220184091847d03e2030c76d41f18246024478f80cd08fa04840f8801f0022013660b8249123e039402641f187e207c40198565036a290a2b2c47d0ada09221f8c39307e2142600f8c1688fb018401985090aca396c1aa8569003e11f22b4cedb018e00cc2b4856b146627a47b889d48ad73ccc15090388ad300cc02b8f3304a11596284803303e21576545824b1879150e4ed824b148514261c98509003e155a284c06105be0fc422b833d1d52129c1ca43f1806607c42cb85fd1e1a0ec625385088587129c62040cd9e3e02440308123024215942ae80cd0ad2030c05f8f750a86289462f856d009a0044498404d80c20d5416183f11d7a114c78383a5094a0ec4026455d8aca3c7c0488061024615ac2ae8e5b06aa30022aec55d0246024478f85650ad615cc8608f5a8ae715ac2b990c1190515760488f1f1a5a106478f80911a5a048c2b2856b0aba15ce2b690c1146115b61708c428abb02446968f1f0aba2bf22b5c0610066007c2b58543054230222a1c01f006607c47578f311486150c588456b80c200cc69681f1151630f48358f308acb3c7c04883930aca03342b58f991a5a317a2b5c565019a3c7c091801f0ad2030c2b58f748ad33c7c2b480908ad728941708c888ad334b4603424984922bf22b2c09107263c7c09185650ad2006c7ad8d2d155515a62538565072615a450f8f5918c915a62b28393190634b460b4565894e159400f8061006615a47998057141515a65128f59190d159657a855d9f22051a2acca2b1eb232621edc2c31d820f6a2abc01b1509154e8108b0288fb28345428c1900ae092a1c3c01f180104b66858cea81230e1c048847d208a02460918091070e3c7c029801700ca3abc318812d1e8105c62a98199049605c46054553802e) (ReplayFast.packedGroup 6 0x1312089ca23009a044a0b0c9cf13a63cb44ee411f93b227b451e8f71144503ee20b83d101f6047c75d82b502c109e64eb8dc1145d08de20b90b6834b14644f8406980d203d2088ca2b144e279c0cc802f013b165467a407b8b7e0a4c85b4069813a01a403d81111b82004400f891a822301a404e801b0022236a07cc3eb1baa0d7c6f0409d813a01a402b802b00f601342c28631022203e40d2823708a61a0211bc02b0b0617dc11b81970c9616942c286310a9632941f583d107fe04cc661423780560f6c01585830bee253c0cc864b12a5069602b802b0b0617dc2d285850c6201346e081a5032e152c32583db194906960158057009a0f6c01580570b0617dc25389511496254a07cc11100d203e40d2802b00ae08da0d2c0570056160c2fb8279073e12b40c281a50c96257a1cfc0570056160c2fb8fbb1496257213cc0570056160c2fb89470332192c4a540f98222015c03480f9095200ac2c185f7032e192c09d847e81f3015c254802b0b0617dc2538949149603e2088c09d00d201ec026811100ae00ac2c185f70b4a16143188dc104f2152c1ed8c5c84f3015c01583db125d0706254892c81fb047c1e8409d813a01a407e80570056070411bc1970315070602b802b0a32257412588e681fb015c01580fd00f60f6c088c111038212b4601421b981e33d457a41c180ae04ec6064111813a01a40888937095a24b2088c0571f7624ca07ec04d013a015c015831d180902760348057005601ec026809d02220f6c07e4111813a01ec1fb8110829338ac10d85fd07fe18ec1ea84411c81044603484a700ae0134088804d125d0276034809d0952129c02b851901f103f602b84a701fa254c09d814881fb00ac2c185f71496052204ec4a9094e027207cc94b027632ea04ec069073e31ca034c057005601ec090804d0382107c03483e704f2007c11b80fd06f2027428c80f907d634dc1e8844107fe33fc1d28dda81f30de42b68b1e813b0f9c0c2812f01f20274252820702a20bd418981fd1a8903f6026807b0382107c0348279046e007c07e85191b8200ac58f815305220eac2568caa875708b423e8c9e81fb0f9c090818501fa04bc25282070626304a11bc01f02420eac1bc82370a32154c2b6c153045a114c2ea45539b822c7a1d5c01f0a3212a42b64279883e015c015807b07b6013403d81c1083e01a41d581210a3215cc2a984ad04f1154e02b802b0b0617dc2bb427980ae00ac2c185f70aa608b479682788aa7154c57f4577984e3cb457c457381fa30b21d5c05700560f6c0908237075515b66e08ca080d30704034851900ae00ac2b24569950e12b45484533950a0bb454340698a66006c00f81c100f60484026851900d22aba148c37b052114ce20f81c100ae00ac03d853307b614642b480570056160c2fb856d0ad63cb41258a628adb00ac2c185f71f763e7c59b456980ae3fbc28c863d005615a42b5824b157212b4565456b997212b466c45699f7639042808cb88acb312c1258a928a6700ac02b83db0a650eae02b802b0b0617dc2b28f9f09520eaa2b2c565094e2c0a2b2c02b00ae160c2fb8a4b160914ce25483ab0056015c2c185f7149630b223ecf2d0bfa174c079845387fe42da1e2c0570056160c2fb83c505c23cb466143c5965a2cbc1178f22863b160c2fb831d0332192c1258ac0875b3fc47ac82e1078905e66598179196102761f38185025e3b4c07c809d094a3a041d683b91c2e13d220fc1c107e301347ea43c5894e331a0e0c3c500f601341f881c1003e370460041c1809a01ec1e283f1083a107c604809318020fac69b829307a1024e0cc837905f20704049889e883f048411b8af51eb2129c606441d809a30121f8c3f100ae00ac1ed8c048833102c11a85d481f3061407c83a5040d03e616f818521123b4c07c828d07fe027411485fe80d31a746fa8d93001612941af806887ef0de402b802b096d0f6e1bc84b6878b0f1400f807b07b60fc41f18c0087e3006c54143e387d6370a1edc3c50036007c03d8c5b1b822a621e2c30f1806015c01585830bee302471984ad208103f620b810d01fa0ea620b908887130fa46f2430f8952300a11bc3e71da604bc03484a5063602e42ad41a3895231aa03dc07b03463c32101c3771489068e03d8f0881c30de40a240d982a63d7203dc203061e004448f804d061e080c0d1801f182e30c411b8379002e000c0908419134601ec62084a701c2310a03dc1dd05222bf400580d900f630f211bc30f0406007c60b8c2509961062070c379083230f40cc824901c22bf20d1c30f0406068c11b804d18f20de40018001069f051420c41a38406068c11fc4ad18d9068e026830f040608dc0088931024230c40c28419034608fc6208c31000207741bd8afd04da34fc69285f90c6e38cc6af833f0d3a30f211fc00b00d201ec11f8cb4834704840708c4106f6068c57e4237803e317a101c51f061e0d3c101844706ae145c11b8011003604845528b0501c2249a1b9c22f00362af452e81d19e5a34c40e8435986fa0a4203dc69d063201ea1a7c34f095a3e921a7c30f0406390c0abc51f02ad08de00f8f1682af111c00880170006000438c81dd06f604fc31b815302ae34942fb8671013238ac68b84e9075206540c980af0a2e08dc2dd434183ba124472084e901320d041a184450cd5))))) (q (q (q (ReplayFast.packedGroup 6 0x11c7db80930246166c2fe802b026e03fc60c81990c96307a07fc59b0bfa01440158fb7068a36d41eb8e130a3e03fa0a4c039185104de0498251009a011c7db80930246014401585850c4a15141a285d11b6a0f5c70981370a62109401585850c7a0de474a82f70656121c1e18465089622943274137808e3edc1a28db507ae384c049851f073d048e69a8fec814b0294049811f8a3225ea052c093009a3f0404980a500a200ac28c8564814b024c0238fb709522a1c74a83ff1bf63dea049c0471f6e024c35480a482170cfc2028d8c814b005c4cd40939416024c02680471f6e301478e8c0b180e384c02c802b07d20a14600409b86f6110468740938136011c7db8093144e3c245128e1307ae37ec1ff845b167a12b41b28a211ad2287a049c41d0136011c7db8f1d1812029460384ad06ca30040498c028137129c04d841d008e3edc1878a0b1e3a30346058c071bf605241ff81971b1a246419f83430d3a300204dc0471f6e1074253809a817f00e42af82d509b1026e04d8fa700d2289204dc30f013602960348c068137303c2018d010133110459e406988b62cf2025cfad18f1011e0268069013602941e080c70186026405f804b0006007c00d810b008e05844ea85fd19ee0fa4317863b02230cfc081cdb10485011e008801b000600cc1bc811116da08b40a980d91e5a17f431785b90ba6227c04b8eab05ea02a4081804711cd04461bc8ac301b22b1a085c01b023e0dcc560404b8066044402d804b036a2852025c03300b6165c2fe810b012a0bd4019805b0b06173c7f282e1045a054c71290990322065c081804b12b904460bc811e817f02fc00d8f9513a62a7c7ba83790332092455240bf980a016c088803300b6165c2fe812316220b84648409980d20294061809b009a02fc04c801f003600440578137118e275427889d6826f030c1e08b6d052215a2057cab311c213c455440998186031c04c811f00b63c4c0cc8e250349026606180c70056015c05785970bfa0264085c24b1e5a295204cc5190a8a02642b540bf80d2029406183c10136013405f801b1f2a274c54c8a9f1eea066409b84ad154502fe06180c7017e047c02d8110817f031c01580570b2e17f4602810b017e048e0cc821a817f31bc2568c8e814b026c034804d017e029480f8f0b0246004400d901f0066016c1bc851f02ae2db411681531e5a03642fe862f0b72174c44f80971d560bd40548103008e25620abc379158603646654123a03e00cc02d8123036a147c521412380b600cc2cb85fd203e3e240ac40a5809a01a404d80bf00b60294000801f0022048c0ab8a37144a150c51884cb11a5055e7848123814a004400d801f009a01a404d80bf0242048c28f8b6d01ca0a440658ff9095a255c2658ca68247029400d804d00d2026c05f8123153e3dd40cc8137047e321a09bc37b03ba0a3c7154123814a006c0268069013602fc0ab81230332068c0a9813718ea12b464c41a3a05612b47904123814a0134034809b017e055c28b812282b33d141258f2d1f0d048e04d8123095a32e2091c09b19b1042e02d802b0b0a18f438c8fbb06f607742db8b10817f048c085856f003605640d18cbf157602fc5958cc1045a07420d1c01b0a3e0562085c123180a042c0bcc03300ae0f1405f831c8247048c00d8179003e006c008851f157632bc65184cb129905e6511815998f63e547c9819902a631fc09bc40719e9048e60280af0217147c51d40af8056015c2cb85fd015e30dc2568178815f00ac02b85970bfa056204dc069009a0d5c1e080c70186129c091809b015e007c00d80110216066c09b89d08337030c556838911c904de1488b6c82170b7c02d8f5b1cfa274c52b8aa311ba0c6416c81dd067e09b42da8e0a815f026c091806906ae129c063804d015e04dc08583c1018e030c25381370066016c00385c50b2e182c757863106ee1244671858b1a1e0e841ff84210882111422183cf07ae066c116866313c2085c06a820e833722544498519081d04de019805b0b06173c25a8545012a026417a9003045a054c71290990322065c081804b124902be02d82df094e031c1e08e7d015e279c6cc8558815f12d40578e0105c21562057c05b1d5e18f43188f5906821a54641409b824601a41ab84a701860f0404d801f003602bc09b819b052212a413c419b89522ada09bc4a914b502be2548a988137026c7e884a91441026e25384b50a8a068c04c84a91855026602d802b0b1a34fc2c2863d01ba19dc2fe81dd06f604ec7de8a4b07b6026c04c84e909d6064c09b83a30d5a167433f80af0d0e066a0d1c4a7018e068c2548c728347016c015858d1a7e07741bd813b1f7a09b404c819103820954585412380d20d5c25380c3018e0f0402681a30246006c4ec8a5d157e0d647ca4123809a01a41ab81a30246129c06383c1075a3c9c7ac8c7c8347031c13480c31422068c00d84a91565068e25380c700ae165c2fe81a3186e3e7c2548b2086af01a402683ab2106107c00d847d06f20d5c20c8b6d0522036429c441986ae0de400d8f7502a6106464443578036111c1ab8da688fb107c008801b003e402455d8ca320ee253220fc3f71f123d021a0c0951d2a10841bc803300ae163469f85850c7a165c33b834087ef402480343db86f6357a1d5cf1f073f12a4288429386ee) (q (ReplayFast.packedGroup 6 0x1c402f901901e73de403840b580e23c7c0268fea80bf06640388047009a38947b8812100be02d407980ff1f6d03ce22d85bf151102d6184805f80e23cb42fe85d3005e08b485f8211206a06f40cc8e25009e3dc478f8047009a016c02a8fb700be37ec1ff80f302a204e428c8d531a6a25ca02fca8b13460b140a1805f07e60fe41fd80b51de60da2090c07101ca3c7c046804d02423fac0618ff4824301c47b881991c4a3c7c02d88ac80e33c7c0388121003614ec6034121811a302403881211e3e013480f80c91f6e14ec7ef8199005e15142cb8ddf19e617f444e889904d608640c48e2d19ea07b4119852082af33ac4ce40cb99d6268a038d01f008e01c400f8017003605e46e0815680e301c40908047009a032c60241219e3e0d0457a8177203e01c40908161008d0486023819305be0234090819502e201fc0ca8c0082e3014c019808d150636cc2f8817106ca30020cac053006610741a28f7c83271a5c7db41779e3e0d040bb8c03095a30320bbc1771f6e407c22d8c030bd22bd20bbc04702c2011c20e8071203e05dc5418af50036016c0238c03082e17a41e8844107ae04dc4518c0082ef05dc0c98ceb1301064e12a8237136105de0cc834702ee13fc5894177846e300a09bc5e9089e105c1c58d7080e30234604406f8abe140c26c406d8332002c027806304963894544807f15f501060cc804d182a247401282ff026e01b42f08d0900de0102036c06b00e201b473b82a8826f30542448335067e0d24688908c822b33ac4d240cb833200bc0728ceb133601542cb85fd0435024e0618136811b0b64049808d0022006c00f81c100660a740e880cb0586129c0cd40cb80360ddc06580d5818619ba065c003069d024e046801b003e074416c8f8a811b0704065829d03a2011c04682d901aa3edc06480c501aa00cc4568afd045a3dbc0c88197123e1a7418c833f2076268c02a849101250356019805b1d5e18c431e83570127129c16a408d808e074414e80cb03820b640468fb70192030404980c5006622b457e89a3042e07bc11680b102ee06447948efd022a393c134408d894e0f94019805b0b2e182c7578631011a09241168359156a38940618195032603544508a85183a085c1bb849119c6076c1078d0f1c220e84243840104c6376206ac05b1c4a064c0ca80330b2e182c55a822d07ca0c3c10b820f050e098c06a88a70562077a06ac03300b6001c2e283770922343c70882cb01a90c3e0618033152212441b98343151d092602d80331f1a3e1c7f98f410f66085c1bb8491018e23b41a2824912fd0b6628f80ca83830704065c30f03a20a7478f834106b63dac253802f01ca016c06580c319ee0fa46c9833f05b6379417a831111561ed4551893719320ffc16c40cb80b60484643831d01950d6e0e8829d061e3c7c1a082ab203e03247db802f1dc218c41ad43738192157c01c823f079612fc81b8ea70a520a6c41f435b894e30341398c0e86b300bc2c18ce7188209cc621435786ee382c34682e486832df47a0433b98da031c585432b9872146420e42e194b22a720e8c2e11e8634d40e842d9846a36220e8c2e11e86116c6a3804705c23d0c7098ceb03a20134136832b05b2015427942d99e86011c675851305b10cae5418c01003633ac1eb899b0d2e01541a28fa915e90c761bb81448637147c4a641ef8ac22a2c10b81ef188504de28c8aae8127024c6038c1700660154545821719e204da049c51f1e2a01541a28092849333cc1248e10861301341fb409380663abc0498db485c30b8478f80470612421402382e119d6144a184c0110036005c284891f1bca33ac1fd897885ef01347e042d980660b6207fc05301fd0b867a181d11f6e0b8414e428f87ce04bc14784a485c300cc02d82d989ca129c60682d58a32315214ec04d04d90a3e05b831b0ab509e602989a084db3f54602426984ae0ff212ac05d1da509260c88308847f00e42af83d720e613620e8c30f038312a47df41a38b0a18f41a290531c0e36d20bccceb135d0586675899a82af33ac4ba410b99d625ca07fcceb1341024e1ad83d90675011e07f80471f6e024c0648f0d1e1203fe085804d008e3edc0498f1f019230c402c80ff1d0d042e02680471f6e024c06080c902ae006c53480110036007c06080c50a3e2a5c54d88dd14ae12a434e810b0bbd055e02680471f6e024c78f8e870192055c02c8fea82af00ac06485970bfa0ec207fc02b01fd048e02889a081ff0304064855c812703fc0238fb7012602940ab86a90036005c28c897b1ec6271a07fc0a5008e3edc0ab8017003e26746bf8c16814b03fc0528093008e3edc28f8159142503fe0238fb70126048c28f851902c203fc74a4161809a30e2091c0930246058402c802b0a3210ac0c54161814a024c0238fb70a3e12a4612815987d2384a052c0a51fa2024a052c0a5008e1aa47db40ff87fe37ec62140a5812600ac052812300b2092c14e85f1042e01340238fb702b2306409b80fe82b3024c02680ff01260294015812300b21614318829d0be2085c28c80471f6e04dc0ab84a918261a041ff8dfb1951055e28f8092826f0d1468f8db5037e0f5c1ec8e130199048e1f88092814b024c02680a501ff268407f89a503320164015818a81ff0164015851f1346129c25489a909ca267a052c0a5009a) (ReplayFast.packedGroup 6 0xec7e8406d99ee0fa425481791d3a2ea41e787df04b100ee0e3806d06ca037401d84ad013603ec63381f3027d03ee06e803b095a071c03684a900b206140a8855f01f604d45824151845a11cc62a40fb82be07d206ec51902a200ec25681c700da00ac06e80fb0cee08a42af8135162a0dec0ee853509d5054601d8235095a146407dc02b01ba17f40c6406d895a071c01d80fb04320544036413f993204fc58b406d80b200ac2c2806d0c7a076c1ed8b3b06862c7a0a8c4ad013600ec02c802b01ba17f40368f9f03e6319a07dc1c700b200ec015821903a6054420b80c70bd237ec1e890b708de110407d83df094a0c2c6ca82f282a301640158150843333dc1f482db1d3a0ecc17787b483a712b401d823503a5081e0c08e550305074e015851903a5054628c8b09021a2c4a09fc50103ba00ac720813f0c6e05442fb8d9107c1076e01580590b1a34fc23981db045205441f041c7838e12b401d85e90882016401585850c7a390464d41fb818e105c097c3d5025e226a0e3c1c71f9e40020efce9320a1071e01d84ad03be0164015858503f608d464c8c9d03ba071a0fdc059007611cc64d41f380b200ac2c2863d01ba17f40f9818d046a326448185f51c5507ce0158059021a0b240e98235192d063601590410319077e072805903be00ea04dc03b0216001404d89fd0076042c002809b1401076e02c802b06f63f9a04dc03b095a042c00280590056076c0f98ae3177e026c2f441f3800a2e4402c822f08e62e7a0edc03b095a042c002805903b600ec08584ad046a016400284730a322eaa0edcbad03b62efa0f7cc1f021a31420f6c23508e5077e2118ffd03b7077455a41d1868607420e9c05908e632540868c64838f0dec31e86790a8e39020e0c05500b2259a0dac35d05ad04be23a83dd060500ee258803a80db32ac0868cdc808f146466a403b837200ec05a812f0052008403681c1008e06d4069c51917d501b601080590952071c069806c838f008401480590a32409448b8417018e17a46fd83d108820e641eb8fd3114633ec4cc83431dbe2fea097c0590b0a18f40e981c717aa12b467b812f17c1071e0e980590b0a18f4256851917d6071c5fe41d3816a00ec5e18059021a161431e84ad0a322ff45fd83db12060cfc4cc81cd2061074673582ce838f33dc097c33f07b500ee01d81b8808f105c06382ed1bf6370407d403b9fc212a401d812f038e2f542788047121e139c22082b905de375a0e3c0590a322fac27889171b8210d424a41c184ca13c4574403b807606e65048a02826b105c2f483e11bf63a0409a854e80773f8401d8bc281a7105c06385e9121e37ec1e8844107320f5c7e9830b05e633ec451833f0686265c0e38bde807706e405a84a90076105c06980292049034e02c810d01a613fc7eb403b80b212a46fd90b701a600a40108519204a245c06385e907320f4401d844107ae0c2c67d88a305e60cfc1a18999038e2fea069c05901ba04342c285910be218942e4851917f62a0401c84ad042e3d2c1eb823f092a06446d580d3015a0a2448b41b9895204ba0dacbd505da243a0cdc5191ffd06661f483a6832f0af40e941958a26260a0b9c173055503060608eee83270d2c16e418b87ba42ea0bcc48304fd05de02d84e082e3007c4b8416186a216f2095c12b055d00160b9800482bf09340af4157818607ea0a1c3451efd04e600987b2825f2f7428c8bf8816b04bc05a8be4825f14747ff41218a2a319a086c4b90509042e07f8c590a32304207fc5150a3a303a079cc4d0a2a312a01bc1e7122207f401b40cb8a322f0205ac51917fd0236064845103e5021e49d8515127101fe633851518d101b6501802915cd011e25684b117c101060078908800f0b7482e8086800b001c0368041000a011c00d8017003e042c6e0815680db011c78f800500da0102038c3bd09420c7a036c0c3018e004400d8017003e236c7c5897306d60e941f74041800a005c78f804701960664008801b003e2a2c48f8c171f0e132c0dc8c2505ea38e46214005800a001e038808d1fb90016023804d00be001457d8697008e02d4079804d00be03fc002812115f60f9c01982df00e202347db804104aa06144d0891d00a60434103806d000e2fdc17a8c150c3a36ba020c035009a011c05a805f000a048457d825505be02344d0807f00810486090804d01e6050c05a83e7025e129420b80471f720bcc185838b04aa001402089a0824300140268c22816b001405a82f700e103ce78f804d000a3fac038400580e2011c0028033028604840c9400581e6050c0b88417216e011c079814302e217a422d841701fe113c0268d57026e0f5c2208161000a02d403885190272228c55741719f7e01c20b0c14301e6066403881610bd2116c7db805b031505860a180f3016a01c40238a8704aa30b4117903509fe42ba0a1c05f1fee01c209ccceb12f5048602d81b4816b03fc02f819900e2011c02682171e9614642f885cb024202d409c81610066386c6fd81431f6d0586125804f001504e60388519009a2cba05ac0b5024301c428c80ff00be066402380f3024200cc09c8fb708b62c142f48c2c82733d2c2f885cb0b62085c09c8143985a105c1e883d71a2633ac4d5413999d626246768d1303ee2cea090c0710a32017c023824b00b63edc34b8b0481ff))) (q (ReplayFast.packedGroup 6 0x3ee417984a5061642dc67583d7116a05dc12888a309e502f600c8015152d02e602a89aa815f04f438b40a3803203ea046c4a90119026e00c81a2811b12b404d808d014605645de40a3811a0864051409b811a026c0648159015d026e046809b014702f46eb82ef05721f7c231409ba03a023401b816709e2026c28c8b0516b2312c61c89271526016c831409d8a322ff204dc09b017102360518af50146027408f8c0f046a2ef46008c091c2602341eb84711231027608f80a3181e08d45a58c01181202f46028fdf021a246404e8a50821b272438685fc813b00145c8802f02262a0c00e809d021a06446058de7047e02b477e411f814612c45e140a381463fda08ec03700ca0e3422b833c8233006445141078412397a05bc1ab02fd028e0838118811b032404683bb006e1aa40318dfb08b6104417882ef167a12941b680b7014607fc1df4119823202f601b8065071a358c1bf8339058202841db81f908220f7c179830d087602f4710827a823312c408c851917a22d647ed8c1f1872249c02d80131d9d04667ea84b11f9e14645e88b59183e00bc002805b1742044c549801d03de389411f8191015a379c77e4113806e030c67580c0820f357401b40fb868a341c82940a584a2300201bc037177a00dc7e7403b80a2262a01bc03b08ae0ccc2568037058200242f18b3d019e14940c082830305017e0528c808077017c01d8c3880bf00ec28c8c04806f00dc02f80fb05d60e0c1aa811f1e1d03ee01d805f0962041a02fc0370226017c1c1804d01f5017e02f803b177600ec09f805f822600dc002805f070603ee1a98351060e04c202fc1130076017c63f8005007603ea02fc4a9095a044c01b803b03f6001402f8fb7019202be1f490550332104417784a5036a096202fc00500be015c16482df1b82047408c813b003602ba09fc519174d044e01b8113027e0bac1c183550962047c214413f822600ec2588bf2822700dc08982eb07060d5408f84b1033504c61f48dd7060a096208fc0671ce1044e01d84b10225047628c8c7c8233015c0f64107947e041c28a8a40806f12b401b8bbd006e3f3a07dc51d199103e67ab80e78a3a029628c8cc880bf2cc428e8b0c806f017c01b8009058100de02f84b108ae17a4254804d01f2178c7388edb07ae1044067804f09020e1419b833f07660edc1f6843f01ce09940db81191b6a00da02fc05f007603e407d84b1020e02945dc8ba71776264c2978b8a814b00ec05280fb976e26fc00b8bb081f30ccc07c805f896200ec063805f01f5044e28c8bd8820f044c50240fb95be0014576405f80760f0406180fb09522e5c5e4805f186503ee3d0800514ea00745d840f980760ccc07c84b1180a3ec4052c0a5179103e6199803b09620cac5c5801f17cd01b609f81068083010446e801114e1010600d8040807701b410c803a8173030c1f38f6307d634dc6ba815717ee104475c82bb0239026e06180f8807700ec04d80b901f6007454140fb980202e604d803b017203ec00e8019023d03ee01d809b017214644e08015155d02e604d80b9031600ea05cc4ad00da04c42588d7f01f6054401d81fd1afe000c0008417018e17a41cc84411ba20c2c05c82f300920dd40c883310c6e17dc0c480d281f70394258824103ce07f40ae80fb146905b60b6801f1e7105b679a8bb4820f155c5c9409b8136041c060c0c11a65041e0b6809a81f7091408381530fa9026e01d809b01f506364fe801f143d026e04d803a82e328d400f8a008137026c12841518a322c7a098c13118020944098c03b0262004c48c413180263d3a097c8df1256003c54b407f91be246c0078a8480db00ec036812f03f6054403f84b1018e002c20b801d003205c46bd813114ee062e00e8fcc82e325cc25884170752077c6b2415180fe00ec0368417216e237a097c03b00da0b7c09782ed046e0542073ca7301ce05c44bb4151827e14cc00d8b92827f007c537412f80da031c20b812f027e00ea06ec0dd003e004c484413f920e038e48d8011172503765d28011125501b60368f0e8183030c071800a801b0034008801711650036465800d12c901b606e803b027e01b4060818b02a231a400e816d154d062e6e18d7d06be062a0a8c515181d0306036813f007613c40608515137a006463440c198ce00644dd406d827e00ec193806d127600340078013137a2a9c63480c307d6030442b848e80db03740a8806d027e00ec28a8c67002624e20a8c13f0076145449c800d137504fe06e803b027e14740a8851909e232b400e8fc302db030c84f800a82a3147401d851909e2273400c8cac81c7030c1f685bf044a05b4071413f81ba00ec28e813f02a201b6084806c82a305440098e90827f04fc0a8c51912c104fe09f800d001e37044be413f827e250c00c88c4827f003400989c2824304844a080191185048600680131381037601d80dd08462b7400f801100362c2447783e314ad037601d84ad01ba04fc0908bab175e2eb41bd81dd09163712090c13f003e00440908c6909e224ea090c011027e048428a84f11271048600f8120827f04fc78d40c187d60b140608eeb0d1d04fe00b851d0a3233844e68291026b35fc7db40dd81ba04d428a84b117c904d62588be281f70e1c5c840dd8a3a14642588bfe80ff3a4403f409b803e3fa201dc03b1416) (q (ReplayFast.packedGroup 6 0x446e090a883a33a9c13a903683370de417d81d081c7009c5a58027141605cc013891901c6300417d81570335038e78e8c07095e098c60640cd98ca3cc4647402185fa0082013c0270022006c00f80e311b63704861403b8022005c8608232804f00ec0b980cd1422233c7788027040207cc5064201827212bc50c41f3895e04fc50c40cd807605cc06688cf1e22009c22b84ab0b7e07a450a89d1141a0684150821705310336785803b82e600ec7db80cd005a3acc31e81f30402091c11b82651251091e0168eb301ce080631286310402091c12c82fb090a12bc6ad83d70072313a123c24904a9080648e8249022507ce0168eb30c7a015c0f98379040212bc60e84cf065908061e0802d1d6618f402b84ef04c6049c72084e512362a141ff84411f1a085c10083ce83e730541318113895e30da066c173007600b47db8eb30c7a07cc7db8113005a3acc3128fed0a3e247c17d84851ab603320f9cfed046e4252089cfed022612bc7c48c40822700b4759863d0c623c0c34a8c1681bf0cfc089403b81be091c0b9802d00762d3425788fd16ae09245c0862708ae12ac2f585bf03e500ee6e0811f0276299c01d90931e75037e0b9802d00ae3acc31282470496037c242819d07ae0cfc7268265895e00b4759863104923ff206fc1731c5217c40168eb30c62037c2558c191f9604cc2298a8481bf015c0168dc1023e04ec13184af152226a410b80df19dd098e230815680430684010424b8496096625789248497092c48d802d1d6618c412acd1509562482125c057005a370408f813b11b622ec2a68922848f091c156424986fa3c12123c173048e430c28f8c1705f6055c2578c40848f430c12383fb1a3a0b7419f83530a3e268c7ce8c3e848f05cc86182ad1c5217c428f8a8b1f9612ac61e42458956312a119cf3d046508b628f822c8483147c469423786f2367a03ac1bf069201d2055cc690a36317a010c02100a202ac682417382e6089e6018173011907b61a18e0a83bf0fa467b82e305b60ffc1d987b483ab059c48e41a3803e005c4e140659e8600dc03281a31805072e01b8c02834701940b9cf43017300dc7df406580ca3d0c05c80c91f6e016c25780c3078209c40e581a3000205cc00d84691545068e7a180b9095e072c0d1827100ca03247db805b095607540f681db0c62077c018837704e6384464882f918cd07b606380c9018600241938037078238045888b09099a0d1419f8f731cae02c477f80a083bf32646328c8f08163bb20eacf43017212bc0e5806501923edc02d8b7d006207520e5c06501723d0c257827103be03247db84ab0a32315402d80c3018e146458283770cde307c0e58c4a83bf3d0c0648fb700b612bc0ef80010036030c28c84691595077e7a184af01923edc02d80c70a322c14018813f18a9068e7a180b9095e01940648fb700b6031c06183c103463c64020858319ce089c0ef8939126e09cc47741df83be326470081ed18c9077e1bb813919c6077c2058c82844f031c78c84af03ab04fc60641a39e8602e4257827100ca03247db81a300b614640528c550272249a0d1cf4301923edc02d84af018614640d1801b0022239a0d1cc55124e009c09f40b99e8600dc05c8c03095e02e47a18ceb133601948428c01068a2e4460684cd095630220cdc4af1819053e0138c6105c902e67a180371f7e12bc28c810b00ca3d0c138819b19d6357405c8fb718aa26ac1bb9085002e12dc60f8031029e0d1458283d7099a382c01c8c4b0c6a314414785ad19da19ba0cdc2710a323d0c0d18fb700b631540cd8926834735747a1419b86ee00440cd410f834614546488c67021e26ea0d1cc93137a31a4087c3450999033e06785151272004401381a3021e319a067c93b0022009c087893b034631a2032c10b00ca033c602416785f6009c0b340cf82163f54032cf43006e115c14b90bd00ca396c25785bf067a3aa406381d507be0f3c06784310ac614ac11382b50aea37e2059c0b31de908b600f822c8467005c00888c0845f006c00888e2845b004449e42299bba063a10dc3770d0d086649580dd004e0f1a104c017003625f20ffc05b04f107ee01181051c7a37320fac0b11df907ce5a98b4b14ce3f2c47e41ef8b2628b20f6c2fb1d89077e49c8f0518cd07760649084811342f4044806683b700c4770419f833e124a088c3e9022233da0e9c2f90b8d071e1378a6c836f0d7c84341878686061a0dac3df0825068e01382fb0525066e01384b683330bec314418b88b20f4c1ea8189885a106a0aec3d502ba0f4a0b3cdfb1c2605761ff847a82af00b40984127805a049a0a8cf511f5e0dd40a5c33f030d04fe2c286310c7a0d5a003c05d01620a7c003413d8c62090a09dc35319ed04de029824682630df4792412988b203246a3411f86aa33da08ec02705fa1a22089c3d71c99035e5ce800518a5021600480b1039a3a5c668808506ce09f406b814a811b3c74046410d8a3e023207dcf1f011b00dc79f8c43006f02340638417006e03ec1c68e8905e604a41e840fb806e023420b80c70d2e03ec2f48e1907a103ee08e826d011a105c06383d5089e0f441ef84a5006e3ee4179830b216e04dc67588b51bf60ee41d98dc707ae11040bb80fb180233ec4518df1136d03ee01b808d082e031c6fd83d508820f4409b844f07be) (ReplayFast.packedGroup 6 0xa040a6807d2009046661a8c3313423d8460a410f80aa026a071c0c307da1e8a020c0190081038660a837718390376745817e819f00cc017902c819b00cc1bb80ab85ca33f4194409783fe05dc12f40938382048c5084075802e01d2009c01302cd024602a811880f700dc18040658b020002028c0650001012e1da820a8083263c001403b82760fa40f4819302c207e413d843b1bad009e0168f5e801b00dc65e40038c4a18c40e9400184e205cc00680010006005c00d8027007606344b489d305be0e4c5118145095e39f201dc027001a05c4013800d0036000c000817300760104013800d0036000c00081731b8212bc23489de8083147c4ed84af0406051201dc027001a006c785803b023e37044ec403b804e003400b896b0aa200ea013c00d0036007c0b980270082024454b804b200a018403d8c5c8097003400f82a70083009c006801b002e05cc020804b023e024c1e08f952109012e6e089748083009c006801b000600040b9804106f205141704041804e003400b80410726012a020c1751369009e0068173004e010402880970a3201ec0b64097803e08e2028c041001a05cc028809386f2021e001800107d233dc0a082da80a30104013800d003614646e08ac080830034020801f054d0106013800d0036000c00081730a3e146456280e11981009e006801b003e3de40138041010e051c0618050810f14740d140518a3a2ac2020c11f007714746e08208804f006c00f8551004e024c0a34027803e006c22b8017010d00360068a0b1fa200362578173004e0104006803b00a20eec12584ab1afe326c08780f880a312bc028800d02e6033c01685850c6212ac0714051801a009c600403ba03e003625780ab00a201040b9802d004e003428e803b00b20de46878e95012a16142c18441090e0ffc17a863d1a4a0f541e790790192030c06384ab08ce3edc06682f907be10fc05480ad012e08fc0a98b38819b0e841ff83d5018e030c1e7842105ea14641e083df087e02a404b816302a6225c207403b8a3205cc01d8ca5198e12ac01685850c62345461940ab80a2009c0b9851f0a320a9c660809505f212ac66540698a320912020c0411e8605cc01380690156302c01685850c7a30042468c0480d3302c2578c01005a01a46bf8061019e3ccc5de406980d230041e0802d0b0a18c45de80dd095600246078f31019a09dc58840e3981a345460440dd805a39c42f183ff07ae049c7d589b8819f015c5a540ab80ae04d44d940419fb2010428c8f4302e6014401d802d0b0a18f42468c3880a3010428e8f4302e602ac016804f00ae01440678b811afe26b2067c297054212ac5a940ab895e146401685850c6212ac62a8d151895021e2df89768083009c128403b80ae01640288fb71afe2682013c03b141612bc013803b02e60b7c0208e7d010e30146bf89b303e5021e020802d010e161402c804a810f18c431e8695180901061dd901e804f00ec0b980271f6e01046024027801a009c01d901e80d301444cd403b895e00ec7bc800d00d2077428e81731f6e016c1f4908505b6031c17a83170626021c4f981df13dd021e02d80311dae04fc1ff87b5149d01a67bc803b0a3228fc28e9085023e019c50e403b82e600ec1bc8059005a3de402080e31f6d01067c2868d012900ee2578f7903ba05cc0068f79004e3edc1318c36804f0fa40b08021874a0b6a006c0270042004401d88d1001a35fc120403b8042009c01d80410c66099a01dc021004e00ec0348d7f025501a601381dd007700ec1168020807705cc01d83790042000c000851f028a08ba01dc021002200ec18d402183aa282c25781730156009c1008173004e07540108087015601a41bc805903320164632821918bd01a60168059126e0f1c49880c900d2033a055c4af004e02ac0108173005a075416f812902960bec06e8e831b5a0f5c7098f5681bb037432e861f06ea130a0a5c0c9069a3172094c02701920d3449740ab895e021c01081d5004e05cc85480ab05f604a464540ab98ba08cc0554129805a0b7c01c824707ae36b2043c02102e600b40ea8027025201641bc814b0192021c0a784d518c5053e0b9802703aa0084094814b010e066c6004087925624d41a190790c6a187484e83d71c26021a0a5c37900b200b4854814b0516318a0a5c19b044504a6257802103aa05cc013814b0252246407c80c9005a11641ea83ff029e0ba4173837d05f631920a7c6270c3a0374600412992320a5c094414b991600840ea802702e60b7c1238919029e31f4632814b1f5d053e0b98c0505be091c2558faf18c2053c604833f0c4e068483f86171b92318a094c16718b900860b98021004e08dc25781730042075402c802d180e0f1c8064021804e00841f481291c2603e2010c1d5004205ca123c3751ea23a0a010d0a9009612ac8608c090042266a0eac1d5004e05cc1238f0b04923c3a125c4af00d1092646781671419091e0ea824707d2009c7098f0e848f3c2c0eac02702e63de410081d4846f032414a41d59ef2009c0b9851d046e0754124837d048d092611b81d5005a03e4064845907a6308477c8928848f12bc62b41d5852e075460a423782520fa470980e6846711742578b3c842f0144093420186f201640f9c02d01c7032425b40dd88b203246f18484804f009c07180dd0082)))) (q (q (ReplayFast.packedGroup 6 0x4e06f801301be023480f8015000e023c30681bd0042300402080430066300a021c99b181604d45a54041818a0096064818a804305440474015800e042c14b807d011e005405e8c01180630244cd8b4b0066010200ac16719ee0fa40338170800f001c03e866e802701f4541400781f6001c7ea8c05000f00540858021000e157c76181cd0982136a003c0071f7e00540108025008606c40038013036601c402e80591ef201f40428fd080e30074128401382160094021800700fa01fc02e805b1ef2146460f892700262d6202eceaf0a323f6431e8c1f03da3152021c015021600940108007036e01747df80431ef20fa40ac8d931ba2090c3188eaf00b63ed2021c00f124a426c1bb8087123d00f60d88e8b01ba060c0d682a2804b129c010c0071f7e001c7bc8021000e0054085807d004a02c401e8071072e010c60c8c471892285400e813c808700cc021801d05f2025450c8e45142d010e0c281e7183607f460e80e109ee05bc424403d816200f460c8c47124205cc624403d80fa01fc0588033008600f427d80c701820574001845b1de23aba021c03d00860d0c49187371601010e0198d0d1c3e187c1bb85a5124a010c581403d8066306c48d819f183900960108007002a042c03e802500e2012c01e8fdc8097157c01c81cd1dbe136c1ef84ed1ba240da01ec519183e31442358a1a804b01f40c2807f007a009427d8519183e249c628819b1435009609b8fdd0a32249c39b8b048043005400380251ef20fa41b58020804b0054003810b1ef201f408480330782421467b83e908be0564063833f06be0b6c02582f5064a39ec21785270a560ae42b18549043a110406680ab06ea0de4083892518922d5c7f9805b0049041e03e84f5032e0b1c0f28a15034a233c778802481e3157c76181cd1dbe136c0d5850e8163157c76181cd020e136a01ec55f1d2e3b0c0e684db043a14140dd40079806005408580070162300400e80f10c1a07346058343203e06cc0d8807d094e02146068a0b007a1242078c0150216001c0588c01203e24642538c0d02723f7c0098b4a8163042425381b700ba2464606800f06ee05047ef80591696282c34b8af502b2301c2b3862d1a5e03c4607405d8c1a06cc8198de5063237b46db40079806001c019801500fa01746048c01003a0be404a8a0b00e202c460383d91dee0b446d68af50c4a0dd40ad81631d5d0176003807d025e01746048a0b02d2025202ec007002a302448c8c01203e13ec02e8af4800f001c505803d06f2407c08880871d5d001e00a807d000e00546048919181e407c76a84fb15e905ce1bb818682e305e40b6ce230a4d04f61a180590921021627d81f480e313ec6ae80b1010a3e6c038843e80bb00740198043004a16ac7ef8f8f0005001e0588439000e02c421c805d1d9a0c4c1d283f51b05001e003835f06c6129200ac0df002902de0e28bf5016d005660180df002904d61a48164802b301406f813d00fa005405e81350066266c02a834509be042a09ec015180104d606f8c0b002a266c02a807d017a37c42488c0d002a37c44cd8055006630047be84a71811005600a80df1809005600a851701be303a00ac0df026a266c00a8055027a31c4636908519ee0d9406480c7067e31dc5af812b089104f64cd801500aa023c09e8c06822318f4318811082cf06bc6f3413581be3c7406f8c070992421467b83e9018e04d416d4165802a381203dc07b19d5058e7ef8b4a810b02146754025801e009474c8042829f06cc0fa814e8237128c08d41618066383209bcc1f18322bdc76a891a816f0b1c0e280b68233073c49340b380ba3a2c05982c6817b02f44ba801d135d037e086851900fa037c33780151355037e28c808f0216037c7bc8067028a04f461640df8a3226ac047851902163de4616803300fa046406f829718962d640208c1e81bf0a5c306903316b22a4c0de821100a604dc2c685c90b5e344c06f8d1a823314640a28161183e00cc757862502c60f5c01c8119068a3df46254163849e3e041684161828a14642538c3918aa12441a28c1e827b33dc1f482db1d5e0c5c6c5813c801b146400641518ce606cc3069033063237940eb85230409053e0d9860d20660dc409d8d8704ae10f20a6cd871df9051604b8d5d012504fe01b813e811f05140478c010216023409f901e828b04340a2414b85ea34e20a2c145021604fc7bc406780ce421209fc365027d051628c808f183d05061bb8491067e4052062c0c51ad904fe1f4908519ee0b6c0638067026b0ecc752836f20be0ae2093c42f08c60ae2047c08f044e043428c8c2d011f39b404785368247147428c89cc811f023c03e88df0216004c0938097024e0bec01982c9024606745448349211a07dc0be412785f600cc22b815d0012396c09a833c80830a84004804082470d142c286890c7a18941ff9053059a11046fe408f80fa322c80b812311be30c44d18a8b123e015417d808e824701f4645901711be268c545891f02a20bec5a88053011f00cc0be8dcf07ae0d2404740e3881607ba060c2f9024501f603e812701c6030209dc17f06e2361c02240e381c608942df813b1d2e11e209dc3ed044a14b209ac375067e0592095c033005e2c2a094c1bb02fd049e03e8c8a82470bec49040e3843e07240c1407d9e860f9c69a8d3301c6) (q (ReplayFast.packedGroup 6 0xe74204800f0802084c10a820d0a7a03bc807868b0d26055431f861b09f20e02007c00f2036041401f905701a211b409284270cb6083c348822a813b12ac0618037203603940bf8181022e12bc62a89ab18b202c40e1800d18a2142c190809c815f3d047fd80088087406c07281a903ea010a055c0d51e8102a60068bc4814f41340044083a036014c0418deb004500267a0808b17863d04061800915060074050c00d180100267a0800d0012406c01885850c6212ac80d8c091802125c60740098956302480d80311e8203240048bbd18020a840b1409d89ee1cfa045c0b90395022601c83cb0041021e80d80e51ade126471a407399f2382a021ce791c6206a40a64023804634ec0078e9880832d140298996807700ec05e904e807b001c5c8403b84963d0a008c4dd09b60ed4734400d806e0fa40068545002233dc039803b000e0b6c2178040807701cc01d8c0500a201cc67b833f0076004400683e91b8200dc0ee8dd71f6e39bc7ef83d3018e00f45c2804315ce2f5c00d8031089101ce28e800c80cb058478c8bd6807733dc0088dd7085e0e6a008c00d0a8a00ec008404180822f0a021c05114f500f601b800702563edc5c88a8300b6006c2244011a0aa032400683e905ba0ae42a2847708c50036842800d00220fa401b82db19ee00f40288041876612ac0d383251c62135c0b6403d87d20b6c064803d0022127c093403d802200ea006c00d17a60046006801107d20b6c18983170f6a4214063803708350046230801101ea15441f48e131b8200dc020825f007a4214063804306fa30e457d80d91809010e02b8c6b164232cc4a28ab30462054c0fd404199ee0cfc00880f507d200dc0218001095601041ed82bf0c6e18d43298669029234e46134043802203d467b833f006e0afc02f404181ea00dc25782bf075d00f62a881131f9100461b283e91c26117c6e08037011204fc84284fb19ee0b6c19f83b305ea004401e82b5008212bc25581e3064a416c711842f0aaa0e441e780a7014211042a480f70152063c0c8804300e63c640438c0900ca24d45508b75001e3412043cc7d126e323c5518b69162a326402d800f015501ce044813f210a33dc19f83e905b60bd40088041095e12ac01b8dc11c260ecc01e905b08be078c1c880a701ee063c0c8855506ca146462a8c4b18a201966e484f7086e1992021c3e91c2600dc7d983e906ca370401b8065008601cc22a8cb280cb0fa46e0803707822a646398c71067624b47ef8c6f1af20192039c04319662514559816b1641010e02d832f0c76052461380651855010609f83e905b633dc1d984fb0112384c6e080371f92010c25383150f6a0ffc5e382db05ea010402d82e3013a2f82020c041168a2b3c0398a6503de23ea021c0891f920d941f4813f05b633dc1d980371b82384c008803d056e143415a82f5067e13ec22f832520b6010c0dd842f0aaa07942b8817f079e13d40de844106ea0ca431b86350c7a339c334808b010e02bc26882e48117134c5f6403d85b600f4192905b1cf6158c295821d0165010e15b82b5076606ec0bf8391082900461f4813f05b633dc1d9833f09f602246e08e131f6e0bd401b80511f92016c00886310c7a0cbc22083cf07fe10bc19284a70086017e5f8851917ad010e705808b05cd0046028801114fe244c5c48bd70086006c130401180be02bc00d801111b102be02d858503b636fa02fcadb038e2e3c2058ed6801b001c05b803700be31dc006805f8076017c0578dc1210a33dc064833f1f6e016c065801b154e146456640cb80660fa42c1858519ce18f408140af800e2ebc00380ca8107014c05740759afe3d0a032c66d0cce0b7416d833f0295005600084ab0abe03c400a81a91ade019415b808300ea08a2010c0210029004e0df8012818b102c11881ee817b001c05bc00504e102ae205811c80bb01745e3407b847601ea047c25704b60602046c24d20c1022e0188af0809b001c026408597ba2f645eb8bd51dda2b9a040c0c7036901fe77e81d902360c8a03ecc4905f2307203dc23d038901d669380e880e3129c0018bca80cf0014030c0071fd101760038b95000a30ba021caeb006e147c5774029805a00a4575404189a22d1a012c00704e1004e1a482a500e9001e00384a90081001e00980071ef1004e80f8007804a001c009804100c2129c08584571d520e5419e4025804a3de480f80258026010401e82b7056606c40038061011601f408f84a709f6053c012804300ba042c0f884571cb6127c29f83df067a0f3c19f8dcb0a5635cc263819102f63bd428c80a9023230b202ec2510087058403e8a831802300c57a891905f6303c11a80e2804b13ec01240418082312c28c8c0880830174086805d1ef2042c020805d0086001c009806100fa34b406385190cde033c616801d0541010602e8007002601f40c284b300823de202ec08d000e004c0218c0f00ce282c015807d15060074030805d1805019e03e800700262a0c00e8061011601ec601803300bb145c60382a114a1010e0038013008643041284043800e004c8608c00808313ec02083bb071e04b2020c4fb00c2022c76e8e3f071e3a141dd8457089a07e41ef827b0a82081c11080b301420adc04081288027037c009810b000e023c00a802108ae407a010d03705363a9a00ac167016d) (ReplayFast.packedGroup 6 0x2d6a015ce1308b203e2010c00300ae149c2968b4900ce042c7098b4a802f116c0364015801200a2001c017002a000c5e14017800600246058017004202c405780f507ae00b47d54021869212ac0018053003230240288c0501a20ddc01f8c0c802f2ef4001c10b002a014c00c8017000601a40338bca802f00247ec802d01ea02c400a805300320d247ea904d095612bc28c8c4b00e6315200ac0ff000e005400b8ba3009a2e5a00bc0ff002e0d240198053003200140df816500ee2a5200bc0070012035a00ac03300a6026a008c04515e90026085800d002e004400a84af0011005600a8017006e00fc25940158022005c8198ea30c1a129c2558015000e00e42af802100ea0f5c1e4815f005611047e48063012201144cb401180720f7c00b8075007e004459e8edf1ba1004601d84ff0022011401c83d7002a237c00b8007006e00fc04b8b3d088200bc2558035136202446354035808a237c78c8003181100be01b8fc917c2019406281ca802300e41ef855f016e13fc00b84a51dbe01d401f8b3d079200441e6802b8076010200ac017007600ac01784ab002a13fc01c855f007a2cf41e48457002200d406480418afe07ac2a74035808a300200ac02f0056005c004c00b03523b0c00a800900b900be01580370966005c003805917a900ae00b8007095e2f5400b8007095e034a00bc27100b601ac028803b000a005c0378035005601040178fc900f6129c01c83df00be374459e407b80de016c0288005006a00bc03d807f0036026203fcfc90056005c01b809107ae015c1ff8084806b00d4037805b002e0014028807b00a602dc0408b3d094a115c02f8fc880f700ec7db403580de001402d8051007600e405b808107ae12942818075204e3f2401a809080df01440028bc480b709c40028051214209c4028803b000a007c7db8039016e0f7c25280751f92016c037407580720f7c2af8457017640a459e406f80be01bc1b080ea80bf00e41eb855f006e12cc59e850709c500260bf8371030201ec0c7805f013e0022038c00f2099019e033800f800e003c138406d88b230ea033c4ab2099018605580b480b301640068061017a09c2030c00700b312ac054404f8162042a022c519005612ac027808301ea147401580b900a2013c02280611fee00c400680590156316202cc0590b0a033466180031949016602c8c3880c3146401588af001a307a027c04f0056014428e851900c2003409040618352003402e903d1ecd013e027800d04a1013e0278ff7005602e4018851900060912027c04f028a021c7e740038b0a000a022c1a9001600dc6b78e3100f2011404780a7013a036c20d805680bf07840f182c680bb12bc0d484ab1c62059c81e807f014e3bf40588e35027602b405f402b8056017428e804d2025017601580b5005f00dc057818900c100ae015803700b900ae8268ff7004a019c006802f0a3a308400f80310056020c50e402f800e00bc038403f895e001c827403588820742014cfd717bd006e067800d006a037c067808901aa00a4006806d005e017c01b803f00ba00fc00d8ae51f8a129c01d8dfb17962f341ff83431ab1006e0338fc30782147400d403f81b22f0a017c00d006a00fc03a8af5178600bc4cd403f806e2f1c57c899f005f00bc01f407580ea2b94046899480eb019c019803f024500d65e28c0100ce3a42014c089019e037c02f800d0b7e01d4220819500ea00dc01a8145005216346878639065e03741a28a0d06f2304a06ec037133e0de44b340cf80a202260038089095e2b92044c089000e033c2578a78819f017c2578007001a00dc5e38bc5016a00c400e84a71bf6384c5e583ff07ae22a2038c0511f92019c073405f81ba001c06780dd0112017c003800d01c212bc5e28ae514f200c403840e181ba001c2578b4281130fb4112903d094e14ac12e808880bf037400384af00bd01c600e840d00e1037e06e8007019f12bc7e440298052033c0dc405d8a3a017206ec05101aa413c06cc005021503560128b82817b0014748402b800a30ec02c80bc8037006c00280b31875006e04180f50056006c03a8fb6819b0de402c86310c7a1a0406683308037001402d906b0c620354622801b030a00dc02e8681019a3a8206ac08301e902f61bc80bc80bf00dc02f40d199f20cb2061c02d00b2030a066c3ff0882010a046c031007d0026004808c80e3002403840cb80120572001c0090005032600480fc818f002408a40c58012139204dc009013501de00480768187002414240bd801212da05bc00908dd02ce00481468163002485e40af8012178a055c0091a59029e00484fc813b002421940898012126a043c0091db5020e0048cea80c700240804061801239c202bc00907a1012e00483d2808700241ea400b8012002a01fc009021d00f602580b0806b018c3234029805600a2011c0370519002678f8009004600f40028bbc804700240308009001f146428e800518b100267a0808b0012029c05580af00d20144007803505ea0be4011808705b60942011c03505f2146401140359e9e014480d8031018612bc28c8c55001a069c60f801d0262286c02180890215008e0068940801f406c01882fd018a01440418105006a147404e819116e2008c2d385a90b46015c02d85c91a5e18243338627097a12ec2bd813305ca))) (q (ReplayFast.packedGroup 4 0x3e0048051005200240078c0a8007000c00880091815000e00880030032002428e801305f2094c0088009008a00640358017052e1a5c07a809301da18a200bc0110012337a009c009002e2dec66b8dfb07fe004a00bc00900ce334a009c0450012085c0338a490d2e2dea008c019069200841eb82d30c42195431c85af00060fb400884b5002e0c9c02a90790436009c01f801b1f6e014434b8271005e286c4e88a0b093a004a013c00314322d5c34b8b030062050a00bc003002e0044010801906920f5c169861f19ce000c01380671809009e253802716ae0a5c64d402780860ffc013804f01e90046001801105f22d4c016802b186500b6001801105f22d4c00c834900420f5c16986210c720b24193907904362854016807c802300641a4802107ae0b4c31086390c3e339c0018011064e414c83c821b0882010c1ff8dbb005e12bc6248a191ab22c0c34b8b56805f2d0c0dc8bcf005b1a5c00d402b852e03ca008c0030032005c065802d006203d40088697021602c412f40178056145400b802f04bd00ae5ac845918710086001802100961104051802a804300842aa82f905f60d2401984d3037a06fc01a89211736001c7188bca806b12ac13880070c1a2432019c04b0882000c336863b20a6012c015c02b16b2097c28a802f88ae) (q (ReplayFast.packedGroup 3 0x2f7c008899700163f2406180830371002e000808b00ce001c001800917be00440308996800f001406c8270800b000c0008067000e2f0a001c4ab0003000401b8c030172000600680a5002600045e5800704e2001407940018026005400780030016031c000400b801630cc05580f28017020c50a83432116030c6c682f5018200741ff8e350352002c546805701b6012403c8d8e8027004c00ac0030a6d004e05982f9001e020c136908b01e9003e004800f008e3232007c00f0006002417c8013134e302c6278083008a005450b8d7b012a055c059825e802b011400782c9001222bc00e81a900462b22009c0070029) (ReplayFast.packedGroup 1 0xf43000600140008bc2800b0004038400381b20092000c051007e000403380a10116001413880030002019c004801f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21916 : (runProg 6 (evenMask 217) (s21916,get4 s21916 0) p21916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h85 h89 h111 h114 h115 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s21916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5353,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1238 96),(R Z7093 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2198,(R (R (R Z7633 u21 21) u85 85) u89 89),Z2198,Z2198⟩,Z3510⟩,⟨⟨Z289,Z5822,Z289,Z289⟩,⟨(R u96 Z1559 96),(R Z7225 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),(R Z7711 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3830⟩,⟨⟨(R Z564 u67 67),Z6784,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1843,(R (R Z7338 u21 21) u85 85),Z1843,Z1843⟩,Z2867,Z4909⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6921 u89 89),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2001,(R Z7488 u123 123),Z2001,Z2001⟩,(R u112 (R u96 Z3306 96) 112),Z5096⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5397,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u122 Z1351 122),(R Z7119 u89 89),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2247 48),(R (R Z7651 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3635⟩,⟨⟨(R Z348 u67 67),(R (R Z6455 u21 21) u85 85),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1606 96),(R Z7243 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R Z7739 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3877⟩,⟨⟨Z618,(R (R Z6823 u21 21) u85 85),Z618,Z618⟩,⟨Z1867,Z7362,Z1867,Z1867⟩,(R (R u57 Z2916 57) u58 58),Z4948⟩,⟨⟨Z1005,(R (R Z6974 u21 21) u85 85),Z1005,Z1005⟩,⟨(R u48 Z2041 48),(R (R (R Z7510 u21 21) u85 85) u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3339,Z5158⟩⟩,⟨⟨⟨Z164,Z5544,Z164,Z164⟩,⟨(R (R Z1410 u89 89) u123 123),Z7151,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2295,(R (R Z7669 u21 21) u85 85),Z2295,Z2295⟩,Z3707⟩,⟨⟨(R u65 Z437 65),Z6724,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1652 96),(R Z7270 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u115 Z2661 115),(R Z7801 u123 123),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z4745⟩,⟨⟨Z697,(R Z6846 u123 123),Z697,Z697⟩,⟨Z1929,(R (R Z7399 u21 21) u85 85),Z1929,Z1929⟩,(R u122 Z3094 122),Z5019⟩,⟨⟨(R Z1119 u21 21),(R Z6999 u123 123),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2083,(R Z7566 u123 123),Z2083,Z2083⟩,Z3397,Z5192⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5691,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1466,Z7182,Z1466,Z1466⟩,⟨(R Z2343 u111 111),(R Z7691 u89 89),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3793⟩,⟨⟨(R Z509 u66 66),Z6756,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1770,Z7313,Z1770,Z1770⟩,⟨Z2795,(R Z7851 u123 123),Z2795,Z2795⟩,Z4816⟩,⟨⟨(R Z774 u111 111),(R Z6883 u123 123),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1966,(R Z7436 u89 89),Z1966,Z1966⟩,(R u122 Z3190 122),Z5063⟩,⟨⟨Z1180,(R Z7051 u123 123),Z1180,Z1180⟩,⟨Z2166,(R Z7584 u89 89),Z2166,Z2166⟩,Z3452,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5361,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1245 96),(R Z7105 u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2207,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2207,Z2207⟩,Z3559⟩,⟨⟨(R Z296 u66 66),Z5842,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1577 32),(R (R Z7230 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),(R (R Z7716 u89 89) u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3854⟩,⟨⟨Z590,(R Z6795 u89 89),Z590,Z590⟩,⟨Z1848,(R Z7343 u89 89),Z1848,Z1848⟩,Z2879,Z4917⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6930 u123 123),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z2007,Z7492,Z2007,Z2007⟩,Z3319,Z5111⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5404,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1360,(R Z7124 u89 89),Z1360,Z1360⟩,⟨(R u48 Z2255 48),(R (R Z7655 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3644⟩,⟨⟨Z353,(R (R (R Z6485 u21 21) u85 85) u123 123),Z353,Z353⟩,⟨(R u32 Z1636 32),Z7249,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z7752 u123 123),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3881⟩,⟨⟨(R Z643 u9 9),(R (R Z6828 u21 21) u85 85),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7368 u123 123),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4971⟩,⟨⟨Z1018,(R (R Z6978 u21 21) u85 85),Z1018,Z1018⟩,⟨(R u48 Z2050 48),(R Z7515 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3357,Z5168⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5562,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),Z7158,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2315,(R (R Z7674 u21 21) u85 85),Z2315,Z2315⟩,Z3715⟩,⟨⟨(R u65 Z450 65),Z6732,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1712,(R Z7285 u123 123),Z1712,Z1712⟩,⟨Z2734,(R Z7817 u123 123),Z2734,Z2734⟩,Z4760⟩,⟨⟨Z719,Z6852,Z719,Z719⟩,⟨Z1943,(R Z7421 u123 123),Z1943,Z1943⟩,Z3134,Z5034⟩,⟨⟨Z1138,(R Z7025 u123 123),Z1138,Z1138⟩,⟨Z2110,(R (R Z7570 u21 21) u85 85),Z2110,Z2110⟩,Z3417,Z5200⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5764,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7191 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),(R Z7696 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3810⟩,⟨⟨Z519,Z6764,Z519,Z519⟩,⟨(R (R Z1791 u33 33) u51 51),Z7322,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R (R Z2810 u51 51) u53 53),Z4847⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6890 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1971,(R Z7440 u89 89),Z1971,Z1971⟩,Z3222,Z5069⟩,⟨⟨(R Z1200 u85 85),Z7058,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u122 Z2170 122),Z7591,(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3467,Z5276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5376,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R Z7110 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2217,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2217,Z2217⟩,Z3613⟩,⟨⟨Z309,Z5871,Z309,Z309⟩,⟨(R u32 Z1581 32),(R (R Z7234 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R (R Z7721 u89 89) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3863⟩,⟨⟨Z600,Z6808,Z600,Z600⟩,⟨Z1856,(R Z7347 u89 89),Z1856,Z1856⟩,Z2891,Z4929⟩,⟨⟨Z989,Z6949,Z989,Z989⟩,⟨(R Z2024 u111 111),(R (R (R Z7501 u21 21) u85 85) u89 89),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3323,Z5132⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5414,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1376,Z7130,Z1376,Z1376⟩,⟨(R u112 Z2274 112),(R (R Z7660 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3651⟩,⟨⟨Z380,(R Z6694 u123 123),Z380,Z380⟩,⟨(R u32 Z1642 32),Z7256,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u115 (R u113 Z2617 113) 115),Z7770,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3886⟩,⟨⟨Z653,(R Z6832 u89 89),Z653,Z653⟩,⟨(R (R Z1897 u33 33) u53 53),Z7376,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u57 Z3003 57),Z4994⟩,⟨⟨Z1030,(R Z6983 u89 89),Z1030,Z1030⟩,⟨(R u112 Z2065 112),Z7523,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3378,Z5174⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5570,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1445 96),(R Z7172 u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2328,(R (R (R Z7680 u21 21) u85 85) u123 123),Z2328,Z2328⟩,Z3756⟩,⟨⟨(R Z480 u9 9),(R Z6737 u89 89),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7295 u21 21) u85 85),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7832 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4768⟩,⟨⟨Z724,Z6859,Z724,Z724⟩,⟨Z1955,(R (R Z7427 u21 21) u85 85),Z1955,Z1955⟩,(R (R Z3156 u117 117) u121 121),Z5040⟩,⟨⟨(R Z1142 u85 85),(R (R Z7041 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R Z7576 u21 21) u85 85) u123 123),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3427,Z5206⟩⟩,⟨⟨⟨Z257,Z5772,Z257,Z257⟩,⟨(R u32 Z1535 32),(R Z7204 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),(R Z7700 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3820⟩,⟨⟨(R Z536 u9 9),Z6769,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u115 Z1808 115),Z7328,(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u115 Z2820 115),Z4864⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6903,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1975,Z7455,Z1975,Z1975⟩,Z3252,Z5078⟩,⟨⟨(R u32 Z1210 32),(R Z7066 u123 123),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2177,(R Z7603 u123 123),Z2177,Z2177⟩,Z3495,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5391,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1321,(R (R Z7114 u21 21) u85 85),Z1321,Z1321⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z7646 u21 21) u85 85),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3619⟩,⟨⟨Z323,(R (R (R Z6449 u21 21) u85 85) u89 89),Z323,Z323⟩,⟨(R u96 Z1601 96),(R Z7239 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2460 48),(R (R Z7728 u89 89) u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3873⟩,⟨⟨Z613,(R (R (R Z6818 u21 21) u85 85) u89 89),Z613,Z613⟩,⟨Z1860,(R Z7352 u89 89),Z1860,Z1860⟩,(R u57 (R u49 Z2908 49) 57),Z4938⟩,⟨⟨Z993,(R Z6969 u123 123),Z993,Z993⟩,⟨Z2030,(R (R Z7505 u21 21) u85 85),Z2030,Z2030⟩,Z3327,Z5150⟩⟩,⟨⟨⟨Z159,Z5488,Z159,Z159⟩,⟨Z1385,(R Z7143 u123 123),Z1385,Z1385⟩,⟨(R u112 Z2281 112),(R (R (R Z7665 u21 21) u85 85) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3665⟩,⟨⟨Z392,Z6717,Z392,Z392⟩,⟨(R u96 Z1647 96),(R Z7263 u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7785 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z4739⟩,⟨⟨Z666,(R (R Z6837 u89 89) u123 123),Z666,Z666⟩,⟨(R (R Z1920 u97 97) u117 117),Z7387,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3018,Z5013⟩,⟨⟨Z1039,(R Z6988 u89 89),Z1039,Z1039⟩,⟨(R u112 Z2073 112),Z7542,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3388,Z5181⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5680,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1452 96),Z7178,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2339,(R (R (R Z7687 u21 21) u85 85) u123 123),Z2339,Z2339⟩,Z3761⟩,⟨⟨Z498,Z6751,Z498,Z498⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7305 u123 123),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7838 u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4791⟩,⟨⟨Z749,(R Z6867 u123 123),Z749,Z749⟩,⟨Z1959,(R (R (R Z7432 u21 21) u85 85) u123 123),Z1959,Z1959⟩,(R Z3181 u58 58),Z5052⟩,⟨⟨(R Z1146 u85 85),Z7045,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2145,(R Z7580 u89 89),Z2145,Z2145⟩,Z3434,Z5248⟩⟩,⟨⟨⟨Z276,Z5800,Z276,Z276⟩,⟨(R u96 Z1549 96),(R (R Z7215 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),(R Z7705 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3825⟩,⟨⟨(R Z559 u67 67),(R Z6777 u123 123),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1821,(R (R Z7334 u21 21) u85 85),Z1821,Z1821⟩,Z2847,Z4887⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6910,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1990,(R Z7472 u123 123),Z1990,Z1990⟩,(R u48 (R u32 Z3280 32) 48),Z5086⟩,⟨⟨(R u32 Z1221 32),(R Z7071 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u122 Z2181 122),(R Z7621 u123 123),(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3501,Z5330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5356,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1241 96),(R Z7096 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2203,Z2203⟩,Z3515⟩,⟨⟨Z293,Z5833,Z293,Z293⟩,⟨(R u96 Z1560 96),(R (R (R Z7227 u21 21) u85 85) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),(R Z7712 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3831⟩,⟨⟨Z565,Z6787,Z565,Z565⟩,⟨Z1845,(R (R Z7339 u21 21) u85 85),Z1845,Z1845⟩,Z2869,Z4913⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6922,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2002,(R (R Z7489 u21 21) u85 85),Z2002,Z2002⟩,(R u112 (R u96 Z3309 96) 112),Z5107⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5399,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u122 Z1352 122),(R Z7120 u89 89),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2249 48),(R (R Z7652 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3639⟩,⟨⟨(R Z349 u67 67),(R (R Z6465 u21 21) u85 85),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1607 96),(R Z7244 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),Z7741,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3878⟩,⟨⟨Z622,(R (R Z6824 u21 21) u85 85),Z622,Z622⟩,⟨Z1868,Z7363,Z1868,Z1868⟩,(R u122 Z2988 122),Z4950⟩,⟨⟨Z1014,(R (R Z6975 u21 21) u85 85),Z1014,Z1014⟩,⟨(R u48 Z2044 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3351,Z5163⟩⟩,⟨⟨⟨Z165,Z5547,Z165,Z165⟩,⟨(R (R Z1412 u89 89) u123 123),Z7152,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2304,(R (R (R Z7671 u21 21) u85 85) u123 123),Z2304,Z2304⟩,Z3710⟩,⟨⟨(R u65 Z441 65),(R Z6729 u123 123),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1654 96),Z7272,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u115 Z2662 115),(R Z7806 u123 123),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z4749⟩,⟨⟨Z702,Z6847,Z702,Z702⟩,⟨Z1930,(R (R Z7411 u21 21) u85 85),Z1930,Z1930⟩,(R Z3103 u123 123),Z5029⟩,⟨⟨Z1133,Z7000,Z1133,Z1133⟩,⟨Z2084,(R (R (R Z7567 u21 21) u85 85) u89 89),Z2084,Z2084⟩,Z3399,Z5194⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5703,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1472,(R Z7186 u123 123),Z1472,Z1472⟩,⟨(R Z2345 u111 111),(R Z7692 u89 89),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3794⟩,⟨⟨(R Z510 u66 66),Z6757,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7318 u123 123),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2797,Z4822⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6885,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1968,(R Z7437 u89 89),Z1968,Z1968⟩,(R u122 Z3191 122),Z5065⟩,⟨⟨Z1191,Z7053,Z1191,Z1191⟩,⟨Z2167,(R (R Z7586 u89 89) u123 123),Z2167,Z2167⟩,Z3456,Z5271⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5362,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1247 96),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2209,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2209,Z2209⟩,Z3560⟩,⟨⟨(R Z298 u66 66),Z5848,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1578 32),(R (R Z7231 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R Z7717 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3858⟩,⟨⟨Z591,Z6796,Z591,Z591⟩,⟨Z1851,(R Z7344 u89 89),Z1851,Z1851⟩,Z2887,Z4921⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R Z6934 u21 21) u85 85),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2010,Z7493,Z2010,Z2010⟩,Z3320,Z5113⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5406,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1363,(R (R Z7126 u89 89) u123 123),Z1363,Z1363⟩,⟨(R u48 Z2260 48),(R (R Z7656 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3645⟩,⟨⟨Z354,(R (R (R Z6486 u21 21) u85 85) u123 123),Z354,Z354⟩,⟨(R u32 Z1638 32),Z7250,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z7764 u123 123),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3882⟩,⟨⟨(R Z644 u9 9),(R Z6829 u89 89),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1893 u33 33),Z7370,(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4975⟩,⟨⟨Z1027,(R (R (R Z6980 u21 21) u85 85) u123 123),Z1027,Z1027⟩,⟨(R u112 Z2058 112),(R Z7518 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3359,Z5170⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5564,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),(R Z7161 u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2318,(R (R (R Z7676 u21 21) u85 85) u123 123),Z2318,Z2318⟩,Z3716⟩,⟨⟨(R Z455 u89 89),Z6734,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1723,(R Z7288 u123 123),Z1723,Z1723⟩,⟨Z2750,(R Z7821 u123 123),Z2750,Z2750⟩,Z4761⟩,⟨⟨Z720,(R Z6854 u123 123),Z720,Z720⟩,⟨Z1951,(R (R (R Z7423 u21 21) u85 85) u89 89),Z1951,Z1951⟩,Z3147,Z5035⟩,⟨⟨Z1139,(R Z7032 u123 123),Z1139,Z1139⟩,⟨Z2116,(R (R Z7572 u21 21) u85 85),Z2116,Z2116⟩,Z3418,Z5201⟩⟩,⟨⟨⟨Z247,Z5766,Z247,Z247⟩,⟨(R u32 Z1530 32),(R Z7200 u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),(R Z7697 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3813⟩,⟨⟨Z522,Z6766,Z522,Z522⟩,⟨Z1796,Z7323,Z1796,Z1796⟩,(R (R Z2813 u51 51) u53 53),Z4860⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6893,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1972,(R (R Z7442 u89 89) u123 123),Z1972,Z1972⟩,Z3234,Z5071⟩,⟨⟨Z1201,Z7059,Z1201,Z1201⟩,⟨Z2171,(R Z7595 u123 123),Z2171,Z2171⟩,Z3488,Z5285⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5378,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1310,(R (R Z7111 u21 21) u85 85),Z1310,Z1310⟩,⟨Z2219,(R (R Z7643 u21 21) u85 85),Z2219,Z2219⟩,Z3614⟩,⟨⟨Z310,Z6105,Z310,Z310⟩,⟨(R u32 Z1582 32),(R (R (R Z7236 u21 21) u85 85) u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R Z7722 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3864⟩,⟨⟨Z606,Z6809,Z606,Z606⟩,⟨Z1857,(R Z7348 u89 89),Z1857,Z1857⟩,Z2892,Z4930⟩,⟨⟨Z990,Z6951,Z990,Z990⟩,⟨(R Z2025 u111 111),(R (R Z7502 u21 21) u85 85),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3324,Z5134⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5417,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1377,Z7131,Z1377,Z1377⟩,⟨(R u112 Z2275 112),(R (R Z7661 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3658⟩,⟨⟨Z382,Z6713,Z382,Z382⟩,⟨(R u96 Z1643 96),Z7257,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u115 Z2626 115) u123 123),(R Z7774 u123 123),(R (R u115 Z2626 115) u123 123),(R (R u115 Z2626 115) u123 123)⟩,Z4733⟩,⟨⟨Z654,(R Z6833 u89 89),Z654,Z654⟩,⟨Z1899,Z7377,Z1899,Z1899⟩,(R u57 Z3011 57),Z4998⟩,⟨⟨Z1031,(R Z6984 u89 89),Z1031,Z1031⟩,⟨(R u112 Z2067 112),Z7525,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3380,Z5176⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5575,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1446 96),Z7175,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2329,(R (R Z7681 u21 21) u85 85),Z2329,Z2329⟩,Z3758⟩,⟨⟨(R Z483 u9 9),Z6741,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7296 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7833,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4774⟩,⟨⟨Z735,(R Z6861 u123 123),Z735,Z735⟩,⟨Z1956,(R (R Z7428 u21 21) u85 85),Z1956,Z1956⟩,(R (R Z3157 u117 117) u121 121),Z5043⟩,⟨⟨(R Z1143 u85 85),(R Z7042 u89 89),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7577 u21 21) u85 85),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3428,Z5208⟩⟩,⟨⟨⟨Z261,Z5775,Z261,Z261⟩,⟨(R u96 Z1546 96),Z7205,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),(R Z7701 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3821⟩,⟨⟨(R Z538 u9 9),Z6770,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7330 u123 123),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u115 Z2830 115),Z4866⟩,⟨⟨Z883,(R (R Z6905 u21 21) u85 85),Z883,Z883⟩,⟨Z1976,(R Z7459 u123 123),Z1976,Z1976⟩,(R (R Z3260 u111 111) u123 123),Z5080⟩,⟨⟨(R u32 Z1216 32),Z7067,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u122 Z2178 122),(R Z7610 u123 123),(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3496,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5393,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1347,(R (R (R Z7116 u21 21) u85 85) u123 123),Z1347,Z1347⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z7647 u21 21) u85 85),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3620⟩,⟨⟨Z326,(R (R (R Z6450 u21 21) u85 85) u89 89),Z326,Z326⟩,⟨(R u96 Z1602 96),(R Z7240 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2469 48),(R Z7729 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3874⟩,⟨⟨Z614,(R (R Z6819 u21 21) u85 85),Z614,Z614⟩,⟨Z1863,Z7353,Z1863,Z1863⟩,(R u57 (R u49 Z2910 49) 57),Z4940⟩,⟨⟨Z995,(R (R (R Z6971 u21 21) u85 85) u89 89),Z995,Z995⟩,⟨(R u48 Z2035 48),(R (R Z7506 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3328,Z5151⟩⟩,⟨⟨⟨Z160,Z5497,Z160,Z160⟩,⟨Z1394,Z7145,Z1394,Z1394⟩,⟨(R u112 Z2285 112),(R (R Z7666 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3668⟩,⟨⟨Z403,(R (R Z6719 u21 21) u85 85),Z403,Z403⟩,⟨(R u96 Z1648 96),Z7265,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7792 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4741⟩,⟨⟨Z671,(R Z6838 u89 89),Z671,Z671⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7390 u123 123),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3052,Z5014⟩,⟨⟨Z1040,(R (R Z6990 u89 89) u123 123),Z1040,Z1040⟩,⟨(R u112 Z2074 112),(R Z7544 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3392,Z5182⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5685,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1456 96),Z7179,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2340,(R Z7688 u89 89),Z2340,Z2340⟩,Z3762⟩,⟨⟨Z501,(R (R Z6752 u21 21) u85 85),Z501,Z501⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7307,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7842 u123 123),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4793⟩,⟨⟨Z761,Z6870,Z761,Z761⟩,⟨Z1960,(R (R Z7433 u21 21) u85 85),Z1960,Z1960⟩,Z3182,Z5056⟩,⟨⟨Z1166,Z7046,Z1166,Z1166⟩,⟨(R Z2159 u58 58),(R Z7581 u89 89),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3439,Z5250⟩⟩,⟨⟨⟨Z277,Z5817,Z277,Z277⟩,⟨(R u96 Z1556 96),(R Z7216 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R Z7706 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3826⟩,⟨⟨(R Z560 u67 67),Z6780,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1822,(R (R Z7335 u21 21) u85 85),Z1822,Z1822⟩,Z2864,Z4892⟩,⟨⟨Z920,(R Z6915 u123 123),Z920,Z920⟩,⟨Z1993,Z7474,Z1993,Z1993⟩,(R u48 (R u32 Z3283 32) 48),Z5087⟩,⟨⟨(R u96 Z1229 96),(R Z7080 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u122 Z2182 122),(R Z7625 u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3503,Z5333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5357,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1242 96),Z7099,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2204,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2204,Z2204⟩,Z3531⟩,⟨⟨(R Z294 u66 66),Z5839,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1572,(R (R Z7228 u21 21) u85 85),Z1572,Z1572⟩,⟨(R u112 Z2389 112),(R Z7713 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3832⟩,⟨⟨Z567,Z6793,Z567,Z567⟩,⟨Z1846,(R (R (R Z7341 u21 21) u85 85) u123 123),Z1846,Z1846⟩,Z2870,Z4914⟩,⟨⟨Z936,Z6925,Z936,Z936⟩,⟨Z2004,(R Z7490 u89 89),Z2004,Z2004⟩,(R u112 (R u96 Z3310 96) 112),Z5108⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5401,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u122 Z1353 122),(R Z7121 u89 89),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2253 48),(R (R Z7653 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3641⟩,⟨⟨(R Z351 u67 67),(R (R Z6467 u21 21) u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1608 96),(R (R Z7246 u89 89) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R Z7746 u123 123),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,Z3879⟩,⟨⟨Z626,(R (R Z6825 u21 21) u85 85),Z626,Z626⟩,⟨Z1869,Z7364,Z1869,Z1869⟩,(R u122 Z2991 122),Z4960⟩,⟨⟨Z1015,(R (R Z6976 u21 21) u85 85),Z1015,Z1015⟩,⟨(R u48 Z2047 48),(R Z7512 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3352,Z5165⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5549,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1418 32),Z7154,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2310,(R (R Z7672 u21 21) u85 85),Z2310,Z2310⟩,Z3712⟩,⟨⟨(R u65 Z443 65),Z6730,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1656 96),(R Z7276 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2671,Z7808,Z2671,Z2671⟩,Z4752⟩,⟨⟨Z714,Z6848,Z714,Z714⟩,⟨Z1931,(R Z7412 u89 89),Z1931,Z1931⟩,Z3105,Z5030⟩,⟨⟨Z1134,(R Z7007 u123 123),Z1134,Z1134⟩,⟨(R u57 Z2089 57),(R (R Z7568 u21 21) u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412,Z5196⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5706,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1502,Z7189,Z1502,Z1502⟩,⟨(R u48 Z2349 48),(R Z7693 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3795⟩,⟨⟨Z512,Z6760,Z512,Z512⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7320 u21 21) u85 85),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2807,Z4824⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6887,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1969,(R Z7438 u89 89),Z1969,Z1969⟩,Z3208,Z5066⟩,⟨⟨Z1194,Z7055,Z1194,Z1194⟩,⟨(R u122 Z2168 122),(R Z7587 u89 89),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3460,Z5273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5374,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1258 57),(R (R Z7108 u21 21) u85 85),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2210,(R (R (R Z7639 u21 21) u85 85) u89 89),Z2210,Z2210⟩,Z3572⟩,⟨⟨Z300,Z5858,Z300,Z300⟩,⟨(R u32 Z1579 32),(R (R Z7232 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),(R Z7718 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3861⟩,⟨⟨Z593,(R (R Z6806 u21 21) u85 85),Z593,Z593⟩,⟨Z1853,(R Z7345 u89 89),Z1853,Z1853⟩,Z2888,Z4923⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6935 u89 89),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2016,Z7497,Z2016,Z2016⟩,Z3321,Z5130⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5407,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1374,(R Z7127 u89 89),Z1374,Z1374⟩,⟨(R u112 Z2269 112),(R (R (R Z7658 u21 21) u85 85) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3647⟩,⟨⟨Z378,(R (R (R Z6488 u21 21) u85 85) u123 123),Z378,Z378⟩,⟨(R u32 Z1639 32),Z7253,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z7768 u123 123),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3884⟩,⟨⟨Z646,(R Z6830 u89 89),Z646,Z646⟩,⟨(R (R Z1894 u33 33) u53 53),Z7371,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4977⟩,⟨⟨Z1028,(R (R Z6981 u21 21) u85 85),Z1028,Z1028⟩,⟨(R u112 Z2061 112),(R (R Z7520 u89 89) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3372,Z5171⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5566,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1440 96),(R Z7168 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,(R (R Z7677 u21 21) u85 85),Z2326,Z2326⟩,Z3719⟩,⟨⟨Z459,Z6735,Z459,Z459⟩,⟨(R Z1734 u33 33),(R Z7292 u123 123),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7825 u123 123),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z4764⟩,⟨⟨Z721,Z6856,Z721,Z721⟩,⟨Z1953,(R (R Z7424 u21 21) u85 85),Z1953,Z1953⟩,(R (R Z3152 u117 117) u121 121),Z5036⟩,⟨⟨Z1140,(R Z7036 u123 123),Z1140,Z1140⟩,⟨Z2122,(R (R Z7573 u21 21) u85 85),Z2122,Z2122⟩,Z3422,Z5202⟩⟩,⟨⟨⟨Z250,Z5768,Z250,Z250⟩,⟨(R u32 Z1533 32),Z7202,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R Z7698 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3816⟩,⟨⟨Z531,(R (R Z6767 u21 21) u85 85),Z531,Z531⟩,⟨(R u115 Z1797 115),Z7324,(R u115 Z1797 115),(R u115 Z1797 115)⟩,(R u115 Z2818 115),Z4861⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6899 u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1973,(R Z7443 u89 89),Z1973,Z1973⟩,Z3235,Z5072⟩,⟨⟨(R u32 Z1203 32),Z7060,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u122 Z2172 122),Z7600,(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3489,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5380,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1313,(R (R Z7112 u21 21) u85 85),Z1313,Z1313⟩,⟨Z2224,(R (R Z7644 u21 21) u85 85),Z2224,Z2224⟩,Z3615⟩,⟨⟨Z320,Z6107,Z320,Z320⟩,⟨(R u96 Z1599 96),(R (R Z7237 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2456 48),(R Z7723 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3866⟩,⟨⟨Z611,Z6814,Z611,Z611⟩,⟨Z1858,(R Z7349 u89 89),Z1858,Z1858⟩,(R u57 (R u49 Z2904 49) 57),Z4935⟩,⟨⟨Z991,(R (R Z6959 u21 21) u85 85),Z991,Z991⟩,⟨(R Z2028 u111 111),(R (R Z7503 u21 21) u85 85),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3325,Z5136⟩⟩,⟨⟨⟨Z141,Z5426,Z141,Z141⟩,⟨Z1380,(R Z7135 u123 123),Z1380,Z1380⟩,⟨(R u112 Z2279 112),(R (R Z7662 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3661⟩,⟨⟨Z383,Z6714,Z383,Z383⟩,⟨(R u96 Z1644 96),Z7258,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2628,(R Z7780 u123 123),Z2628,Z2628⟩,Z4734⟩,⟨⟨Z660,(R Z6834 u89 89),Z660,Z660⟩,⟨Z1906,(R Z7381 u123 123),Z1906,Z1906⟩,(R u57 Z3012 57),Z5000⟩,⟨⟨Z1037,(R Z6985 u89 89),Z1037,Z1037⟩,⟨(R u112 Z2070 112),(R Z7529 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3384,Z5177⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5582,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1450 96),(R (R Z7176 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2331,(R (R (R Z7683 u21 21) u85 85) u123 123),Z2331,Z2331⟩,Z3759⟩,⟨⟨(R Z484 u9 9),(R Z6746 u123 123),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1749,Z7300,Z1749,Z1749⟩,⟨Z2776,(R Z7835 u123 123),Z2776,Z2776⟩,Z4785⟩,⟨⟨Z736,Z6863,Z736,Z736⟩,⟨Z1957,(R (R Z7429 u21 21) u85 85),Z1957,Z1957⟩,Z3158,Z5045⟩,⟨⟨(R Z1144 u85 85),Z7043,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7578 u89 89),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3430,Z5223⟩⟩,⟨⟨⟨Z270,Z5777,Z270,Z270⟩,⟨(R u96 Z1547 96),Z7207,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),(R (R Z7703 u89 89) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3823⟩,⟨⟨Z545,Z6771,Z545,Z545⟩,⟨Z1818,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1818,Z1818⟩,(R Z2837 u117 117),Z4881⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6906 u89 89),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1977,Z7463,Z1977,Z1977⟩,(R (R Z3262 u111 111) u123 123),Z5081⟩,⟨⟨(R u32 Z1218 32),Z7069,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u122 Z2179 122),(R Z7616 u123 123),(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3498,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u122 Z1348 122),(R (R Z7117 u21 21) u85 85),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2242,(R (R Z7648 u21 21) u85 85),Z2242,Z2242⟩,Z3632⟩,⟨⟨Z328,(R (R (R Z6451 u21 21) u85 85) u89 89),Z328,Z328⟩,⟨(R u96 Z1604 96),(R Z7241 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),(R (R Z7732 u89 89) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3875⟩,⟨⟨Z616,(R (R Z6821 u21 21) u85 85),Z616,Z616⟩,⟨Z1864,Z7355,Z1864,Z1864⟩,(R u57 (R u49 Z2911 49) 57),Z4944⟩,⟨⟨Z997,(R (R Z6972 u21 21) u85 85),Z997,Z997⟩,⟨(R u48 Z2038 48),(R (R Z7507 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3335,Z5153⟩⟩,⟨⟨⟨Z161,Z5522,Z161,Z161⟩,⟨Z1403,Z7146,Z1403,Z1403⟩,⟨(R u112 Z2286 112),(R (R Z7667 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3670⟩,⟨⟨Z405,(R Z6720 u89 89),Z405,Z405⟩,⟨(R u96 Z1649 96),Z7266,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7796 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4743⟩,⟨⟨Z676,Z6841,Z676,Z676⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7393 u123 123),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R Z3075 u58 58),Z5015⟩,⟨⟨Z1095,(R Z6991 u89 89),Z1095,Z1095⟩,⟨(R u112 Z2076 112),(R Z7550 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3394,Z5188⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5687,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1457 96),Z7180,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2341,(R Z7689 u89 89),Z2341,Z2341⟩,Z3763⟩,⟨⟨(R Z506 u66 66),(R Z6753 u89 89),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z7309 u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7844 u123 123),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4795⟩,⟨⟨(R Z772 u111 111),(R Z6872 u123 123),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1962,(R Z7434 u89 89),Z1962,Z1962⟩,(R Z3184 u58 58),Z5058⟩,⟨⟨Z1167,Z7047,Z1167,Z1167⟩,⟨Z2164,(R Z7582 u89 89),Z2164,Z2164⟩,Z3445,Z5256⟩⟩,⟨⟨⟨Z281,Z5819,Z281,Z281⟩,⟨(R u96 Z1557 96),Z7217,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),(R Z7708 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3827⟩,⟨⟨(R Z562 u67 67),(R (R Z6781 u21 21) u85 85),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1828,(R (R Z7336 u21 21) u85 85),Z1828,Z1828⟩,Z2865,Z4899⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6916,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1996,(R Z7477 u123 123),Z1996,Z1996⟩,(R u48 (R u32 Z3284 32) 48),Z5088⟩,⟨⟨(R u96 Z1235 96),(R Z7084 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2184,(R Z7628 u123 123),Z2184,Z2184⟩,Z3505,Z5338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5359,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1244 96),Z7103,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2205,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2205,Z2205⟩,Z3540⟩,⟨⟨(R Z295 u66 66),Z5841,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1574 32),(R (R Z7229 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),(R Z7714 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3841⟩,⟨⟨Z588,(R (R Z6794 u21 21) u85 85),Z588,Z588⟩,⟨Z1847,(R (R Z7342 u21 21) u85 85),Z1847,Z1847⟩,Z2878,Z4915⟩,⟨⟨Z941,Z6926,Z941,Z941⟩,⟨Z2006,Z7491,Z2006,Z2006⟩,Z3317,Z5109⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5402,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1354 u89 89),(R Z7122 u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z7654 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3642⟩,⟨⟨(R Z352 u67 67),(R (R Z6479 u21 21) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1630 32),(R Z7247 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z7750,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3880⟩,⟨⟨Z628,(R (R (R Z6827 u21 21) u85 85) u123 123),Z628,Z628⟩,⟨Z1871,Z7366,Z1871,Z1871⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4969⟩,⟨⟨Z1017,(R (R Z6977 u21 21) u85 85),Z1017,Z1017⟩,⟨(R u48 Z2048 48),(R Z7514 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3355,Z5166⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5559,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R Z7156 u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2313,(R (R Z7673 u21 21) u85 85),Z2313,Z2313⟩,Z3713⟩,⟨⟨(R u65 Z447 65),Z6731,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1658 96),(R Z7281 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2680 u114 114),(R Z7813 u123 123),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4758⟩,⟨⟨Z718,Z6850,Z718,Z718⟩,⟨Z1934,Z7414,Z1934,Z1934⟩,(R u57 Z3117 57),Z5032⟩,⟨⟨Z1137,(R Z7020 u123 123),Z1137,Z1137⟩,⟨(R u57 Z2095 57),(R (R Z7569 u21 21) u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413,Z5198⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5761,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1508,(R (R Z7190 u21 21) u85 85),Z1508,Z1508⟩,⟨(R u48 Z2350 48),(R (R Z7695 u89 89) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3799⟩,⟨⟨Z518,(R Z6762 u123 123),Z518,Z518⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7321 u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R (R Z2808 u51 51) u53 53),Z4839⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6889 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1970,(R Z7439 u89 89),Z1970,Z1970⟩,Z3211,Z5067⟩,⟨⟨(R Z1197 u85 85),(R Z7057 u89 89),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2169,Z7589,Z2169,Z2169⟩,Z3465,Z5275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z7109 u21 21) u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2212,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z2212,Z2212⟩,Z3579⟩,⟨⟨Z308,Z5862,Z308,Z308⟩,⟨(R u32 Z1580 32),(R (R Z7233 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),(R Z7719 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3862⟩,⟨⟨Z595,(R Z6807 u89 89),Z595,Z595⟩,⟨Z1854,(R Z7346 u89 89),Z1854,Z1854⟩,Z2890,Z4927⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z6947 u21 21) u85 85),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2019,(R Z7499 u123 123),Z2019,Z2019⟩,Z3322,Z5131⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5413,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1375,Z7128,Z1375,Z1375⟩,⟨(R u112 Z2273 112),(R (R Z7659 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3649⟩,⟨⟨Z379,(R Z6518 u89 89),Z379,Z379⟩,⟨(R u32 Z1640 32),(R Z7255 u123 123),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7769,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3885⟩,⟨⟨Z651,(R Z6831 u89 89),Z651,Z651⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7375 u123 123),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u57 Z3002 57),Z4992⟩,⟨⟨Z1029,(R Z6982 u89 89),Z1029,Z1029⟩,⟨(R u112 Z2064 112),(R Z7521 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3375,Z5172⟩⟩,⟨⟨⟨Z194,Z5568,Z194,Z194⟩,⟨(R u96 Z1444 96),Z7169,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,(R (R Z7678 u21 21) u85 85),Z2327,Z2327⟩,Z3733⟩,⟨⟨Z472,(R (R Z6736 u21 21) u85 85),Z472,Z472⟩,⟨(R (R Z1735 u33 33) u50 50),Z7294,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7828 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4766⟩,⟨⟨Z723,Z6857,Z723,Z723⟩,⟨Z1954,(R (R Z7425 u21 21) u85 85),Z1954,Z1954⟩,(R (R Z3153 u117 117) u121 121),Z5038⟩,⟨⟨Z1141,Z7037,Z1141,Z1141⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7574 u21 21) u85 85),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3424,Z5204⟩⟩,⟨⟨⟨Z251,Z5770,Z251,Z251⟩,⟨(R u32 Z1534 32),(R (R Z7203 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),(R Z7699 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3817⟩,⟨⟨(R Z533 u9 9),(R Z6768 u89 89),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u115 Z1799 115),Z7325,(R u115 Z1799 115),(R u115 Z1799 115)⟩,(R u115 Z2819 115),Z4862⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6901,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1974,(R Z7451 u123 123),Z1974,Z1974⟩,Z3236,Z5076⟩,⟨⟨(R u32 Z1206 32),Z7064,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u122 Z2176 122),Z7601,(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3491,Z5294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5390,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1315,(R (R Z7113 u21 21) u85 85),Z1315,Z1315⟩,⟨Z2230,(R (R Z7645 u21 21) u85 85),Z2230,Z2230⟩,Z3617⟩,⟨⟨Z322,Z6255,Z322,Z322⟩,⟨(R u96 Z1600 96),(R Z7238 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2457 48),(R (R Z7725 u89 89) u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3868⟩,⟨⟨Z612,(R Z6816 u123 123),Z612,Z612⟩,⟨Z1859,(R (R Z7351 u89 89) u123 123),Z1859,Z1859⟩,(R u57 (R u49 Z2907 49) 57),Z4936⟩,⟨⟨Z992,(R Z6960 u89 89),Z992,Z992⟩,⟨(R Z2029 u111 111),(R (R Z7504 u21 21) u85 85),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3326,Z5149⟩⟩,⟨⟨⟨Z158,Z5481,Z158,Z158⟩,⟨Z1383,Z7138,Z1383,Z1383⟩,⟨(R u112 Z2280 112),(R (R Z7663 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3663⟩,⟨⟨Z386,Z6715,Z386,Z386⟩,⟨(R u96 Z1645 96),Z7261,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2647,Z7783,Z2647,Z2647⟩,Z4737⟩,⟨⟨Z663,(R Z6835 u89 89),Z663,Z663⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7386 u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u57 Z3015 57),Z5001⟩,⟨⟨Z1038,(R Z6987 u89 89),Z1038,Z1038⟩,⟨(R u112 Z2071 112),Z7539,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3385,Z5179⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5666,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1451 96),(R Z7177 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2338,(R (R Z7684 u21 21) u85 85),Z2338,Z2338⟩,Z3760⟩,⟨⟨Z491,Z6748,Z491,Z491⟩,⟨(R (R Z1759 u97 97) u114 114),Z7301,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2780,Z7836,Z2780,Z2780⟩,Z4789⟩,⟨⟨Z738,Z6865,Z738,Z738⟩,⟨Z1958,(R (R Z7430 u21 21) u85 85),Z1958,Z1958⟩,(R Z3179 u58 58),Z5046⟩,⟨⟨(R Z1145 u85 85),Z7044,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2136,(R Z7579 u89 89),Z2136,Z2136⟩,Z3433,Z5225⟩⟩,⟨⟨⟨Z272,Z5784,Z272,Z272⟩,⟨(R u96 Z1548 96),(R Z7213 u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),(R Z7704 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3824⟩,⟨⟨Z550,Z6772,Z550,Z550⟩,⟨Z1819,(R (R Z7333 u21 21) u85 85),Z1819,Z1819⟩,Z2841,Z4885⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6907,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1989,(R Z7466 u123 123),Z1989,Z1989⟩,(R u48 (R u32 Z3274 32) 48),Z5082⟩,⟨⟨(R u32 Z1219 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2180,Z7619,Z2180,Z2180⟩,Z3500,Z5328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5396,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1350,(R Z7118 u89 89),Z1350,Z1350⟩,⟨(R u48 Z2243 48),(R (R (R Z7650 u21 21) u85 85) u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3633⟩,⟨⟨Z340,(R (R (R Z6452 u21 21) u85 85) u89 89),Z340,Z340⟩,⟨(R u96 Z1605 96),(R Z7242 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),Z7735,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3876⟩,⟨⟨Z617,(R (R Z6822 u21 21) u85 85),Z617,Z617⟩,⟨Z1865,(R Z7360 u123 123),Z1865,Z1865⟩,(R u57 (R u49 Z2913 49) 57),Z4946⟩,⟨⟨Z999,(R (R Z6973 u21 21) u85 85),Z999,Z999⟩,⟨(R u48 Z2039 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3337,Z5155⟩⟩,⟨⟨⟨Z163,Z5543,Z163,Z163⟩,⟨(R (R Z1408 u89 89) u123 123),(R Z7150 u123 123),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u112 Z2287 112),(R (R Z7668 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3680⟩,⟨⟨(R u65 Z434 65),Z6721,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1651 96),Z7268,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u115 Z2659 115),Z7797,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z4744⟩,⟨⟨Z694,Z6842,Z694,Z694⟩,⟨Z1924,(R Z7397 u123 123),Z1924,Z1924⟩,(R u122 Z3092 122),Z5017⟩,⟨⟨Z1114,Z6993,Z1114,Z1114⟩,⟨Z2079,(R Z7562 u123 123),Z2079,Z2079⟩,Z3395,Z5189⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5689,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1458 96),Z7181,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2342 u111 111),(R Z7690 u89 89),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3764⟩,⟨⟨(R Z507 u66 66),Z6754,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1765,Z7312,Z1765,Z1765⟩,⟨Z2787,(R Z7848 u123 123),Z2787,Z2787⟩,Z4797⟩,⟨⟨(R Z773 u111 111),(R Z6879 u123 123),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1963,(R Z7435 u89 89),Z1963,Z1963⟩,(R u122 Z3189 122),Z5061⟩,⟨⟨(R Z1172 u21 21),Z7049,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u122 Z2165 122),(R Z7583 u89 89),(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3446,Z5269⟩⟩,⟨⟨⟨Z282,Z5821,Z282,Z282⟩,⟨(R u96 Z1558 96),Z7218,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),(R (R Z7710 u89 89) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3829⟩,⟨⟨(R Z563 u67 67),Z6783,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1834,(R (R Z7337 u21 21) u85 85),Z1834,Z1834⟩,Z2866,Z4904⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6920 u21 21) u85 85),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1998,(R Z7481 u123 123),Z1998,Z1998⟩,(R u112 (R u96 Z3300 96) 112),Z5094⟩,⟨⟨(R u96 Z1236 96),Z7091,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,(R Z7632 u123 123),Z2189,Z2189⟩,Z3506,Z5339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21916 ok21916)
