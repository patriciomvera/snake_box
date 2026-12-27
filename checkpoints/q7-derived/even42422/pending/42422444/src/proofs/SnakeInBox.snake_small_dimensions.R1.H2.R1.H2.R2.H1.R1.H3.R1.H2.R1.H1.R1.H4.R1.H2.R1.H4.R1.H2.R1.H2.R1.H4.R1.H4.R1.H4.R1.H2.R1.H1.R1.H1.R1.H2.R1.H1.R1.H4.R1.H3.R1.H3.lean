import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s10216 : Store4 := (node (node (node (node (node (lf 548875) (lf 135804250415255) (lf 1261594) (lf 548875)) (node (lf 32437673615371) (lf 23757406274) (lf 32437673615371) (lf 32437673615371)) (node (lf 9076653869361651925142) (lf 3326259) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033081278475) (lf 918829986596020270) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 5033287691) (lf 1794139) (lf 137450899849266) (lf 5033287691)) (node (lf 52228882915351) (lf 1684412239320891446) (lf 52228882915351) (lf 52228882915351)) (node (lf 1126004373065261234) (lf 3342675) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121509793849485) (lf 1144026463994478659) (lf 121509793849485) (lf 121509793849485))) (node (node (lf 10671497359) (lf 9224371956933029675162) (lf 130855172161606) (lf 10671497359)) (node (lf 3288702989) (lf 1148555360443547838) (lf 3288702989) (lf 3288702989)) (node (lf 8523341879) (lf 3342697) (lf 8523341879) (lf 8523341879)) (node (lf 131405532717199) (lf 115458116829196) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 30238650343447) (lf 14967070927) (lf 30238650343447) (lf 30238650343447)) (node (lf 168229171806259) (lf 3277079) (lf 168229171806259) (lf 168229171806259)) (node (lf 1515697) (lf 927820693310562320) (lf 1515697) (lf 1515697)) (node (lf 14631485651) (lf 9224173755661961019406) (lf 14631485651) (lf 14631485651)))) (node (node (node (lf 1630351) (lf 135804116164807) (lf 1359910) (lf 1630351)) (node (lf 10404369013426366930954) (lf 7449960523) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16711622839) (lf 3547567) (lf 16711622839) (lf 16711622839)) (node (lf 99740291233317385788735498) (lf 1116988373153112110) (lf 99740291233317385788735498) (lf 99740291233317385788735498))) (node (node (lf 9887797121270329483274) (lf 121510733439179) (lf 1949806) (lf 9887797121270329483274)) (node (lf 855771350710796430) (lf 136356019486902) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 3318163) (lf 1548349) (lf 1548349)) (node (lf 1695823) (lf 1117009263874179139) (lf 1695823) (lf 1695823))) (node (node (lf 1140973581) (lf 8389369933) (lf 135253487173706) (lf 1140973581)) (node (lf 1433647) (lf 3252619) (lf 1433647) (lf 1433647)) (node (lf 12819325103) (lf 3252619) (lf 12819325103) (lf 12819325103)) (node (lf 14027448521) (lf 9076473702282449567758) (lf 14027448521) (lf 14027448521))) (node (node (lf 1252047979033116695) (lf 14967038111) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12483739827) (lf 3178789) (lf 12483739827) (lf 12483739827)) (node (lf 680003) (lf 1143997876692082712) (lf 680003) (lf 680003)) (node (lf 14832804051) (lf 135249460641806) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 108862792450190) (lf 14564384969) (lf 108862791794726) (lf 108862792450190)) (node (lf 119857371906203) (lf 139654084813006) (lf 119857371906203) (lf 119857371906203)) (node (lf 16711622809) (lf 3244363) (lf 16711622809) (lf 16711622809)) (node (lf 13826097355) (lf 1144014369366499382) (lf 13826097355) (lf 13826097355))) (node (node (lf 112160656195725) (lf 122610245066907) (lf 135253487173706) (lf 112160656195725)) (node (lf 999903581552427150) (lf 68727732002875) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12685107373) (lf 3162467) (lf 12685107373) (lf 12685107373)) (node (lf 100948774286038799349235726) (lf 963862689435271192) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 936845489248256140) (lf 14832804045) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1071961176664227982) (lf 3326211) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 17114325175) (lf 3219847) (lf 17114325175) (lf 17114325175)) (node (lf 16174948497) (lf 1163278) (lf 16174948497) (lf 16174948497))) (node (node (lf 14429708439) (lf 1585318752055656528) (lf 14429708439) (lf 14429708439)) (node (lf 12685058227) (lf 3326245) (lf 12685058227) (lf 12685058227)) (node (lf 1468220762757849154) (lf 900806791725080606) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 47834326425623) (lf 1228822) (lf 47834326425623) (lf 47834326425623)))) (node (node (node (lf 1006739467) (lf 16711885013) (lf 108863597101106) (lf 1006739467)) (node (lf 10537361549) (lf 2023543) (lf 10537361549) (lf 10537361549)) (node (lf 138001394393243) (lf 3195219) (lf 138001394393243) (lf 138001394393243)) (node (lf 1495245659191222346) (lf 1144016568389754938) (lf 1495245659191222346) (lf 1495245659191222346))) (node (node (lf 43432789811215) (lf 120410684874907) (lf 9076707909254282559538) (lf 43432789811215)) (node (lf 1368103) (lf 69827243729007) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 3309923) (lf 12685058205) (lf 12685058205)) (node (lf 122609439695047) (lf 78074720927756) (lf 122609439695047) (lf 122609439695047))) (node (node (lf 14228357272) (lf 8523604055) (lf 14228357272) (lf 14228357272)) (node (lf 16174686353) (lf 3326217) (lf 16174686353) (lf 16174686353)) (node (lf 1564857) (lf 3506559) (lf 1564857) (lf 1564857)) (node (lf 1522266157846519874) (lf 137448483930126) (lf 1522266157846519874) (lf 1522266157846519874))) (node (node (lf 1261056277933662230) (lf 1810649) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 65424633258023) (lf 3195187) (lf 65424633258023) (lf 65424633258023)) (node (lf 598087) (lf 1144001175226966046) (lf 598087) (lf 598087)) (node (lf 103367511432038389123694614) (lf 108861718052886) (lf 103367511432038389123694614) (lf 103367511432038389123694614))))) (node (node (node (node (lf 17314627594) (lf 122609976631495) (lf 135250265948186) (lf 17314627594)) (node (lf 50029859659787) (lf 8121098313) (lf 50029859659787) (lf 50029859659787)) (node (lf 3825655861) (lf 3350935) (lf 3825655861) (lf 3825655861)) (node (lf 58829174300683) (lf 927837185984978990) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 5033385995) (lf 67626072694859) (lf 1622086) (lf 5033385995)) (node (lf 105014032031895) (lf 1684415537855774774) (lf 105014032031895) (lf 105014032031895)) (node (lf 1126004373065261210) (lf 3424597) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 13758980237) (lf 963883575726948419) (lf 13758980237) (lf 13758980237))) (node (node (lf 13892722831) (lf 6241820749) (lf 135253218738246) (lf 13892722831)) (node (lf 11879686285) (lf 1148555359906676926) (lf 11879686285) (lf 11879686285)) (node (lf 4228243487) (lf 3285391) (lf 4228243487) (lf 4228243487)) (node (lf 5436465225) (lf 82472901722126) (lf 5436465225) (lf 5436465225))) (node (node (lf 47830836387863) (lf 14967070879) (lf 47830836387863) (lf 47830836387863)) (node (lf 102816619602099) (lf 3424537) (lf 102816619602099) (lf 102816619602099)) (node (lf 104466222612656) (lf 783709902542848024) (lf 104466222612656) (lf 104466222612656)) (node (lf 1744981) (lf 108861181181966) (lf 1744981) (lf 1744981)))) (node (node (node (lf 1368215) (lf 1777753) (lf 108862791794726) (lf 1368215)) (node (lf 10404369013426501148682) (lf 8255266891) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416622745) (lf 3211591) (lf 12416622745) (lf 12416622745)) (node (lf 120410416455883) (lf 1135002771931029550) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 112710479126669) (lf 138003542139083) (lf 2015350) (lf 112710479126669)) (node (lf 999886538786652302) (lf 139654554370230) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 3375457) (lf 4094074925) (lf 4094074925)) (node (lf 61028197556295) (lf 1144030862041055299) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 97316511015053) (lf 14832853205) (lf 130855977467986) (lf 97316511015053)) (node (lf 61026049777679) (lf 3260675) (lf 61026049777679) (lf 61026049777679)) (node (lf 12819325087) (lf 3309943) (lf 12819325087) (lf 12819325087)) (node (lf 14027448465) (lf 9224047654872394416142) (lf 14027448465) (lf 14027448465))) (node (node (lf 10671562903) (lf 17114587343) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 3195173) (lf 1482805) (lf 1482805)) (node (lf 47834058006599) (lf 927827290380328988) (lf 47834058006599) (lf 47834058006599)) (node (lf 120960776315090) (lf 137448483930126) (lf 120960776315090) (lf 120960776315090)))) (node (node (node (lf 4899151889) (lf 16711885015) (lf 111061815083046) (lf 4899151889)) (node (lf 119859250954395) (lf 139654084812974) (lf 119859250954395) (lf 119859250954395)) (node (lf 1531963) (lf 3440973) (lf 1531963) (lf 1531963)) (node (lf 14631403723) (lf 927843783054745658) (lf 14631403723) (lf 14631403723))) (node (node (lf 112161730035853) (lf 138003676356811) (lf 137455463252086) (lf 112161730035853)) (node (lf 19596214316) (lf 13946306041455445885018) (lf 19596214316) (lf 19596214316)) (node (lf 12685107357) (lf 3195235) (lf 12685107357) (lf 12685107357)) (node (lf 100949364644899552838074382) (lf 819747501761806366) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 114361021636750) (lf 16980353237) (lf 114361021636750) (lf 114361021636750)) (node (lf 3288719405) (lf 3350935) (lf 3288719405) (lf 3288719405)) (node (lf 17114325151) (lf 3244411) (lf 17114325151) (lf 17114325151)) (node (lf 1728595) (lf 108861181181966) (lf 1728595) (lf 1728595))) (node (node (lf 118209782210711) (lf 1827037) (lf 118209782210711) (lf 118209782210711)) (node (lf 103366442524850) (lf 3211559) (lf 103366442524850) (lf 103366442524850)) (node (lf 14430101703) (lf 927828389891956766) (lf 14430101703) (lf 14430101703)) (node (lf 65426780905495) (lf 111060741341206) (lf 65426780905495) (lf 65426780905495)))) (node (node (node (lf 1812045835) (lf 14564368537) (lf 115460666966066) (lf 1812045835)) (node (lf 990895282651873420) (lf 69827109511255) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105015911276699) (lf 3227987) (lf 105015911276699) (lf 105015911276699)) (node (lf 14027432139) (lf 927851479636181059) (lf 14027432139) (lf 14027432139))) (node (node (lf 43433863553039) (lf 138003407855771) (lf 9224480020227832070194) (lf 43433863553039)) (node (lf 19730382887) (lf 14093884494345342271550) (lf 19730382887) (lf 19730382887)) (node (lf 16980091061) (lf 3342691) (lf 16980091061) (lf 16980091061)) (node (lf 131405532717255) (lf 84671790792716) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 14228553880) (lf 6376054815) (lf 14228553880) (lf 14228553880)) (node (lf 32439284441139) (lf 3293453) (lf 32439284441139) (lf 32439284441139)) (node (lf 1564849) (lf 711647910458277904) (lf 1564849) (lf 1564849)) (node (lf 119861130461395) (lf 97866064740366) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 12416393367) (lf 1810641) (lf 12416393367) (lf 12416393367)) (node (lf 65424633258007) (lf 3227955) (lf 65424633258007) (lf 65424633258007)) (node (lf 14497218761) (lf 927836086473351212) (lf 14497218761) (lf 14497218761)) (node (lf 119311441748167) (lf 111060741341206) (lf 119311441748167) (lf 119311441748167))))) (node (node (node (node (lf 1237135) (lf 135804653068499) (lf 108861986488346) (lf 1237135)) (node (lf 50031738740763) (lf 24160174152) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639513) (lf 3440961) (lf 8120639513) (lf 8120639513)) (node (lf 58829979607051) (lf 963865983540813870) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 24740152582155) (lf 50033349713947) (lf 1654858) (lf 24740152582155)) (node (lf 122606218076311) (lf 139654621749462) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126003273486450842) (lf 3424599) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14027432077) (lf 1117005965339246659) (lf 14027432077) (lf 14027432077))) (node (node (lf 13892837519) (lf 8389369941) (lf 137452242026566) (lf 13892837519)) (node (lf 12684992653) (lf 3162371) (lf 12684992653) (lf 12684992653)) (node (lf 8523341871) (lf 3342709) (lf 8523341871) (lf 8523341871)) (node (lf 5436448841) (lf 6567716508253387145230) (lf 5436448841) (lf 5436448841))) (node (node (lf 47832447000599) (lf 14967038159) (lf 47832447000599) (lf 47832447000599)) (node (lf 12215287987) (lf 3277083) (lf 12215287987) (lf 12215287987)) (node (lf 581699) (lf 927825091357073432) (lf 581699) (lf 581699)) (node (lf 1531274456747122770) (lf 115458251046926) (lf 1531274456747122770) (lf 1531274456747122770)))) (node (node (node (lf 1630359) (lf 5973401673) (lf 111061815083046) (lf 1630359)) (node (lf 120407194837147) (lf 1957999) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 3293511) (lf 16711622837) (lf 16711622837)) (node (lf 119860593524939) (lf 1144009971319988270) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 112711552868493) (lf 121510733373595) (lf 2048122) (lf 112711552868493)) (node (lf 999903581552459926) (lf 991351) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 3440993) (lf 4094009373) (lf 4094009373)) (node (lf 43435743043599) (lf 756691609017630744) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 114908697059469) (lf 14832853197) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071953480082833550) (lf 3293443) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 17114325179) (lf 3449251) (lf 17114325179) (lf 17114325179)) (node (lf 14027432137) (lf 84671925010446) (lf 14027432137) (lf 14027432137))) (node (node (lf 12282175639) (lf 14966972575) (lf 12282175639) (lf 12282175639)) (node (lf 434227) (lf 3260709) (lf 434227) (lf 434227)) (node (lf 1468216364308684866) (lf 783713201077731358) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1761367) (lf 7748542316153569624078) (lf 1761367) (lf 1761367)))) (node (node (node (lf 17716936720) (lf 14564384921) (lf 115459861659686) (lf 17716936720)) (node (lf 119859250970779) (lf 139654017433774) (lf 119859250970779) (lf 119859250970779)) (node (lf 67623924949019) (lf 3359055) (lf 67623924949019) (lf 67623924949019)) (node (lf 14631420107) (lf 963872580610580538) (lf 14631420107) (lf 14631420107))) (node (node (lf 1171471) (lf 122610245001371) (lf 108863597101106) (lf 1171471)) (node (lf 2392108) (lf 139654822838458) (lf 2392108) (lf 2392108)) (node (lf 16980091067) (lf 3228003) (lf 16980091067) (lf 16980091067)) (node (lf 114912858300615) (lf 963862689837924382) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 14295670941) (lf 14832738461) (lf 14295670941) (lf 14295670941)) (node (lf 11879686289) (lf 3178761) (lf 11879686289) (lf 11879686289)) (node (lf 1441185969646010416) (lf 3383707) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 50033618231379) (lf 111060204470286) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 963870386419859607) (lf 1827033) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1499191) (lf 3309863) (lf 1499191) (lf 1499191)) (node (lf 117661570236615) (lf 1080950779504255006) (lf 117661570236615) (lf 117661570236615)) (node (lf 103366625961301253300994070) (lf 137449020801046) (lf 103366625961301253300994070) (lf 103366625961301253300994070)))) (node (node (node (lf 5033271307) (lf 14564270233) (lf 130853829984306) (lf 5033271307)) (node (lf 1302559) (lf 66528440148023) (lf 1302559) (lf 1302559)) (node (lf 138001528610971) (lf 3277139) (lf 138001528610971) (lf 138001528610971)) (node (lf 114912724082829) (lf 1117002666804314179) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 43433863667727) (lf 138003407790235) (lf 111063962566726) (lf 43433863667727)) (node (lf 19730448423) (lf 140204578889967) (lf 19730448423) (lf 19730448423)) (node (lf 12684992669) (lf 3211625) (lf 12684992669) (lf 12684992669)) (node (lf 113813078204559) (lf 1146892) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 14228553884) (lf 6375989279) (lf 14228553884) (lf 14228553884)) (node (lf 168228903354419) (lf 3211535) (lf 168228903354419) (lf 168228903354419)) (node (lf 1548473) (lf 783705504496336912) (lf 1548473) (lf 1548473)) (node (lf 14363033811) (lf 8781451897892126474254) (lf 14363033811) (lf 14363033811))) (node (node (lf 14563877015) (lf 1777873) (lf 14563877015) (lf 14563877015)) (node (lf 65424633159703) (lf 3277107) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663051) (lf 837765192699297838) (lf 1663051) (lf 1663051)) (node (lf 135804250415315) (lf 135249997512726) (lf 135804250415315) (lf 135804250415315))))) (node (node (node (node (lf 1368207) (lf 122609976631447) (lf 97867675353126) (lf 1368207)) (node (lf 50031738707979) (lf 8255299691) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416639129) (lf 3522881) (lf 12416639129) (lf 12416639129)) (node (lf 99740291233316286277107722) (lf 1080959575597277230) (lf 99740291233316286277107722) (lf 99740291233316286277107722))) (node (node (lf 9887797112474236461066) (lf 67626072694811) (lf 1720402) (lf 9887797112474236461066)) (node (lf 122606218076303) (lf 139654621749430) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126004372998078618) (lf 3539287) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832738445) (lf 1144027563506122819) (lf 14832738445) (lf 14832738445))) (node (node (lf 927837191354318991) (lf 6241820701) (lf 130855440597066) (lf 927837191354318991)) (node (lf 103365905588364) (lf 3195139) (lf 103365905588364) (lf 103365905588364)) (node (lf 12819325111) (lf 3228023) (lf 12819325111) (lf 12819325111)) (node (lf 14027448525) (lf 82472901722126) (lf 14027448525) (lf 14027448525))) (node (node (lf 47832447049751) (lf 17114587351) (lf 47832447049751) (lf 47832447049751)) (node (lf 12483723443) (lf 3293467) (lf 12483723443) (lf 12483723443)) (node (lf 614467) (lf 1116976278525206552) (lf 614467) (lf 614467)) (node (lf 14564368595) (lf 130851414065166) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 1630375) (lf 14564384981) (lf 115459861659686) (lf 1630375)) (node (lf 102265185861787) (lf 69826438094895) (lf 102265185861787) (lf 102265185861787)) (node (lf 16711622825) (lf 3342663) (lf 16711622825) (lf 16711622825)) (node (lf 119860593524939) (lf 837769590745808950) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 94568470151309) (lf 122610245066955) (lf 115462277578826) (lf 94568470151309)) (node (lf 999903581552459918) (lf 16711876792) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685107381) (lf 3514795) (lf 12685107381) (lf 12685107381)) (node (lf 61028197523471) (lf 819747501359153176) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 114358941237388) (lf 14832853149) (lf 114358941237388) (lf 114358941237388)) (node (lf 1071961176731410574) (lf 3318163) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12819292319) (lf 3187075) (lf 12819292319) (lf 12819292319)) (node (lf 14027432081) (lf 91268994875406) (lf 14027432081) (lf 14027432081))) (node (node (lf 12282224791) (lf 17114587295) (lf 12282224791) (lf 12282224791)) (node (lf 12416622771) (lf 3309861) (lf 12416622771) (lf 12416622771)) (node (lf 1468220762355195970) (lf 837756396606275614) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 65426781003847) (lf 97866601611286) (lf 65426781003847) (lf 65426781003847)))) (node (node (node (lf 17717329936) (lf 14564368585) (lf 1458226) (lf 17717329936)) (node (lf 1286173) (lf 204517484953652) (lf 1286173) (lf 1286173)) (node (lf 103916399648923) (lf 3490127) (lf 103916399648923) (lf 103916399648923)) (node (lf 1679437) (lf 1116994970222878778) (lf 1679437) (lf 1679437))) (node (node (lf 25840603766799) (lf 138003407855819) (lf 8781560004074392862770) (lf 25840603766799)) (node (lf 2392116) (lf 139104999932092) (lf 2392116) (lf 2392116)) (node (lf 12685058221) (lf 3260771) (lf 12685058221) (lf 12685058221)) (node (lf 131405666967755) (lf 963870387090407478) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 12080873624) (lf 6376054863) (lf 12080873624) (lf 12080873624)) (node (lf 16174686381) (lf 3211529) (lf 16174686381) (lf 16174686381)) (node (lf 1564861) (lf 3441023) (lf 1564861) (lf 1564861)) (node (lf 1522266157712302146) (lf 115458251046926) (lf 1522266157712302146) (lf 1522266157712302146))) (node (node (lf 1253401) (lf 1827025) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 3326247) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973286983) (lf 1116979577060089886) (lf 5973286983) (lf 5973286983)) (node (lf 103367511432038939215151126) (lf 9224173760060007530518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)))) (node (node (node (lf 1812062219) (lf 16711884953) (lf 135251876560946) (lf 1812062219)) (node (lf 17044242358287) (lf 69826975031351) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001260109979) (lf 3293523) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832738507) (lf 1144024264971190339) (lf 14832738507) (lf 14832738507))) (node (node (lf 9961593097067841052682) (lf 9224371956933029675210) (lf 115462009143366) (lf 9961593097067841052682)) (node (lf 1417261) (lf 1148555360443678942) (lf 1417261) (lf 1417261)) (node (lf 4228309039) (lf 3309929) (lf 4228309039) (lf 4228309039)) (node (lf 131406606491851) (lf 108861046964236) (lf 131406606491851) (lf 131406606491851))) (node (node (lf 1237015) (lf 14967070935) (lf 1237015) (lf 1237015)) (node (lf 168229171789875) (lf 3211543) (lf 168229171789875) (lf 168229171789875)) (node (lf 1548465) (lf 837748700024881168) (lf 1548465) (lf 1548465)) (node (lf 14631469267) (lf 9076599803072016171022) (lf 14631469267) (lf 14631469267))) (node (node (lf 118759605084310) (lf 122060556402896) (lf 118759605084310) (lf 118759605084310)) (node (lf 135801968418983) (lf 3309875) (lf 135801968418983) (lf 135801968418983)) (node (lf 58829979639883) (lf 900815587818102830) (lf 58829979639883) (lf 58829979639883)) (node (lf 119311441748119) (lf 9224480004834669281302) (lf 119311441748119) (lf 119311441748119))))))
set_option maxRecDepth 524288 in
private def p10216 : Prog := (q (q (ReplayFast.packedGroup 6 0xc2e0b482ce85ff11342424265898a0992170c08f01d3053c07441cb84aa026a021c0310396010c06a4265841e099210ec17906150766090814b0121072621480cb0811069e065841c808b011404a419d813200ca0c7c1c9031d06160b4834e812f0264243808700b102060408235012d021e10e84b88107042c0794081812e08b40ce40578132015a034c1f101ee01a4040808701060bfa034c0f703e20b2c1a78069034d05fe0df819480ef01dc03a408583e202140c1818508b50216239817f069d01a6170808500d102060f8808103b1134e10782a889270bd424942b385720aca133c267057d134614583f487db008c00f83ec891f123c05a447f803e027c23f82ca8117007c04f808b059505460a882a488ff0b84034418f84f609dc0e68241031d0f3e01083ce834f03dc23f41a5834a069a267c20906a50b36166849284e308f413842e785ce0382240c23d032508ce17a80bc8447025c119822b0339022e172808a812f065404b819282a30aa40a88222861b0424157418183e2059423a8281061a0c7c266818103b1114e0bf81d8869b09d405842ff869a038216ec1a90901037606e8453064100fe16e803e85cf022c17382fe899708f40ca44c1891e02da25fc01f08e911660b2849088ab07bc07c80bd09820bd21a6c34d05f10c8607b80bc861f0c3c19084be85bf07c422c84ca81030c6422a82df010201a222cc45903b10c761128023063913360f88170899707c40b741a7834e09fa264c09900b106760ce827f036a064219cc1950322097c1268240812f06e40ce4033805e0ce40194089812e02220d0c19104c209020b6c47b02d906760ce81a084cb065418d826485fb098c05542ed816e0bf417644c7818a030c0b143c380160f0a0a3c0ff01c9048e0a38122898b092c1288192898707fc0f381dc89830c3418f84bf82e20d0e0d48343032912f611b84a30942065206ec0ed01b912ee25a833a8343068413f446580fe119425cc21502e90c7618e81d688df008423744b582ca000a039c14f00e510f610c84b4843f054c21e420782ca081a088c111043d0a7614e8284854f07040ca42a385720a8a138c1a3032507de138832303ed043607f80e501fe0af4153810d01fe0af4153835304260aba08bc11701cd12de127809a80e701cc13480ac896b043415744b3843607aa253c01f00050c6e0c981c703290bee17d831b01be075c07581e300b912860e384a103c2129c0ef447f88fe0382254c22703b111be0d68472887b09bc058420782ce10f2057c4a901d2118c0a580af040e11ba254c14f095212c6057846f84c6078209dc13b08dd12be0e08190895b0b5400b44ab8132023a161c15304de02ba111c26b058506261118188840b08140f04355846e07820c4c18906aa0762254c14f00e609a4058445b83e2116a17bc16505ed0cfe186833e894f083c132c26504fd129615e82a48593059c164429d889a0cd40b7829d0179122e07b848a843f087c15744a3846e064a250c24d04a2077a06ac03300620354029412780ba0164085807e824b04940ab8126893f0064167449d8476024217bc1f301fa0bda06ec0f701b90ba617480b689370cdc17ec2fd01b9126611c8192892f03d424ac0eb01c9124e06580ba8923007c1674029803200a2247c2eb091b113405e448b859a02f2244c1a3032104e604d813900b5121e10b820f02e90c2e185816c890b03e405e4483847607820e8c1cf03a112060f6817088ff0bf4165432d81fa02f2025c04b005d046604c815500b2017408c811d06590d460d6830d02e10d3616f8068868708840ec433d82f205ba19cc1cf00a50cbe0a780b080530124014432d8216058a195c09900650ca608f80e6864b06b40b84317813201720b7c16502dd061e0b381868313059c0c44303865e0c5a001c30300050c06181830085b30c0c16c42e786520b9a16dc32905b50c8e1a6832486130d3419142e586860b92183c35106790b5e1a882d685030ce41404271865a09c2168c32b04e1000e1688002858f0b1c00141d982d207620b8c16502e1055604c809281a305541848306819b03340ad80d088fb059417b447b866a0baa23cc0ed016511de11c819482db05940b642cd80060b3417a44758502000c166833888e705940b8830b80060c2c1a882c688e30bcc05e433b86760a020e8c0d500a103660e880d900a511be12982b685ef0bdc05e42e3869a0b8a182c30502a90b2e165800286630cc4140446d844207b40f0446b800a01fa22fc11f01d10d3e0ec831d80060c741a182ca85ab0d3c16a42f785ee117c0b742df86a20b7a234c115082d119e02b805d043601fa232c21d00fd118e0a580a886ab0c4418d425984b20aea1a9c2bd05550d261a48352862b0d5418a446185e602ea199c33305010b861a182e0861b0ca418642cf80060b3616782cc85a70b4c17b445f85a60c3a22dc16908b50b761a882dc88bb0c3419482f488b705c40ec845986160d4418c431186920c42162c2c500050bc616982f083af05a40eb431f86520c7a22bc34306390bce14082f306a20cca22ac16903b2038418f832905fd114e22682f8866f0cdc14042e9869e0ba2228c45308a20a02229c0ed01bd114619b82fd86860bf2164c18905920c42227c00305d20d3c162433586a20c2a164c2c9066a0a02226c35105e5) (ReplayFast.packedGroup 6 0x6e40b98385070209240f080af0452067c1b68073042e082c10c821b04b60afc1bf838906c600dc1c6405f8056026c030405180020642027c089004d00f60008191007a009c0da819f03f6077201ec001032500ee199822f03bd00e60db81be806f0a6c03181c503ed00d608a80de805b00240e4402b806a00b40158026805b0024013402b80ca003c0e440138322064c0db819e800300d4000804f002601440f0822f03ba00ac23b8097005a073c0f3819e805b011c00280e9015900ae0b481650072017c01c80510002013c0098477015e078411781dd039a05a40b2803b07460dcc1cd825b028600dc1068361039e00b40cf837b027a08640698365074a018c08281f5064e0344094812d00560daa01dc03900a20004027801308ee02bc0f0822f03ba073401d803d039e0dc40cf821906ee0a0c06c837480730144000804f002611dc05781e1045e07740e6809706aa0e0c1b6837f010200e41ae81cf033e08641c4828301b20e1a040c16902ca0f8c1f5808707620f9c15f83e905720e32028c097009e0004009835508ee0284028809b024a020201dc03d00760d6a040c16902ca0dbc1be8393007a017e1f1800f010101460508097009e0004009835508ee0144092809b00be0b0c04f838f029e12c204fc16902ca0e641be8393072a0a3c14f825702820c8c0fc405181420004027801308ee025c1aa80ab0152118c04f827702b6026c1be8393007601441af40a1809e0004009835508ee05940028009000e1014222843507f2104408a80f701c2123417c409f82ce05940a9812501360df41cc8393072a0514147825703660c0c1ac82bb02820a6414d838f072e053c0848100812f009c0048089801e05a404380cc809f013c0c5800102ca05a40f0843e80e709640a8404f809e06e40c581c7000201cc0c5804f0002079c0ed4081810e0722039c27f04a2076a027c00f037a05a404381c7034605a41e083e508961054065804f009203341ae406580b6009a02ec08900b900060008027006a004c1018139060e06440da819e80c304941be403582ce1092013c165084500060328000802705a42134001842a083c1098211041609d40b4816503da081c21f81ff03fa0fe42218175012e06541108237013e00d40c88073051a038c0408001055a0e72000c165080a02840cb820709120efc0b38001055a0d9c1d483a500c206cc0e182a1062a0d2c12382db0026009a071c165080a0fe4000809d015a001c0748411086a026c07e82e680e705942228169087e07f422181ff07f208541078211041609d40f6844104ce0ae41d383ab073e0da40e180e306f201cc056839101d203ec21a40e382ce059412e806103620a8c18a834705a20d2412282b2813f081c04b819502ea05940b4843f03fe0bf420283f907c6027c109837703fa0ab4221409782ca05d42028169087e07f422181ff07f2081c10980e302f6063c0e082fd012e0f8a0c7c165040e05a421f820f094611140fe84430422082c0b3844104ce0ae41d083ab073e066412181cb062505ee10380e3032505d60b28169087e08e410340e38316083c0b2816903be10fa04bc09f01030ab41bb406582d207ec213405b801a021c0e9805b0376019419c817480cb021c1f8808103760654110800f02d200241e88409077a012400c80e3069e061403282d6810306ec04b808082eb021c0e9805b037605d40c7819503220934120827504be05ec0ba419f845e0b82043c087084d04e60cf8222810f08ac0dd8477091206540c8822f0452066c13f8087027108ae0dd8487032a0644262822f0447066c13f409b885a11a4200405b837612240dd805b001a026c2658223032a08ac09c409b8216119202dc1bb01360574111805b010e003403f42238376088a04dc1bb0136088e24384bd098a07aa0c6c0bb080d026e0dd84cb00b601740438223013612dc12a818c864b07bc1924217898a085c13f43b585160cea19ec30f05e90c6e05b847b067905be156816e861f059c01082ce822f03c408b41d183de0c3a016c02d03a10c1e18d8193033e09fa0dfc1bf04fd07260e483d085c308a413f42af82f20c1c14e4247848e0b4210ec1650439043e08782ae80d3059403442b3850e0aca08dc11b05c109861268260839b085c0e643b382ca12ea18ec16706390ec61048174875f08c413f4259837206d413f8219066500be04c802e8333090c0cc4141853e0502028c1a300a106660e281988283050412c423382d208ca1d6c165050109a60ac815d01de04820a5c26902950d5e021819085af0b5c00a403f8032012401f82c684c309840e3827e869f05a4163433f8432134a199c1df03ba08a40fe827e82db05e40b680b486470c8c1ab426f8122052c049426580e2127211cc23904ca078209cc13900b1099611c826480870264021426584ca077a0a9c15304dd033e0ab815f019d052e0a580b084df09bc05641cd84a2073413f406786660cfc1d88067075d0cfe0308063076d0cce1da83ad00ca0eca02ac23b08be01541944133812204cc090417188ba05c2184c16500060c3a119c23309990a160f8847283130a2c0c44233866a0cca0f2c44f016d05be0bc8285067e05ba074c14b01d1072e18481e4827b085410d81dc818f04f4063402b8056072a071c49f0465015607181df00aa024a17bc17905ed)) (q (ReplayFast.packedGroup 6 0x84001823900aa003c03381f302dd0086013802b001e012c001802103da07cc0ee81e1080610cc0f1822101be022c22c83450226039c0758297056202a2010c00f009600840b784028043007c010402b8006002c00783f10056032e0f9842a805711bc25e8424804f002c1f840218282038a007c0970007109c1e88003001e009c015804b004204340058425035a0fc40f88189085900ae001800f0016008401581ad050a0fc2015c44701960fea013c00f0006002c015802708de1122013c021069e0cd419284248007109c1e8804b000603fc005800f01ca03ac1f881f10635000e007804b004e033421581d10006006406983bc819b10ac06d80cd08ae07bc21684a90801009e01380db001600ac18440ed88520a1c21640db803e100205ec4d107e5019e03384308163098c058406983e212a2010c0210849006e00d83cc8097012c20b405d835a008408481248097017402580db017a003c1ea80ed00d203b414583d9090607b418d404b80ba0f5c02e83c300ba003c06d804b07a9017606d805d0849036e1e8800f017a0114069c1a306ad011602283bc81a308d40bf40bd882e0f4405e8400819706bc142403581da00d2041c4c901060c5a05bc3170436015a050c23d09960244136826e801f003c21140978002108a031c121025e018a04ac1f1015a08cc22b8342810b09e413a823e8103079c01d400180120002039c0230811007600e83bc80df00641dd4001801e01bc000805b039210b4204842901760a1c07b400180021092037c4bd0002003c0118412800301bc011800100de017c0324069815e0bc405b4067851610ca02fc28b0859000603780010412003402f806907c20f14145806101ea077415482ab067e0444087821f00cd01a6034805f801a01bc06d830f05ea0084190810107e90006037805f00e60f7c1f0800105a60cb404a407380be01bc006810505160fdc21d833d0659017e006806f00e6037402f4073804201cc04f828b01020ffa039c02101a5017e1e483cb01f203b4145805e80df003c2044069820a0a2c210405d8042048a022c01900d1009e022806e8047009c00283f101ba105c01b84250142008c02e404b810a060201ec11b098e012c0b1402b83de07c41fe402787a200dc013840100e6025c212802101a60fc404c800d084600ac06584268057008401e83b301a210a40158144819709942414071813208ec241849d02aa01c40a54097877a01cc00c812281130c5c259805680e7105c013805d80e61002013c03700ba025c01383d50046022406883e702f204ec06583e881b70f1c06e83da811306ac1448114804f025c02e803707a600341ea811f0046036c10481dd004e022409640db81f6034c06d40fb878a02041e440db87be0f1407e832c812f025c05ec01f0245025e00f8037012e036c0d6821c812f007c068844d00ba025c20c800d026602f407d80f5099d03ee20f832d07dd036e00f80d101f6028406d82af087104ce0d380ba825b048c1ee411f87aa008c05040db819610da04bc01f0141017602e809707ad0286050812c812f00dc02e83ed012e048c20d4097806e01741f68037085e0c3c096405d87a200dc2128133003e089406682e506160bd420b818500ba0c7204ac00d0789017605e809701d6036c02e40898512027a01ec289007901a60248179095a033a01bc069099608f424084a1084e00dc1388068806f022403484cb012a01140d48417000a0fc40f88036812b022403484cb037a108a022c23d0996047c0224073865201cc22f4089877a01a42658089012a03a600c83d0812b06a410e406f847a132c037811f012a09ac15a409588be047c197809480d301a4200408987a20ef4211801901d101be11e845f023e01bc04a4069897a109c09c808900d205440448135027101760f181d500b904d622a83d1026a10ac00f80cb01a1022609c814f082e07c4044414f829e054600283f0829f105c1e88133803e04ca0a2c0cb0855050e05082ee828303d4072813d81d6025a09dc4b501a20d0414e41398846016c0048135885203ec1e840e980b610a407483d08037006c00f83b882670c2c096c09705ea03ac05e80f501c904a607e80bc81f703ec249408982f20c6c24b847c805707bc17f80f9011200aa092c3510759048e0768096822b11cc084c46d05910416010809e8197113419a82bd017a02ec07a80c906a60b7414a403d819600f2039c0f500e50406145809e81fb028417a400180020ed207dc001092103de00082f2807f000401f408b8002022a042c001010903a600082cc81c7000423f40e1800212fa06fc001094d034e000848a81a3000416340cf80020b12066c001059502be000833a815b000419b40ab80020cc2054c0010501028600082ce80070004001409f800211d204bc00103c9022618c8452810f0004228408181f203b4176407381d61302032c0010676018417880f5092a02da031c15d08cd0186000847080bf000424d4027857a129410c802680a304cc04a404f82b6057c090403d8002118201bc0f7005705c405e400182ce00042124027854a0c34155400182d2109c00080270012128c01e8169004e021c0158253006e033c15b4037807a04ec000849900be039c0728135024500ae0008499009e017c015804f004e05a40438001093200f41c58051036a) (q (ReplayFast.packedGroup 5 0x460028001013200c40088088806302640188317000202dc0f5824b00820242008c27904a2049a000c099006607a40f38001009200c400880a70349004604c803303d2079c00080490062001401e84ab093a024413080470292018a001c155025e009a000c00300660004008807103ce00f404c8045017e03140138231034a00c402180d900a2028c255814d0522006c17882d3039211e40c640518186031405f816300f6015c075804b80360bc4059404580e200f4195819d034a056c11880a500a100fe01781cf065500ce18b84c9021600f401f8033095604bc041403f807a0c5c09b8082807b034c01e8424806701ac04c802f008200cc03f815b069900f601f803d00ae026407281170236041c0b1403f807a03940b08057013201b4233403d81e203bc04c803d000e004c0be804d0279002e00580448077002c02e40398016025201bc00b00c100ae00580868053002c05640218016061a00dc00b015d006604980b1011d004e0058064801f002c055400d813e002e003840900de003c211800f0172002c0088013004603b400682a7095e08840cd803b084e05e416f401380160fc2007c02300b603b2006c03f0017002c006807300550036002800d034600dc02d801a801b00dc00684c30025003600184090042064c014800d0096093c1108037032206dc02d80d500320f441de8423001e109a010c029000610240d18021006e016c00683d1085a0ef42118401084e089c007c185001e04a201bc0ed0053002c01b400d801a00a40038036805300141e88007081200340698055017e02d417782db0072065c01483bc807300340768055017e123c07a80b505d6113405d80c905de0c7c068819103261264110822d007201dc03e8059018e02340ad80d700ea0a4c10082c080ef078c0eb8426801b0034037c02300550036003840d000e015400680bf081605b405a81830285015602a802b00cf001c039405f800e102202ac055000e00dc0764055800a016c02a81a30037006c211405580b6108c002832b003500de01b8408809b0f3c206403b807602040f4827f033e0812025c1a103250126020804d075e0242022c40101c20f4201fc42b05ee0fc200ec01d084900ae02f8424804f02640ec8154804303a41de401f800a0f4200dc04507a1006600d801f00dd001e0038002801f07b406782d50092003c0b58016801f03d400c80cf05aa012401f809d00ee0052001c3d10096000c01080ff028e009c007804b0042051c075831a804f07b40ee843d0551008602580030016003c01080550472009c05e805d07e5009e00780cb004e003c0928021000608e421240278096) (ReplayFast.packedGroup 4 0x40098005000e000a000c0010022100400384090046006c180842d006a105a002c00f084d000e01484570812008c21680030802002c0048005084601a41f8400380360b4c20480030846016c01680ba80071024006801b05a60bc416c8001077a02d401b80bb000603040958025027e040c1828017002a00e4171817700f1004e00e800c8023004c02f400f800e10240098097082e019c0078011013600aa008c239084a00ec00f400f800e102406e83f080070ba40074001807a0044017803f00ce00040018057003212ac0278053004205642354021800600440178099003200fc01e80670956013c029800500c5000e033803d0006004401f80010656093413f8263095609a409780f2800302dc000800380ce00f4001400180020044033832b0346021200cc011007e0cac017831700ae02dc128827f014e0294029816100fd004601e801102ae00640aa811d004d006600c827904f6092c1268099024e001406a4019802205640ab8001007a03cc0444011807a02640088051003204c409080a100a20264008803d0002001c00c8113026204840118031032e10340268021044209bc13a8273018607ac08c40318062004404c80d48063000404c805104f600c2010c0210622101c17d840e806309f40f581268023004407580bf0095))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10216 : (runProg 5 (evenMask 217) (s10216,get4 s10216 0) p10216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h34 h50 h51 h57 h67 h74 h85 h114 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u18 := (R (R (R (R (R Z7502 u21 21) u34 34) u82 82) u85 85) u98 98)
  have u52 := (R (R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98) u116 116)
  have u58 := (R (R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98) u122 122)
  have u2 := (R u18 (R u4 (R u1 Z38 1) 4) 18)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have u20 := (R u52 (R u18 (R u4 Z1005 4) 18) 52)
  have good : Claims4 f s10216 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z2225,(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98),(R u1 Z14 1)⟩,⟨Z632,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z632,Z632⟩,⟨Z1409,Z3561,Z1409,Z1409⟩,⟨Z1886,Z4387,Z1886,Z1886⟩⟩,⟨⟨(R u1 Z207 1),Z2295,(R (R Z7642 u21 21) u85 85),(R u1 Z207 1)⟩,⟨Z737,(R (R Z3023 u51 51) u57 57),Z737,Z737⟩,⟨(R Z1514 u85 85),Z3706,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z1959,Z4619,Z1959,Z1959⟩⟩,⟨⟨(R u67 Z331 67),Z2344,(R (R Z7737 u34 34) u98 98),(R u67 Z331 67)⟩,⟨(R u18 Z1107 18),(R Z3260 u128 128),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u32 Z1579 32),Z3800,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2019,(R (R Z6994 u34 34) u98 98),Z2019,Z2019⟩⟩,⟨⟨Z518,(R u112 Z2429 112),Z518,Z518⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3427,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1652 96),Z4019,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7127,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z2229,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z643 u9 9),(R u49 Z2693 49),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1446 96),Z3620,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z1897,Z4411,Z1897,Z1897⟩⟩,⟨⟨(R Z270 u2 2),Z2326,(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),(R Z270 u2 2)⟩,⟨(R Z771 u80 80),(R (R Z3049 u115 115) u121 121),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1519,Z3756,Z1519,Z1519⟩,⟨Z1977,Z4663,Z1977,Z1977⟩⟩,⟨⟨(R u4 Z354 4),(R u48 Z2362 48),(R (R Z7746 u34 34) u98 98),(R u4 Z354 4)⟩,⟨Z1148,Z3322,Z1148,Z1148⟩,⟨(R u96 Z1600 96),Z3854,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2061 112),Z7066,(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R u112 Z2434 112),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z3488,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4119,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u74 Z2169 74),(R (R Z7135 u34 34) u98 98),(R u74 Z2169 74),(R u74 Z2169 74)⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),(R u112 Z2273 112),(R (R Z7588 u34 34) u98 98),(R (R u67 Z139 67) u68 68)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z2834 u115 115) u117 117),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1458 96),Z3665,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z4511,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z2334,(R (R Z7665 u21 21) u85 85),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z775 u80 80),Z3114,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u96 Z1547 96),Z3765,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z1999,(R Z4946 u20 20),Z1999,Z1999⟩⟩,⟨⟨(R Z403 u80 80),(R u112 Z2385 112),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1200 u85 85),Z3327,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u96 Z1605 96),Z3868,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2076 112),(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩,⟨⟨(R u67 Z556 67),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u74 Z1339 74),Z3496,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z1791 u3 3) u51 51),Z4215,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2204,(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98),Z2204,Z2204⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u112 Z2280 112),(R (R Z7634 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R u74 Z702 74),Z2999,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1502,Z3699,Z1502,Z1502⟩,⟨(R (R Z1945 u34 34) u54 54),Z4551,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩⟩,⟨⟨Z309,Z2339,Z7710,Z309⟩,⟨Z936,Z3222,Z936,Z936⟩,⟨(R u96 Z1557 96),Z3773,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2014,(R (R Z6889 u21 21) u85 85),Z2014,Z2014⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u48 Z2407 48),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1247 96),Z3359,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u96 Z1644 96),Z3885,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7117 u21 21) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R u112 Z2477 112),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1375,Z3555,Z1375,Z1375⟩,⟨(R u52 (R u4 Z1828 4) 52),Z4251,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2215,(R (R Z7353 u34 34) u98 98),Z2215,Z2215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z2226,(R (R Z7432 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z633,(R u52 Z2645 52),Z633,Z633⟩,⟨(R u32 Z1414 32),Z3613,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z1887,Z4391,Z1887,Z1887⟩⟩,⟨⟨(R u1 Z212 1),Z2312,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),(R u1 Z212 1)⟩,⟨Z762,(R (R Z3025 u51 51) u57 57),Z762,Z762⟩,⟨(R Z1516 u85 85),Z3710,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u118 Z1960 118),Z4627,(R u118 Z1960 118),(R u118 Z1960 118)⟩⟩,⟨⟨(R u67 Z333 67),(R u48 Z2359 48),(R (R Z7739 u34 34) u98 98),(R u67 Z333 67)⟩,⟨(R u118 Z1137 118),(R Z3261 u128 128),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u32 Z1580 32),Z3823,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2035 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩⟩,⟨⟨Z519,(R u112 Z2431 112),Z519,Z519⟩,⟨Z1281,Z3434,Z1281,Z1281⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z4067,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2136,(R (R Z7128 u34 34) u98 98),Z2136,Z2136⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z2242,(R (R Z7569 u21 21) u85 85),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z644 u9 9),(R u49 Z2698 49),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1451 96),Z3644,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z1899,Z4415,Z1899,Z1899⟩⟩,⟨⟨Z288,Z2329,(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),Z288⟩,⟨(R Z772 u80 80),(R (R Z3051 u115 115) u121 121),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 Z1530 32),Z3758,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z1989,Z4671,Z1989,Z1989⟩⟩,⟨⟨Z382,(R u112 Z2375 112),(R (R Z7750 u34 34) u98 98),Z382⟩,⟨Z1167,Z3323,Z1167,Z1167⟩,⟨(R u96 Z1601 96),Z3856,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2065 112),Z7067,(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩,⟨⟨(R u67 Z543 67),(R u112 Z2435 112),(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1307,Z3489,Z1307,Z1307⟩,⟨Z1770,Z4159,Z1770,Z1770⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z7136 u34 34) u98 98),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R u112 Z2274 112),(R (R Z7589 u34 34) u98 98),(R u4 Z159 4)⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z2835 u115 115) u117 117),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1466,Z3674,Z1466,Z1466⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z4523,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z2335,(R (R Z7687 u21 21) u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R u18 (R Z905 u17 17) 18) u20 20) u50 50),(R Z3126 u57 57),(R (R (R u18 (R Z905 u17 17) 18) u20 20) u50 50),(R (R (R u18 (R Z905 u17 17) 18) u20 20) u50 50)⟩,⟨(R u96 Z1548 96),Z3767,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2003,(R Z5196 u20 20),Z2003,Z2003⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R u112 Z2386 112),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨(R u32 Z1203 32),Z3328,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u96 Z1608 96),Z3869,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2083,(R (R Z7109 u21 21) u85 85),Z2083,Z2083⟩⟩,⟨⟨Z557,(R u112 Z2472 112),Z557,Z557⟩,⟨(R (R Z1355 u82 82) u122 122),Z3500,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨(R u67 Z1809 67),Z4223,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2209,(R (R Z7335 u21 21) u85 85),Z2209,Z2209⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R u112 Z2281 112),(R (R Z7636 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R Z721 u80 80),Z3005,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1504,Z3701,Z1504,Z1504⟩,⟨(R u118 Z1953 118),Z4559,(R u118 Z1953 118),(R u118 Z1953 118)⟩⟩,⟨⟨Z310,Z2340,Z7732,Z310⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u20 20) u51 51),(R Z3236 u64 64),(R (R (R (R Z959 u3 3) u17 17) u20 20) u51 51),(R (R (R (R Z959 u3 3) u17 17) u20 20) u51 51)⟩,⟨(R u96 Z1558 96),Z3774,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2015,(R (R Z6934 u21 21) u85 85),Z2015,Z2015⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u48 Z2408 48),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1255,Z3378,Z1255,Z1255⟩,⟨(R u96 Z1645 96),Z3983,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7118 u34 34) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩⟩,⟨⟨(R u74 Z594 74),(R u112 Z2478 112),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1376,Z3557,Z1376,Z1376⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z4339,(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨Z2217,(R (R Z7354 u34 34) u98 98),Z2217,Z2217⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z2227,(R (R Z7444 u34 34) u98 98),(R u67 (R u65 Z125 65) 67)⟩,⟨Z634,(R u52 (R (R (R Z2652 u20 20) u50 50) u51 51) 52),Z634,Z634⟩,⟨(R u32 Z1432 32),Z3616,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z1891,Z4399,Z1891,Z1891⟩⟩,⟨⟨Z250,Z2313,(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98),Z250⟩,⟨Z763,(R (R Z3046 u115 115) u121 121),Z763,Z763⟩,⟨(R Z1517 u85 85),Z3719,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u118 Z1966 118),Z4639,(R u118 Z1966 118),(R u118 Z1966 118)⟩⟩,⟨⟨(R u67 Z344 67),(R u48 Z2360 48),(R (R Z7740 u34 34) u98 98),(R u67 Z344 67)⟩,⟨(R u118 Z1141 118),Z3317,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u32 Z1581 32),Z3849,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2041 48),Z7057,(R u48 Z2041 48),(R u48 Z2041 48)⟩⟩,⟨⟨Z522,(R u112 Z2432 112),Z522,Z522⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z3446,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4091,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z7130 u34 34) u98 98),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u48 Z2247 48),(R (R Z7570 u21 21) u85 85),(R u67 (R u65 Z129 65) 67)⟩,⟨Z648,Z2787,Z648,Z648⟩,⟨(R u96 Z1452 96),Z3649,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z1918 u97 97) u117 117),Z4419,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩⟩,⟨⟨Z289,Z2330,(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),Z289⟩,⟨(R Z773 u80 80),(R u58 (R u52 Z3054 52) 58),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1533 32),Z3760,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z1990,(R Z4921 u20 20),Z1990,Z1990⟩⟩,⟨⟨Z383,(R u112 Z2376 112),Z383,Z383⟩,⟨(R Z1197 u85 85),Z3325,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u96 Z1602 96),Z3861,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2067 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨(R u67 Z546 67),(R u112 Z2436 112),(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u58 (R u18 Z1316 18) 58),Z3493,(R u58 (R u18 Z1316 18) 58),(R u58 (R u18 Z1316 18) 58)⟩,⟨(R (R Z1788 u3 3) u51 51),Z4199,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2189,Z7145,Z2189,Z2189⟩⟩⟩,⟨⟨⟨(R (R u4 (R (R Z162 u2 2) u3 3) 4) u20 20),(R u112 Z2275 112),(R (R Z7590 u34 34) u98 98),(R (R u4 (R (R Z162 u2 2) u3 3) 4) u20 20)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2839 u115 115) u117 117),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1485,Z3680,Z1485,Z1485⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z4531,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩⟩,⟨⟨Z300,Z2336,(R (R Z7688 u34 34) u98 98),Z300⟩,⟨(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z3157 u117 117) u121 121),(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R u96 Z1549 96),Z3769,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2004,(R Z5202 u20 20),Z2004,Z2004⟩⟩,⟨⟨(R u74 Z504 74),(R u112 Z2389 112),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1241 96),Z3351,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3881,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨Z2084,(R (R Z7110 u21 21) u85 85),Z2084,Z2084⟩⟩,⟨⟨(R Z561 u73 73),(R u112 Z2473 112),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1360,Z3505,Z1360,Z1360⟩,⟨(R (R Z1812 u97 97) u115 115),Z4239,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2211,(R (R Z7342 u21 21) u85 85),Z2211,Z2211⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u112 Z2286 112),(R (R Z7639 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z724,Z3009,Z724,Z724⟩,⟨Z1508,Z3703,Z1508,Z1508⟩,⟨Z1954,Z4579,Z1954,Z1954⟩⟩,⟨⟨Z320,Z2341,(R (R Z7733 u34 34) u98 98),Z320⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u20 20) u51 51),Z3248,(R (R (R (R Z960 u3 3) u17 17) u20 20) u51 51),(R (R (R (R Z960 u3 3) u17 17) u20 20) u51 51)⟩,⟨(R u96 Z1559 96),Z3794,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2016,(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98),Z2016,Z2016⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u48 Z2410 48),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3384,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1648 96),Z3995,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7124,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩⟩,⟨⟨(R u74 Z595 74),(R u112 Z2481 112),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1380,Z3559,Z1380,Z1380⟩,⟨Z1871,Z4379,Z1871,Z1871⟩,⟨Z2218,(R (R Z7360 u34 34) u98 98),Z2218,Z2218⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z2228,(R (R Z7567 u21 21) u85 85),(R u67 (R u65 Z126 65) 67)⟩,⟨Z638,(R u49 Z2692 49),Z638,Z638⟩,⟨(R u96 Z1445 96),Z3619,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z1896,Z4407,Z1896,Z1896⟩⟩,⟨⟨(R Z269 u2 2),Z2314,(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),(R Z269 u2 2)⟩,⟨Z765,(R (R Z3047 u115 115) u121 121),Z765,Z765⟩,⟨(R Z1518 u85 85),Z3724,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u118 Z1970 118),Z4647,(R u118 Z1970 118),(R u118 Z1970 118)⟩⟩,⟨⟨(R Z350 u69 69),(R u48 Z2361 48),(R (R Z7744 u34 34) u98 98),(R Z350 u69 69)⟩,⟨(R (R Z1142 u82 82) u85 85),Z3319,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u96 Z1599 96),Z3853,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2058 112),(R (R Z7058 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩,⟨⟨Z531,(R u112 Z2433 112),Z531,Z531⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z3447,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4111,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u74 Z2166 74),(R (R Z7133 u34 34) u98 98),(R u74 Z2166 74),(R u74 Z2166 74)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u112 Z2269 112),(R (R Z7571 u21 21) u85 85),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z665 u69 69) u73 73),Z2807,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1457 96),Z3651,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z1919 u69 69) u97 97),Z4471,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z2332,(R (R Z7660 u21 21) u85 85),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z774 u80 80),(R (R (R Z3104 u116 116) u122 122) u128 128),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 Z1546 96),Z3763,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z1996,(R Z4940 u20 20),Z1996,Z1996⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R u112 Z2378 112),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R Z1198 u85 85),Z3326,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u96 Z1604 96),Z3866,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2071 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩,⟨⟨(R u67 Z555 67),(R u112 Z2437 112),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u74 Z1336 74),Z3495,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z1789 u3 3) u51 51),Z4211,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2203,(R (R Z7332 u21 21) u85 85),Z2203,Z2203⟩⟩⟩,⟨⟨⟨(R (R u4 (R (R Z164 u2 2) u3 3) 4) u20 20),(R u112 Z2279 112),(R (R (R (R Z7633 u21 21) u34 34) u85 85) u98 98),(R (R u4 (R (R Z164 u2 2) u3 3) 4) u20 20)⟩,⟨Z671,(R u58 (R (R Z2971 u50 50) u57 57) 58),Z671,Z671⟩,⟨Z1498,Z3686,Z1498,Z1498⟩,⟨Z1924,Z4543,Z1924,Z1924⟩⟩,⟨⟨Z308,Z2338,Z7708,Z308⟩,⟨(R (R (R u18 (R (R Z907 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z3207 u122 122) u128 128),(R (R (R u18 (R (R Z907 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z907 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R u96 Z1556 96),Z3771,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2006,(R Z5357 u20 20),Z2006,Z2006⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u48 Z2406 48),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1242 96),Z3352,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u96 Z1643 96),Z3883,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7111 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩⟩,⟨⟨Z565,(R u112 Z2474 112),Z565,Z565⟩,⟨Z1374,Z3506,Z1374,Z1374⟩,⟨(R u4 Z1827 4),Z4243,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2212,Z7352,Z2212,Z2212⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u112 Z2287 112),(R (R Z7641 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z735,Z3018,Z735,Z735⟩,⟨Z1511,Z3704,Z1511,Z1511⟩,⟨(R u118 Z1958 118),Z4587,(R u118 Z1958 118),(R u118 Z1958 118)⟩⟩,⟨⟨(R Z322 u3 3),Z2342,(R (R Z7734 u34 34) u98 98),(R Z322 u3 3)⟩,⟨Z1095,(R Z3258 u128 128),Z1095,Z1095⟩,⟨(R u32 Z1577 32),Z3799,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2017,(R (R Z6992 u34 34) u98 98),Z2017,Z2017⟩⟩,⟨⟨Z512,(R u112 Z2428 112),Z512,Z512⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3424,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1649 96),Z4007,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7126,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1401,Z3560,Z1401,Z1401⟩,⟨Z1885,Z4383,Z1885,Z1885⟩,⟨Z2219,Z7397,Z2219,Z2219⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10216 ok10216)
