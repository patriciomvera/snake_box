import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s24645 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 819738698689249304) (lf 2113540) (lf 2113540)) (node (lf 34637770743823) (lf 882782501436162060) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465229) (lf 7231889366900686536718) (lf 5436465229) (lf 5436465229)) (lf 17114751195)) (node (node (lf 1216014783430770703) (lf 810734797835190300) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002857885867424759972) (lf 115459862306898) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151127) (lf 9932996628) (lf 5839151127) (lf 5839151127)) (lf 3375385)) (node (node (lf 84628054144109948558278664) (lf 8043555122140730982430) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12550824107) (lf 7748299118475156291592) (lf 12550824107) (lf 12550824107)) (node (lf 6241820701) (lf 7453250307880231714852) (lf 6241820701) (lf 6241820701)) (lf 3342661)) (node (node (lf 1319057) (lf 8855274919476792344620) (lf 1319057) (lf 1319057)) (node (lf 1459208065542299652) (lf 1108019657879486472) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114734767) (lf 7453367409167124955186) (lf 17114734767) (lf 17114734767)) (lf 3359103))) (node (node (node (lf 1368215) (lf 7822131139562495524888) (lf 1368215) (lf 1368215)) (node (lf 3288702993) (lf 909815644944941070) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 115458251046926) (lf 16174948553) (lf 16174948553)) (lf 1720445434923302974)) (node (node (lf 26939175837705) (lf 981877083783626780) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802505322663) (lf 909824989921361970) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401625) (lf 135251071516694) (lf 5973401625) (lf 5973401625)) (lf 3522845)) (node (node (lf 50029859676187) (lf 9150422816960100646942) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 84671522357256) (lf 16980091067) (lf 16980091067)) (node (lf 6376054815) (lf 16510124068) (lf 6376054815) (lf 6376054815)) (lf 3195219)) (node (node (lf 11745435815) (lf 8043618185729653817398) (lf 11745435815) (lf 11745435815)) (node (lf 12101460473106039078920) (lf 747682209934295052) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577880275) (lf 111063828348996) (lf 16577880275) (lf 16577880275)) (lf 774698303697944592))) (node (node (node (lf 13490069641) (lf 6641602569237720039448) (lf 13490069641) (lf 13490069641)) (node (lf 168228903354419) (lf 1157522970701611028) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 6272631656766815633428) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 46732801187861) (lf 927843783054671900) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 2015393) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 1098960780235997206) (lf 16711884953) (lf 16711884953)) (lf 3260715)) (node (node (lf 85837127663781805736280084) (lf 9371927861033094037534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325087) (lf 7453250292487068925960) (lf 12819325087) (lf 12819325087)) (node (lf 778321) (lf 945863685028069444) (lf 778321) (lf 778321)) (lf 3473761)) (node (node (lf 1400875) (lf 666607520298729480) (lf 1400875) (lf 1400875)) (node (lf 13826097355) (lf 882796795825520652) (lf 13826097355) (lf 13826097355)) (node (lf 136905641074869) (lf 16510435402) (lf 136905641074869) (lf 136905641074869)) (lf 7600770206279531741200))) (node (node (node (lf 9887797121270329483268) (lf 7600878297068635340824) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93089501971846011145191444) (lf 1157532866709061658) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319253) (lf 93468420816916) (lf 134704470319253) (lf 134704470319253)) (lf 3178761)) (node (node (lf 1252047979033067543) (lf 1144034160575987740) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 34638576050203) (lf 5460875831733246869512) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070931) (lf 9002812833374113513498) (lf 14967070931) (lf 14967070931)) (lf 3424565)) (node (node (lf 105014032031895) (lf 7527055302971760164908) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564857) (lf 882780301003620360) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 7748515309948968140842) (lf 2105553) (lf 2105553)) (lf 3309941)) (node (node (lf 59926403915789) (lf 725157614727577612) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 9396125708) (lf 114912724033677) (lf 114912724033677)) (lf 1144050661371592886) (lf 9150359758868735950864)))) (node (node (node (node (lf 4630585349) (lf 927825091356753944) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 10805673996) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 9002776797980024717326) (lf 5436448841) (lf 5436448841)) (lf 139654890143930)) (node (node (lf 113810124972175) (lf 918821190502694940) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424645268) (lf 2105510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631447) (lf 6051225692985136201750) (lf 122609976631447) (lf 122609976631447)) (lf 3490073)) (node (node (lf 84122774184073) (lf 6862999530218191224862) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 5682272789415183171592) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 1107978977827700772) (lf 14832853197) (lf 14832853197)) (lf 3457353)) (node (node (lf 1315075283132653572) (lf 8855337969871575646252) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 125907840344261) (lf 639588120148426764) (lf 125907840344261) (lf 125907840344261)) (node (lf 17047617710) (lf 1107993272418598962) (lf 17047617710) (lf 17047617710)) (lf 3506559))) (node (node (node (lf 22541129293829) (lf 9150296712871999160344) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879702701) (lf 1098966829294845966) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 16509943822) (lf 50033618231379) (lf 50033618231379)) (lf 2089151)) (node (node (lf 82209907429036952849072136) (lf 918828887084204060) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925142) (lf 945863684692525124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 765694407273168918) (lf 8120901705) (lf 8120901705)) (lf 3473695)) (node (node (lf 1270064574955225115) (lf 7822320294045380313118) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564735) (lf 7231862342004387381256) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 801734203300790314) (lf 14967070935) (lf 14967070935)) (lf 3342675)) (node (node (lf 1384489) (lf 9150485882748046737466) (lf 1384489) (lf 1384489)) (node (lf 114362699776136) (lf 1107970180123934732) (lf 114362699776136) (lf 114362699776136)) (node (lf 16309182643) (lf 945863681135755332) (lf 16309182643) (lf 16309182643)) (lf 837748699420655632))) (node (node (node (lf 110511187435657) (lf 7822194189957278826520) (lf 110511187435657) (lf 110511187435657)) (node (lf 133603213615283) (lf 1157536164841340948) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 90169885884436) (lf 64327135043605) (lf 64327135043605)) (lf 3260675)) (node (node (lf 12080840853) (lf 1080966172666970140) (lf 12080840853) (lf 12080840853)) (node (lf 16711622839) (lf 5534653800828964536328) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 7231862351899992031258) (lf 50033349713947) (lf 50033349713947)) (lf 3457325)) (node (node (lf 17044242358287) (lf 7379508369780556333096) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 9002776794681489833992) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 135253084913732) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178861)) (node (node (lf 163831125213227) (lf 91270270746632) (lf 163831125213227) (lf 163831125213227)) (node (lf 44535388921925) (lf 7231889365801174908940) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298276040563618382004) (lf 134154512400466) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7527028265980833103888))) (node (node (node (lf 13691388045) (lf 7600959361861928157208) (lf 13691388045) (lf 13691388045)) (node (lf 101716973740181) (lf 135250736005146) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 7453286327881157722132) (lf 134705007206597) (lf 134705007206597)) (lf 3162383)) (node (node (lf 118208171548823) (lf 6862945487022662680606) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399648939) (lf 7231763262812585050120) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698569931) (lf 115459056353306) (lf 14698569931) (lf 14698569931)) (lf 3350935)) (node (node (lf 7010483411371519295630) (lf 7379508371979579588652) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548473) (lf 909801898767892488) (lf 1548473) (lf 1548473)) (node (lf 1982692) (lf 7748542331546732412970) (lf 1982692) (lf 1982692)) (lf 3408249)) (node (node (lf 97318390292645) (lf 725162012774154252) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769868) (lf 1108019658147921932) (lf 990906280989769868) (lf 990906280989769868)) (lf 1693423836756377656) (lf 7527091316375616405520)))) (node (node (node (node (lf 2483200005) (lf 6346391613663047041048) (lf 2483200005) (lf 2483200005)) (node (lf 12819226795) (lf 725164211931660302) (lf 12819226795) (lf 12819226795)) (node (lf 7583965201) (lf 801718806245687310) (lf 7583965201) (lf 7583965201)) (lf 2072701)) (node (node (lf 13892968591) (lf 981871586225405980) (lf 13892968591) (lf 13892968591)) (node (lf 1396149973103861782) (lf 1157536166317735978) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 9076798002144061571222) (lf 747687708163604502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277083)) (node (node (lf 119309428007061) (lf 7379517371482252951582) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107771) (lf 82472499068936) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 882795694166409252) (lf 16980353229) (lf 16980353229)) (lf 3244363)) (node (node (lf 125905692598437) (lf 8855419034664868462636) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554284229) (lf 747678911399362572) (lf 125358554284229) (lf 125358554284229)) (node (lf 1657395039200477232) (lf 9002920932959310135346) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6346364587667236257808))) (node (node (node (lf 40133852274697) (lf 6715371531134182948888) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 1157509776561881108) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 6051225691885624573972) (lf 185823505596499) (lf 185823505596499)) (lf 1056893)) (node (node (lf 97316510998665) (lf 900815587817930780) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655849) (lf 945866983227408458) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 107762206408726) (lf 14564384969) (lf 14564384969)) (lf 3309861)) (node (node (lf 119859250970779) (lf 7600977379558972555294) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341883) (lf 1107975677413720072) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 11409866794) (lf 14967038159) (lf 14967038159)) (lf 3424599)) (node (node (lf 97318121824421) (lf 9150566947541339553850) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 7231862344203410636812) (lf 1663051) (lf 1663051)) (node (lf 1675405039931916340) (lf 134153572876356) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 981863889643995152))) (node (node (node (lf 1155085) (lf 7379481339386699038744) (lf 1155085) (lf 1155085)) (node (lf 133053390700723) (lf 88520619032596) (lf 133053390700723) (lf 133053390700723)) (node (lf 119311307530437) (lf 801732003069575188) (lf 119311307530437) (lf 119311307530437)) (lf 3326211)) (node (node (lf 116560313385109) (lf 1117002666804314140) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416524441) (lf 6272523563778688778248) (lf 12416524441) (lf 12416524441)) (node (lf 12765570287955624935450) (lf 9002749782979330211866) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3506479)) (node (node (lf 52228882915343) (lf 7379535391378320605224) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 7748434226463977652232) (lf 516153) (lf 516153)) (node (lf 2105567) (lf 1359980) (lf 2105567) (lf 2105567)) (lf 3285391)) (node (node (lf 12483657899) (lf 801715509120090120) (lf 12483657899) (lf 12483657899)) (node (lf 59928551661581) (lf 97865930522636) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775538391) (lf 16375513196) (lf 136905775538391) (lf 136905775538391)) (lf 6715389541134645952528))) (node (node (node (lf 1171471) (lf 7896134288639582126104) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 882795697723179044) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 882786898073387028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3440913)) (node (node (lf 14429708439) (lf 9150341752166807830558) (lf 14429708439) (lf 14429708439)) (node (lf 12685107355) (lf 639585921125171208) (lf 12685107355) (lf 12685107355)) (node (lf 8191345281055680184474) (lf 1098962979259252762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3473729)) (node (node (lf 8191210140627843072142) (lf 7896017206044386557996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 945830695786921992) (lf 1515697) (lf 1515697)) (node (lf 134155788124324) (lf 115460130095146) (lf 134155788124324) (lf 134155788124324)) (lf 3506553)) (node (node (lf 103915460059277) (lf 738678858970333196) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214671) (lf 82472901722126) (lf 5302214671) (lf 5302214671)) (lf 9445854497302812229816) (lf 7600977371862391160848)))) (node (node (node (node (lf 1237129) (lf 6862900447727854010392) (lf 1237129) (lf 1237129)) (node (lf 3288719401) (lf 801718802353233934) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 9002893891570336563214) (lf 14027448465) (lf 14027448465)) (lf 16980549821)) (node (node (lf 9346855575561) (lf 1144001175226662940) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642841255) (lf 93469293772842) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 801732003203792918) (lf 1777753) (lf 1777753)) (lf 3391773)) (node (node (lf 7969822190145161576584) (lf 7822257243650597011486) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 6272586614173472079880) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 115459727441956) (lf 8523604059) (lf 8523604059)) (lf 3391821)) (node (node (lf 125355869667493) (lf 7822320302841473335342) (lf 125355869667493) (lf 125355869667493)) (node (lf 712783) (lf 81373255860236) (lf 712783) (lf 712783)) (node (lf 2007283) (lf 134152364916786) (lf 2007283) (lf 2007283)) (lf 7600743184681767469072))) (node (node (node (lf 9740205152083120300036) (lf 7895963151853741735960) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174686377) (lf 141298385453076) (lf 16174686377) (lf 16174686377)) (node (lf 119861130461395) (lf 7748326146669990330388) (lf 119861130461395) (lf 119861130461395)) (lf 2105597)) (node (node (lf 1220629) (lf 837769590141796380) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 115455969345569) (lf 3825639449) (lf 3825639449)) (node (lf 16711885013) (lf 9002920917566147346454) (lf 16711885013) (lf 16711885013)) (lf 3522857)) (node (node (lf 51129237069845) (lf 8043744273325080887326) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 11141185544) (lf 4228243487) (lf 4228243487)) (node (lf 14966972575) (lf 909824992404389938) (lf 14966972575) (lf 14966972575)) (lf 3318163)) (node (node (lf 6789194545579406164104) (lf 88520216551438) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459003467) (lf 9002749775282748817420) (lf 181425459003467) (lf 181425459003467)) (node (lf 134706483601589) (lf 945866979670638666) (lf 134706483601589) (lf 134706483601589)) (lf 6346391609265000529936))) (node (node (node (lf 42333143965709) (lf 9371729699350954491928) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 17248206870) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 11141283860) (lf 134705007206611) (lf 134705007206611)) (lf 3482023)) (node (node (lf 47832447000599) (lf 981901273039798300) (lf 47832447000599) (lf 47832447000599)) (node (lf 33539064487963) (lf 76974940848136) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832853195) (lf 93468823470106) (lf 14832853195) (lf 14832853195)) (lf 3277107)) (node (node (lf 86441664369572614550798358) (lf 9150485872852442087464) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056825) (lf 1107983373995229192) (lf 1056825) (lf 1056825)) (node (lf 1810593) (lf 7231925411090868355114) (lf 1810593) (lf 1810593)) (lf 3506545)) (node (node (lf 33538124898341) (lf 909801900177178632) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082829) (lf 909804097791148044) (lf 114912724082829) (lf 114912724082829)) (lf 140204310192311) (lf 7600833256674315042832))) (node (node (node (lf 43433863667727) (lf 9372062965723380514840) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025301) (lf 11007172644) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401683) (lf 909808495837659156) (lf 5973401683) (lf 5973401683)) (lf 3277077)) (node (node (lf 13745439023113) (lf 6862963501421172195358) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 6051198663690790535176) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369947) (lf 909818395200405540) (lf 8389369947) (lf 8389369947)) (lf 3178821)) (node (node (lf 270361) (lf 9371756731943835041836) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 134149546344456) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1639378441600868396) (lf 134151828045866) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3391869)) (node (node (lf 846773498580123812) (lf 1157518572118163468) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972619) (lf 7231862345302922264590) (lf 14966972619) (lf 14966972619)) (lf 17114833115) (lf 711652306021744664))))) (node (node (node (node (node (lf 872488965) (lf 837753097467166744) (lf 872488965) (lf 872488965)) (node (lf 1360121175547961358) (lf 909815644810723340) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465225) (lf 7748398200965493506062) (lf 5436465225) (lf 5436465225)) (lf 17114751163)) (node (node (lf 10671497359) (lf 819741997224149020) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424759956) (lf 1359905) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617996333166656897046) (lf 134150351650836) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3408153)) (node (node (lf 84628054252200188107210772) (lf 7379481342685233922078) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550824091) (lf 81372987424776) (lf 12550824091) (lf 12550824091)) (node (lf 6241755165) (lf 7748398213060121411620) (lf 6241755165) (lf 6241755165)) (lf 3211591)) (node (node (lf 1351717) (lf 7822320301741961707564) (lf 1351717) (lf 1351717)) (node (lf 1459212463588810756) (lf 6051171644292049518604) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16174932143) (lf 7748515314347014651954) (lf 16174932143) (lf 16174932143)) (lf 3383707))) (node (node (node (lf 91269532598408) (lf 7895918115857467949080) (lf 91269532598408) (lf 91269532598408)) (node (lf 3288670225) (lf 945844441963970574) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 945833994321805326) (lf 14027399313) (lf 14027399313)) (lf 1720445434923302974)) (node (node (lf 44531361882121) (lf 810742494416699420) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 1157536166854606898) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 7453250300183650320406) (lf 5973385289) (lf 5973385289)) (lf 3359007)) (node (node (lf 50031738724379) (lf 9297996769550045495326) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 693629116653715464) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 1098968476817391652) (lf 8523604047) (lf 8523604047)) (lf 3227987)) (node (node (lf 12282306727) (lf 7896107283534492270646) (lf 12282306727) (lf 12282306727)) (node (lf 114912455598217) (lf 6272586616372495335436) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577880243) (lf 909834884116725828) (lf 16577880243) (lf 16577880243)) (lf 783705503086903312))) (node (node (node (lf 11342651529) (lf 7379472332187444281368) (lf 11342651529) (lf 11342651529)) (node (lf 168229171789875) (lf 882794047583322132) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158341) (lf 6567779561946705330196) (lf 64327135158341) (lf 64327135158341)) (lf 3195139)) (node (node (lf 10182981059645284720644) (lf 954865381221548060) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416639157) (lf 2105590) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 1108019658819010582) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 85837127663781805736280076) (lf 6641602578033813061672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325179) (lf 7748398197666958622728) (lf 17114325179) (lf 17114325179)) (node (lf 761945) (lf 13154697284) (lf 761945) (lf 761945)) (lf 3490145)) (node (node (lf 32438747504683) (lf 725164211529007112) (lf 32438747504683) (lf 32438747504683)) (node (lf 14631403723) (lf 11141218316) (lf 14631403723) (lf 14631403723)) (node (lf 139104664461525) (lf 1098989367538319434) (lf 139104664461525) (lf 139104664461525)) (lf 7895918111459421437968))) (node (node (node (lf 9887797121271134789636) (lf 7379535382582227583000) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 93091568025196665124454420) (lf 945844442769276954) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771141) (lf 765693307761541140) (lf 134704738771141) (lf 134704738771141)) (lf 3211529)) (node (node (lf 1252047979033116695) (lf 6420223629252828135454) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 32439015923739) (lf 6051171642093026263048) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 107762474844186) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 122606218076311) (lf 7600842279266732589100) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564849) (lf 1107993269600026632) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 107763548586026) (lf 1712289) (lf 1712289)) (lf 3342709)) (node (node (lf 90671650296583557193433100) (lf 725160913262510092) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 134149814779916) (lf 121509793800333) (lf 121509793800333)) (lf 1144050111280234678) (lf 9371720687753653223440)))) (node (node (node (node (lf 1409392645) (lf 963853888912588824) (lf 1409392645) (lf 1409392645)) (node (lf 105015105904807) (lf 88520082161676) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436448785) (lf 1107978976351305742) (lf 5436448785) (lf 5436448785)) (lf 139654889947322)) (node (node (lf 113811198713999) (lf 927828389891653660) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 16510140577) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 84672461881366) (lf 135804116164759) (lf 135804116164759)) (lf 3522841)) (node (node (lf 101715094462613) (lf 7896017198347805163550) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094124085) (lf 6051207670890045292552) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 97867541135396) (lf 16980353243) (lf 16980353243)) (lf 3490121)) (node (node (lf 1315079681179164676) (lf 9150485875051465343020) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 125908377247941) (lf 1107963583054069772) (lf 125908377247941) (lf 125908377247941)) (node (lf 16107815086) (lf 7748542335944778924082) (lf 16107815086) (lf 16107815086)) (lf 3539327))) (node (node (node (lf 40133315338245) (lf 9297870665461944008728) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879702697) (lf 135250735906830) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 1098956382189486094) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 17114783967)) (node (node (lf 82209907429036952849055752) (lf 927836086473162780) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 107762944933956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 7231925400095752077334) (lf 5973286937) (lf 5973286937)) (lf 3490079)) (node (node (lf 1270064576834289691) (lf 7896107270340352737310) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341815) (lf 7453223270889304653832) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 882798996593606698) (lf 14967070927) (lf 14967070927)) (lf 3391829)) (node (node (lf 31338833158153) (lf 8043699252721969889338) (lf 31338833158153) (lf 31338833158153)) (node (lf 118760746287240) (lf 747687707492515852) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007157) (lf 9002956971651933814852) (lf 2007157) (lf 2007157)) (lf 918813493921284112))) (node (node (node (lf 110512261177481) (lf 6641611576436974796824) (lf 110512261177481) (lf 110512261177481)) (node (lf 102266796671155) (lf 945844442366623764) (lf 102266796671155) (lf 102266796671155)) (node (lf 102762089264516544363790356) (lf 738671709997269012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3285391)) (node (node (lf 14228324501) (lf 1116994970222805020) (lf 14228324501) (lf 14228324501)) (node (lf 12416622761) (lf 5682227753418909384712) (lf 12416622761) (lf 12416622761)) (node (lf 12765570287955625001034) (lf 7748371185964799000602) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3359023)) (node (node (lf 34636696870935) (lf 7600869298665473605672) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 1107978975948652552) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 13557350474) (lf 1827037) (lf 1827037)) (lf 3244397)) (node (node (lf 163831125229611) (lf 91268592967688) (lf 163831125229611) (lf 163831125229611)) (node (lf 59928551710789) (lf 7748398199865981878284) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150688575524852891828) (lf 16510500946) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7600815242275805528080))) (node (node (node (lf 112161729937549) (lf 7896107267041817853976) (lf 112161729937549) (lf 112161729937549)) (node (lf 103915996995749) (lf 91270472278052) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330671253) (lf 801722104780570644) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 12282175639) (lf 7379454321087469649950) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 7453124191697502322696) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 10335649818) (lf 120410684874907) (lf 120410684874907)) (lf 3375425)) (node (node (lf 8191075032088930599054) (lf 7527082324569524437036) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548465) (lf 9002920909869565952008) (lf 1548465) (lf 1548465)) (node (lf 16443547845) (lf 111062083518506) (lf 16443547845) (lf 16443547845)) (lf 3424633)) (node (node (lf 97318390292621) (lf 725164211797442572) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989720716) (lf 6051198666989325418510) (lf 990906280989720716) (lf 990906280989720716)) (lf 136905775554777) (lf 7896026197850478526480)))) (node (node (node (node (lf 4630683653) (lf 6420178589958019465240) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 738678859104550926) (lf 11745452175) (lf 11745452175)) (node (lf 14027448525) (lf 9002812826777043746830) (lf 14027448525) (lf 14027448525)) (lf 14020102025498824769596)) (node (node (lf 113811198828687) (lf 1080950779503951900) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107957927) (lf 945849391041364010) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270019068054) (lf 7231862349700968775702) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293467)) (node (node (lf 6789122479188201341064) (lf 8043600158137004769310) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4094074925) (lf 675614718144200712) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 111061680865316) (lf 1826911) (lf 1826911)) (lf 3260747)) (node (node (lf 125906229469349) (lf 9150666019036560490540) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554316997) (lf 6272559594774731063308) (lf 125358554316997) (lf 125358554316997)) (node (lf 16174948529) (lf 115460666966066) (lf 16174948529) (lf 16174948529)) (lf 6420151563962208682000))) (node (node (node (lf 40134926016521) (lf 6862945483724127797272) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686289) (lf 738678859507204116) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 747682210471165972) (lf 120410953392339) (lf 120410953392339)) (lf 1056889)) (node (node (lf 7674638256168252850316) (lf 918829986595848220) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 111061479817290) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 882787997585014806) (lf 16711885015) (lf 16711885015)) (lf 3326245)) (node (node (lf 14631256219) (lf 8043699237328807100446) (lf 14631256219) (lf 14631256219)) (node (lf 4228309039) (lf 765703205245239304) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 93469629317162) (lf 17114587351) (lf 17114587351)) (lf 3359067)) (node (node (lf 101716168335525) (lf 9298140900131284402234) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 7748371178268217606156) (lf 50033081294923) (lf 50033081294923)) (node (lf 1675407238955171892) (lf 16510386244) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 1116971880478375952))) (node (node (node (lf 15944059559941) (lf 7600842268271616311320) (lf 15944059559941) (lf 15944059559941)) (node (lf 1482805) (lf 135250735955988) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 882796796362391572) (lf 134704738771155) (lf 134704738771155)) (lf 3350935)) (node (node (lf 1237015) (lf 1144024264971190300) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 7231754255613330292744) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 882796796765044762) (lf 121510733439179) (lf 121510733439179)) (lf 3162419)) (node (node (lf 52231030431771) (lf 8043618178033072422952) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 97865662087176) (lf 516145) (lf 516145)) (node (lf 1826977) (lf 16375922804) (lf 1826977) (lf 1826977)) (lf 3408241)) (node (node (lf 12483674283) (lf 882794046778015752) (lf 12483674283) (lf 12483674283)) (node (lf 100344237589254090412032012) (lf 107761535320076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140204444672215) (lf 2015340) (lf 140204444672215) (lf 140204444672215)) (lf 6862963493724590800912))) (node (node (node (lf 25840603766799) (lf 8043708241229526974488) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 909817295487451172) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 9002893894868871446548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457297)) (node (node (lf 14429905047) (lf 9297915704756752678942) (lf 14429905047) (lf 14429905047)) (node (lf 105015911276715) (lf 9002650693891923230728) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 135250265866266) (lf 1810525) (lf 1810525)) (lf 3506497)) (node (node (lf 1318945) (lf 8043591158634331406380) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 9002956938666584981512) (lf 1515681) (lf 1515681)) (node (lf 68727060930605) (lf 945849387484594218) (lf 68727060930605) (lf 68727060930605)) (lf 3539321)) (node (node (lf 97318390243469) (lf 1157515273583230988) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 675618016679084046) (lf 14027448523) (lf 14027448523)) (lf 1153058410315055288) (lf 7896125277042280857616)))) (node (node (node (node (lf 1368201) (lf 7379409281792660979736) (lf 1368201) (lf 1368201)) (node (lf 3288719377) (lf 801729253887852558) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 1107993270002679822) (lf 14027432137) (lf 14027432137)) (lf 16980353213)) (node (node (lf 26939175854093) (lf 837761893560287260) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802505322675) (lf 882803394304573490) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973401685) (lf 882796796496609302) (lf 5973401685) (lf 5973401685)) (lf 3440925)) (node (node (lf 7969822190145161560200) (lf 7896044219945569435678) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389107741) (lf 7231817306008113594376) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 945846088949710884) (lf 6376087583) (lf 6376087583)) (lf 3457357)) (node (node (lf 125356406538405) (lf 9150485876150976970798) (lf 125356406538405) (lf 125356406538405)) (node (lf 179226167328840) (lf 666609717912698892) (lf 179226167328840) (lf 179226167328840)) (node (lf 16443662547) (lf 16510238770) (lf 16443662547) (lf 16443662547)) (lf 7895891089861657165840))) (node (node (node (lf 9740205152083657170948) (lf 8043537104443686584344) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174686353) (lf 765700457271476244) (lf 16174686353) (lf 16174686353)) (node (lf 133055269994707) (lf 693635713723482132) (lf 133055269994707) (lf 133055269994707)) (lf 2105593)) (node (node (lf 29139004497941) (lf 900819985864507420) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 115459526328402) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 10067214358) (lf 14564368537) (lf 14564368537)) (lf 3162411)) (node (node (lf 51129237069837) (lf 8855419026968287068190) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 135251071401992) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 11946737714) (lf 17114587295) (lf 17114587295)) (lf 3375457)) (node (node (lf 828759099802173604) (lf 88520619204628) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 181425459019851) (lf 1107975677682155532) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104933028053) (lf 9002956974950468698186) (lf 139104933028053) (lf 139104933028053)) (lf 6862900443329807499280))) (node (node (node (lf 42334217707533) (lf 7379508360984463310872) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 738678859909857306) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785941) (lf 1098969578476568596) (lf 121510330785941) (lf 121510330785941)) (lf 3514795)) (node (node (lf 47832447049751) (lf 1080983764853276700) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064422427) (lf 630578721870413832) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733373595) (lf 765696606296424474) (lf 121510733373595) (lf 121510733373595)) (lf 3309875)) (node (node (lf 86441664369572614550798350) (lf 9150512894450206359592) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056817) (lf 7453367386077380771848) (lf 1056817) (lf 1056817)) (node (lf 1777873) (lf 7453286339975785627690) (lf 1777873) (lf 1777873)) (lf 3539313)) (node (node (lf 24741897609229) (lf 945844441561317384) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 9002920912068589207564) (lf 121509793849541) (lf 121509793849541)) (lf 1144050661371822294) (lf 7895981161854204739600))) (node (node (node (lf 1215997190170869775) (lf 756691601501437980) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 103915996881045) (lf 93469629751338) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587159) (lf 9002920916466635718676) (lf 48934106587159) (lf 48934106587159)) (lf 3162391)) (node (node (lf 31337759301653) (lf 7379472335485979164702) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325099) (lf 747678911130927112) (lf 12819325099) (lf 12819325099)) (node (lf 6241869853) (lf 11141414948) (lf 6241869853) (lf 6241869853)) (lf 3227973)) (node (node (lf 270353) (lf 7379535393577343860780) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 16509894664) (lf 1613893) (lf 1613893)) (node (lf 1639371844329504812) (lf 16510173226) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3416479)) (node (node (lf 846773498580123788) (lf 801729253753634828) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893197967) (lf 90169483231246) (lf 13893197967) (lf 13893197967)) (lf 17114833083) (lf 756688302966538264))))) (node (node (node (node (node (lf 1409359877) (lf 900803493189877784) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510375) (lf 945844441829752844) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965263) (lf 93468018163726) (lf 7583965263) (lf 7583965263)) (lf 17114554555)) (node (node (lf 13892722831) (lf 837756396002066460) (lf 13892722831) (lf 13892722831)) (node (lf 9002839869819446395028) (lf 1360033) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415315) (lf 16509992980) (lf 135804250415315) (lf 135804250415315)) (lf 3424537)) (node (node (lf 84628054252200188107210760) (lf 7527055295275178770462) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550758555) (lf 9002677715489687502856) (lf 12550758555) (lf 12550758555)) (node (lf 8389369885) (lf 93469494558756) (lf 8389369885) (lf 8389369885)) (lf 3293511)) (node (node (lf 29140078370853) (lf 7896107278036934131756) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857246212) (lf 6272532573176966791180) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114456239) (lf 107764085456946) (lf 17114456239) (lf 17114456239)) (lf 3408255))) (node (node (node (lf 1122313) (lf 8043492068447412797464) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 10805690382) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 9530343438) (lf 16174948497) (lf 16174948497)) (lf 2089207)) (node (node (lf 82209907356971112272592904) (lf 837764092583575580) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7010591510958326464662) (lf 909834887673495620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 7748398205363540017174) (lf 8120901717) (lf 8120901717)) (lf 3408159)) (node (node (lf 50031738740763) (lf 9371783745845017919518) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091061) (lf 747687707224080392) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 135250936954916) (lf 6375989279) (lf 6375989279)) (lf 3277139)) (node (node (lf 12282355879) (lf 7822320309438543102010) (lf 12282355879) (lf 12282355879)) (node (lf 119310502109321) (lf 7231817308207136849932) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990867) (lf 9002920942854914785348) (lf 1990867) (lf 1990867)) (lf 810727101253779472))) (node (node (node (lf 13490135177) (lf 7527046284777389129752) (lf 13490135177) (lf 13490135177)) (node (lf 168229171806259) (lf 1157532866306408468) (lf 168229171806259) (lf 168229171806259)) (node (lf 46734814781461) (lf 7231862348601457147924) (lf 46734814781461) (lf 46734814781461)) (lf 3219847)) (node (node (lf 10182981059645553156100) (lf 963872580610506780) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639145) (lf 5239505895649074839560) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278171) (lf 747687708432039962) (lf 51133398278171) (lf 51133398278171)) (lf 3326251)) (node (node (lf 85837127663781805736230924) (lf 7379481348182792060968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292335) (lf 93467615510536) (lf 12819292335) (lf 12819292335)) (node (lf 1056861) (lf 107763280478276) (lf 1056861) (lf 1056861)) (lf 3514795)) (node (node (lf 1342104577880981547) (lf 738678858701897736) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14631420107) (lf 91268861231116) (lf 14631420107) (lf 14631420107)) (node (lf 139104664461493) (lf 135253487091786) (lf 139104664461493) (lf 139104664461493)) (lf 8043492064049366286352))) (node (node (node (lf 112711552868493) (lf 7600896311467144855576) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 1157540563290570778) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 9002776801278559600660) (lf 119311307415701) (lf 119311307415701)) (lf 3178765)) (node (node (lf 10671562903) (lf 6641584558137745408030) (lf 10671562903) (lf 10671562903)) (node (lf 11584834534455804051498) (lf 6272532570977943535624) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14967070923) (lf 111061009776666) (lf 14967070923) (lf 14967070923)) (lf 3522871)) (node (node (lf 105014032031887) (lf 6715425585324827770924) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 7748542312855034740744) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 882798992701292586) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3252619)) (node (node (lf 90673421238059478307651596) (lf 666609719321985036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990906280989769924) (lf 1098955282677858316) (lf 990906280989769924) (lf 990906280989769924)) (lf 2039929) (lf 7379481334988652527632)))) (node (node (node (node (lf 2483134469) (lf 981868287690506264) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 135250735890444) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965257) (lf 7231925395697705566222) (lf 7583965257) (lf 7583965257)) (lf 138554707230906)) (node (node (lf 11745353871) (lf 954849988058529820) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796951) (lf 882798996258062378) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568621101266) (lf 693636813235109910) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3195163)) (node (node (lf 119307280507029) (lf 8043591150937750011934) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124077) (lf 6272568599774962565128) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 7453367401470543560740) (lf 14832804045) (lf 14832804045)) (lf 3162443)) (node (node (lf 1315079681447600132) (lf 7600977387255553949740) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 116561924391109) (lf 5682263784414951669772) (lf 116561924391109) (lf 116561924391109)) (node (lf 139654084542638) (lf 111062620389426) (lf 139654084542638) (lf 139654084542638)) (lf 684626310076760080))) (node (node (node (lf 40133852209157) (lf 6420223625954293252120) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879702673) (lf 725164212334313492) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 9002686729286012026900) (lf 185823237144659) (lf 185823237144659)) (lf 17114783935)) (node (node (lf 97316511015053) (lf 1144008871808172060) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515577) (lf 107760797450308) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 97866601611286) (lf 8120901657) (lf 8120901657)) (lf 3522847)) (node (node (lf 12483543195) (lf 8043681222930297585694) (lf 12483543195) (lf 12483543195)) (node (lf 4228341807) (lf 7748371176069194350600) (lf 4228341807) (lf 4228341807)) (node (lf 17114587355) (lf 909820594357878826) (lf 17114587355) (lf 17114587355)) (lf 3424597)) (node (node (lf 1333096279248805896) (lf 8043735281518988918842) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 118761216090248) (lf 6272631652368769122316) (lf 118761216090248) (lf 118761216090248)) (node (lf 68727597867093) (lf 1108000970208067652) (lf 68727597867093) (lf 68727597867093)) (lf 927820693310242832))) (node (node (node (lf 110512261243017) (lf 6715398552731947221016) (lf 110512261243017) (lf 110512261243017)) (node (lf 133053122248883) (lf 1157540562887917588) (lf 133053122248883) (lf 133053122248883)) (node (lf 102762974726248130400632852) (lf 1107975678219026452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293443)) (node (node (lf 116560313385109) (lf 1135009369000722460) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416622745) (lf 6051162634893771505672) (lf 12416622745) (lf 12416622745)) (node (lf 104575551798932480008470554) (lf 90170288537626) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3408175)) (node (node (lf 52228882915351) (lf 9371756729744811786280) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 7231925392399170682888) (lf 17114325151) (lf 17114325151)) (node (lf 1827033) (lf 14094221394) (lf 1827033) (lf 1827033)) (lf 3309933)) (node (node (lf 102816082665643) (lf 765686712101060616) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 93467883945996) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298262528114529304756) (lf 1098993765584830546) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6420241635954756255760))) (node (node (node (lf 13691617421) (lf 9150485864056349065240) (lf 13691617421) (lf 13691617421)) (node (lf 103915996995733) (lf 765702107411333156) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704470204565) (lf 7453367392674450538516) (lf 134704470204565) (lf 134704470204565)) (lf 3244303)) (node (node (lf 14429659287) (lf 7600815249972386922526) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 7748272096877392019464) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698569883) (lf 134150754304026) (lf 14698569883) (lf 14698569883)) (lf 3408193)) (node (node (lf 8191210140627843104918) (lf 7600869300864496861228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 1107996568134959112) (lf 1548449) (lf 1548449)) (node (lf 16443547813) (lf 909820590465564714) (lf 16443547813) (lf 16443547813)) (lf 3449251)) (node (node (lf 103915460059301) (lf 693631317086257164) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 81373390077966) (lf 1695823) (lf 1695823)) (lf 136905775554745) (lf 8043618164838932889616)))) (node (node (node (node (lf 4630814725) (lf 6641539518842936737816) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 91270270795790) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 107761669537806) (lf 14027448521) (lf 14027448521)) (lf 14020102025498287898684)) (node (node (lf 927837191354318991) (lf 1116979577059786780) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802102669491) (lf 945849388893880362) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568621101206) (lf 90170020102166) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3326235)) (node (node (lf 7969714099905612644488) (lf 7379535385880762466334) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094074909) (lf 9002686722688942260232) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 909817291930681380) (lf 6376087639) (lf 6376087639)) (lf 3293515)) (node (node (lf 125906229502117) (lf 8043618181331607306286) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839118409) (lf 6567707499954620760076) (lf 5839118409) (lf 5839118409)) (node (lf 140753663295664) (lf 945853785531105330) (lf 140753663295664) (lf 140753663295664)) (lf 6715299469142098378768))) (node (node (node (lf 40134926082057) (lf 7379454317788934766616) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686381) (lf 1157515274120101908) (lf 16174686381) (lf 16174686381)) (node (lf 133605361361107) (lf 7231817312605183361044) (lf 133605361361107) (lf 133605361361107)) (lf 1056881)) (node (node (lf 7674638256168252850312) (lf 927837185984806940) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 135253487525962) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 111060741341206) (lf 14564384921) (lf 14564384921)) (lf 3424553)) (node (node (lf 119859250970779) (lf 8043708244528061857822) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228309023) (lf 801732002264268808) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 135251340083242) (lf 14967038111) (lf 14967038111)) (lf 3391835)) (node (node (lf 97318121808009) (lf 9371927876426256826426) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486237360290627659) (lf 90169349013516) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104664576213) (lf 1098986069003436100) (lf 139104664576213) (lf 139104664576213)) (lf 1143993478645252112))) (node (node (node (lf 42332338626565) (lf 8043564126041450856472) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339638579237) (lf 882794047717539862) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 909818394126663700) (lf 119311307530389) (lf 119311307530389)) (lf 3416479)) (node (node (lf 30238650343447) (lf 927853678659469340) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 7453115184498247565320) (lf 16711622809) (lf 16711622809)) (node (lf 14832853203) (lf 11141333018) (lf 14832853203) (lf 14832853203)) (lf 3195187)) (node (node (lf 34636696838159) (lf 7600959370658021179432) (lf 34636696838159) (lf 34636696838159)) (node (lf 499769) (lf 801715507710803976) (lf 499769) (lf 499769)) (node (lf 1810649) (lf 2015398) (lf 1810649) (lf 1810649)) (lf 3457393)) (node (node (lf 1417261) (lf 909801896485855240) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1107993269868462092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140204444672183) (lf 16510779508) (lf 140204444672183) (lf 140204444672183)) (lf 7379472327789397770256))) (node (node (node (lf 43432789811215) (lf 9150512885654113337368) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973625493) (lf 909817293339967524) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 7748542319452104507412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3490065)) (node (node (lf 963870386419859607) (lf 6420241643651337650206) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015911276699) (lf 5534689829625983565832) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 765703207124287524) (lf 6241869909) (lf 6241869909)) (lf 3522881)) (node (node (lf 270367) (lf 8855247897879028072492) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 1108000966181535752) (lf 2105529) (lf 2105529)) (node (lf 62129722466349) (lf 9002956957358282653738) (lf 62129722466349) (lf 62129722466349)) (lf 3187075)) (node (node (lf 103915460010125) (lf 91270270779404) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 84671925010446) (lf 114912858300559) (lf 114912858300559)) (lf 1153058410180837560) (lf 9150503874056812068880)))) (node (node (node (node (lf 1237135) (lf 7526983234382605828120) (lf 1237135) (lf 1237135)) (node (lf 7583703087) (lf 801718807654973454) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 111060204470286) (lf 16174948557) (lf 16174948557)) (lf 1153060609204125884)) (node (node (lf 26939175854089) (lf 900812289282998300) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 909824986230177825) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 11141300246) (lf 5973401673) (lf 5973401673)) (lf 3473693)) (node (node (lf 1269787) (lf 8043618172535514284062) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 7453178234893030866952) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 9002956954059747770404) (lf 6376054863) (lf 6376054863)) (lf 3539277)) (node (node (lf 125356406571173) (lf 9298059828740921819182) (lf 125356406571173) (lf 125356406571173)) (node (lf 1646665) (lf 1107966881589002252) (lf 1646665) (lf 1646665)) (node (lf 16443662515) (lf 1098976173398786098) (lf 16443662515) (lf 16443662515)) (lf 711647907975233552))) (node (node (node (lf 10268844169) (lf 9371702677753190219800) (lf 10268844169) (lf 10268844169)) (node (lf 1466419) (lf 1157518572655034388) (lf 1466419) (lf 1466419)) (node (lf 133055538430163) (lf 9002704743684521541652) (lf 133055538430163) (lf 133055538430163)) (lf 2105585)) (node (node (lf 46731190542357) (lf 963870381587218460) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 115457378844754) (lf 3825541145) (lf 3825541145)) (node (lf 16711885001) (lf 134150485868566) (lf 16711885001) (lf 16711885001)) (lf 3195179)) (node (node (lf 85835946946058649289785356) (lf 9150566932148176764958) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819325111) (lf 6567806576947399835656) (lf 12819325111) (lf 12819325111)) (node (lf 778333) (lf 97867675828274) (lf 778333) (lf 778333)) (lf 3408225)) (node (node (lf 828759099802173576) (lf 725156514947497992) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416455883) (lf 765703205513674764) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104933028021) (lf 13556875338) (lf 139104933028021) (lf 139104933028021)) (lf 7379409277394614468624))) (node (node (node (lf 42333143932933) (lf 7600869289869380583448) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325524299813) (lf 1157515274522755098) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470319301) (lf 7231889370199221420052) (lf 134704470319301) (lf 134704470319301)) (lf 3547567)) (node (node (lf 1252030385236410391) (lf 1117012562409111580) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 34638576115755) (lf 9002641686692668473352) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853147) (lf 9002776804577094483994) (lf 14832853147) (lf 14832853147)) (lf 3326259)) (node (node (lf 86441664369572614550765582) (lf 9372062974519473537064) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 7748515291257270468616) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 97867943788586) (lf 2105561) (lf 2105561)) (lf 3178869)) (node (node (lf 59926403964965) (lf 10805641224) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 115458116829196) (lf 112713566560397) (lf 112713566560397)) (lf 1144050661371822262) (lf 8043555114444149587984))) (node (node (node (lf 1216014782356914191) (lf 774706000279355420) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 134702322458773) (lf 107763280912452) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401623) (lf 115458653700116) (lf 5973401623) (lf 5973401623)) (lf 3211543)) (node (node (lf 48929945346069) (lf 7527046288075924013086) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325083) (lf 6567707497755597504520) (lf 12819325083) (lf 12819325083)) (node (lf 6241820749) (lf 91270471843876) (lf 6241820749) (lf 6241820749)) (lf 3260741)) (node (node (lf 1319071) (lf 7527109346167288709164) (lf 1319071) (lf 1319071)) (node (lf 46734412161093) (lf 1098953083654602760) (lf 46734412161093) (lf 46734412161093)) (node (lf 1639378441399271468) (lf 1098971775352274986) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3506557)) (node (node (lf 846773498580074636) (lf 1157522970164740108) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999913480378728590) (lf 738668411462385678) (lf 999913480378728590) (lf 999913480378728590)) (lf 16980533435) (lf 774702701744455704))))) (node (node (node (node (node (lf 2483101701) (lf 918817891967795224) (lf 2483101701) (lf 2483101701)) (node (lf 11879702699) (lf 1157540562351046668) (lf 11879702699) (lf 11879702699)) (node (lf 5436465169) (lf 765690009226657806) (lf 5436465169) (lf 5436465169)) (lf 139654890143962)) (node (node (lf 96217938927759) (lf 900806791724777500) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 1360001) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068499) (lf 1098959680724369428) (lf 135804653068499) (lf 135804653068499)) (lf 3473689)) (node (node (lf 84628054252200188107194376) (lf 8043564129339985739806) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7010609527555859234970) (lf 1107966881320566792) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853205) (lf 9002776810074652622884) (lf 14832853205) (lf 14832853205)) (lf 3342663)) (node (node (lf 1315079681447624741) (lf 8043681230626878980140) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747322053) (lf 7231763265011608305676) (lf 117111747322053) (lf 117111747322053)) (node (lf 17047617742) (lf 882803390747803698) (lf 17047617742) (lf 17047617742)) (lf 3473791))) (node (node (node (lf 13745036271621) (lf 8855148807692109463576) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583703057) (lf 88520216379406) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 134149948997646) (lf 1728595) (lf 1728595)) (lf 2089183)) (node (node (lf 82209907429036952849072140) (lf 900814488306286620) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 909834885526011972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 93468555034646) (lf 5973385241) (lf 5973385241)) (lf 3440927)) (node (node (lf 1270046982769180699) (lf 7600959365160463040542) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091053) (lf 6272631650169745866760) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 1108019659758534692) (lf 8523603999) (lf 8523603999)) (lf 3293523)) (node (node (lf 100067236446375) (lf 7896107285733515526202) (lf 100067236446375) (lf 100067236446375)) (node (lf 972891882211803272) (lf 693631315676971020) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1990835) (lf 115461874925636) (lf 1990835) (lf 1990835)) (lf 819734300642738192))) (node (node (node (lf 92919001391241) (lf 7600833261072361553944) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816619602099) (lf 909815645347594260) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158293) (lf 7748371182666264117268) (lf 64327135158293) (lf 64327135158293)) (lf 3227907)) (node (node (lf 117110136316053) (lf 981886979388424220) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639129) (lf 5460866824533992112136) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905995) (lf 6272631660065350516762) (lf 52232909905995) (lf 52232909905995)) (lf 3391789)) (node (node (lf 1302559) (lf 6715425583125804515368) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 765686710691774472) (lf 12819292319) (lf 12819292319)) (node (lf 1056857) (lf 1098986072358944836) (lf 1056857) (lf 1056857)) (lf 3539297)) (node (node (lf 163830319906859) (lf 91268592181256) (lf 163830319906859) (lf 163830319906859)) (node (lf 1679437) (lf 135251071434764) (lf 1679437) (lf 1679437)) (node (lf 139104664330421) (lf 14093746258) (lf 139104664330421) (lf 139104664330421)) (lf 6420223621556246741008))) (node (node (node (lf 11543904397) (lf 8043618169236979400728) (lf 11543904397) (lf 11543904397)) (node (lf 101716973740197) (lf 10805788698) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 7231925398996240449556) (lf 134704738771093) (lf 134704738771093)) (lf 3244301)) (node (node (lf 100615985504407) (lf 6715371534432717832222) (lf 100615985504407) (lf 100615985504407)) (node (lf 11584834534455804051482) (lf 6567680476157833232392) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967070875) (lf 909811794372542490) (lf 14967070875) (lf 14967070875)) (lf 3359035)) (node (node (lf 122606218076303) (lf 6862999537914772619308) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 111059801817096) (lf 2105535) (lf 2105535)) (node (lf 1990885) (lf 9002893906963499352106) (lf 1990885) (lf 1990885)) (lf 3375481)) (node (node (lf 90673421238059478307602444) (lf 1157506477490077708) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 135249326342156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13872528070710125068344) (lf 7527055287578597376016)))) (node (node (node (node (lf 4630618117) (lf 6198817661073102192664) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 725160913396727822) (lf 11745452199) (lf 11745452199)) (node (lf 5436416017) (lf 97866064740366) (lf 5436416017) (lf 5436416017)) (lf 139654218858682)) (node (node (lf 13892837519) (lf 963857187447488540) (lf 13892837519) (lf 13892837519)) (node (lf 34638307680279) (lf 909820594022334506) (lf 34638307680279) (lf 34638307680279)) (node (lf 999917878962176150) (lf 9002704744784033169430) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244315)) (node (node (lf 101715094446217) (lf 6863008537417445982238) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124061) (lf 7231799291609604079624) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 107763145932836) (lf 16980353237) (lf 16980353237)) (lf 3195211)) (node (node (lf 99517413531813) (lf 8043708252224643252268) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017413317) (lf 6051198665889813790732) (lf 125358017413317) (lf 125358017413317)) (node (lf 17047339182) (lf 909824988512075826) (lf 17047339182) (lf 17047339182)) (lf 5829855753602429288464))) (node (node (node (lf 22541666230281) (lf 6641584554839210524696) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686383) (lf 693635715132768276) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 1107967981637517332) (lf 185823505580115) (lf 185823505580115)) (lf 1056895)) (node (node (lf 114908697059469) (lf 837765192095219740) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655861) (lf 1098986072023400516) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 1107983374934753302) (lf 14564384981) (lf 14564384981)) (lf 3178789)) (node (node (lf 14631026843) (lf 9150485867354883948574) (lf 14631026843) (lf 14631026843)) (node (lf 4228341791) (lf 90169080578056) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 945849391376908330) (lf 14967070879) (lf 14967070879)) (lf 3539285)) (node (node (lf 10920724719606218129416) (lf 8855419042361449857082) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 972891882211803272) (lf 6567779557548658819084) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 68727597867061) (lf 13154222148) (lf 68727597867061) (lf 68727597867061)) (lf 963849490866077712))) (node (node (node (lf 900812294652559497) (lf 6862972505321892069400) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 133053390684339) (lf 10805739540) (lf 133053390684339) (lf 133053390684339)) (node (lf 102762974726248130400518164) (lf 765703206050545684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3318163)) (node (node (lf 14228553877) (lf 1144016568389681180) (lf 14228553877) (lf 14228553877)) (node (lf 16711622837) (lf 747674513084350472) (lf 16711622837) (lf 16711622837)) (node (lf 12765570287955625000986) (lf 738675008532152346) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3457327)) (node (node (lf 34636696870927) (lf 7379517376979811090472) (lf 34636696870927) (lf 34636696870927)) (node (lf 9371806279240076607646) (lf 7453286321284087955464) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827025) (lf 1098993768940339282) (lf 1827025) (lf 1827025)) (lf 3342701)) (node (node (lf 11678351531) (lf 801715503818350600) (lf 11678351531) (lf 11678351531)) (node (lf 59928551710733) (lf 9002776796880513089548) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298276040562678857908) (lf 1108019662845542482) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6641602564839673528336))) (node (node (node (lf 112161729937549) (lf 9371846792941266337816) (lf 112161729937549) (lf 112161729937549)) (node (lf 99517816152213) (lf 1157518573728776228) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 107762072190996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408145)) (node (node (lf 12282224791) (lf 8043537107742221467678) (lf 12282224791) (lf 12282224791)) (node (lf 12685107371) (lf 78074452492296) (lf 12685107371) (lf 12685107371)) (node (lf 14698504347) (lf 16510042138) (lf 14698504347) (lf 14698504347)) (lf 3440961)) (node (node (lf 8191210140627843104910) (lf 7822230229749414133804) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 115457848393736) (lf 2105533) (lf 2105533)) (node (lf 15369543845) (lf 9002920928561263624234) (lf 15369543845) (lf 15369543845)) (lf 3473785)) (node (node (lf 95119232770189) (lf 1157509776025010188) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 6272568603073497448462) (lf 6375989323) (lf 6375989323)) (lf 136905775325369) (lf 7600959357463881646096)))) (node (node (node (node (lf 1171593) (lf 6715326495137909162008) (lf 1171593) (lf 1171593)) (node (lf 7010555477762724118670) (lf 765700456868823054) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948559) (lf 882783599538503694) (lf 16174948559) (lf 16174948559)) (lf 16980549853)) (node (node (lf 1187857) (lf 1134993975837704220) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 11408850977) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1107975678353244182) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375389)) (node (node (lf 7969822190145161576596) (lf 7527109338470707314718) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107765) (lf 6051225685288554807304) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 1107996570014007332) (lf 6376087631) (lf 6376087631)) (lf 3342667)) (node (node (lf 98967590600869) (lf 7600959373956556062766) (lf 98967590600869) (lf 98967590600869)) (node (lf 712777) (lf 7231790286609372577804) (lf 712777) (lf 712777)) (node (lf 16577896691) (lf 11946262578) (lf 16577896691) (lf 16577896691)) (lf 7526956208386795044880))) (node (node (node (lf 9740205143287027277828) (lf 7600815246673852039192) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879653521) (lf 91270270844948) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970954121427) (lf 7453178241490100633620) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2105599)) (node (node (lf 7674638256168252833928) (lf 981883680853491740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639465) (lf 14094180434) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 909809595349286934) (lf 14564368585) (lf 14564368585)) (lf 3457321)) (node (node (lf 15944730714125) (lf 8043735266125826129950) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341879) (lf 882796795557085192) (lf 8523341879) (lf 8523341879)) (node (lf 17114587343) (lf 882803394640117810) (lf 17114587343) (lf 17114587343)) (lf 3490139)) (node (node (lf 101716168319113) (lf 88520082333708) (lf 101716168319113) (lf 101716168319113)) (node (lf 181424653697099) (lf 738667311950757900) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104664576181) (lf 115462277578826) (lf 139104664576181) (lf 139104664576181)) (lf 6198817656675055681552))) (node (node (node (lf 24740957921293) (lf 9150368770466037219352) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140480991253) (lf 10805755926) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 945847191145693204) (lf 121510330785989) (lf 121510330785989)) (lf 3449251)) (node (node (lf 47830836387863) (lf 981896874993221660) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 7748263089678137262088) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 135251071549466) (lf 121510733439131) (lf 121510733439131)) (lf 3227955)) (node (node (lf 52228882882575) (lf 7822320299542938452008) (lf 52228882882575) (lf 52228882882575)) (node (lf 466993) (lf 9002812823478508863496) (lf 466993) (lf 466993)) (node (lf 1810641) (lf 16510140524) (lf 1810641) (lf 1810641)) (lf 3482023)) (node (node (lf 26941055131685) (lf 909815644542287880) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 111060070252556) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905775308983) (lf 135256305729644) (lf 136905775308983) (lf 136905775308983)) (lf 7527046280379342618640))) (node (node (node (lf 43433863553039) (lf 9371873814539030609944) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025317) (lf 1157536165915082788) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 111060607123476) (lf 1761367) (lf 1761367)) (lf 3522833)) (node (node (lf 1253401) (lf 6641602572536254922782) (lf 1253401) (lf 1253401)) (node (lf 12819325107) (lf 5682263782215928414216) (lf 12819325107) (lf 12819325107)) (node (lf 6241869901) (lf 882796797436133412) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 270365) (lf 9150395803058917769260) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 9127690248) (lf 1450145) (lf 1450145)) (node (lf 68726792233005) (lf 11409391658) (lf 68726792233005) (lf 68726792233005)) (lf 3219847)) (node (node (lf 6936768500368374268044) (lf 765700456734605324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448463) (lf 6272631653468280750094) (lf 14027448463) (lf 14027448463)) (lf 17114833139) (lf 9371864802941729341456)))) (node (node (node (node (lf 1368207) (lf 7600770210677578252312) (lf 1368207) (lf 1368207)) (node (lf 3288703017) (lf 882794047180668942) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 909805197302775822) (lf 14027432081) (lf 14027432081)) (lf 210015311880254)) (node (node (lf 44531361898505) (lf 927833887449874460) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418967) (lf 909824992068845618) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901719) (lf 91269532319766) (lf 8120901719) (lf 8120901719)) (lf 3490077)) (node (node (lf 32437673631771) (lf 8855274911780210950174) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 7748326140072920563720) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 11006738468) (lf 8523604055) (lf 8523604055)) (lf 3162451)) (node (node (lf 100617059377319) (lf 8043618184630142189620) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899512329) (lf 6051225687487578062860) (lf 4899512329) (lf 4899512329)) (node (lf 2023667) (lf 7748542345840383574084) (lf 2023667) (lf 2023667)) (lf 756683904920027152))) (node (node (node (lf 11342585993) (lf 6420241640352802766872) (lf 11342585993) (lf 11342585993)) (node (lf 32439284441139) (lf 801729254290505748) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055538446547) (lf 747687708029386772) (lf 133055538446547) (lf 133055538446547)) (lf 3162371)) (node (node (lf 46732801155093) (lf 900822184887795740) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 135254024396882) (lf 8120639529) (lf 8120639529)) (node (lf 14564270233) (lf 16510009366) (lf 14564270233) (lf 14564270233)) (lf 3244331)) (node (node (lf 85837127537679366701088780) (lf 9298140884738121613342) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819325103) (lf 7231889363602151653384) (lf 12819325103) (lf 12819325103)) (node (lf 778329) (lf 135251876954162) (lf 778329) (lf 778329)) (lf 3440993)) (node (node (lf 828759099802157192) (lf 725160912994074632) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119860593524939) (lf 801732002532704268) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905641205941) (lf 134153975529546) (lf 136905641205941) (lf 136905641205941)) (lf 7526983229984559317008))) (node (node (node (lf 42334217805837) (lf 7379517368183718068248) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 882794047985975322) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 7453250299084138692628) (lf 117112149942421) (lf 117112149942421)) (lf 3383707)) (node (node (lf 1252047977422454807) (lf 1135026961187029020) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 34638576115739) (lf 1107962483273990152) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 97866870046746) (lf 122610245066955) (lf 122610245066955)) (lf 3391797)) (node (node (lf 87421577519247) (lf 6641611587432091074604) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 107761266884616) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 7453367404769078444074) (lf 1777825) (lf 1777825)) (lf 3277173)) (node (node (lf 59926403964941) (lf 135250735857672) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793849485) (lf 945832894810177548) (lf 121509793849485) (lf 121509793849485)) (lf 1117028513516011702) (lf 8855211853688846254096))) (node (node (node (lf 1216014783430656015) (lf 783713199668314140) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 6936804533563976614036) (lf 111061815795786) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641470487) (lf 9002956945263654748180) (lf 52232641470487) (lf 52232641470487)) (lf 3277079)) (node (node (lf 48932092846101) (lf 7600833264370896437278) (lf 48932092846101) (lf 48932092846101)) (node (lf 102816351084699) (lf 7231790284410349322248) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 7231889378995314442276) (lf 8389369941) (lf 8389369941)) (lf 3293509)) (node (node (lf 1319065) (lf 8043618180232095678508) (lf 1319065) (lf 1319065)) (node (lf 46734412128261) (lf 135249057906696) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114734799) (lf 1108019660161187882) (lf 17114734799) (lf 17114734799)) (lf 3539325)) (node (node (lf 1433647) (lf 882794047046451212) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 11141234702) (lf 1712209) (lf 1712209)) (lf 16980336827) (lf 783709901133414424))))))
set_option maxRecDepth 524288 in
private def p24645 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34c0138029000a00240128a7714fe0f741ef8a450c1a384c30e4a7f801200147118c6c94ef07d403883071c8a0d841b28113101e29d60c8856888fb025c0348123098607d40e2811d01a600ac0138029004a11f41ef83d9078a29d4539860d0c1e0dcc1ba82750c3a14dc06784670ac929d6183836106ce0d0c536860704fa187223ec4fb024607540a48027013e05ec0048e231abe2a9c0e486bd0c8a19f406f851508f929ce536818f1066392c4a84a6f84ea06cc0cd4a6d819229d40674a4d9206392c40941c58292009c04b81c500ce01a40f581f103de169c1e380050012001c476828b01ba19f4322870f14da29341dc84c3099229bc6238c45146a0c04306843d08ba115c30e4a6f8602183412786390a2209cc30e4a6d87ba33dc0d28e24949b33e453b8a731c9d23b6180825091c7317c1ee8c5c838b169c0e246c185a229d2346c6910c971d4436041c5949a0524013807111da238c680811d01a6009c0148097000e071414580dd0cfa191434686bd0e1e04ac16b824f18aa0b0c0ea8323038e33d45368a6f053205a453f8378838b0474014809704a2093416b8e4502561a4432586c10e26315418e82d7000a001c0ea8a7f038a31045368a6f05ee09a41bc48e391da29340a4802700e2238c680c0771c6d238e0698027012e0014471828b01ba19f4322868d0d7a1c3c09582d7049e0b0c135826f18aa07540f981c7189e0a6451e48e3823a00a404b800504a2093416b8e4504de099c09586910c961b0438988e318ab387403748e3863a0b5c0ea81f3031e0714471833f147929fe114823111c523b653f8a4d0292047406980270052025c0388009000e019c03481d51a0233fc6868a7119ee31540e380771c920a640d1816911de0ef44764d0183aa052408e80d30056009c01480710012001c1ee8d0119f229cc62a81c71c920a640d1816911d60e242b44c558d7a1b04322864b0cfa1a4406e812b05160b5c7054a7f949a0524038811d01a600ac0138029012e0014004802500ce01a40fa81f31c8e29fc14580dd0cfa1914346812b05ae093c161826f148a314c5218e34949b169c5264a7589763902526cc55099229d403b81230986052408e8071149938be13780c8947b28ec51e8378949b034c04b80050012001c012806700d207541e38a4d1c5a38bc7214e2d876e37a66f481c8949b025c03483c700ce034c0138029000a0094526828b01ba38b433e4a4d84a209347228a4c98ab169c62a4e4f852638d262aca750246052401380970012001c033806903aa3154724828b01ba19f432286bd1c9e072467f4e4f87ba07246804e4983fe094418f8e4f1c9233da727c1ff07ba33e4724c1f90462069a62ac09700ce0754034812302920474069802b004e00a403880050012001c01281f503e6391c14580dd0cfa191435e8a7f0392390a53fc3dd14fe0b0c1378c551492291c71ac29906f129fe2b783dd049e066c72781a3058a03240678a7f1c69391e128824d1c923914137818f04ce0f74475880f1486391a727c3dd0ade31545248a4703360bdc0d983789c9b06c41bc4e4b82fe391e25f8118949b099c526818f087a10fc40784af1c8305fc08c4a7589f6048c0a480d3004e027c0bd8097000a001c033806903aa39040e286bd0c8a19ac33e808101be0374145851707da130c1e283f114e9293618f81f304de099c5258a4d1c8d29d653a85a71c930944724824c94eb29d423e4e49863e07cc13782671492291c723c2f706f139060028009000e009472183dd1c8139160be834102d139060028009000e130c72084c90b4e15a42b78e2e9c872a346958cff18ba169c137824d019e03241498e349c8334046af85a71c4538fe1dc8e3d8e221c8a71dc0dd0cfa191436a82449c73167c7114e3787761c6c38782d70c8a094433e828b01b938d625d81189c671d943364e3188fe11ec2a44e2f9a061d4c6204e2d8c8a1c3c1db4e2b8b4e15a2714c45f0875389e3c186e69c4b0c040e94e238ade15a26b2c6250bc50f4e1d983d29a2335940f78d1107ba3452710c6250b0d387e3ab869c9c3b0f1c1dc46238c5e148c3114e1b8c5e188a70cc6310a0a0d740a286ed1c2f1dec34c4d6d8c6a16441ae87550eae1bc26b2cd6d07ba3592265c4cb0c6218d42bc475388be10f238dc12b0d22192c38983ba8997132c28281450d321a7432a86590ea61c6c2c883d30af5132e2be85790a060f4c2c887190ef61d4a23ec48108fa132c2a487330f061cea70ac1ef00cd384e2b685689c23168c2b44e0f8b460932706c27d019d382e2d382509c1309f40ce45458dbe1b8432a86570dda1a6c1ae8545028919fe3a8867e8e0b1ce438246c59bde0eea0e5c64f0395191e32380008ca7194c362464f8d861936000864f0c99381e1dd8e059bd2072a701c7770cd538062d285688e071c0c3bb87208e231d943884dff802a0632359c6530d6537f61ee83929bf71be438f4de1800237840c647278e721c9a6fcc7510e4937de36986af8eea1aba6fac259048519963ba86649be7117c0674df18ea21b626f7c0010e2237b63b286469bd700540c44de98d861c5639c87149bcf0f2c1dc4de58e1a1be63ba86f89bc7062c0008de18d5e1dd431f4ddf802207841e7813700c51afe3b286be9bbb176c14f848e9bb718f431b820f0b11376620682250b21) (q (ReplayFast.packedGroup 6 0x196436481e70aee187441548e391c609bc3208b9091c719045d5468d804e0094069834f029200a40038003001200140bd809f0056071404e847d0aea203c346818f171e2ec45d580cb0c8211b462f468d804a009c069834f0292001c0018009000a05ec04f80290056071404e847d0aea03245c8868d0416209e17d81d28d1b0d8c1af81fa8c830bdc14c8e0a8aeb0d9406981131c82126425d84bf098212d406788eb125624a449785010c6615d447d831911c515d61b1835f031e07f223ec14900e2034c23e880f103619044088319154615d434689e7171e2e544f18b9103620de418e8325103220ac171850503c6051470f86c88d1b0c6440d80cb096e1a340e081e30d92196434e81450a0628fc40e468d8d1a0c7413d89fd10311a3608e868d104e27cc4fc8379036227f65d682e3175d27e64fd82e313ed27ce5de82e3177d209e4fe82e313f115d6551857513ce2e3c4f18b9104d639322bac811019609bc13689f313e22ec41bc8387047220744138575176d2a8e0648b97171e15bc0ce46418462190454f80c913ce2e3c4f181ed06f12a7e1188323031e28e64f989f106f11906118811d153e032451c8b93172a0b8c3204a9f84620c8c0c781f6947303244f389e30b4e0de418f824e88fb034c720847d093212ec25f84c1096a23ec4958929125e0c64280863311c7051434c869b0caa195c39e872d1c62112a42ac315189d1d261c3846e8bfb05fc720855d06f116e63b686e0838b052408e80d30056009c014809700e200140048007004a0714033806903de16e41b08a730bfa203c40d82cb019231141c48c4d0cd7167c2b445fd86e60b3416888eb097e106c08a83af019d16e604b806703de07ac1a785b9037e203a2dcc06703de07ac72084bf037e23aa23ec17f153e044a1a7c11d00e205f442a8168838b07140a4811d01a6009c014809d02f601c40028003000e0d3c156836106d229cc183866b061e314440782cb058a20546278816869f11f40e28149023a034c0158027005202740bd809700e200140018007004a1d241b28aa310aa203c40d85b90bfa0d3c03345fd86be310c620827f05c620542fe8818869f063c40a85fd1032048c471882503460684300834e8bfb0c54194833d0bfa205c41582af1c31215608e8a3902462152551c1131c82153425d84bf02d6033c47580670b32317a3a4c11d01a629cc551880f103616e4033811d0c8208c43a481f518860b8c62045b9819603242dc84b718be28fc0374c5f831e31561918280954705fc0898a9f00cd11f60e28149023a034c0138029013a05ec03880050006001c23e8aa306c20da453983070cd6314440782cb058a032440a8817047e310a628c30f055a0b3416882c711ca239c627c23f065615162a28260954711f40e28149023a034c0158027012e001400380251546310c62082e300ce01c45538640954711f40a480d30056009c0148097004a019c08e807115462a9e1af836303f12a8e5398a9f101e08c40df4a9f82fe39042ae84bb097e033c4758a91864608c41bc464194e61a3418f864088fb025c23e806694ef051434d869f0cae196c396877d089e184c252882b0b7a20a253ac56f07c921ce0bf811290ab0d94038816b0692153429785391c82215403b887294e705f40b44a41896e28fe20d83af870e0eba51cc36500e205ac1a083490a9a14e4720884f90ca01dc427468d860e1a340b486419032392c48a447d838a052408e80d30056009c0148071000a00940fa847d0c820d841b9830702d219ac47181b3101e23ac25f81148cd723a416888188c8311f40f981f5029204740698027005201c40128a39031e19043358113101e05ac1a0852f1066048c41d4a3988fa07cc0fa81c5029204740698027005201c40028009004a29d40cd86410cd615bc0898c6718ba203c17183411065238e62882e3189d1d2651e82e3147e29041bc46bd8d3e0d7432d86f28d1b05f40bf88188c8b28dc51c837888fb11f41d88149023a034c0158029012e01c4034864506c20dcc13a81690192033c168850d033623ac2b7841b07c919ee288861c8cd719040b48379101e1574720464182fa05fc40744cb8c52162223ec1d5038a052404b8005001211f4265866b00d2238c1ee864118cd19ae62f8c690c830b8c095868d0391132e01280710052009c01580d3023a05240e281f514e607cc32084cb154e29b4548818f068e29da320c09700d200940388029004e00ac069811d029207140fa8a7300120f741ec86410c8a0d841b98275036605a406488eb02220eb2322c02501a629b40ca85688c8334dc1718d2a899700940388029004e00ac069811d029207d4539800918aa132c1b0837304ea29bc0d981690ade2394473823f1b01132e01280710052009c01580d3023a05240fa8a73012e01a4536818f18aa0c3c0a48027013a027c0bd80090c82132c6af464183aa052432081ff034d190601381c70d7a1914335867d01020e6406f44cb83aa00140048003000e344454f80df0cf619043a484ca953f11dc2408e291ad12a4654882e315462a7c1bc4a91951e2a441bc4c559a5a0b8c69c4a7398aa29cc1b0837304ea05a406482d111d131561838e4506c229b40c78a7791d6392c407447d838a025c034847d14ed2a9e13a82c7019129fe19e830694ef130c0fa8149023a) (ReplayFast.packedGroup 6 0x4bc096833d10f222fc1c8856f037d22fe2f08bd490f301a443bc3bd07f9213e4198847867e04b22fec5a5087506e61b181bf01a6025c0dc4545804a034c72084bf097615742ad855502fe044c0b581690056025c0048003000e15140678a9100ce17f41158833025e00240018007108e2ec41c683bd07d1211e00480030362064c1c88bc08bfb05fc0898e410976033c42385fc8a8b390425f84bb0aba05fc08980970a891dae06980970ed60d8c1a1812d037e390425f84bb02fe044c0dcca6d03ee06e23b5c76b025e18140964847863a04b2419c83300ee01d44814833924e01cc4cb476b9c8212fc25d855d02fe044c2a2c0cf1522019c0dccb9f174a064c1c8416b82d2009c014809d013e00140048003000e06e42a2816a8dcf238c1ae454581a601c40be836102e214ec29a852f0a2605ec42380d300e205f41b081710a7614e42978a73055a025c16582c505a621e42a282cb06e20d8409989f90d8d15160bd882b102220744108315066e1af42a246c98bc217742d0848e82d71b241a6834706820ca40dc8169004e00a404e817b000a000c0b587fb107a20cc373883082d71b241a6834706820ca40dc817d02d2034c0158027013a05ec0388005000600943b58863109e14e443b816a909f0d341a4834706820d9c1b18329109d218e402886f10c6217c373c62f061e04f434b86990cbe195437386ed06ba0a34173487791a612dc04b80050012000c0038025019604cc20a83fd129a0ef45cb88bf171d213e0bd8097104221dc415884f102218bc187813d0d7a1a6432a86ed06ba0ad443a81bf031e019c25e85f504fa09c45ca487590ea01dc42b476b8d920d341a48347068206e40158027013a05ec03880050006001c468876b0a72251a3b5c76b10dd251e069817d02d6251c469494d93e601a24a3c4b701a2105404b80050012000c00381330d8e0ff40c8c3bd00d22e3c5cb81910725234e01288fa91a305ec410884f1022207442ac2af10a9229e15282ab10b3168c12746df8dbe093c2d181a305551b26069807102fa05c429d85350a5e144c0dc8169004e00a404f817b000a000c36488478ff620f441d88390c5e13ec42c813e8d930094013802b01a606e4364884700e229cc0be88a702e122fe0c9839290e312041f888708d7b05ec4158811104204f419b828d0d79211e038817d02e214e42a8854f0a9a0c741bc822b075a21da41fc83f00ee211a364c1b902d2009c014809f000a002400180070d9121e6317863310f122ee24f8354916319743a348a78a5e04ca364c0d300e205f40b8853b0a6a14bc289817b0d9220bc3fd883d107620e418a813d0c5e13ec42cc6970d32197c32a87330e7a38c426746c980e205f40b8852f0aa229cc04b86c902651dae317868e8dbf067c152468f90be216c34788628d9305f43638231063e0de2363c067154506e60be814702d2034c0158029013a027c0bd8071000a00240018007004a06e41568361059a0b4416382d514e605c42a6854f0a5e14ec01486c902d200ac013809d02f60014001813305ae21644a4889d062a1b1c09e46c98c5e18cc4ae46c7800a001c34c869b0caa195c37686e106ba1b1c130828f1c751b1e4a68337128d1a3632b876a8b5b04fc1aac5490d321dec39e41b982fa034c0898e41093215342aa855d097612fc26084b502e20d041a38349069a0ca40dc895112b2253c44e830f0c660ad40f1c6bd027906e60678363065206e445888bb11a6234445f862f056a06fc0c788a7061a070c1ae81e30dda07163bd86c683730d8c1af81b9027a1a6434d869d0caa195c32c873d0e5a1b240df818f04fa0714280844b089e1a341aa81e3038618744cd85ad13390d564c2835513151a364d389a906ab18cc71841c5930626944cc81c303c506e61b1835f06aa0c3c18c89a5135225ec280868d031e16ac0dc8641050105a60148027029207140b4807101a604741b08a730dbe1fe2347c32b0d1d27e60e681a1042d1b7e168887a82d307140a4811d0056009c01286df02d21fe24f9c41b07fa0f741d4492f834206f23a1c73d0e571dec395465b8cb61d0c2a448fb882a0eb2479c54d07f923a61ae8e1b11c71bac443c7830f0119f63bb867c82d30094013802b023a05240e286df01a601c40be816902d60d242a6854f0a72216443bc85100ee21a242cc02507591a3e18582af047e0d7434782609057216403b88769043213403b8860903b212c03b885c90231ffc03b88088dbf034c038817f1c82153425f816b110d1a3e36f877b0dd91a36319844f0e5619543b485e68aef10bc09587230aeb1d94347434f870e01a20fbc18f00cd07160a4811d01a600ac0138029013a05ec03880050012000c0038025038a0d3c1b08a7303ee203c16580c9171e06cc5c841f786ea0dcc1b8836901a60b3416882c705aa314447488eb11e2239425f8115019e07dc0cb8bb108d611b45dc85af0c3a23ca0fbc57703ee15d45d54577833615bc0fd8bc10aeb07340d3447d884216521a7c025000e000c004800502f6027c04e8029004e00ac0e280d3069e11f41b3835f029215d440d868d10222a8c18c88e311f6279414185ab0aee20842808a768aef204452085c7103a20ac2bb8b9a91f72a8c06588fb176224a6236828091f712dc408827d0756079e18c846b070e207428181450d3a))) (q (ReplayFast.packedGroup 6 0x206c40281b910d9044e04f82ad02d605a40698027005202740bd80050006001c0128113027e203c3fd807302aa01d4416883704c2078c18a882f05860b3c41880db0b0a20e425885310d921252130c62f0b0a20f209fc2ad02f612fc16682c705aa04fc0aa807511f60982131c56f033509864a5895b0326227a09fc87b11ca23c447383150c6604f434c869b0caa195c37686e106ba0a3c1304113813e0dd41b9837106c20ab40b58169004e02740bd8071000a0024001800705960b1416882d3022604fc13182af172e2e3c2b781b3033a085c0e6813106661652157c2d1058a0b2c1ba837302f6025c038806700d20abc70a81cd188a04c42ca8389066701d42a286c6855f0dc41b48361042e06cc0fc426382f62134131807306661fe440a81931051098e40987ff1096215c0dcc15503270c5431981e2832301dc03a8812827f30c40d98c328227027c16882cb0191027e0b5816901a600ac0138029013e05ec0028003004a044c09f883511d622747208157093212ec260895712b2140431985ac827f044c0b5816901a6009c014817b012e01c400280090006001c0128e4b101e1fec039815502ae01d44168837032204fc0c989e7172e2e3c4f1856f033606642a28323045204c419f83788327001c0018009000a00940698e4b101e1fec41b813f082a01a40c9836506ce0cfc1a28131106214ac28480db0aca12c441c419380ce08a403482af025904fe5168c31146230d4517856f033606642a28229064604fa0c8c0d31c961fec0c881b9032507de11481fa8373032c25b8415101e034c0978023034a0e9c295883108be036c2478838832727ac4f78b9f174a27b42b7819b0332151413d8229027f20ec1bc84fb069604fc41e86970cbe1e04310419181a6392c1a7411382d605a40158027013a05ec04b8071000a000c00381130372064440d880500e605540ab807510a221a435e819313ce27945c789e303ee08ac437826306f2210c0f6831f042e067c34746bd900a03240c981f704c721bc54f8842832708ac033812d067e27e20c8c1b902d6025c03880050012000c003819110120d941b386bd10222e5c5c7819304c61514097426382d606e4404811301a600ac0138025108e098a408c35f00ce063c13f82f50259202601280270056034c0b581131022098c0c880070d7a000c00280971012019c0d08b9084c7098c194480984622022408c6bd032206e40b5809700e200140048003000e20441188067171e06c45c848119012019c4f38b97171e278c0c98379063a04c42a2c4150a56151445f8565077a12dc1c94809831e0c8c15d46bd822605ac0158027004a202401286bc88fb18f423e480981a6098c194880901950f9e1c3850d07cd202620a88208d8f202442e886510aa21822cac7f9102e206442a881489b718f42ca42af878e07540028009000e0b5c18f82bb1c2a28f471682af06f229241ee8a44855f290c1ee8a4684c701dc03a8a4c8323044c0dc816b02d2009c04e80050012000c003802504c6211c1b383650192025c038812f025a1b1c1a182af082a14ac1fe84db032212dc2b242af855e18bc4154263822606e40b58169004e027400280090006001c01282630d7b08ac49745458a0e14241c942638192025c097812d0d8e0c7c118826313ce278c1bc42bb946a28cc1bc426380e208c404b806904c6106c295887684c705ec408881d062a04f434d86570dc2098c302882b0c5e06f40d186bc84c7098413182bb0b5621d431d84bd0be90ca640f807310a50abe194817b102220741578315027a12f434c88750caa0aec0f3c6ed06b906e6089816b02d200ac013809d02f6001400181b90652079c40d807310a207de1a5833f068a218a0f3c169012e001400180070a8a079c61881f71719079e2a281b906ce0d940898169012e00240018007004a032c25b81e7082a0d3c5cf8ba504fa11ac2fa85650a6e14c441f85e1175120fe5d482a117410d3e20a80cb096e0d3c1d341e78226032c2a281b906c605ac0b48027013a00140048003000e00944388b9f174a063c13e892f06ce0d7c0bd8811107e079c039884e90e3032c04b834f03ee33222a2c025022605a403880050012000c00380c9186230d45c6856f0a8a10544388dfd117e15341d64871882a0094410c4b7075915160128169000a001c08980c91862000c5c68009186a15bc0138545072637f420d8871075915160018005022605a40648097171a00241a78c34855f0d9c1b1832902f6204440e8315027a1a6432a86ed06ba0abc15d882110ea17cc15081bc8373044c0b581690056009c0bd80050012000c00381b910362014039815502ae01d44288869045621e44378843031e29742a2486f863204f434b865f0f02161470d886e90f303245168c31146230d45c6856f06f21dae0fa819c8373044c0b48097000a00240018007004a06e43b58878917f10541fe476b812e032c3b589eb13de2e7c13d837903622e82426c81700e621323b5c8bf0ed6297245fc545148201ba43cca2d14622e34548806690e330dc25885fd10e230e2427c07510a51dae530818f070e01ba2a2c18f14b62a420dcc0c9145a30c45188b8d00ce08c40fa8378822705ac0b480d30056025c03880090006001c012817f022639042a6855b097612fc26084b50ed615141b181b9109e) (q (ReplayFast.packedGroup 6 0x30824acc39f164111f62b7847d047208d40cc427784ee1af24abc4c3085d046620f81188ef71b0c36d877a9297004c224894a92a3077c03048ad915a1c5a4a7c00916492536310838492970f2c1c249499be219224a3c9470012001462249479652004c57c49418c1e181c190861c925f130c21e49278392192c1214925898610f4481c44111e321c41c248eb88b610f2270c4d509c21592473c01118a523962b5838e91c7169421f48e1815a019a402c133025e032c06782f105fa05f440248d390e20e02468c0050c91233e1818132917f0aa40d3484d89922132458c375085922b632981c6914b0b04375489f801a063244ec0070c99226626183ba90f7077442548799bca0eda43bc015000e2cda43ac259048121c637c800090df130c1dc486d83ba063237ac2d70de921a632686db048121963288717076d2176178885c90c709dc0d986bc90c3107c05a485d85fa0de242dc2d70391215e1f1839290ab0d1c0b8465f8796197a429c09900c1213e5858009192521361dd8e3d0e95212e32380010d7e1abc3a2c1c9031a0b5c3a2481784ae004440b48318132000c323866700c1205e1208df70319201616683788fc7001c0c647838b321f8a3bdc2e30ef3090c0e4825303aa06723bbc65b0f111b3e10186cf0c7d1dd60ef83cf0af91db62d38303049d1d962648e3f0e951d7e2cc8e128ebb0f3c1db4757828e04d23a8c58f09860fb41dd474b899210c23a2c253049d078e0bb81e2855b05dc156467382f219ca1aac4fb06a9027e162809e8e7305dc70c4737894e2012194c5010ef106460c883288b6b129c2da404385a2010a37bc179102d185631886148bd318cc2f4414382ee050a0a0c177028104f60bb813c828b05dc0a2461f8c5e187a052c17b0149179e31985e6815705ec055410782f2041a080c1790201040e0bc8102820b05e408246138c62184a350c6f70d411c2e3a287368dd31d1438546ab8e8a1aaa328c6e90ca11b7637486dc8d2b1ba434a46938e721a4a367c7570d9d1cc63b687308e5b1db439647358ef61cd238cc77b0e311cce3c187328e8f1d443af46918ea21a4233cc7510cf11d063b2874a8ccf1d9433346638eee198a39fc7750eb915263a385488e7b1d042a4473b8e7e1522379c73d0a911bc639d854886bb1bcc1ae463f8de20d72000c63f0001194632880008c87190c000415982ea05620adc17502b502a60bd80a8905714d441548298a5620c208cc181023120760c08828902305fc40840a782f6029a33dc4fb10390f9e20d83e68c7318e433d483b8596317a05bc181016d02d60c080b481670604059417182fa05c20b6c17d02d918ee31a8dd8823705fc08d411582fe045208bc17f022d187631c861c8beb18ec2fa45f38c7617ca2f8c63b0be105be0be816e8ddf06b41ae86ef0d6b1db435a46f58c221832375c35d0a9222c437a42e786ba0b9c71386ea8db31bac1ae46cb86ba1bdc37a464b8c961b6231bc7830d95157631d86370aba154441d46498c920002407c6390c6e203a03fc09900fd211e26183c2908718e431b84ef0b3e181a41fc259030d20f66ed8a889077168c6ee85dc907318e431b84e90c0d20d645280590fa51f9e3f387f100f21efa336c07500ee241a2e1c149010200046f6866c8b6b05dc05e82bd020d0eae2da85c30ad1046611980b28087010c08c43a98752156c1d54831882621da417c41b0a1215922c8c6350b2120ae0bf80e902e120a621180b28c2b0c6c30a48218a96153c1f446e1896214c420a856482bb1524370815c903b05dc187812302811b7e2ac854b06821b7a40bc4a101ae040a40ac17b00b2140c0a248138b36118421e4673858212b42a486730205204625a8116901f167c30441af857e06ba404c3dd00d1201605e85010d8d19d63a28674814f089c20880a687a713dc1e947ff88da0e423fdc56d1c111a7e3a2869e8b2f165c2b447e38ad615a23dac7b511c2233c09288988f6b1ed4492812113691ab61c383ea8cbb197435647b58246047c4a0463d8c7a18dc2c347818f021ed402f87e28f03016402d88ac8d1f05dc3474779894a05dc16080bd0d1f041c34781408eab15bc1c947438ade0e4235bc7570d6d1b1e0bc86c68e4b0d7408286ef0d0b1db434247098dde0d7237fc179020e02ac376c6850eda19c2372c7730522197437246e38f061b8a1aac1770242146c1aa81428dcf01441f546898e8a1a22370c6a30e7519ce342876d0e7d196632c86728dbf005c0b846a38f061a8a048c0910b111b2602280e51c811b1e083868f02891af62b6819a8d7309f42b680c90086066a33bc65d0ced1a660df801b03751a3e34c877b0d051a2e32c87548b9f1d5c38445c98b9e159c2e446618cba1ae232fc0090701195e3bd87788cab00541c287010d660632310c7390dfd17f62cd85688b5b197434545958b5209421d3c5a7060609421c4c43106eb000439287510c910d3e181812c86671dd433042af8c6e14dc2b242ad89f614540f1426186ba17a434686ee83c70d540a241b98a921d0c22741938a92386c443873a82d7197c3c08e1a82d308ac0cf81bc827f1b9c311411388da033204fc3450dbd02762fe84f0805305ac0b4802b004e00a404e817b000a000c04f82ad022604fc41a88eb113a0b3416a81551292064c4ac413f855a0b2c16882d310b6) (ReplayFast.packedGroup 6 0xebc49b44ff8ac61564280814500a20fac1bd844b04cb120421840bf901a0dcc0c0817d02e60db42ac837702fe22443d8832f09fe237c30e85ab0c3e16f42dd88b701a2236418582b9017e129c4dd877311423a7c46d82270e121a142dc810704ca00940c181be8ee700bc1118e5d020d187e2ac836d09fe237c30e859902fa2244197880d0ac60ddc46e84db11b6187c18588b70e6317142b4461f83021ec411384ad058218cc2d581730d961dcc2f341bb8ebe06ea27fc17d11220cbc406831109fe237416081810f6205cc2b1837709b6236c11384111ad913fe188863102fa224419781810f6220342af837302e6158c1bb87310f6a136c2fa88db0b56089c30f87850f16195c3658613057213fc45b85c111b11cc6308855f06e618942f885990c19120e39d8731090524860c0817d0f76089c48f48cb82fa248409088ca903305f452b480382fa05fc401812110313a8e05381370205209608f8505127d20360be817f104a047c4064a3d8c660b042568a3d0bd13a8626d89ae9d3f158c1bb84da8c7f02a432c863e94af295c4914e9d853a168c12685a3053a18942ee8d65059e12cc2b485bf0be93a6e3128d109d3308a40fe42eb85d6093a74bc1db03113a56294848e9d270b3406384bb02353a4624e851d0a913a3e16785c10be93a3611980b688d312ec237446388c611a41bc4e8b8426074a744c3c308260f12743c82b096a03a41b081169d0b14241f440c58c9219e46f880c50246090a686c0091a191b5e36b8723048610bc741c2531d0311040674e0b8a121d0c20d8e0a9cff095c73ec18d18a3090c0ea82d703a12e5619e819d18a21af2471c4130b4a29742d288e3172a10f273dc445085d39e610989e69cef158c2ac83e51cc939d6182812c9ce705fc42080bd114539c616b82429cdf083c2c54e6d86da0ddc0fc8e669cd706040be821307f6025234cc699009d39a616b812c9ccf06040334e65830201a2731c5a10ad139860a081590d461a5a72fc37306da0ddc1b28999088a27fa34cc37306ee1a6272ec6850e11396e293833b02b5396618d86129caf16741264e55865a0d72729c44104a6034271bc4191c6d1e6e3e180d50f3539461f888648ddb089c2088590892f0b0425681050dda02a2249c4970a9a124a0b4c2c502d1393e29d81709c9b07cc0fa82869bf710b46fd83829c930fec1e04e47890210b2722c4410195390e0f781d09c7b06cc16681969c7707440e981ed03d2082c14348ad83de22b22c1c4170b06073c0f484da94c315b42cb48ad839e074453088ac9c6f08b404580b29c6b07bc1f54e3186960d0c0e94e29897a12e43a14e1f868a0cf40e94e1d8c16183c2cc861c9c0b15bc7024dff9bfe0f0270cc5871c27163c11784da9c1714a41bc84b1095e1d0a6ffc56f0eaa0f0c1c784b70a56141c20a83788acb14a42b24de9879a0e02456c1ef115a37a46ff819c93db27b43094e0583a2073c0cc819d1bee0c747024dff863a37fa704c3050265381619f8dff84560a1a6fbc19d059606626f6c1b7033537a60f788ad059606726eec4af09291a5634a87169bb70e7c6c24dd98a1a0de269cc27b019134b60cc8323033534462ee85e3096617d2686c39f0701340616981be99f314ac298843e99eb13a44714cc983a60c7c0e74c93840a08d40e74c69841e073a2b2c4b10ac9317e10789e698b70bbc0e84c51858a30e2627c1d31872073a622c53502e1310e1078c4317420d040108170988714e429d858e987308c418f8286986f11241c14c3582fa0bfc0964c3382fe38ba5dbc44507092ebe0bf80ca975316a421d4ba1841e074a5cac4af171b14c41bc4b258c4a176a585c5a7049d2b0e1e583b695470b242fa4a9f896617ca548c48b0b4210ea544c2d30be929de11d80b694e7130408b4a65898217d22dbc5b70ad1298e27483c294c3073c19f81d094bb1424286843c933701b40348233016921762aa845b105f033c06582cd1c810d9e1b3899a900b0d9c40244e186ce1382370c36710b915961b3882e8aa30d9c370454586ce15121bcc3670ac90a1e1b38378850b0a1c1b4828486cf0d9c2a84a5b90e20e0a52cc3c7108d295e09088cc93571c9c3b049338b5210fa441c1df038d202e44780d51015200644180d71001235e46b8933023e26aa4bec4ed025d22a64be88a9023e23f247cc87d1202048c47c455d80ea01cc2ae4a4d860a0742524c1430edf029c32c869c8c7b0b0425685e90b221a2c3b745618b52093a2a8c551003e2a222a8c5610aa20ff431e49b39366047c46f4a45899210ba51fc015070128f6346873a946b110c1c14a319bd20ee2516c253019d281e3578dfe93fb0f741e049f983f2019a456c1ef0331210e0ac865d0a9120f600a8384907338141db480f8006193a2aec8ad076d0dbe43c838086cf20f41b7836710722b0c2ae880f10860c1a41cc5a5107127ce0a4808093df06a46f549ed8cae1bca4f3c30503a51e1e345878693cb05ec39e873b0cb21a140548357020d26d62d284ed087926a652c8a5706f124be1e583850772110449749a78c9e0722031c13700c6199c32349a584de093a4cec4ed11c504a632486910251266e191822906f126665038a0506f1132e5328a6306f111f610a84ca847315bc23e8239071e265e20e84da9307110c62d495d879e0f2c5e0495b87e2)))) (q (q (ReplayFast.packedGroup 6 0xf120a5c4ad114904ee06a8e60814f029c0be813114cd04e6018897a824b07540e8412182fa0db42b1855906ee0fa40fd88fc817f0b042568260814f048409c80a7017e04940c0817d02461e7474f8893082218d40b9836d0ab2052c37687590cb613e427a8897027622320a5c17d02fe1fe425084ad111e088c44a4139814e02fc091812502fa0db42ac813906220c2c44b88810c3a17142db4139817e029c092812302fa14643da85171116161443f832d02fe1fe428a888f0446225416081810f3a3a7c4498411044e05cc6b640bf830205f42b18377017e1eec0a68e9f014e200c09c88cb095a05cc0be80bf110a13ec0a5814f0f6a14640a8414f8ac60ddc26d817d017e052c05388030272232c256888509f605cc0a781518cb61d6448f89210b21053e053817d017e145448d86250abe154c1b68559091a1694306813b087904e60a5817d017e029c0a781510272145428c891b04461ed20a5c17d017e158c1bb8635029505460be80bf110a029c401855f06e6129c25084ab1232246c48a82230f6a3a7c49081510be617d474785d70b7624244878819062e02ec15c83370e7105460be81810f7622142b1855900a201643568916829f05f40c087bb0ac60ddc0a6c411029504e6053817d017e221427d81730ac60ddc32d86f30a921df470b872b0cee16b409c814b89b6247a09cc0a702fa02fc44284fb03021eec401855f06e6089c09c85ab0be904e60be81810f7622141b685591cb2248c30e85bb0b7a246448482b9062a1ec417240bf817e04861b685591c3902fe05381210ac60ddc05f84db119102fe05f80a70abe0dcc09c814b119618942f9414b830204843d488af00e6104411386350a36200c0b984ad0296196c3688202827302fc053818102421ea420886350a36200c0b98585118201d40a5813911960a9c11188b9118a0354250815c827312b409c414b86da156427c84f5119a230c09dc3ab0c3904e60c087a90822089c31a81730cb61d642c840bf8302029c09087a9100605f41a9833b029e052c19c83350f6a22bc45c8581054e23244658411092e00bc0dd889a814f02fc2b183771d4205fc05f8867031e26c425682c1035e231c0c087ed02fa24740b9836d0ab2089c2088151136618742cc8139014e0c54398899e827305fc43381810fda05f448e814f02960ce419a8497132a2684012802f02d2254a053c14d0822089c375835d027204ec33a8689014e0524081414d844e05320a8c227095a0b0418d8289029b054c0a8814d06ba19d43448ea285130c6c2828411044e12b416086eb0a92053c0a58677014e04dc339418f835e02fc0bf886703021fb40be891d0abe0c3c0c782bd05660ae44a989a1133e3a7c15389af0f6a10442938a8902fe219c463817d123a05cc2d585c10b7a26b44d98501094e27b20d7c0bf0ac60ddc31a8ea0831f02fc1a8830f031e05fc43388c703021fb40be891d0abe0dcc0b9835d03ce1a2432b828912a600bc2da89ad035e17d2144c0bf06a20c3c0c781810fda3a7c1448411135d0d460be891d06760cd43da82a713410c3e05f88c702fa24741b68559062a0c6c4cf85af13650a260bf8867118e05f448e855f02e60d740f386890cae2a240d789ad0a02129c05e86eb029a040a0d7c5ab0b7626cc2828612831f06043f682271d3e26ba05fc18102fa05cc40680bf023e0c3c3e2818f0a7e151c25384a1095a24dc49c893d035e088c3da828906a20ebc36543518abe05f415e82b911de24342e08a8885131e2c70d42238abe0dcc2e985f2835f05f4195833112260a9c3da418f82fa02fc08f81810f8a0c3c406837302e60db40c788ef005e088c15e83510f6a150449d8635082215cc1958913054e24f42bf86ff015602e405d8671121a1a3435a85e7035e16ac0c182888aff0af4111802f02fa0db41bb805100ae04dc47c810703fa1a1c0c186b7035d15ce15e8223005e0d743b986750c3d15060c0817d0f8a05cc2bf8581126a025448384070cda0cb44dc863e86a3203415e818102fa047c3e28223005e0c3c0b9862f06621dcc365835d026e1e2c33a80ab0a82386a0c7c17d017e047c0c087c5101a05cc1b685590b72063c1a882b305820ae4489893d121a3a7c49d8411054e1ed42b985d71272147c70d87890cb620942d7c5bd0c3915ce2af83730be513fe34586ec854f157c1b985d50be5063e05f811f02fa063c196832b0662241c48987b50377067c0dd862506e60d9415385a70c1906ee0cf837306da15641bb81bb0c39063e05f811f030205f43e2818f075f089c27f418f817e047c2dc817d061e157c0b986cb0efe0ebc486818f127a2a242d585bd104a184c49f418f817e047c0be83af121a20340c087c502e616e418787090d0a0d7433a87b11d3e24ec34f86d91c4e1b2c397877f06da15640c7861d0b56171c49b850105c90ebe0b980bf023e16e418787090d0a203405d83af020d0b9605e8107102a113c01388d2831f02fc187811f02fa0db41bb8825127e185430985af0ae616ac48688f91076063c11e81f903820b923d8c031081e041c30fc137015516e60be863509ff3a7c49d43af82fa02fc08f856306ee0ebc31a84db12750ebe05f817d023e20340c087c5004e19443948031125a009405d830f0abe05cc2b186cb0e120d7439786850d3e040c40a88d709fe) (q (ReplayFast.packedGroup 6 0x15de2178481003615dc3818b448aef15dc22285408aef10bc00f801b090215dc218839f11b22434581457789021c0c577442f885e12042bb8d3105c62484009800918b22ce400b8bff029218fc49d86b91aa518fe39087290cfa1b7472e82428aef2a142178921001e004c0048bc318b22ce44568e431ada005c16b8d5317fe110c0a485770c7e3552490c42f1242110c3af8d52885f10bc171848119f600542a08389088a130c62c8b8d029a2ffa217ccfb1a6210bc62c890d07f62ffa486c01512422434628437f82920dfa34ac00900262ddc5b38b03136235b45bc437f85c6132434a837f0aed3a462c785838b061622103c207050d39ce18f83069927083c73986250b12105c64984da921b190c33e844102922e34129823f12193a3e630864f190139fe602864f184910be336842e921b24340664b8d8c9237c433f844102922e32462c3f1118931463268c509cfb0b5c5d04e738c4a0d4272ec0df01ee094c064412585ae04946f045c584a61712359c4430d652e3652c8b8d048539662218920907b07fc0e946b3802a096435987290e0220f2727c2531bc110be00987290e0210ba2c3c3c50c02161a6fdc0151bf538fe25785de9c4f066c0ce81b31c9938766a883d11785384e0078650923f247c4784de7846e02d26e8ce7312dd04ae0a4812a98a3378436d8c50885f111421746b38d661b7473e4d9d82923674324464f8c9e2a2252cc14914b219226cec67f01c535b60f787fa9273003c49c47798d861b6c3bc4d658a220faa65ec8ad03de399a641c2d704893196141819698b7153c1f24c3f83ba071a34ac3b90d2a04aa5cac4ef07852e36129842901a203dc06f417b8a0605ea592c3270c112966348812a868b0d1410b442f885e0e1241ec83d085f29642174a8983ba236a53bc1e1106129ce2648de694cb004c22488f093630f2c4d84a5787e21b123a5c74b07320eea522cdaf0ad6374251ec54d02e127b6240874a8c97077417188db0c9637d24ddc3f10b8526e664a856d197926ce68f856d1ba11136396844c9363132471f89af888629124d6c6250c1126960ef81c8934337242b68d1891df0044477499f801a076c6f049959b5215ac6e6497b83c237824abcdc90ad6369a4a9c3db128124fe10c86ee927b097c6ce4657888a195a49dc4431c8d24e61e888f08c7315b42b384ef149a0c141e181ed0c7124de1e888d2926b11142218c82925b08d426d49239a3e15bc6d7492191e2194448fc3c70e52255c1e1491d97f6246e2b78c148eb734142b78d628cc3111c72341ad8c7606b4330875a9233096412b8c648c2b111430a49179c0601f248ac2e310491fb612d87ec92070f1c4814913837a065a487c015002630fa486c0f701b9242627783c48bd7159c2f585da8cdb0044359866c87f70fec7458213078a18142c748ef84be3782436c01104ae21b2471c0111cfd237e0db8275032d23761f6839a91b70b8c0e442b381be038c159810691b30e7c59748d784b6030a062c0c50e5210ba466c005073e30da465c4810b9519ce1cf84430ce60e0a464c30103a1231e26486c4918b120442646398c721832461c00700222bfa460c6251c26388245cc4db0b1522de25784709163152c2aa848e915f11bc5d748a58aae14344cd486180ce218403648a1864607e244dc2cf0be9225e0ee8de0912b0b3425a8e4091270f2c4694891864615cc1b58323016a019a446c4af08e92216161831d0501220614e81a690ff08240d34867841e069a429c281059a032a341c5670d0520ee1a28366904b2524121481985c6269a406c4810e070e7c218c431078e234a218c3c30782130c1f684310e060e6a401c55b0fff0f944cd47f983aa37822b9c06d083e019a1ecc3d90ae51fb617182428f770f147448b8c8f6b152c2a684748f63155c2ad84748c0f189430347a98e020e0a3bfc2c7022d1cc621d8731087d1df61a481708ee705fc0644739845a02d2398c50708e91cbe12281a90e570a2c0d34725890a0de238cc06d046601a237fc20f19911b461fe852b0a6224ca35bc009073e234a35ac1d518d11a0e31285dc8ceb159c2ef85dd096a14cc24746738dfa37e4723467189020e22336c6dd1cfd195e32886148c7f130c2a3c6250a8d187e14e824c8c2b004c309c7290e0210b41cb83828c1712ec06445d58a0e14341e145cb8ca21ca43a545c789920eea2e2c0f7019917061f983d9078116f618085608b7313a453188e3078916de35786d31be9079617f824e838b07140f245b585c625246fa45af85160eba2a3c5670a8e0f0a2bfc1f118b515ce1ef83788a8f0f7c4a04541890222c2293c1eb040e073a1bac4c3031f0dd4217417b82f6063a0a5c179029506be0bc81ae817f05e405f450582f228f224bc4031d2112362b68b94889f18cc339440b801a3a5a1e9c00310a50b4e20083d285130b4c1444223895a088a1eac56b0ffd0ebe2cf8d6486a7167c5924351841e163a1a6c5a91349010e0bf8042867712e47474337869a393a19ac2d514c90c6e2128a76862f0b5453943158ade0e3a188c20f18110c3e2d1829f04990b962ce85ca854f12a42f442298452085a144c4b90be9098610e859084470b042f441bb820e113c3958682835f12b41608724831f102c02c86f30e320f520a9c3311c350546312860e829f1614305414d87f6) (ReplayFast.packedGroup 6 0x30cc53848d583be2aaa3f8c1810fe2263402b88d4950305fc3fe8059108927d61f681ff1c0d27c64f18c3313e104a60a48128937b26f400d89f480ff01fc3234a15841e285252ac9d31477006c53e49fb801e00340058a710ff6290a4f7c06913fd27a60ed81c692c3258473249a982fe39124d1c17d09de04ba4b0c0f31ccd25160be812c91db13ac488437586ea04ba459c7a306e60db41bb836513511d262af85590e911ef63d18a5f143e296452a402d830205f40bf87bd005a1e3a416c30509de029a3f9c01f1509198e2d388ec8073198c01c47e79426004450747c7928a1f1c018882c8f5f1ebc3ed805f0fe5181e0c0817d0c0e1f9c494896100ae22ca494c07300ee24c23b9c7731252032a4a4c3bd1ccd24ae1de806e922305f409748af82fe117c065486b9bea001c4a447cd8712193426186db1906029a3d1c021150915762af8559115d04862ac856307d20ef40c083cf076e1c5c3d181df0fae157409047a39476002c3284607830205f4303886b0f46017c3dc80790f991e8e0c0817d0f4601e43ce486b82fa016c03a805910f9181e3ec80590c0d1f660c087d900be1eb21decac10cd6159c1de485f82fa05fc488885f1036036c43549119256268c06b89109257036406a892a91a7120455f40f993ae03e452348b987660e2244cc7151131198e3318642916b0f1c5184645806a00cc3c9460782fa22d4039888a8bf705f44be43bd9d9e0db41bb856903f615bc73b41bf82fa39d2079c1bf03aa0f1c079839d802a06040bf88d300020e7435789ef009d03ce1bd85630ab203cc71a8a6b003606fe2fd81bf077a03cc1e386b71392083c2b18377117117ee1bd85f38ac615641f241bf81e6029c0e6837b0ac6156471a80a706e6158c1bb836509b606fc54280210b12069c2fd8301055210d62cf860685cb27dc4fd89e913d60b8c52c40f381e60db41bb81fa8493006c76840f3878e3b3c12480f305ca3b5c1bd837306da0ddc1b28587086a2edc0098644886b292c0098a8085cb0dec21a85871d9615641bd84350abe11c42d3801906e60db42ac836505ca187430382ab1c56065412642e58abe0dcc2b682e50b2e17ca21ac0a70abe05f41b6855906ca25f41838c331a8e1d7c23a40f39d9e09241bd8e77078e157c0be836d0ab20d9476a84351dae0f1405385a512fa0c1c6a3893308ea15b4138824d0cd603cc75f4ed786f613a473b4435878e3b3c1248ed502fe30cc3b980cb1d96065421a85689dab0dec2c38ed515032a045dbc6510e022edc768c37306da0ddc1b286448b0f157c2ac817f0ee6032c13e846e8493007c767801b078e3b4476c8ed706f639dc1bb856309b615a40d0819b049220a42c34249814e09247654ed7832a1dcc76b4ed19d9e006c76881950ee60f1c76b8ed9873e277276bc8d31dab002400989be9da3158c1bb84db1da13b4e3f280790f793b462c585890ad220a430180a69d9f0db41bb81f89d9b130c16b80a69d9705f41b68365014e04bc1834ec9821a119c065446b88ca11ac1bc46e58dca17a2763c11101993b160d982670336159c12642e584e215b41724ec39d6a045a760c2631872067275fc9331a8e12bc29884949d7b187426a850f1a8d3aee24a87309d73068c0cb4eb78be62a7c25c843a8753006c1d44eb5896a12ec21d421189760842759c5a30bba260c44dc4b31135187e2d1861e9d6308dc05b4eaf895e143c1bc48e98a4618bc11388e891cb11c447284729d5b0ecc27b86f30e6a13423c3c5910f0e386a116c22d0b193a8600b8ea09d5715bc0cc4ea9803205c2750c4251d41390e0da81989193091c099445988b23a3a41dc2c3119220ec7124d4f852a09a4126459d8b3a093a108c0c7022d081e108820684170bcc10581d2911b22346a3c5a9087935062ea8e4298af099c14a8ea29307168c14e85e2889311246a08d47088e314a224c4491306315a224c449088a353a753c12d068e0942752c1ed03a13a8e2d4824c9d4308ec059420583d208140e74e9f8b3a09c4126848d049d3a5e2cd843b0ad63762747c59b087939fe0348419010a266a061c0f9000a030a72ec35315460eba721c4af0f75382e28384af0a520de26eccdd9072137ee1e683b89bb30e4c2b2843c9adb110c6fd4b8d87220e3c2578dd893db0f741c7407f9c6601fa490c443123d243613e86bc91b3023c09a48ad8ada35e2391ce0b0ea91c862d0861e8c17182c067469589860e2231fc2cd050115de261813481c303842e28240886313bc099437f886218fc0048577085e006c00f8b67168a0dfc57744318c7e15dc218842f0012003c00d869515b118fe2bb842f119618fc00f8c1c8c7f232c218842f0902052432185410cfa1104222844301be31dc6df80f704fa03322bbc42f1a9627b4391871114e63542218c4310e4210c421784811196344c00f8c1d1b3a15042228c77171a0b8c11f8c511ad510c62178d4b19f60054465442f885e006c46c842f0862007c00480130aee12045778b03168a0524171863f127622b246cc42f0862007c0048013001e15dc240801b15b22bbc5818e43029235b416b8b790c7e24ea218c42f003615dc24085410862110c1cf88ad96f229845bd4577885e1c84217857705c6007c2a08445038222b45c68e8f189122b673f8bfa8aef10bc2bb8721802a0024381c01b165d))) (q (q (ReplayFast.packedGroup 6 0x22f402987ea805b22cc0c0817d02fe036c40580530f3500ae7118028804f048402a80270056002c4de402b804e00ac4ee8029005a22bc527402d91661e8c2af8553091e03cc02e87a30aa6157c247801b11660dcc1b28c33054a0e5c42f402b8052278c4578128804f05f40bf802d004e00ac40d412986ca0dcc1b68377133222cc3d1855f0aa6123c240812880ab048411e8055141a0b6e71c802880ab00a42af8563001601541c383ad00360b6c4578a3685b722cc5d7805d8902292a02ac18102fa01743ce8055111101760c0817d00ba014c3df423d941203cc00580290f46157c2a98563091e0eb44578248825306040be817f0f86208c01389bc824329e40068a0881e706040be87c300a6223a06ec18102fe1a62014c121005203cc73385590ac60fac0904029824217cc06e8029030210bc06e83b513fd00a606e80290986029c1b68365047a27fc4c68128847b0374736823d153630cc16d423d8052130c053836d06ca08f4094c9a3060d037609085f301ba0fb401484c3078903762ac856302420fac0948aa50052130c0be86470d7e11ec06e812f14bd11ee73380290986029c16b81d5039239ac54640dd8c8619f432386bf1c66000435780290986029c16b88b30302287c2e1814903fe01f473381d503922a3470a8a71031229540d488b3005e29f439580dc825304841e38864805304a4554812108f6287c0148a5f11da17ca014c11d024217cc0388129155228ec4e984e9005111ee00f8a7c825304a42ac85630dce04821bac1db106104a609489fe8053287c05382d7116606040be8a5f0f7a052401487c4825304a40c08375085f3854538800714a90dd62138e6d0b0e0b6e521800514a904a633888b28243060409089ef0252211c09082db15360dd41dac00314a90dd609083b5143e04a45ca8a5f11661ef41718a8d07820fb41ba42db82420ed450f8129172a297c16d81d5131a049c3de813705ae290c6198b0b1c9e29c21dace4902510b6e0908129172a297c45982db0292392450f439d80ae05ec02c82e580be1e42094c12102521fcc50f417b830205fc02b87fd00b61e32094c12102f6297c09488b302920b6c1de8301014e22cc090817b14be052416d83bd03aa04a42a9855909e216f41298e6513fe263400081270d5e04dc5218c33031a29c216dc121030201bc2ba89fe82f704a40be834e825304a41de81bf024204a41de87f3143e22cc2a9818102fa158c52f814902f61efc16d80a7039a24141fe892885b7048452f88b30fe6287c0c0814902fa05ec3df8e6513fe222402986510e2e2a9426183f1076905ee0908aa51cca27fc1e78aaa824f22cc3248691024d04a60908e6513fe2a6c0c0817d06da0d942ba8129151a05ec16d8a5f060e0b8c41a88a885b704845528e6513fe05ec2ba8129151a2a6c45982db155e27ec55583cf00ae035406b87cd0bf62aa216dc1211536157c2ac817f0b560b6c0648a4308ea096c6e842db8b560dcc1b682530506157427680a705ae249a0bdc1210aea04a446a8a8c8253048445987f3149a287c0a48a5e8243048400780091cca26f2090c8b306da0ddc094805102f60b6c090814903f615d2090c12114c604845ca88b306ca0db41b9837709960f0c261848106ca0db41b983770712132a16dc12114c60b6c7248a2285b722cc24081210d2a0f0a0bdc121172a22cc1e183c10fe6130c27483ed02f6288c508842f14362854712417b91660dcc1b6837706ca0dd433884ca825304845ca88b312c227ac09483c307821fcc26183ed06ea2782094cbb7172a1e8c1b9836d06ee0d9432887290786130c274812905ca266473d89f0825327ac4fb88b30c8619f470180010d5e05244db83b10f460dcc1b6837706ca130c274839d05ca04a452c89990b4e0b5c16d8b0b04a2094c1458897031637846ce80dd057a070c23d847f0e6e01ec0bd88f0873b27ac4fb88b30c8619f470180010d5e05243d184c305ca29642d382d716160944129828b0316378406e81c3005e01ea1baca590b860b5c41e4121873a048456081bf0f2e04841b9818102fa0db41bb8365077a01bc4f185fb1332397c1ba4797824206fc1de892b030201bc1b9817d06da0ddc1b2897d025a157416b87fb1472282c0ee89a6824304843cb89a8824304843cbc3cd1ced04863f981208aeb39143dc405782fe015c4034121873a15d43cb83bd0c8e1afc000866502422a3c55981df038e254403987b882430ef4328871702422a641db83b907da130c30380a703fe0b5c0e5412180a20fc40904797873a06fc533457582fa284473a8a210aea285a02bc18102fe211402b87968aeb194438b83b90986289c05381df05ae269a1cecc830c8e15d43f98e3514260f341ce8a33141e29943af8a2894670f344598e130e021c5c0be8149111204dc5288a73149616944974a139166291c5108137024f05240938ecd02510e760008665073a284c5078a211bbe289a1cec8b302fa05247228889106204dc4df839d146539de1e88ab2935326a44784e45830205f4722888900ae1efa722c18102fa017c02d879c9c6b2ebc6418441127223c41e68ab2990725845044bb79c922782495c181125627da560c96113d523f6261867090fb06040be865103961c5c0ff83bb07da02523dcc18102fa23f443e80590f712636005800d1486) (ReplayFast.packedGroup 6 0x23fc0438962855b087472a4139893205e409c80bb017a25cc4b7896912ea145425c86350e7625dc34682c1054d04e624c855b06ce0ae4012813913220dcc31a80b5016e01440f185210a3a2404044898e8273009424c855b02f214541ac82ad0a92014435080b70cf604e43e9435981ee18d44c08993024612e40688133145d0ae624c817906ee145415c85490c6a0d644c081230d1d0ae635085ad0cf6041c15c896686ef12642a6817912fe25cc4c38991057218d43478107023a047c34385ad11f2196424b816f131e01c404487dd06db089c0544367893205e431982c106ce041c34486850ee21cec28a82a7130d0d9e31985e508ee12642a6855b004a0d9c02881e3055a148428e890106e6263c04480b486cf05e401280b706ce0db41b984fb0a2a0ddc31986f31c2e0de405d896900621f3a1bcc44f01a6035c0a0811d02da23e21bbc98b00621f821b9c98700621f721b6c36d131210443ea436d806210343ef4367930a00c43ed4365859a21ca157c45f055d0d5627688ce863314bc29a893286270bfc12842e59b86096468a42db963a2da45a08b2b16d6192c5a7425f85b62d5c12f8afc85b7096412b8b0482a3167c0a842af855e10ea15ec4150842388215dc5c109b2015a013c0271d3d0abe0138dd8840f009c1034287804e2e3213fc02708d509960138eae8493009c6a0423d804e1eea110c0271d2d06fe013883a8303009c705417f804e3b020bec0271c4d05ee01385b882e7009c1ec4157804e118a0aac0271c9904fe0138e3a826f009c2b24131804e1c8a094c0270919049e0138c4e8243009c61c40fd804e381207cc0271bfd03ce013836681bb009c27040d5804e1b82053c0270aa10246013854480bf009c1574057804e0de202ac027050d00b601385a1078a3a2421f83f90e4900ae0048672805301947464027804e00b40c080291012019c0df83bc804f00ac01385590ac60fa2013c02d02fa39a4013882d0059014e2b58596804f00b4476802711661944394864d0d8628240be812f0986099455d89a5152500ae01581bf005900ae0488a25012200ac02b805313ee26dc0168027005222cc2a9818102fa158c0bf88ed115e0ff450189e307e20154326865109861b0c38b8131076e0b5c0e581c900e61e643d6805f01fa0c64204835480af00ac4fb89b7012200b408e8027005222cc2a9818102fa05cc2b1817f00ae23b445783bd07fa280c4f183f1126223fc02a87c11116191c110831909ee38cc0a18081103e1a7c10080fb06b9015e0158053940a22cc24080270d2a014a015c091005a1e8c2af855306da0ddc01588ed00a6123c26181fb00ad017e01388b301ae016e32887070735015e01388b30aea037402d80d707122ada015c02911661e8c2af8553030205cc2b1837706ca0ef41fe8575014e181c0ab815500ea085c02b80d501ba1254247859f005622bc02f87d70f421f4420085030bae17643f087810c6612b43bb862280bf03742ba88b300ae03540c0817300be1eac3f48319033e175c2ec87c90fea1fdc15e821f0c6604fa02fc373030205cc1b6805f0f4e067c2eb85d9053a1e7c3d9878104fe0af410f86330c461e943c583130d950376459857500ae035c0c087ae80af06040bf805705ca05ea048c02d02fa04bc72480271166130c04882d701ba19c40138ab110fa2a4a06ece490986024401488af002e0b5c01380dd140621f44fb40dd81220b5c1de818102fe0e744598027003e03e443e8a7a80b7015c02d8a80814f1fc43ec805b00b222aa048c945005901560138def0776280a029c911005b00b453487f3116602440a480290302014c404802d0abe1e8c2a9849502fa283402a88af11a61f0c04c89df00362a2a048c02d1455014e01680531cca0f1c3f98a2b005a009c3288717156a01761f883b680a700b4534802900a622bc01687f300ab009c5068a2b14a604dc093405380a6110401688b311a6009c3248df9085a2afa029c8b3005a157c3d18553092a014c02a802714d22ad44658abe80ab169421b4053805a157c3d18553092a156404e402d805a015402985631181014e029856306ee1b4431284db0121014e2748d47078600a41c58e2a805b00b40294055805219ac2b587a30abe154c2478e5c80a70db42ac80290cd615ac30e8434805b2a14014866b06ee158c26d836d0ab215ac30e856706ca00b410785890c0a074a016c3071359009e02a8053004e00b4014837306da05fc3b94027804e0374053830100b9009e0168027186a39b206ec055004e00a40c088090aa6156427888af00a7006c0294055805a29ac02a80111da10156013805d1cce015401680290302202473285530ab205fc45781bf09e2029c0e680f30242032c236874901b903ce01280f28243154c2ac80290302009c40484f1014e0b5c459817d13ae276c4e181490992241c3e280770e3503ce0168a6b000e272202ec02d1cda009a02ac02d004e06041b683770fe627e4014802d0fce22bc51188b3030212040138809144239941e381bf0eca2842029c02d00a6271400889be80a700b41b9836d06ee0d940038005057500b601380290302202470a8948804f04840138a09005a002c0018249137d00b601488b30f46157c2a98373030205f41b2817f115e30cc16d82a9092200b402a80d71002014c3ca40558302)) (q (ReplayFast.packedGroup 6 0x36a09dc0570a260cbc03a896d014e017c295897112f225cc06dc0db02071c2c3c48e1a81b7133c268842907620f9c4b740d992ce015c2898697110e02f405188f7065e01d4060c96d00be036a051c513014502f634b86a3110e259c451815d0a26041447b80a38a76024e0a9897880970c9419380490f9e228c190896706120dac1af854d093212f425884bf017a25dc4b888410582024c038804b020e1a1c050c65906da136c4ba4093810e050434d868502061bdc069817111ed021e08e80c080970c9419384bf108212f44bb82c10c6612c44b888a3017a12642a681770642259c184835f00e2012c05080a3010e050433d811d023e25cc47b816d01a6113c28f85f912f1021e34d869f1c2e1a141ae86f30dee0cb428e88f712be024c4b6404b897e21040178943004a12f44bb82c1096225c405e8499028a1a5c34d86370d0a040c06c896502d2257c196821b040501261938325114605dc190896706120dac1af8049108204ec2a68499097a12c405e897712e218cc160804b004a02dc05a8051028a1a6c34f86a10d0a1bdc47b80870112257c4b682ad0a3a25d42a4840109b1012e16086330d1e1b1c08e811f00a2030447b80b7010e05b4025895f01a6250c1968219035d057608f812311ee14bc4b9413b86d604ec05b8017103904ee020861b00ae144c192832700922104451832112ce0da4184836b06be02d400e801f010601b445388f71482259408f832f017604ea082c32f02b501261b4836b0092392c00e80b481f7050c0a08059017202ec3e78049023502f625b84bf017502161938325013e026c4b6832112ce0cbc451811f06d613cc2a1850109f625bc4b9852b0302015c4b884bb096e21044b480d7058205643538685020a009401887cf010a02d204fc32706420c944b3832f1146047c04f850312d6107c20e84130f9e25d44b6807502b613fc354409f87fe0c9c190832512ce228c08f863302ee0da41848611013e02f435286a31c2e1bc40a084a9093e12b405c896912e2210420d881102de25aa05ec3ff0aae259c197811f0c6605dc0ad80bd1c2e1bcc254849f12d225c4053842312da01d43e740bd92ce0cbc08f815907fe027c22086330612050c0a080b9001601cc32688410ec212b407d847b0ee216cc2f3409f92ce047c3198177061225bc25286f30a92385c32e8141017201cc05d409b864e0c841928967065e228c08f863302ee0c241b5809f12e202f404d86971c2e221c351815b00e201d43e780b5004a05744b784a506521bcc4208403009225a20aec32706420c944b3832f04ca04f629980db9c3625e205ec325064e027c4b888a30a02036c257896e81370c94193809f12e20c844b3832f1146047c319817706d20c240a080b9017a25bc05d84a5102201cc069809b02ba1f3a05ec325064e027c4b8832112ce0cbc451811f0c660da4184850f095e09942998979017a12b4420881101a6122416a40bd864e0c841928967065e228c08f830906d602f470d409f864e0c841928967065e228c08f863302ee0dac24f83170d4604f437884050802027a26cc99712d504f61928327114614044b780db096e04f206dc327064a228c27d897309e6036c02b431782b60564038807501ae1f3c42080b5009204f61ca8968817b05dc3c287891c2e1aac32d814302b6101c02880710179036e1938321064a259c19788a3023e0c241b585290a5a25c44bc86230f0a1e2470b86ab02b60564038807501a6036c06b87cf12ca2104059877f00a202e409e42d582b21a9470b86a30c6605dc7308143017211c416a86f1095212b44b48841070e046c4b5804900b21f3a16ac403080225a41c3896a857f16ec2f8416f81a60c9c190832512ce0cbc0ac86a51c2e1974351855b07fe155c45181770612140c7308143017201643e78425084610644ba896912da18d424b86f112e212a42558977108216ec16a848b08e5030608f812311ee25cc297816e81370c243528e170286014432e86a3064e0c940608441017602e41b4836b0136046c024896909460afc2a486351d4225d215fc327064a0dac204840d013f25ac4cb89748137156c26084bf096a02dc4bb896912e2011c3198943092e0afc4b686d91c6e08644af407392ce0cbc08f836906120dac0ac815b01a601c408b8873062e20442ad8499097e25dc4b8896901b6259403987cf008e02cc4a18051057e050c34d868d0bd101ce3198967065e047c0ba830900e6103c4af86f31c2e050c04d86eb057e027c4a144cb88121bcc70b814300a2016405ec0b30f9d02ee05d8841017a25ba05dc0c101762122248c373173e331c0ef8cce891b01cc10d80a882bb05d4203807502b9120e214851509050576292815c86830d040b8447f808a392a014c41f00510b5626082d50be111ee0bc84ad0cb510462e98a9e86db10441b6410581ae0412235c5a1090e10fa19fc31d067e01520c5c18b1ca60e0a231c90913ce13bc182814e889b0f7407c422188ba088221bc009001e2b32217c41500ad0fae6578c9704b2330a1ecc4330b990ef66ed8b52876b07742bc439d9896077c5c74397987a095c670437986f2095c49e437998d60964643437799e2077466e437386e607840ed8cda86e72e9c0ee8ba286cf1454214849b089a1cea1acc51708023ab215cc0b50572022404588f48573) (ReplayFast.packedGroup 6 0x12a44bb84110125012e1938321064a259c451805f12e6048c27d804707fe0c241af896b0096145428b851b12e225b447b8419082a1f3c4b48059044e050c524869d00e2196441580ab00622102025c327064a25ac19089671146017c4b9812309f618d4023855b07fe05dc1b48309009625dc04f88f700ea02243e78059010a050c45d897081130da419283270642259c451804707fe156c31a805f12e6027c47b8075024613ec2ab8177084610644b4896d09520ecc3788733099a109c1d58472810b18d40bb80590286292470b80710de63a1c256884080eb13ec0bb80b90cf6385c37984a9095a25a4364884080bf18d422080470ab6155c193832511460c844b386110986012c4bb86190bf225e4198807512d6140c02f8971086611cc05c80850a4625b420c87cf00de01645f18bdd0b6626ac2154085864e0c8419289670662011c45183091c36140c1ff81770f0a1e2470b865b102a12a43e7842312d101d61ff841f08261f3c4b682270a461e1a02fc49f0c6a011c1ff8327064a228c0bb83210182259a025c0470ab60da402f4049882625b2023c325064e228c1b480470a0225bc02489770972017a024c32706420c9402489791146011c27d89730a0225bc29e84f3010a23dc2978057096e12ec42082c112d2259c19882a702d61d9a024c047064e0c9445184fb0179011e193832511460c844b38309009225a4025809b00ea25d404480570a1e142c4b980b3008e25b2044c327064a02244bc804912d201d44ba840d11460c84184836b06be02a425984c112e221042fc813881530c9c1928499009225a403a8975081a026c451817712ee02a432d87710eb216441ab85e881530c9c192804900ea02dc044897901360c84184836b06be02fc4b884b50bf225cc28b80a8817f0c9c1928515017b17e44b940b7864e0c940448979009225a403a8975081a012c13284b9097625c44bb88410c7a141410e851d12be16144b64089864e0c94025808900ae02dc25c80d912ed02de025808900ae0c9c192804912d201d44ba840d0136228c190896706120dac1af80b7017a25da05bc49902ee12cc2608971108202ec28f873b0a92078c34286a100a2050408e811f11ee05b40698101004a00c405b87ce8113026c1938325009225a4451832112ce0c241b585110a1e142c4b5896f12e6128c04440bd864e0c9402489690952012c04d88a30642259c184836b017a015c288850b12d602244b940bd864e0c9406c832112ce0cc40248969095201d44ba840d0136228c0bb830906d60d7c05e8971096a210405d80db0a4625b405f8223044e08743b487cf12be385c04580870281036e16081770e76052c0f18685044e014408387cf004a02da06cc327064a01244b4807512ea1034025850f04ca015c4b884bb0a3e141442040c1866202f628f819281670c9c192804912d201d44ba840d0096026c451832112ce0da4184836b00ae1444287896b12de0df4251808912f216144af82610eb21a7c374867b074202e405d8025023502a64b7849912ce228c4b9812312d225d42068177108202ec09c867b12e21a7470b84b30d161bcc4bb86ed04c2146c19487cf004a0ae2023c96f094610340bb81230a2e196c2a487590d4218ec376867b0286250c3e780bb00a2011c75840a381d22042044c40902ee048c1ac8519099625b42a480710d421974082814311ee016404487ce81370c94193863512ea01d61b584da80bf16ec2fa404b864a0c9c1908967114605742a685130a9601244b4817700961f3c03a88f7065e026c3c580a900be152420180c080bf0c94193854d0a9625a4317897900be14cc05140a98a260c9c192849d027a25c204dc30906d61a8432e8143020a014403880b280eb144c0bb853b0a7214d44bc896d12e218bc19884030179012e19283270642259c451815d009225a40bb83690612103c025809b108212ac03a88f70a7214d4051c96d01430e544b840758a9a144c2a5832f014201d44b6805f0a6225e44b8862f01ae210a050c15b0d521a8c32c86f106b602a204dc309064e0c94451832112ce057402489690136050405c83690096103c289817706d6036447b80730146028435440d98a2614ec29a897912e218bc19880bd893a064a051c40f0a9a144c2a5817700ea01cc4b686a300be14c44bc89710c5e1274378409b881e259c451854d0a26152c0bb86970d4202f444380a311ee01d44b6805f0a6225e44b8862f093a1522025c967114605742a68513004a00c44208e410236034c05c81410d2e221c35180a311ee0cbc0ac4049864e0c94451832112ce0da4184861b00921f3c025805702ba03640a081430172014402c896b0136009408d86ad0175026e1848325064e0c844b388a30c3601243e7804b00ae057406c814300b225ac06d8513013625e429d805f11ee25b4197815b080e1aa432c836d091a25d42c0895e81370c2419283270642259c45181770c3601243e7804b00ae057406c814300b225ac06d85130c5e040c297852b026e23dc4b689711cb6026c20386a312ee1bc424d84a112de04ee42085bb0669040e1848325064e0c844b388a30c3601243e7804b00ae057406c814300b225ac028851312e6040c26883b11041040e1938321064a259c198810281b7014402b8513027623dc297853b0a6a25cc4bc89710662))))) (q (q (q (ReplayFast.packedGroup 6 0x24588415b8012056c0108b1082b7056c00f800915dd056e0bb800902b2056c0b48b5304de05ba0adc1af02d206e40ad41bd8c4a0ebc0d2858e82b705ac2d5815b00122d9c1f883cb15862dec38985a11be218940de82d705c6183c2768b20837b20e412281ff0516057468841b982b2034c42e800916f600b42e084df00ae115408141af80122dda0cfc33d068e04b20c9c33f069204b20bbc00916dd05ae0ac816b10c609f40108a6c82df05041a68ea3067a055475c416b80122de20b4c009001e2b620adc009001e056c56c415d83660a5c0d3415b82b605740f781ce82bb00245a2415b8012056c0f78b4482b700245a28205041a21820acc01300122c0a0abc1570026003c0048ac682af055c57f8003172d055e005800515a5054e15581b100a9052e154835f0505050e0a1834b0282082402a831f067e06840cb4145994a26ec6b4414386960504104805504d6093c1a581410412015413585670286067c12541438282082402a826b033505061498ec4827b156c479413b8132245c3214139873610a41dd41238a56104c02b412183d238c402a411f84560dc41b1812681c319fc6f880e082370cf40ce819b058a048208bc4b91c7d041e0ab838709ca0f0a082c013186d040e2d0843d0876134c242805682030f44686408b81161ce207fc2c303a6074470f80f281f70a5c150815481d318947108e190b26265a06dc2d1037903661c78391082609fa068c12f068204ca060c441136902fe0788134817b0dac1b88280817713bc70440b789de2e543128952813f159c275809f087d02ce057806881570f8403640a989ae23aa052c45f1369028e23089b481432254065409f8ace13ac124843c813b12d4065409b89d210f2049c35309723972044c9330492351a016c3c30b42297401640878b4e0e9c0df81e4810b1a04351815880eb18942c440418846010405a407381de215202fc567087901662cd84610875012e251837d0371012611d822c808f006419b4033864e0c9419083690612259c4518177008e0ffc2ad803312de140402580490f9e10942118419083e25d44b4896d12d618d41be8059017202ec08b811b0136009439e85cf074101661938325008e01243e7842312d200cc4b7841f12d60df421289750c6a106418483690642259c451804b0a02153c1ff855702ee01642a4873b0d421cb40a0867b089604744b98427078213c202cc327064a011c02487cf0832017a024c35f06120c94193832112ce011c0198073114625bc28083ff00b2021c0a0869d0d1601244ba82270b2101261848327064a00cc190804700e60d7c4b383690092105c02f405986be0c241b48325064e0c844b38047006601cc02488a300e2016402fc09312d90166209841712d625d402c876f10290126451804b12de14042a783ff02ee017c068807512ea18d40f1854900b21a844b581410836047408f896911ee05b40748971072a012203ac097114625bc28083ff084210744b4896b00de0df402c81e3071a280202fc8a3009625bc280855b00be046c42080750c6a27044ba8031084225a203ac55b07fe05dc0f1854900b21a844b581410836021c4b4807100ea279202fc8a312de14041ff8177004a02144ba86350e7a152432c86a106da017c0a04085812e25bc4518421083a25a41c6896b00de0df402c8b9680e7025c1af830906d2259c451804b12de14042ad83ff02ee02e405d81170236009403989750842105c20e8969071a25b44b5806f06fa026c02c8a01010a1522039c0bb06d2156c05c811b004a045c1af830912ce012c4b7850107fe05dc31a808900b225ac20d841312d225b404d86f10d4601cc47b80e90141026e28e852512e203a447b4089844e18d44b785010a9e0ffc2ab8177010a02ac2a4866f1c2e050c08e811f0246021c47b897301d225c404e851d07ea25b2025c96f0a02156c29f84a3094a129c24d896912ee21044b8841b084610444b587cf12f20cc402580fb102a047c05c80a311ed012e0b586968067011c1938325009625d42108969006612a4255813b12ed00ce19383251146011c0258975083a25ac281841712da10943e783ff02ee0c2404480b9102a1a74350865900661524049c5230a2e02f44bc4033864e0c944518047009625d420e896b084a1f3c02c842112d20ffc319835b12ee02ac2dd82890066250a044c327064a228c023804b12ea10744b58503084a1f3c02c841712da10844b4855b07fe155c190896706d20c241af8075010a1c74044837b05a60e544b9897108662392044c35f06120c94193832112ce228c02383ff009625d421287cf083a25ac02c850306d2156c210896900ea021420b896d0aae05dc3d884710b7625dc3198549092e145c4b8843312e5021635086770286029402fc071010d012e0238327064a012c20d841312d225b402f80a080eb0094018811b1081017e193832500be25cc023804b082625b428b841b12d2107c3e788a309f618d41ff817700ea25dc254865b0eb21bb203ac32706420c944b388a300be25cc03a867b0172011c025841312da145c20f87cf09f618d42ad83ff0aae05dc1b483090b760afc20884730ba225e424583311d8623a40c980ff108101d6193832500be25cc023804b082625b428b841b12d2228c27d863507fe05dc190896706d21a5c70b88870de6) (q (ReplayFast.packedGroup 6 0x13d6222844318f513ce277890906062362231c4ef1212118c2d3830309e614dc30744f3874e0c0c42a8134864f279c1938a4c88c713bc1d3830301de04d2193c32708c512ce3028588847b19ac1d7868309660aec1e183df047913c623d8acd000a2e3a272c0151185049632686db04b204946fa44e18a66250226dcde104a60aaa10ec625043913662db818c899b1ac436d88e2873b0e2c22b839c8983076c425412799aa13042668cef199a049c0298cdf003633b45908e7d10d5133666684c119aa133466c84d9000e33ac0ee8de104b21e0c67644d980362c821cbc259072d13462618752899b33bc66a8e9d19bd132e0ed889e8983338c666801519aa339400d8959112633aa25ec39f027112ee1e68e50896f096435a8de0859309cc23082c8896b149c02a44b18cda1852255c52d077d12a631082e6853f122c14f41bf837e198a204c015081110e62d4840c880b0f2c02e42d583ba0f2c00a82d4837f169c18081bf049d0b5616a8439077211042618d46850f0a242028286809b09f41ea804d022512961b48a6c853f0a7c1d744a3873e0d1a250c2751bd9114e229810288b3135422c43a3874a0e8a1a9c62506a612e41df449f87863a246b2449d886622da24dc3f11c0d126629685e2892f24b42c4448d89861b1202dc3f100b5045675a8114877f176c55185e28207168408184df08790e761df83f3073902461e08091078512261e083c307e60d9a238c32303f506060c08bdf03b6346a0c0c1df08e22eca053c8b107ba27f41e180a703020e32217c0570baa040a105c20b00a90e5602b83ad0729017e22b805f085d0e5622b8394885f115c42b43a38746015a160c26508ae0b04217838e806700cc30e41078ad6041a132c3db04c9102638b840889071684157447b801600340018af888e709bc707425184a20c74126447183c207745e5445d83be236a1b3c4df06cd113e0078936866f0cdc006800316510cde5d8800715a508461088b85066e2fda225c1b10366015221cc3850caa1bec12986bf10b6158221bc2730b3910ae1f0806a88532f3c5dc81dd17c903fe44280fe884b339c65b8d8f06fe36e2210c56719f1107e11a85888597006c0ad42c98ace10f412785ff0591049e708820f0ace0a744408e0f04a20b2c1798126882f09b417540e38292120407144118ca2110c30942b58b620cac15a86e48663105c6de8411184a0fc44d98a45002a0cc4328841f1b8e0df609c837d0c25107e20b8dbd082230941f889b3148a005432887010e2e1c1c6a8822d08310cc620b8dbd082230944d98331148901be04b806e882f354420b841980362dda20bcd51082e1c0438389b3148a00542b3839f0d6e0e0c1e3844107820fb41cd84770876371c24080211975105e4d98a45082b00543284411803e3542164c5a908763a8c2e482c90bae3ada207c567002a103632386510e221026380892e8233019408c4327864e3a62203c2cd01e51016258848e880707bc63444018ace0b1c166824c87ff15b42fe43f580ce01a40ea88b487d3073c6648235125a17040fe412b83a60f1416b84c302550f9e2b3894087b315ac460855b1cb90d761ae85dc818b001432880c487430f74724439d87f2015a1cac3e307190e1e0038b0e86db0b5c26181508187234433c80c286cb15bc749836504ea392c1c8402f8f8e19143f2802f10a1028605080ce86cf134c02b411b849e046c707435d8b7e226a05bc59f016d064e1b18192865f126c19742a989da0aa2162c5a10bbd054e162815282970b0c0a5413b800604ea090c1ed02410d6e14e8eb28577139415d435984ea3b1a1abc2f51d4d05fe2b7817e869722b4682409b8b4a026a1a4c015086d04a613e8128868f00541c142e985d23a92091c50902450d1600f8c4285cf00540ee86b10d8637ac0c681c9038e0adc10c825904ba0cb41734181851206021a0cdf911a10cfe00b8828842308440ed81dd17110cde0ed81e1180d0276257809c866b105c2c74331802a3942197c4f509050ca61ce81db03ba2e6a192c9550f9600c441b43218c1a14b4304431789ea0d9a187c34b01e506460c887990f1e01e43c9430983be0f4a17dc4e300ad0b562d487170ca61c3435781dd0e8904e632887070e2e04e430942d385420a5c02a40a1814210ea160c4e9077d08465c181df17f9013e02782cd042106d602a8155036a065a15fc2fb00a90ae648788e719ed0ab63ae8003079e0264386866512a10a9e2a782a68317185c1f4403b80120ccc35786f9007603dc0c542a9860a279c09a808d05510aae37c8e8107090aa61a48c44854f0fe470c404b881213f40254137826e14a41f082868513153c2ad848e84cb0f5c02b410793fa27b46fe8415020d098622e8e8e8493166c2ff83d8847739c409941bb894e06ea117c5a5055d08b61cf800907360eec23b84c30706110421c422b8a6a0d02113c4e308d505e673f83c081171064045417582f205d424086430cfa037a111c2731cad0876710858f045e0d12106c26f061d06be31682a11a2105be26487150e4e1d2a0b5c8910501056e0ad8009002a2cba0adc15b02de05ac2218e470e521b7438f873f0042056421385ab00122dec0dc8b53035e083412985b1048217941458682841b29b4064829703c70cd433a41b984de187a0d7c00902ef19ac5bd416f8042) (ReplayFast.packedGroup 6 0x378414581dd06e608f4679408b8c8e1afc3248c8f06ee12042a08de10392110404540e1872e37840ee837718760d0464640c596122c8c58c8b1f0ca212040ee8729085a37844d38649088203fc045c23f01c101ae01080a7018a0f541bd80b904be193436183450c9a1b6c361806b0b6a0b8c54482431982094c740854080d7190c701864d0db635e412c88751bc2378c14581d50352069c0ff806b179a02640f0807b029232a2035c3dd011601aa12fc6490cfe193436d86c3030e06ec0a485410902038c147828d02ea037c09584a704b216d46fa82b31bc2378c4e682d90d0a18f2062c7830c9a1b6c361802104be03141a2cd710b6a2a246e640c5818a0b8c54483790485031648c8de103aa03141ee806c8117022c4fe40c59232176406284471afa0784214425f8c9a1b6c36181870376097c240824307120b5c17184c302a22d2a19bc66b1af50a163358d7e83772d0c5448b70830f2c345448b128257192433f81490ce2150424084c50376037a07fc25704be014c58340a78c76001c577863b000e005407f80a7066e2d8c10786ff0a4e398c16981a71a021a0a053c0a701fe16f422f86ff10a637ca07fc0ff024e18ec0038015004204ac1c38b5b118a2d72095c0210f06001c0958b11000e061c1078c690dfe149c0e981d505ae37d436a86d30cfa1abc41f81a9034e0a2c16980e316e9061e2f488c50be104ae5b98b15118a2daa07fc63b000e029c5908007002a03fc19b8b630afe149c169823c81ff001c006802101fe11b42b580531bfa2b7a07fc12b01fe061a095c623159103fe1078c6903a6075416b8df50db61b4c34986af025620fc1f983f9035209fc06780ff034d061e3118adc814f008431d8011000e13c42728af7068a083c63486ff0a4e074c0ea82d7014e0884582825f1bea1b4c35781870bf206a431f40a78aa600440038af50292139427885e709021e0c142825f1216029c14484928c4331cc3108c7e8ca72dcc1cf8daa8c8b0fc425e463f85a6069a23fc0cb0c7e033a1eac46d07aa033c23f80ca8c7b087c384463b8c9a18de36d86b10c67083c63481d303aa0b5c39781888c5f189c43084a583f22284252462786e202f4536462387ba27f400d8e7e8c430dfc616461f8f060a2230dc2cb08190a26312859f00420f642b488b105120f9c460813d1d2918664ce84ed136a380426b84af07ce189c312849488132a2432984088c2f105449046098b3e3a6a112ce0109d2089404d4039813200e2303c259133d17f622380c48bf713bc484812f0a72034226dc00d09b517e60088007160d17ce6d1886d18d917c6006800715a9179600a85e48bd300340038ad68bcf00440038b008afb07742be45e5800e2d722f1c0070b97172c1cc88c68bbb00540038b5a8bb70f3435b45d98652318c0f08b928baf0e7c5b345d583fe02022e9c44711ad12ee1e383dd10622e7a189c00f097501ce2d482ff06260794464812d09c601ca275c4eb00591746328822d8e0e1c5c380822c8b9f351c6ee893281031d5c04045cd8026195a2e1c067010604b21a0c3410cc105ae06780cb059a05aa03fc00300fd11ee1e7847b10c916fe40789a48b7b15ac2cd82ae8b770f7473f89fc88a71704016845306cd16e61b38455020516de14a8e0e8b670f8c4cd45ad841e302a28ac3e104fd01f609d85150d8901be1e386471c66052452c83b300de01f22cec1db039101de328864d00021c5c361866500ed164e0078de88b2300540078baa8a8b00242a24517801e145a08ac5a9022903060608ce48b0f00145af45819722000c57d44f189e211ec0038011158d15e667b800d17810e1e1c3884e82b305645a6800518cd15de0ac8b3f000a31722bac159166e0014629456589ca251a2b1c54500062e9229fc53f00062f222afc169166e000c5e0455d967e001c67f453790ee14da2acc55915c600545744559800e00245fc45538aa62b8c0088ae08aa7001c0028bea8aa31544003800d1589154657180031705152659a80091a6d151658d800f1595150e2a18b63001e2b7a2a1c00300122f5229fcad1001e2cfa29ec53d15be002c583453d800600145ce4537929e33da117c56f045d14d62b78db286df0f2c1b740778eba0f3c441807712a109262d082488a6715bc7004521881a3542279c64d0ef1127669b839d881a34f2160c45105810896228839c812302441c741818382060208dc5a3023506b611281ac83270d840c943498a0e1272026c04d12190cde1a48336897f12fc364446389e6118a06bc5a31a9d021629080d7010a1bda155c00f055506be1b081ae8a4b103467e4523881a34ca28fc54f0ffd135e2a584d701a111fe13c847e8983003426044cd8c9a133228ec305024d146e00886c48a33139c0b3812e8a2f194438b83cd124a37ea26cc25909b1136e0f083d109b5144e182851313cd08ae276899d12fa04cc078822a8a2b051c2bb40bf860a13b405f899c8a2704cc09684e70ef90d4e09684e710a90b26312875102a10aa62cf8625164a140a05fc0bf055109261a9843a80b3204c02c82c9086e09cc1244511881a320219ac4b90bb501d6312833500e9142e45883e687b319ac0298e5d027a0f62282c207104e0152281c6250b3e0544280c6090a16187227fc7150b8d13f60f5805489f7132452b44f7879e0ee226dc4db0001))) (q (ReplayFast.packedGroup 6 0x275437740998c7635ba042c085006601ac05382591bc2077404c82891b89029e042864d006601ac6df83f10d8a130c06f86c303ba029c0e440df8512375a042c08500d602640198d6b096e021204cc3f10117193436d8df505ae0964434828b1bc606a43218e030d8a130c2ea81a6810b01ac0198c5f051235fa019c17b006601ac06f8085172a0f1c04582590132185c576839f082a1c0451f409989de267c5c380ff1835022e5ca83c715e61adc60c40858c76300c5728c09180201fe1cf82590116110c0158d6d0e021bf423c86dd0e8e37d415a887480730f1c0bc4037873e026401c80010ca21adc0d583330e0e18541e3803707820fb409d807f07360ce404240df80d613bc06f864d0db6029c6fa40ff8a8e19aa06fc06b172a0f1c01980df1b6a1adc5be40df80d6037c27781dd014e269a06fc4ef01be03fc6bf8547050903fe5ca83df121213bc2bf89e7060a18740a740df972a0f1c19380df1691029e16b81328067029c07f806b038213bc5ca83db07ba0844613825909b2267c01982d70c1a167c5c540a781fe01ac053864d0d622e541e383dd06ea051412c818d03ba02dc5f34145972a0f7405b8be881ff03fc0a284b71aed051607f85bb04b225ec25b8bcc81ff01ac053889d0c6e35e206fcbcf14ee35f2053c0a7172a0f7406f8259133e37840ee8ada81bf02dc5c040a78b76193406f80a704b231445a340df8002193435780a704b231440c681e115a1029e31b8b4880d701ac053800716a500b62dc802c814f01ac66f806b181e029c03580df028a0884328871702de03fc6c2812b1b1905be5a78b4d07e22b0c5aa414581be01ac274802d1b3504ae1f8839f06dd038e6c88d8b01163602053c0e3014e01ac328864d0e2e365c36181dd187e07240ff82d71b360b246c640e382f6038a083c001066602644cf85c5006d038e053806b01be287450c8ae71826227435886c31822077444b81c9038e062415b825d05c2086436740df814e01ac6c98d970c9219fc32686c30d62077461f818903fe06a401081a70516038c65640c590e228d2053c0a700d63572053c06b1926366a035c0a700d6001c06f80c50aa61564572810715d6061c57985bd15e22bb4544816f0d85041e2ac8551000e2bc4325810715e5037e0358007164103160358015014e037c06282e3025606ec11084e50bba204c1f884c30e3605240a241bb800e00540dd85e50bba00844628b0e8377001c0e283f1037615ac17181dd151238b436183c70e2a0e4c2e3846d0bcd07160038b668257001c00a8b5f0256001c00882db07e207142d08b810c962dfa0e2cb770c962a2458286c311321d4a095c00702560b6c0ddcb71118a0084589412b8c962a2416d8b730d860fc427f40df818a037c00380150f062d7a06fc00701be001c006801502562d820a2c021070d04ae2dd8ada81bf192c5bc40c5800e2d12035c06b17ea01ac05380c5180a037c0a28c050c8e1afc5448af11846178c60f40df8b6a309a062c06b014e04ac06f8c0509d2098460a86470d7e2a240628af081bf04ac03580a701be06ec32386bf1512308c1bf802117e506ee32386bf15121e0c60b40df9806037c2b58597181504ae03581c505c606ec435812a838b029c0358c0483772bcc0c3c64b15e104ae32386bf151230aa06fcc0106fe01be0108bee80d7029c035812701be01bc09581458c9a1b0c54480ff8b5603fa095c65101ee35ac1f8822d1c02103c5a340f78f06358a037c0a700d6049c06f80f7025619343618a8905c61944380814507e21b1443284fb10320f240dd8ab9157a07540c0839f094601bc197805a828b0084212412b8c9a1b0c544812b09f61e0c6d4412b8c9a1b0c54487831b4503de09380f70ca21c0409584fb16860e7c32f8d728257049c6b4837f0042328a07bc6510e2e03dc1f887830b8e358207bc7831abd037e03581270c9a1b0c05380df01ee16d454480ff8662380207bcd7904b2378c0d4864d0db621d41458d6b034e00840ff89bb194d037e03581270c9a1b6c05380df06f603dc2da82e301fe194c6dd805b048a11dc2d78dce81ff049c2da837f09f6008465c40f78c9a1b6c32887010e522a5c07082591bea21d46f08de305be0b6410f82b101ee35a45a18a95073e079c2c9865f038903de4d78a35073e2d02070cd6f1aea19145a440df80d6049c05380df0c9a1b6c2da82e304861b0c54480e1132a19ac6e740e189f60b9206fc64d0db6037c12c88751bc60a2c01081a9034e07fc0a284fb1ad5037e6b784fb1ae901ae0bd806a818b1adc1e38a6280d7031467480c500d62c840108ce3101a322a062c06b014e193400086c30db6008406280df0b6a0b8c5448b7101c20e7c35b83c701ee090c12b83c310320cc426181850b2e296407f40f78b6a3722070cdab132a165c6d640df9686358465286b702920f1c1e083ed027639fc5e540c58042193436d86c3000203142da82e31512090c12b80e101be0dfc1cf80f710320cc40c2859701ff00ec61740f7873e095c2da80010c4200ec0c2881881bf32cc32686db05c6090c12986490cfe0524240854101be110407b80cd18e1038632686db0486095c12a86c301c20dfc0c340e182562c3a062c0211ac60dfc653408b8886128a035c0a7004201ac0628ce9004233643c186491be20384045825910ea) (q (ReplayFast.packedGroup 6 0x5443d40df918a32fa04fc09f003600cc74e80b7800e2dea04fc0331d3a027c01980b71af502fe0108cbe816f169c43d8dd2813f06fc01940398a5e05c2019c0331a1600cc01c8bfa810318942d28081087900e601c80bf059600e404f8033016e02fc68983f10ca208b438140bf8066343a05bc17b013f006c04f8033007202dc6878d191a26191459740a785c628b4121409f803600e4019809f172a0f1c05380b782b6343a053c6510e02343c6868b2e813f00e40198d0f1a3233341bf8021192900e600d803880bf06bc0b8812e80730084019837b007208943c185a51c02029c04f8619024e344c1f8805f165e1d6c64a800505c6052462484d10e35017e3628d210986189402f83e6814f00cc1128d130042169405384f108be0282053c3f10b4a1b1426187531a3e11ec5da409f9926348201cc0390b7600cc30f8d20807300e4019809f00062ed204fc033165d00e60198d19013e00cc1f883b1014e00e430f80b717760ab459840b78066187c69240398c8e1c441bd8bad1a1200e4491866a814f0ec462f84fb024d027e0198783013e0a2468b409f8066193432380a70db6199c04f80b7165a340c5d980df05c602fa06fcbb31a062cb42df8d1a816f191c33387831a0a037c01080e1172a02dc1e38bbb1a4a0c2459840e1962e124464484bb108e19c206fc6491bf2193436d878305c6090c12282530516008406f8e810859037e23b8481075e0faa053c0330f06193432386db0cce027c0538b2d1a0634745d98c470fda02fe6658b95078e06041e940a78066193436d809f0c9237e436187830042029c6208c4d065202dc40c8c30814f029c05f8661191202dc64b40a7814e0b8c3f68bb9134a348a05fccd1016e349a053cb271a0e096c2fe409f841e1bfc63481d303fa0b5c08f872b0489026615d83c3078a0fe40b94033803600ca045c93b1b3101ae1f8865106fa394201cc3f10eb900de22b84e919ea1384160403380d608ac01b8033000e00545af4037806e00cc01c803700d600cc01083b10f06317c30f862f0bf100e61d88007001a187c56f4037806601ac0038783006e0a245b64037800e00345ca80b707ba2b7a019c033181e00dc019806b00720fc40458b53013217446c34099806e00cc01c8b5302563612045c3f116a6022c6c384bd1b29022e0958d831b12317c6ac81dd004232ac338806f86da269a01cc03300d600e4037859b00963632037c0331b1a00dc0198d8516a6364c010880d195900e601b803300d600e4037817b1b2236046c78aa1153a047405f89b51ab6110425484a280df01ac01980370072047462f806f1b222a745508d811b1e038c2548d5a80df24241fc84ef0042034201ccb4f007213ac5ac403996aa2d5c5a68b510886273c4e8811d01762e5459e83c7129a0b9a01bc0370ad6165c0198d9a806f00dc019806b136a115c2768e0107ce18946cd4037806600dc1d882891b3500de019806b1b1a02dc6cd403380de00dc0198039011630542cd840d1849022e5778c21182a01fe1cf81390d6e0e6445c406f806601bc035803701163072037c06f006e01ac01c8c1d09de2e541e38aef184a30546148d0d086a1bec30887410af901be01c8037180a30746108c1515de083c31b8021073e0fa43828bf11cde120446e4037806601ac01b806f013208841f8859b0d8a130c409807f0a2231ba04cc09907e2166c32686db0d8a130c4098637013e31742068c62813f095c11d409987e21234130406f806600dc035806f0c9a1ac432887010442022c4da80a3088217cc2eb834680df00cc01b806f0b36012c035408b8b36012e04f8568806f01ac01980370116166402583f10b56194443286c50e2e1c043c18099014e2dc455e8ab91b520e7c1e484a3062e016a053cac312ae15a204cc3f100fd012e1f8807f0f060fc4432865106fa1b14263874f0e5216ac04c804b004232c2025c48102ea391c025805a813318d431883b51559022e01b803300d600e404c86510c9a1ac4380808b1b3e36e45b281dd10da128c6f08e8318e9022e2cc874f09de2e541e3808b1b8d00ee1cf803a813319443808099014e368c5b486b7073e128c1e38441088a31e40838bd9019e01b412987f8814f07744d382d7004237040a888fd196902662cc874f0b5613bc5ca83c70ad20cc4045c1dd0afa1bd44d340398f0600ca01bc033006e18ec01c8b430f0635840958d728073191c388865107e20edc1be80f6806f01bc03580330c7635c408e8b45006e35ec0298d63179a00e435b4037806e03da042c23700cd00ce019806b00421862040c4350a1e0f9a03fc2570c9a190c3628de10db6380c261824305ae070c040406f8c9a1ac436d86331ad500ce019806f184e09640e08de11bc621a40ea81a90516069c108820910c101be035803300fe01bc25b8c0280df01ac019807f010a12dc037408580d600cc03f808504b2378c434886b0ce206a414582d70986069c0a885ac810b12dc572407f98120c444f34033810a01ac01983f10116194438b83b71b620df46e4403380d600cc042807f013236842088db6813319443808da51b762dac251839f088213d4083816b17b501fe03f83f1011618ec0708d6680ff026412c864d1bc2378c43486db043e0ac46fa832b061a037c03f84b71ad101fe03f80a681bf12dc6af40a793b2) (ReplayFast.packedGroup 6 0x19c04b8de70332008453a8bff086213bc48482d7025e0fb40a380ef048634ea077c9170da902de04680b701d606ec036857300ae143428480cb00e604ba075c10b057502de0428049105e0344283846f04fa243406482d114d9023604284e7025e14e44848172810b15bc108808d030e02ac2a684e7026604bc17e8163041e032413a815500aa02140e240ab815609fc02b80cb021a06aa055c3e100d2108c18a408d8ade0844250823d05fa04cc26e84e707460e4428a838e80f739d4046812308da39e4022814701d6006401080e502c603c40778bff019209fc12980ab07c207540f781eb18aa01a404f8041059e025c1c785670bbe279c0ff807b0cd21abc05b818c8247023402280cb019e0b3409180e5097e01cc1ea874303e211fa091c0cb019e0b3409682ed05f212d207ac08300d103b62a5850701a1023604680eb9cf2144a073c5550a1a20ba046c0e7011a006405d80490196032407581eb03e2015413c801d114a200c23740eb819602ec03685730a1a0f92073c08d0216039c17684b481cf0394096408d85f20582024c9b508b61154115828900d225f40b38057083a023402440c78c4e1292022c045056a118c6a540a1819e11a4064407381ca019c152808310c239041b18a3c808b1db4134826d0b4e0d5c02a871906c603d4022854d021a0d3c0b888e1080e08d4024c08f0b15011607a80c7008a04bc024801702be20ba024c0f5018e0ec4022812f009203940978133105e034436f8c5a80930f8c1f080570a7214ec70c4045878e0ec4039808701ea031c13982b50986048c050852f0a5a04b416b824701ce012400c8045007a0e441fa81e31a69012604380f5018e0ad412980eb105e007404f83b90e1a1abc024806707ea07543f18b3281cf0ec407a80a10a9e02a628483e48143142402b83e101ce0e9a039c0f5018e09b41348253056a03ac2d480731d6a2ea46a380a906ae03b426184e300aa028402b81e50e32005c15283e1025a0f1c04f81d505ae0ee4518870d140e34aa07ac35501960b1407a8017003205ba162c08704da03ac28682c881eb032c1d880f5058a1194059851900ad0b16139826d04d2169c23783570ab60154161c3e50e3103d604380cb04e609b407582c308de0b1407a82c980da04de38c81f881eb032c1c583e100ae058c096812f048e04dc07a42c5856a008a161c3b10196156c23287fe83cb07940b840e7818e091c099812d0a1214bc07383e510aa156c0f2c017105d01ce2d4835703ca01ca15ac0eb02e9090612182b504810b062088d52854b00f4033428586d20d7c0aa827b050a065a084c47f019e032c1af831d1122042401c419f833e0a9416382c30191079620b81e505fe09a427e85c2857f0024095420f841e3902125c4ed04c9066e0ca85b702a903ae13780eb033603240ce82d102aa0bd40cf824a857b005c5ff4039826600e409642bb84ea032214ec57f0a4e14120a1c5a917fe00cc15d829d1d4616541288c2902860d6c1a1844a853b2ffc14e8c2885772ffc153c0270065050e3908881004e050c1ad4295852a2ffc2d2817b183a186c612429597fe00cc48d8e00851b15b415342658102398a107c2cd05a2066a105c025000a16020f6c55b0a9e099407c4141840a0ba40a0820a82bb05041378a6c82430504090414b82ea083c2c18350824306cc431815d14de069c0a5819a822707b40908112811302241b3828d0bde0a5416242b39bea0cc2087c3fb05de043c0118e91039a237c103410f87f6053c3028569078a16140e78023021e04820a7c6030c0217dc0a742b196720ab600c8c9c827f04fc17782be83a70aa40e8414f83a6053c1e242ab8cd615b404042a789d2169421f809b095e12542a584e0851f326c00c8b36851b12142174289810602bc17d812e849319ac0298081049210cc06e4277836e09da031c00b00c500de2b78036850b00fc03340e98b4e0bdc07442618b52145a12fc26b05d5087e10f846a84bb001456c42579a8e1ed42e7424f86920cd423a424d911a24ca11fc15511c2015211ec05502aa390a11dc29b0c5a344208cc39307220e94132404f8232013a01bc2210b4a00dc04d41fd934a0f440fe410f832a043a016c5c1005908de20e858c8463168428b422583da0bb40e8410f821e03220c4c2070311087e2a68529095506260e98189039d086613780d714d903ae1378567049a093c19e8417019203ac20081b514d9084613d876a83fb0aac35d41e988c23832074c62901d1079e02a80d503c3059409641c987960f345f041c582aa06620e1c441127104f6312859f00ea163c09e83fd0a620efa074c5010c1d037624280dd07ee0af4074838c8383007428c80b3002e09fc0d540b387c202ca0ddc1f302aa03540b0c161025906ae0658365019d044e1038497039d036e295827f071a0114065404d809a1fec48681130462036a0d4ce290be906260f482f900a9061e2ab85b28303158c1bd854482f316442bc411384fa044a0bac01f006505ce2a5851e82df0c0c1d38353119d05ae662837f1921051626184c90a3a054209dc62b054d04e62d085690272040c2ad83d7091104e6228838b0911047e33584e9013602041d58434813f33ec019c0331d3a027c69041078b52012a07fc0150ab903de00d8b6c81c70a7439085a90ad218941ae898281c3)))) (q (q (ReplayFast.packedGroup 6 0x1061fd8bff01fa075407c83c70ade32f464e8019178620c459c4023807e03e41ed81ed01fa15bc0698d5507f604ec089802302320e8c0db804f1bd900fe0488041007e02c46a1403f812201440148099178602440288041013a1934358803f03aa37ac6288255024a354c00086f90e9a02d419885971aa902d6080844f07a206b42bd409981220144020809d013102461fd809e80a30144020c041001a04940738d5280a302440288179013304940728d5281230dec0488cd5002a0dfc3288c51123e094c220809905620e7c5e1844f1aa10266066809902220a72028c0510082350a048c2b9016213346294041830605d41fd809100222f0c4fe85270b820f741fc80b500820e3205ac27f18b1010602088088123060c0ba8091016a014c5e340b5830605d405a4091830605d41fd83dd012215ac05a40e7830605d406a40e59a8603560298d54807f074417681cf040e35441bd86b31aa602c40148279007e035426d8bc681ab17b42e481c3178502c62588c5880cb005c03283cb1aa101965ff83f100ba1c3c70180b117fe0ec400c8c9d07fe04f403281ff13e502c66a680d51aa233544d880b081ab2ffc02e87171c2635345e185cd00523162068c20d0431033e1af80e8807b0d8401e40c79d7205d2042c639010902f62018174816f10dc111812902e901fe004807e809f005c00c804e816b04946a9403f807e127a058ca611aa502b61828cbd0b32062c30640ab84721622054c37106d207ec6fb40a5840a04fa037ce79013a33dc6a28bff07e235240528d2b03ba01bc36240a597fe35241f8809d01430ec40a286c4813b05e401482b8812f15c47004095888226d4224408f810a15a40a7814a811b20cc76987ee810b0234042856f192636ca046c17b010a006c0a0856d030602340478d9919da0dfc01089b8811f021400d808d010a006c0ad8410811b371c5b7839f089e100c5ee408582f602342b68d531a9a021462c80131cb102362b78d42810b15bc6a1856d1aa605ec0428d55021e074a042c0191a9a1044041c00916710206008812480f7003c20840739b9610446ea40398042007c01c406987e20af2033c66b1aa901162c0820b008901966aa824b19a901261108bff07e201247008d550ade020404f84c30a3501261108bff07e20ec42d28c59014a117c3a9822f0986049c1dd870f1c06355409e8a9103fe27cc64e404580162b3a01fc5ff03a100f62d1823a805300f42b9806d007e142427783e5009200fc273803d0ae600a4022801d04fe170c1ea82f108fd012601e857300da00fc28484e700ae00a4022804904fe032c084810d07a9012601e806d007e13bc2b980a8807f04bc033813305fa00f401f804900ca00a40ba807b007a01b40338573008a09fc236853b0a7202f410b89970b19019e01e857300da019c06780c90c161434152805702ce058c05a83711c810126097803d007e0124032c0cb059a01ca024c13305fa0bc4097803d0ae601b401480450a1a0124140846700ae0f9429c8908809300f4036850d00920dc413c886108de1534754403f825e00f40418066807b00a403d8aa7007a00fc2fd808500ca0f1c01e8049005205d4022803f00720c7c03d82d7045207546a58069098604bc068853913f208d42c54085807a00a401f8039063e01ec09b4069877228c43888d290dae34ba01fc03d003200fc0348891011901a6014807b00d200a40ba808f007e01ec01e8229008a0a0402a8ec90e3208d40b18019010a015c45280e50195023e01f808d81ca032201fc07b005205d401e8229025a04bc18f84dd09ce00fc064860b0216015c02a8719046a0216209858a807f04b418f807b005200fc034c37103f100fe01e802902ea0114096831f00f62ffc09784ef1a96139c26e84c305ae006404f828100aa3b2438c823300ae0fd41f08d3301fe2ccc0958d2a807b007401e83230052011428c803f01660f5413f847e807f0214097801709ba13bc024803d007e005c2ad80af105e01a4237841304f203cc04a4085802e021407380f4810b059c024803d010a079402b80b3015e11bc034827908261074079858a810b021400b803d0ab600fe014807b008a031c45083d5058500f600b802900f60074536837106d207e2014c049007a005c014812f02ca057c0e0803f03e6055440282750192182c36086bd08de020c2868068807f00a4099803d025e059400b815f05e20704024806d11c21fec073805504ea0282014c4e7007a005c01485550a0e00744174029805201b401e808f015a00fc02b860b04ea03540f08154805300f404780ad007e023400b850914ea00a41088df703cd023e01f808d007a005c034850901560f9201fc03d002e01242ab855b016602bc034801d082620bc01f846f01921b04486408d89de00f40978085811e242201fc067007a09d40aa81650326025201ec03f007a01a201fc08d003200fc2a5850901a100fe01f81f3011a1ae40428049014209d40aa80d5032604cc0968431067e011c11b83e4807b00fc0f9808d0032011400d819f0d720214024803d01960aec076846f0972035404e812d008e17846aa403f811a0064033806d0ae60a9446f803f0162032c0cc80d501da10c453a408d810a023405b85550ab6266c04b80d109de0f9204bc0b70ab6266c2aa8045021a03ac06481bb04a6) (q (ReplayFast.packedGroup 6 0x19c2d08007003e0144612840d1839014603086510c9a1c0436d801300fa36fc02885d7070604142208c770052029c672407d8ca2019c2d08007081a0fc4116841880cf38040038175003601f42b3856f1b66374c20680671b8101f6003815b00ee36ca030c00700361694030407581523aac1318d2d08e207dc1b188be80c3001c0ba806100ea150c023853c80eb001c00d8061000e05d403a856f090601f412e8b9880fb002c0018b0280eb0184003817502ae07a403e800700ea05d203ec061000e056c011853f02ea092c0c082e3003e04f4155829503fe130c24d8da080c305ec04380611b4201de003853302e90186043807d000e05d42998023084e358c6d786470e220004332864d0e9a1b0c0ef83cf00ee2694441845d0eba1dd403083b905ba0fbc27c821b0406133c39a86cc810f05ec03e8023010e35ac1188d7a810f05ec32686c300fa38042b385171b7a1174060893880fb001c0ba853317a6000437c807d073e16945f08381081a0f1c5318bd680fb001c00d8ad880a3006c003c17b00de004c6a9800719f609644cf8d5103ba192c4778064800f352c003853300a2350a003c01300de015c6a5800700fa14cc043811d0122350c2ed80648123354c05c825b012a030a043c651010e350c35b83b30459021e66a86470e220ee41e3881903aa350c03681c880fb001c29980091a85001e67d8d53000e09646f0806f0b6a0774093824b1aad015e02b817b196901d67008067823e0a3202cc17b1a95015e64e805719760f2c35b801b1621015e65880570ade19ac65f405782ea3272022c0270089004e033805700b201d4013817518b2166c009407580ae009c03e805700ea166c110817519ee21ec6a2407d80ae0164110802702ea0ae202bc3ff00ad01ee2c38c6e8027004c290405780ae019c03a822102ea027403d8175044201f469b864d0d6208840518d4510da314a03ec59b0a4101ee0ba8cfa80eb01bc0ba80231a6207a403382210046006c2bb801f0c8e1c446028d63080a35da033cd4b07fe05d202bc3ff0442049c033809f006601d403d8bff1a96015c15c801500b234da02bc22100fa26ec0ff80571aa901f664c8c9b05aa327a03dc2e30066027c1108bff1a960fc403d82b9193a204c0a484c30e3501ee1718649103237c40ee82b31c0101d6033803300df008c6984067803e0114093859b0442019c03780930a4a352a037c59b002a01bc01185231a9501be00a859b1a960e742cd84091aa1019e110806719ed015e22c8e0100ea1894460842100ae12142f54067844201140938067012634dc40c81dd1a89019e0118d2a809b0c640b64045844201640ba82b91a9605d41108d4308723542020c1431819008e0208ba100460114020802100ce0734090804c80cf01bc011806700820114102819d1bee0c7402a82f3050501be020804510c60136026804480d311ac243849880bb153c2ad8eba8047010400d806f02b6194438b8069003e008c6148dc1017a072402e406f80d214d4022406999260102033c04100420104022806700d206cc06482c710cd01a6020801b14da019e0228275009b029402040478ade0aba022c175008301040118d4b00d2021c0228091013a010403380231a961b1426185991cf20c1430780470269010602280910082019c0118d4b009a2cec03f878300dd013602080450046352c0268bff07e2019c02985370141011602280670ada024402080231a9632f40268bff044a0fc40c482770abe01ec05680231a960fc40488b37060a01f2056c0231a96010402280670ada32f40268bff07e20244112818904ee0c4c03dc55f178212f4567404d9cf20242022c0670ada32f4033804d012202b403d8044815b010403380910ada008c05884410eaa1d0c20d8e8501590246033875f0082019c0118d4b024e1e0c0488bff013e13ec46282ad10ed02460118091024d024e00b85368123019c3c180410046352c00b85370b95021e06a80668103231464e407b84ee0242020c0411a99019e0208d4d010233ec03d8d5300ce008c6a58cd51a8626c46a8407b80f6020404380678ade019a03dc0931aa601ec6a140b1831e130c70440938102024c0588bab0b9a2f042b7866b178d02c6040808703de2932043ce79013d0206040800d0022021c049c11d00cb019462c40878306008c09380231a9602046a98087109a171c23b84810e2637c40498d550102001c00a80231d160f641474093800e0b5c1808df50125021e0118d4b07da0fc45ff82130b1e18946aa40818306008c6a580810b96049a040c087060a29346a982a90101024e64c80191669023e2458093152102161e688790b25013e00a804e80cb2f0c0148cd4808335542d0804100ca008c2908d4a8103049469f40418082350a032c0411a8601040118d4b0012005402780519aaa019459c404f8a6e005c04f4041837e355402080231a96168462c875308be10ec06e8048808335540208d3b0442354c0408cfa80831684711402382f6008c0208d4c8047008c020c0bb011e05d2011c1bf004500fe2d18d54804734ec011803f078e03e46a18e1d197a021401f4023807e013c6a180230081013e027803f00a200fc0588d530d72173462c40b180f62f0a048c2250311013e01f804f012205a404cca610581024601f8051810a32f2027c6b71675) (ReplayFast.packedGroup 6 0x3404f826f1a86355442c82d703fa3542006c00d03b600fc42540138026006c0164013805a008401a802d02ea15bc5378013006e08e4536827b08fa112a01bc1750ade008c131826f00e900d60168175006a11b47064035805a00840038037005a05d42b78a6f035200d414385e10c5a05d45378095007309ec5364037800e00d401681750ade29bc01b82a31c96032c23288fb050e06f201bc007005a05d42b780350e86036423280370546123c0de4037800e00b40ba8315006a1d0c13f841d08ca15bc06c8a6f035200dc2478a6d0bc2162c0ba81a1061e3aaa01bc021005900d601681750a9a153c1d683150276004c410402d805a3554018ce3919f500b66aa8013178601bc0168d3b00a6181c6a9402d80de168c26040138052004c0ba8cd5005a352c0188175005e33ec2f18b38806300640098175005e005c5ff802d1a9600a40408cd4805f001c6a6402d87ba0e842e089fd0786036c4cd40138ade19ac6aa8029003e00840098c29089a37040038cef01be372a009c56f042229bc03b82a1042a18b405581a6800f00b401780070026047c6a580491a8500b60178031005a008c6aa8d311aa2168401a80e11a7500d601681dd008e205c24585ae806300bc6a8802f005a0054011807d006234c469d80338c9e0192018c5a9005e00b400a802310f634c2016c033005e350c0bd802f005a3164003809f005e2ffc6a5875f1aa600c46a84033800e00bc01980491a9500ce0038037013d00b6003809f002600bc0f4802d000e008c019834d08e60b5c08f8d4b006a04f44fa821c806b07a42618264806700d402381e9006500d60178d3a806310146f2894a805b00bc0374007805e3544003802f04923552003c02f1a8601f40038051006216a401a802f005a024c43d8baa805b01440164035805e0242019c02f00ad00b600b802c806300bc0188d36805b004c71c802f00b2001c017802d1a7a2f141308d44805b00bc00380331a6e00b4011802f1a56001c5e081df166e25742af829f006a314c03186470b7e334c38882d710de04ca01ac5a918ae019c7174033805e157c21c8031805e01f45df402d805e3522003c007002700bc6aa4007802e00bc0038e490272170401683c7020611040098575005e00744388047070a34da009c5a1000e05342698453005a04e42e08103049e18b42208e631c920f1c26f8017005e02240098565005e21c41c28d428027005c11f819b0069001e00b802f000e00743af8047002634ec0188c5700660e54057842b007a0552019c02f000e007402380131a7615bc08d826b18ae1684034829b047d004e00e8047005e352c2d08017006615d424e8013000e005c0178c5702aa08fc01ac36b04d6244a019c007005e352c00e85a1002e00ca009c007005e352c00e85a1002e004c019c0d1008e00bc69e8d370a921032009c007003a011c0178d4b0ebe168400b8575019e1272003c0130b42088400e8007043e00c400b80b3072900c624284511751001e0178006802700740098096805f007c02281a3003600e40188021006a004c019804501f600bc0208891032d00e600d8031006a008400985a10066011414b8039005e008c0338d3914fe140a022c01b0062008401a8013006601140d98608808b00d40198031034e08240228e63032a2182022c0310b42008401a8013005e00cc0d780390046065c73982a8807300c40108035002616840178029003600e421d801f006601340d780450082177c08b833b04c61cc2020c29701f6319201cc01f007210cc23b8033026200c40108035003600bc2d0802900ba011c1de81590096365c6c6805500b6010202ec01b0042011c0178b5280ab0084023802f057e303a026c36b03ea2182022c033036606c40aa8860807300c41138021006a004c2d0801f00bd00d600f80310042011c01a807d011d00d60198e010ade0084023802f1b0900c60178021008e366a017c09b053200bc0188247007100c6010802f02ea026c2d481a50526006c0338e2f003e135c14c825f00aa068c08380450ac2031c131823509660932017c175005e007c0a1402f80e20a9c017802101360a641498561006a05fc07182570c0a00c40308054806b006c0ae4031805e026c104841f018d00be0bd809b05320a4c13580550412038c0108153003e050c138801b04de045475e8247009a16a4715856f032a0c84306805d07520ff426a8a750b1601b418d8b7b03220234017803500620c9403c87b6813716a400f8ea304a200cc1338641012b007c019844b10fe0152048c0231a5601f45de408f97a2038c5e140878ebe05d203ec07d0042011c03e808701c6365c2d2800f12721034220809b1b19021e2d2807d001e1944380808702f6145c6e240878b4a003c49c840d0202110404d80f680fb35442d2800f12721034220809b1a95019e75a8e4080c30c7c0634007800e34ea02bc08f1aa9014600e8047800e0144165800702ea018400f806700a201f401482950b42011c02b80231ac6338c1718149005a36841f880870e3501f62d08e23003601ee0ad807a80ef112c0e2401388a6004a028c07702f6014403e8067000e05d46d083f10d8a021e26182aa80fb001c00f829480a3019c2d0800700c2007c028807d004635ac2068d7680a3019c0038061003e014403ec01b0b82040c481899a80a3))) (q (q (ReplayFast.packedGroup 5 0x56c328864d0e020e0c2208007004635c400ec6db014e000e00380090002000c0ad800d02ea00ac1cf801d17ba113c6e3401d800205d4004800302b6007420886510c2600d4016800700060024000815b02ea1944309803300e500d66df803384fa3a02016c00102ea0024001815b00561adc1e3841114c22e54676402b800e2dec5b7841114c22de200ec007003a0004004800302b600ac0168b6f00d62bba016c007073e01fc4ad80848057001c006800300122b6403f8bdc803b007c0004003803a003400480010046004c6718db316be358c5e980030c8e1c4401482d7086205446d08daf098613da014c00302ea060c2df892309e50076009801d004f36140008175002606e46d9401d800e0024000815b02ea003c00ac0b7037201ca007c00f000e00240068013077a366c6568b531b262f44015844f1b320cc42cb400d80020084006400f80420002006c009000205d40068369007100360068001010e05d40138029089600240118013002a05f40cb856703aa07cc0aa815d005a0d641838d7b0882003c00e4015800205d4011801304a609bc13a8307012a0a2c00a40278002021c014817506c20d8c0138361001229b2016c00705a6078c08b80cc801b00040ba875f0019003e0ad800f12b2296a007c8190ca20ef43d4400d800205d4014800d1a72003c0d981b10192009e129826f004e001c004800102b6008c009802d077a364c0628d98805b00b46538915191500b6003802d19d22c840158cec805b001c1bf89151ae1009e00080131b660b4c304400f800205d4014800d1a72008c009890d0192094c137800f034e0a2c53f8015802a00762818db2802b001c004800102b619244348df9195a022c6c9400f800205d400680c904ea34e40d28001042a0252006c007001200040ba802300263904107804310c638f416381d5034e078c0ff8d7b038e1b0c326815b1b65002600d8001805e004c6a18001001233ec26d8d50801300040098d43001e0052000c0131a86003469d802f0002002400ac0991aa9002605c800900ca2ce41bf82ac800301bc0068d3b005e2f0c00980b9002a350c009804f000100561718064800300a405c8001002a00cc0b540158822354c198859719ae0dfc650400181a6006400e8bff013e193400089a70396209436d81d903ae080412a8185048a0a44371803b1396271c36c400d9aaa004c6a1800d002a00b46a98083004d00b61118437025233ea013c411005d0056017800d002621dc016806e801b01bc00b800d004e027c0098d43005e355400a802d9c22168c20880e10661009e013826f1aaa035c01e8bc3050a06d2006c0170026) (ReplayFast.packedGroup 4 0x14d40058e2b1b35002e0058175000600046428005000e173429a864d09e61dec16b843119dd002e00f81750306001c000800b17da30a42e6891d0cd5002e0058175000e000463b8dc10b9a38e46d0400b82ea001c00180010016321403f8e3918dd002e1f88175000e000c00285cd10ca0f1c00580bf001305d401080088017000c00280070ca21ca42e683411c8e11043aa875f1b61002671c8cb0800f001c0178dcb02ea002471c8da68013001c001800118fa00bc6e580050ca21c040ba8183119a37244d085968007001c001800900362dba004c0090006000458181750b9a2d7c2b781768013006c001cb39002e2ce40118d310002316401785cd1a862a1c5418d5500122f0c005864d00060032004c00118b200bc2e68d431aaa0024008800d9c72027a004c00717fe00246a583f10002316401785cd1a86355436284c30c4a1e0c33583d90032142a004c00118b200bc2e68d43089a0f7400c8cfb0786327400888fc80071b0c358840b099616744f482b706160cb449f4001800e0024000800d02b605d400a800d0006003a006c0030026009a001c003001a00240008023002600745e98b5f1ac60b8c014401d801200040ba815b005600b41cf80090002056c0ba81830046193432880c50c26110400e834b066d00b61cf80090002)) (q (ReplayFast.packedGroup 2 0xe0048003000e35540008c590b9a350c0058d3b000a192433c864d0db619443b1800c801700142d18d5110f600c2004c003004a0004007807b02ea002c5308007002231bc6d88341001100463288007000224d4309400f82ea38e4005400d8682111c12d85d3048212b42d8400b82ea001c0008c850b9a) (ReplayFast.packedGroup 1 0x230002001c001806f1af631840ba85cd03061d6c3354003800e00040048c590b9a350c00187831aa5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24645 : (runProg 6 (evenMask 217) (s24645,get4 s24645 0) p24645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h5 h9 h35 h50 h51 h57 h67 h78 h99 h116 h118 h119 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u52 := (R u51 (R u49 (R u35 Z2578 35) 49) 51)
  have u55 := (R u51 (R u49 (R u35 Z2587 35) 49) 51)
  have u59 := (R u51 (R u49 (R u35 Z2589 35) 49) 51)
  have u19 := (R u51 (R u49 (R u35 Z2591 35) 49) 51)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s24645 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z4909 u78 78),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1162,Z6063,Z1162,Z1162⟩,⟨(R u48 Z2032 48),Z7108,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u125 Z3143 125)⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z5060 u78 78),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1355,(R Z6422 u19 19),Z1355,Z1355⟩,⟨(R u35 Z2204 35),(R (R (R Z7278 u52 52) u116 116) u118 118),(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3432⟩,⟨⟨Z587,Z5217,Z587,Z587⟩,⟨(R u125 Z1510 125),Z6757,(R u125 Z1510 125),(R u125 Z1510 125)⟩,⟨(R u48 Z2361 48),Z7504,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5460,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6881 u59 59),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u119 Z2822 119),Z7689,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3880⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4930,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1215 32),Z6138,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R (R Z7152 u52 52) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z365,(R Z5083 u78 78),Z365,Z365⟩,⟨Z1404,Z6503,Z1404,Z1404⟩,⟨(R u48 Z2249 48),(R (R Z7330 u19 19) u59 59),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3458⟩,⟨⟨Z622,Z5265,Z622,Z622⟩,⟨(R u96 Z1549 96),(R (R Z6787 u52 52) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7555 u52 52) u59 59) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3699⟩,⟨⟨(R u67 Z968 67),Z5658,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1844 u52 52),(R Z6933 u19 19),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2933 113),(R (R Z7742 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4953,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6192,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z7203,Z2136,Z2136⟩,Z3318⟩,⟨⟨Z478,(R Z5140 u78 78),Z478,Z478⟩,⟨(R u32 Z1432 32),(R (R (R Z6666 u52 52) u59 59) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),(R Z7389 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3522⟩,⟨⟨Z694,Z5306,Z694,Z694⟩,⟨(R u96 Z1601 96),Z6821,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2458 48),(R Z7590 u19 19),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3761⟩,⟨⟨Z1042,Z5963,Z1042,Z1042⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6961 u19 19),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2988,(R (R (R Z7806 u52 52) u59 59) u116 116),Z2988,Z2988⟩,Z4776⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4994,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1328,Z6312,Z1328,Z1328⟩,⟨Z2172,(R (R Z7232 u52 52) u116 116),Z2172,Z2172⟩,Z3351⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5186 u78 78),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1480,Z6731,Z1480,Z1480⟩,⟨(R u125 Z2333 125),Z7441,(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3566⟩,⟨⟨Z762,Z5422,Z762,Z762⟩,⟨(R u96 Z1644 96),(R Z6843 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),Z7645,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3848⟩,⟨⟨Z1114,Z6030,Z1114,Z1114⟩,⟨Z1963,(R (R (R Z7022 u52 52) u116 116) u118 118),Z1963,Z1963⟩,(R Z3050 u115 115),Z4810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4913 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u119 Z1181 119),(R (R Z6078 u52 52) u116 116),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2041 48),Z7115,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u125 (R Z3153 u117 117) 125)⟩,⟨⟨Z335,(R Z5064 u78 78),Z335,Z335⟩,⟨Z1359,(R (R (R Z6428 u19 19) u52 52) u116 116),Z1359,Z1359⟩,⟨Z2228,Z7293,Z2228,Z2228⟩,Z3437⟩,⟨⟨Z593,Z5236,Z593,Z593⟩,⟨Z1519,Z6764,Z1519,Z1519⟩,⟨(R u112 Z2376 112),(R Z7510 u59 59),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3656⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5469,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1750,(R Z6896 u118 118),Z1750,Z1750⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7695 u59 59),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3885⟩⟩,⟨⟨⟨Z153,Z4934,Z153,Z153⟩,⟨(R u96 Z1229 96),Z6158,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,(R (R (R Z7161 u52 52) u59 59) u116 116),Z2084,Z2084⟩,(R u125 (R u119 Z3252 119) 125)⟩,⟨⟨Z378,(R Z5093 u78 78),Z378,Z378⟩,⟨Z1409,Z6542,Z1409,Z1409⟩,⟨(R u48 Z2259 48),(R Z7338 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3464⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5270,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1572,Z6796,Z1572,Z1572⟩,⟨(R u112 Z2428 112),(R Z7567 u19 19),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3706⟩,⟨⟨Z989,Z5714,Z989,Z989⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6944 u59 59),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u113 Z2939 113),(R Z7749 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4757 u78 78)⟩⟩,⟨⟨⟨Z185,Z4959,Z185,Z185⟩,⟨Z1287,Z6204,Z1287,Z1287⟩,⟨Z2156,(R (R Z7209 u52 52) u116 116),Z2156,Z2156⟩,Z3323⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),(R Z5144 u78 78),(R (R (R Z506 u66 66) u73 73) u78 78),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨(R u96 Z1446 96),Z6715,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2313,Z7401,Z2313,Z2313⟩,Z3531⟩,⟨⟨Z735,Z5342,Z735,Z735⟩,⟨(R u96 Z1606 96),Z6826,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),(R (R Z7595 u19 19) u59 59),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3810⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z5978 u19 19),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1925,Z6972,Z1925,Z1925⟩,⟨Z2995,(R (R Z7820 u52 52) u116 116),Z2995,Z2995⟩,Z4790⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z5013,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨Z1336,(R Z6342 u59 59),Z1336,Z1336⟩,⟨Z2179,Z7240,Z2179,Z2179⟩,Z3382⟩,⟨⟨Z545,Z5197,Z545,Z545⟩,⟨Z1497,Z6738,Z1497,Z1497⟩,⟨(R u125 Z2338 125),(R (R Z7468 u52 52) u116 116),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3613⟩,⟨⟨Z771,Z5433,Z771,Z771⟩,⟨(R u96 Z1648 96),(R Z6858 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7660,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3859⟩,⟨⟨Z1122,Z6038,Z1122,Z1122⟩,⟨(R Z1974 u118 118),(R Z7034 u59 59),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3077 u52 52) u59 59),Z4840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4922,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u119 Z1189 119),Z6110,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2050 48),(R Z7123 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3158⟩,⟨⟨(R u67 Z345 67),(R Z5068 u78 78),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R (R Z1385 u19 19) u59 59),Z6464,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2238,(R Z7307 u19 19),Z2238,Z2238⟩,Z3446⟩,⟨⟨Z607,Z5248,Z607,Z607⟩,⟨(R u32 Z1523 32),(R (R Z6773 u52 52) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),(R Z7526 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3665⟩,⟨⟨Z922,Z5499,Z922,Z922⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6904 u19 19),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7709,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z4736⟩⟩,⟨⟨⟨Z159,Z4940,Z159,Z159⟩,⟨(R u96 Z1238 96),Z6176,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7188,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z391,(R Z5105 u78 78),Z391,Z391⟩,⟨(R u32 Z1418 32),Z6602,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2273 112),(R (R Z7356 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3495⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z5277,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u32 Z1576 32),(R Z6804 u59 59),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7572 u19 19) u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3719⟩,⟨⟨Z1016,Z5744,Z1016,Z1016⟩,⟨Z1871,Z6949,Z1871,Z1871⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7756 u52 52) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,(R Z4763 u78 78)⟩⟩,⟨⟨⟨Z247,Z4969,Z247,Z247⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z6214 u118 118),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2164,(R Z7216 u19 19),Z2164,Z2164⟩,Z3327⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R Z5154 u78 78),(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨(R u96 Z1456 96),Z6719,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2319 u61 61),Z7408,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3542⟩,⟨⟨Z739,Z5363,Z739,Z739⟩,⟨(R u32 Z1628 32),Z6832,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2475 112),(R (R (R (R Z7618 u19 19) u52 52) u116 116) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3823⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5987,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1943,(R (R Z6986 u52 52) u116 116),Z1943,Z1943⟩,⟨Z3028,(R (R (R Z7834 u52 52) u116 116) u118 118),Z3028,Z3028⟩,Z4801⟩⟩,⟨⟨⟨Z300,Z5030,Z300,Z300⟩,⟨Z1342,Z6362,Z1342,Z1342⟩,⟨Z2184,(R Z7252 u118 118),Z2184,Z2184⟩,Z3394⟩,⟨⟨(R u67 Z556 67),Z5205,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u125 Z1502 125),(R Z6743 u118 118),(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2343,(R Z7480 u118 118),Z2343,Z2343⟩,Z3617⟩,⟨⟨Z775,Z5437,Z775,Z775⟩,⟨(R u96 Z1652 96),(R Z6864 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2574 u116 116) u118 118),(R (R Z7667 u52 52) u116 116),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩,Z3863⟩,⟨⟨Z1129,Z6046,Z1129,Z1129⟩,⟨(R u35 Z1990 35),(R (R Z7062 u52 52) u116 116),(R u35 Z1990 35),(R u35 Z1990 35)⟩,Z3101,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4926,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1206 32),Z6125,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),Z7134,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u125 Z3191 125)⟩,⟨⟨Z354,(R Z5072 u78 78),Z354,Z354⟩,⟨Z1397,(R Z6474 u118 118),Z1397,Z1397⟩,⟨Z2242,(R Z7321 u19 19),Z2242,Z2242⟩,Z3452⟩,⟨⟨Z616,Z5261,Z616,Z616⟩,⟨(R u32 Z1533 32),Z6781,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R (R Z7546 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3672⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5544,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u51 (R u35 Z1782 35) 51),(R (R Z6911 u52 52) u116 116),(R u51 (R u35 Z1782 35) 51),(R u51 (R u35 Z1782 35) 51)⟩,⟨(R u125 (R u113 Z2924 113) 125),(R (R Z7720 u52 52) u116 116),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩,Z4743⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4946,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1245 96),(R Z6184 u19 19),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7195,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z459,(R Z5127 u78 78),Z459,Z459⟩,⟨(R u32 Z1425 32),(R Z6633 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2280 112),Z7374,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3515⟩,⟨⟨Z678,Z5298,Z678,Z678⟩,⟨(R u32 Z1580 32),(R (R (R Z6812 u19 19) u52 52) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2436 112),(R Z7580 u19 19),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3756⟩,⟨⟨Z1036,Z5883,Z1036,Z1036⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6956,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2982,(R Z7798 u118 118),Z2982,Z2982⟩,Z4769⟩⟩,⟨⟨⟨Z262,Z4978,Z262,Z262⟩,⟨Z1316,(R (R Z6272 u52 52) u116 116),Z1316,Z1316⟩,⟨Z2168,(R (R (R Z7221 u19 19) u52 52) u116 116),Z2168,Z2168⟩,Z3335⟩,⟨⟨Z522,(R Z5173 u78 78),Z522,Z522⟩,⟨Z1472,(R (R Z6725 u52 52) u116 116),Z1472,Z1472⟩,⟨(R u125 Z2329 125),(R (R Z7428 u52 52) u116 116),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3559⟩,⟨⟨Z747,Z5379,Z747,Z747⟩,⟨(R u32 Z1638 32),(R Z6837 u59 59),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2480 112),Z7633,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3831⟩,⟨⟨Z1100,Z5999,Z1100,Z1100⟩,⟨Z1954,(R Z7011 u118 118),Z1954,Z1954⟩,Z3044,Z4805⟩⟩,⟨⟨⟨Z320,Z5055,Z320,Z320⟩,⟨Z1349,(R (R Z6378 u52 52) u116 116),Z1349,Z1349⟩,⟨(R u35 Z2191 35),(R Z7267 u118 118),(R u35 Z2191 35),(R u35 Z2191 35)⟩,Z3417⟩,⟨⟨Z567,Z5211,Z567,Z567⟩,⟨Z1506,Z6750,Z1506,Z1506⟩,⟨(R u48 Z2351 48),(R Z7493 u19 19),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5442,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),(R (R Z6871 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7675 u52 52) u116 116),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3874⟩,⟨⟨(R Z1143 u118 118),Z6056,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u119 Z2017 119),Z7085,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u125 Z3134 125),(R Z4904 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z4910 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1173 u19 19) u55 55),Z6070,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R u48 Z2035 48),Z7111,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u125 Z3144 125)⟩,⟨⟨(R u67 Z331 67),(R Z5061 u78 78),(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1356,(R (R (R Z6425 u19 19) u52 52) u116 116),Z1356,Z1356⟩,⟨(R Z2212 u59 59),(R (R Z7280 u52 52) u116 116),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3433⟩,⟨⟨Z588,Z5225,Z588,Z588⟩,⟨(R u125 Z1511 125),(R (R Z6758 u52 52) u116 116),(R u125 Z1511 125),(R u125 Z1511 125)⟩,⟨(R u48 Z2363 48),Z7505,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3644⟩,⟨⟨Z883,Z5466,Z883,Z883⟩,⟨(R (R Z1736 u33 33) u50 50),Z6887,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u119 Z2823 119),Z7690,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3881⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z4931,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R u32 Z1218 32),Z6142,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R Z7153 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z366,(R Z5089 u78 78),Z366,Z366⟩,⟨Z1406,Z6504,Z1406,Z1406⟩,⟨(R u48 Z2253 48),Z7335,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3460⟩,⟨⟨Z628,Z5266,Z628,Z628⟩,⟨(R u96 Z1556 96),(R Z6788 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),(R Z7558 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3701⟩,⟨⟨(R u67 Z970 67),Z5666,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1857,Z6934,Z1857,Z1857⟩,⟨(R u113 Z2934 113),(R Z7743 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4956,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6194,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2144,Z7204,Z2144,Z2144⟩,Z3319⟩,⟨⟨(R Z483 u9 9),(R Z5141 u78 78),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1440 96),(R (R (R Z6668 u52 52) u59 59) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R Z7395 u59 59),Z2295,Z2295⟩,Z3524⟩,⟨⟨Z695,Z5314,Z695,Z695⟩,⟨(R u96 Z1602 96),Z6822,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z7591 u19 19) u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3762⟩,⟨⟨Z1044,Z5970,Z1044,Z1044⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z6965 u19 19) u52 52) u116 116),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2989,(R Z7809 u118 118),Z2989,Z2989⟩,Z4778⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5002,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1332,Z6322,Z1332,Z1332⟩,⟨Z2176,(R Z7233 u118 118),Z2176,Z2176⟩,Z3352⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5194,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1483,Z6734,Z1483,Z1483⟩,⟨Z2334,(R (R Z7447 u52 52) u116 116),Z2334,Z2334⟩,Z3572⟩,⟨⟨Z763,Z5423,Z763,Z763⟩,⟨(R u96 Z1645 96),(R Z6846 u59 59),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),(R (R Z7646 u52 52) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3849⟩,⟨⟨Z1116,Z6034,Z1116,Z1116⟩,⟨Z1968,(R (R Z7024 u52 52) u116 116),Z1968,Z1968⟩,(R Z3051 u115 115),Z4812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4915 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1185,(R Z6082 u118 118),Z1185,Z1185⟩,⟨(R u48 Z2045 48),(R Z7116 u59 59),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z336,(R Z5065 u78 78),Z336,Z336⟩,⟨Z1360,(R (R Z6442 u19 19) u59 59),Z1360,Z1360⟩,⟨Z2231,(R (R Z7301 u52 52) u116 116),Z2231,Z2231⟩,Z3439⟩,⟨⟨Z594,Z5241,Z594,Z594⟩,⟨(R u32 Z1520 32),Z6765,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2377 112),(R (R Z7516 u52 52) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3658⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5470,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1755,(R Z6899 u59 59),Z1755,Z1755⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7705,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z3886⟩⟩,⟨⟨⟨Z154,Z4935,Z154,Z154⟩,⟨(R u96 Z1232 96),(R Z6162 u59 59),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7164 u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u119 Z3254 119)⟩,⟨⟨Z379,(R Z5094 u78 78),Z379,Z379⟩,⟨Z1411,(R Z6550 u118 118),Z1411,Z1411⟩,⟨(R u48 Z2260 48),Z7343,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3465⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5271,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z6798,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),(R Z7568 u19 19),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3708⟩,⟨⟨Z1003,Z5720,Z1003,Z1003⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6946 u19 19),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2946,Z7751,Z2946,Z2946⟩,(R Z4759 u78 78)⟩⟩,⟨⟨⟨Z186,Z4966,Z186,Z186⟩,⟨(R (R Z1301 u73 73) u81 81),Z6206,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2158,(R Z7210 u118 118),Z2158,Z2158⟩,Z3324⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),(R Z5145 u78 78),(R (R (R Z507 u66 66) u73 73) u78 78),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨(R u96 Z1450 96),Z6716,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2316 u61 61),Z7404,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3536⟩,⟨⟨Z736,Z5344,Z736,Z736⟩,⟨(R u96 Z1607 96),(R Z6827 u59 59),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7606 u19 19) u52 52) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3813⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z5979 u19 19),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1930,Z6975,Z1930,Z1930⟩,⟨Z2996,(R (R (R Z7821 u52 52) u59 59) u116 116),Z2996,Z2996⟩,Z4791⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5015,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1338,(R Z6350 u19 19),Z1338,Z1338⟩,⟨Z2180,(R Z7243 u118 118),Z2180,Z2180⟩,Z3384⟩,⟨⟨(R u67 Z546 67),Z5198,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1498,Z6740,Z1498,Z1498⟩,⟨Z2339,(R (R (R Z7474 u52 52) u116 116) u118 118),Z2339,Z2339⟩,Z3614⟩,⟨⟨Z772,Z5434,Z772,Z772⟩,⟨(R u96 Z1649 96),Z6860,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2556 113),(R (R Z7661 u52 52) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3860⟩,⟨⟨Z1124,Z6042,Z1124,Z1124⟩,⟨(R Z1976 u118 118),Z7039,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3081,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4923,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u119 Z1190 119),Z6114,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u112 Z2058 112),Z7125,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3181 u61 61)⟩,⟨⟨Z346,(R Z5069 u78 78),Z346,Z346⟩,⟨Z1388,Z6466,Z1388,Z1388⟩,⟨(R Z2239 u99 99),Z7310,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3447⟩,⟨⟨Z612,Z5253,Z612,Z612⟩,⟨(R u32 Z1530 32),(R Z6774 u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2401,(R (R Z7540 u52 52) u116 116),Z2401,Z2401⟩,Z3666⟩,⟨⟨Z924,Z5503,Z924,Z924⟩,⟨(R (R Z1763 u66 66) u97 97),Z6905,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u119 Z2876 119),(R (R Z7712 u52 52) u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4737⟩⟩,⟨⟨⟨Z160,Z4941,Z160,Z160⟩,⟨(R u96 Z1241 96),Z6178,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R Z7189 u19 19),Z2110,Z2110⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z403,(R Z5106 u78 78),Z403,Z403⟩,⟨(R u32 Z1419 32),(R Z6610 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R Z7357 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3496⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z5280,(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨(R u32 Z1577 32),(R Z6806 u19 19),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2433 112),(R (R Z7573 u19 19) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3733⟩,⟨⟨Z1017,Z5745,Z1017,Z1017⟩,⟨Z1873,Z6952,Z1873,Z1873⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7757 u52 52) u59 59) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,(R Z4765 u78 78)⟩⟩,⟨⟨⟨Z258,Z4971,Z258,Z258⟩,⟨Z1307,(R Z6226 u59 59),Z1307,Z1307⟩,⟨Z2165,(R Z7217 u19 19),Z2165,Z2165⟩,Z3328⟩,⟨⟨Z512,(R Z5156 u78 78),Z512,Z512⟩,⟨(R u96 Z1457 96),Z6721,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,(R Z7413 u19 19),Z2326,Z2326⟩,Z3553⟩,⟨⟨Z740,Z5368,Z740,Z740⟩,⟨(R u32 Z1629 32),(R (R Z6833 u52 52) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2476 112),(R (R (R Z7620 u19 19) u52 52) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3827⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5990,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1946,(R (R Z6995 u52 52) u116 116),Z1946,Z1946⟩,⟨Z3031,(R (R (R (R Z7835 u52 52) u59 59) u116 116) u118 118),Z3031,Z3031⟩,Z4802⟩⟩,⟨⟨⟨Z308,Z5031,Z308,Z308⟩,⟨Z1343,Z6370,Z1343,Z1343⟩,⟨Z2185,Z7254,Z2185,Z2185⟩,Z3395⟩,⟨⟨(R u67 Z558 67),Z5206,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1503,Z6745,Z1503,Z1503⟩,⟨Z2348,(R (R Z7481 u59 59) u118 118),Z2348,Z2348⟩,Z3618⟩,⟨⟨Z777,Z5438,Z777,Z777⟩,⟨(R u96 Z1653 96),Z6866,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2749,(R Z7668 u118 118),Z2749,Z2749⟩,Z3864⟩,⟨⟨Z1133,Z6048,Z1133,Z1133⟩,⟨(R u119 Z2006 119),(R Z7063 u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R Z3103 u116 116),Z4870⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4927,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1209 32),Z6126,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z7135 u59 59),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u125 Z3194 125)⟩,⟨⟨Z356,(R Z5077 u78 78),Z356,Z356⟩,⟨Z1399,Z6494,Z1399,Z1399⟩,⟨(R u48 Z2243 48),(R Z7322 u19 19),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3454⟩,⟨⟨Z617,Z5262,Z617,Z617⟩,⟨(R u32 Z1535 32),Z6783,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),(R Z7547 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3675⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5548,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),(R Z6912 u118 118),(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u113 Z2927 113),(R (R (R Z7721 u52 52) u59 59) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4745⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4947,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1247 96),Z6186,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7197 u118 118),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z471,(R Z5128 u78 78),Z471,Z471⟩,⟨(R u32 Z1426 32),(R Z6634 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7383 u52 52) u116 116) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3517⟩,⟨⟨Z680,Z5303,Z680,Z680⟩,⟨(R u32 Z1582 32),(R (R Z6816 u19 19) u59 59),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2437 112),(R (R (R Z7582 u19 19) u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3758⟩,⟨⟨(R Z1037 u116 116),Z5887,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6957 u59 59),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2984,Z7800,Z2984,Z2984⟩,Z4773⟩⟩,⟨⟨⟨Z263,Z4981,Z263,Z263⟩,⟨Z1317,Z6294,Z1317,Z1317⟩,⟨Z2169,(R Z7224 u19 19),Z2169,Z2169⟩,Z3337⟩,⟨⟨Z531,(R Z5183 u78 78),Z531,Z531⟩,⟨Z1474,(R Z6726 u118 118),Z1474,Z1474⟩,⟨Z2330,(R Z7429 u118 118),Z2330,Z2330⟩,Z3560⟩,⟨⟨Z748,Z5394,Z748,Z748⟩,⟨(R u32 Z1640 32),Z6840,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2481 112),Z7635,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3832⟩,⟨⟨Z1101,Z6002,Z1101,Z1101⟩,⟨Z1955,Z7013,Z1955,Z1955⟩,(R Z3046 u115 115),Z4807⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z5057 u78 78),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1350,(R Z6402 u19 19),Z1350,Z1350⟩,⟨Z2193,Z7269,Z2193,Z2193⟩,Z3422⟩,⟨⟨Z568,Z5212,Z568,Z568⟩,⟨(R u125 Z1507 125),(R Z6751 u19 19),(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u48 Z2352 48),(R (R (R Z7495 u19 19) u52 52) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3635⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5454,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1712,(R (R (R Z6872 u52 52) u59 59) u116 116),Z1712,Z1712⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7676 u52 52) u59 59) u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3875⟩,⟨⟨(R Z1145 u118 118),Z6058,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u119 Z2019 119),(R (R Z7089 u52 52) u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u125 Z3135 125),(R Z4905 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R Z4911 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1175,Z6074,Z1175,Z1175⟩,⟨(R u48 Z2038 48),(R (R Z7112 u52 52) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u125 Z3147 125)⟩,⟨⟨(R u67 Z333 67),(R Z5062 u78 78),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1357,(R (R (R Z6426 u19 19) u52 52) u116 116),Z1357,Z1357⟩,⟨Z2218,(R (R (R Z7281 u52 52) u59 59) u116 116),Z2218,Z2218⟩,Z3434⟩,⟨⟨Z590,Z5226,Z590,Z590⟩,⟨(R u125 Z1512 125),Z6761,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u48 Z2364 48),(R (R Z7506 u52 52) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3649⟩,⟨⟨Z894,Z5467,Z894,Z894⟩,⟨(R (R Z1737 u33 33) u50 50),Z6889,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u119 Z2833 119),(R (R Z7691 u52 52) u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4932,Z141,Z141⟩,⟨(R u32 Z1219 32),(R (R Z6146 u52 52) u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R (R (R Z7158 u52 52) u116 116) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u125 (R u119 Z3248 119) 125)⟩,⟨⟨Z375,(R Z5091 u78 78),Z375,Z375⟩,⟨Z1407,Z6538,Z1407,Z1407⟩,⟨(R u48 Z2254 48),Z7336,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3462⟩,⟨⟨Z634,Z5267,Z634,Z634⟩,⟨(R u96 Z1558 96),(R Z6793 u19 19),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R (R Z7559 u59 59) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3703⟩,⟨⟨(R u67 Z979 67),Z5710,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1859,Z6936,Z1859,Z1859⟩,⟨(R u125 (R u113 Z2936 113) 125),Z7745,(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩,(R Z4755 u78 78)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4957,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6196,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z7205,Z2145,Z2145⟩,Z3320⟩,⟨⟨(R Z484 u9 9),(R Z5142 u78 78),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1444 96),Z6713,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2302,(R Z7398 u19 19),Z2302,Z2302⟩,Z3525⟩,⟨⟨Z697,Z5330,Z697,Z697⟩,⟨(R u96 Z1603 96),(R (R Z6823 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2463 48),(R (R Z7592 u19 19) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3763⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5974,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6966 u19 19) u118 118),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2990,(R (R Z7810 u59 59) u118 118),Z2990,Z2990⟩,Z4779⟩⟩,⟨⟨⟨Z289,Z5004,Z289,Z289⟩,⟨Z1333,Z6324,Z1333,Z1333⟩,⟨Z2177,Z7235,Z2177,Z2177⟩,Z3372⟩,⟨⟨(R u67 Z543 67),Z5195,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R Z1488 u61 61),Z6736,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u125 Z2335 125),(R (R Z7462 u52 52) u116 116),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3579⟩,⟨⟨Z764,Z5431,Z764,Z764⟩,⟨(R u96 Z1646 96),Z6856,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),(R Z7647 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3854⟩,⟨⟨Z1119,Z6035,Z1119,Z1119⟩,⟨(R Z1971 u118 118),(R Z7028 u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3052,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4916 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1186,(R Z6094 u59 59),Z1186,Z1186⟩,⟨(R u48 Z2047 48),Z7118,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u125 (R Z3156 u117 117) 125)⟩,⟨⟨(R u67 Z343 67),(R Z5066 u78 78),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1363,Z6454,Z1363,Z1363⟩,⟨(R Z2236 u99 99),(R Z7302 u118 118),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3443⟩,⟨⟨Z595,Z5242,Z595,Z595⟩,⟨(R u32 Z1521 32),Z6767,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),Z7523,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3661⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5473,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6902,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7706 u52 52) u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,(R Z4733 u78 78)⟩⟩,⟨⟨⟨Z156,Z4938,Z156,Z156⟩,⟨(R u96 Z1235 96),Z6174,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7185,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u119 Z3255 119)⟩,⟨⟨Z382,(R Z5101 u78 78),Z382,Z382⟩,⟨Z1413,(R Z6551 u118 118),Z1413,Z1413⟩,⟨(R u48 Z2261 48),(R (R Z7347 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3467⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z5272,(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨(R u32 Z1574 32),Z6799,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2430 112),(R Z7570 u19 19),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3710⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5733,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R (R Z1869 u99 99) u116 116),Z6947,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2958,(R Z7752 u59 59),Z2958,Z2958⟩,(R Z4760 u78 78)⟩⟩,⟨⟨⟨Z187,Z4967,Z187,Z187⟩,⟨(R (R Z1304 u73 73) u81 81),Z6208,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2159,(R Z7213 u59 59),Z2159,Z2159⟩,Z3325⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z5146 u78 78),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),Z6717,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2317,(R (R Z7405 u52 52) u116 116),Z2317,Z2317⟩,Z3538⟩,⟨⟨Z737,Z5351,Z737,Z737⟩,⟨(R u96 Z1608 96),Z6829,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7612 u19 19) u52 52) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3816⟩,⟨⟨Z1070,Z5983,Z1070,Z1070⟩,⟨Z1931,(R (R Z6976 u52 52) u116 116),Z1931,Z1931⟩,⟨Z2997,(R Z7824 u118 118),Z2997,Z2997⟩,Z4799⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z5018,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨Z1339,Z6354,Z1339,Z1339⟩,⟨Z2182,Z7249,Z2182,Z2182⟩,Z3385⟩,⟨⟨(R u67 Z547 67),Z5200,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1500,Z6741,Z1500,Z1500⟩,⟨(R u125 Z2340 125),(R (R Z7476 u52 52) u116 116),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3615⟩,⟨⟨Z773,Z5435,Z773,Z773⟩,⟨(R u96 Z1650 96),(R Z6861 u59 59),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2557 113),(R Z7662 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3861⟩,⟨⟨Z1126,Z6043,Z1126,Z1126⟩,⟨Z1977,(R (R Z7047 u52 52) u116 116),Z1977,Z1977⟩,Z3082,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4924,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u119 Z1192 119),(R Z6118 u19 19),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2061 112),(R (R Z7131 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3182 u61 61)⟩,⟨⟨(R Z350 u69 69),(R Z5070 u78 78),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1390,Z6467,Z1390,Z1390⟩,⟨(R Z2240 u99 99),(R (R Z7314 u52 52) u116 116),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3449⟩,⟨⟨Z613,Z5258,Z613,Z613⟩,⟨(R u32 Z1531 32),Z6776,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2402 48),(R Z7541 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3668⟩,⟨⟨Z927,Z5537,Z927,Z927⟩,⟨(R u35 Z1770 35),Z6906,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7713 u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z4739⟩⟩,⟨⟨⟨Z161,Z4942,Z161,Z161⟩,⟨(R u96 Z1242 96),Z6180,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2115,Z7192,Z2115,Z2115⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z404,(R Z5107 u78 78),Z404,Z404⟩,⟨(R u32 Z1420 32),(R Z6622 u59 59),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),(R (R Z7371 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3510⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5287,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),(R Z6807 u19 19),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),(R (R Z7576 u19 19) u59 59),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3735⟩,⟨⟨Z1027,Z5746,Z1027,Z1027⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6953 u52 52) u116 116),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2978,(R Z7760 u118 118),Z2978,Z2978⟩,(R Z4767 u78 78)⟩⟩,⟨⟨⟨Z260,Z4974,Z260,Z260⟩,⟨Z1309,Z6254,Z1309,Z1309⟩,⟨Z2166,(R Z7219 u19 19),Z2166,Z2166⟩,Z3331⟩,⟨⟨Z518,(R Z5157 u78 78),Z518,Z518⟩,⟨(R u96 Z1458 96),Z6723,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u125 Z2327 125),(R (R (R Z7417 u19 19) u52 52) u116 116),(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3555⟩,⟨⟨Z741,Z5374,Z741,Z741⟩,⟨(R u32 Z1632 32),(R Z6834 u118 118),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2477 112),(R (R (R (R Z7621 u19 19) u52 52) u59 59) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3829⟩,⟨⟨Z1095,Z5997,Z1095,Z1095⟩,⟨Z1948,(R Z6999 u59 59),Z1948,Z1948⟩,⟨Z3032,(R (R (R Z7840 u52 52) u59 59) u116 116),Z3032,Z3032⟩,Z4803⟩⟩,⟨⟨⟨Z309,Z5033,Z309,Z309⟩,⟨Z1347,Z6371,Z1347,Z1347⟩,⟨Z2188,Z7265,Z2188,Z2188⟩,Z3397⟩,⟨⟨(R Z561 u73 73),Z5208,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1504,Z6748,Z1504,Z1504⟩,⟨(R u48 Z2349 48),(R Z7489 u19 19),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5439,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),(R Z6867 u59 59),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2750,Z7670,Z2750,Z2750⟩,Z3866⟩,⟨⟨Z1138,(R Z6050 u19 19),Z1138,Z1138⟩,⟨Z2007,(R (R Z7076 u52 52) u116 116),Z2007,Z2007⟩,(R Z3104 u116 116),Z4873⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4928,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1210 32),Z6127,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R (R Z7146 u52 52) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3210 u118 118)⟩,⟨⟨Z359,(R Z5078 u78 78),Z359,Z359⟩,⟨Z1401,Z6501,Z1401,Z1401⟩,⟨(R u48 Z2247 48),(R (R (R Z7326 u19 19) u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3455⟩,⟨⟨Z618,Z5263,Z618,Z618⟩,⟨(R u96 Z1546 96),Z6785,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2406 48),Z7549,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3679⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5549,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1818,(R Z6915 u59 59),Z1818,Z1818⟩,⟨(R u113 Z2928 113),(R Z7724 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4951,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1254,Z6188,Z1254,Z1254⟩,⟨(R (R Z2134 u73 73) u97 97),Z7199,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z472,(R Z5132 u78 78),Z472,Z472⟩,⟨(R u32 Z1430 32),(R Z6635 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2285 112),(R (R Z7385 u52 52) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3519⟩,⟨⟨Z692,Z5304,Z692,Z692⟩,⟨(R u96 Z1599 96),Z6818,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2456 48),(R (R Z7583 u19 19) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3759⟩,⟨⟨(R Z1040 u116 116),Z5954,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1899,(R Z6959 u19 19),Z1899,Z1899⟩,⟨Z2985,(R (R (R Z7803 u52 52) u116 116) u118 118),Z2985,Z2985⟩,Z4774⟩⟩,⟨⟨⟨Z265,Z4983,Z265,Z265⟩,⟨Z1325,Z6296,Z1325,Z1325⟩,⟨Z2170,Z7228,Z2170,Z2170⟩,Z3339⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z5184 u78 78),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1477,Z6728,Z1477,Z1477⟩,⟨(R u125 Z2331 125),Z7431,(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3561⟩,⟨⟨Z749,Z5416,Z749,Z749⟩,⟨(R u32 Z1642 32),Z6841,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),(R (R Z7637 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3842⟩,⟨⟨Z1102,(R (R Z6006 u52 52) u116 116),Z1102,Z1102⟩,⟨Z1957,(R (R Z7016 u52 52) u116 116),Z1957,Z1957⟩,(R Z3047 u115 115),Z4808⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z5058 u78 78),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1353,(R Z6410 u19 19),Z1353,Z1353⟩,⟨(R u35 Z2198 35),(R (R Z7272 u52 52) u116 116),(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z3424⟩,⟨⟨Z569,Z5213,Z569,Z569⟩,⟨(R u125 Z1508 125),Z6753,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2359 48),(R (R Z7496 u19 19) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3637⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5455,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1723,(R Z6875 u118 118),Z1723,Z1723⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7679 u118 118),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3878⟩,⟨⟨(R Z1147 u118 118),Z6060,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2025 u99 99),(R Z7090 u118 118),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u125 Z3138 125),(R Z4906 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z4912 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u119 Z1178 119),Z6076,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u48 Z2039 48),(R Z7113 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u125 (R Z3152 u117 117) 125)⟩,⟨⟨Z334,(R Z5063 u78 78),Z334,Z334⟩,⟨Z1358,(R (R (R Z6427 u19 19) u52 52) u116 116),Z1358,Z1358⟩,⟨Z2227,(R Z7284 u118 118),Z2227,Z2227⟩,Z3436⟩,⟨⟨Z591,Z5230,Z591,Z591⟩,⟨Z1513,(R Z6762 u59 59),Z1513,Z1513⟩,⟨(R u112 Z2375 112),Z7509,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3651⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5468,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1749,Z6891,Z1749,Z1749⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7692 u118 118),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3884⟩⟩,⟨⟨⟨Z152,Z4933,Z152,Z152⟩,⟨(R u32 Z1221 32),(R Z6150 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,(R (R Z7160 u52 52) u116 116),Z2083,Z2083⟩,(R u125 (R u119 Z3251 119) 125)⟩,⟨⟨Z377,(R Z5092 u78 78),Z377,Z377⟩,⟨Z1408,Z6539,Z1408,Z1408⟩,⟨(R u48 Z2255 48),(R (R Z7337 u52 52) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3463⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5269,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z6794,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2411 48),(R Z7564 u59 59),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3704⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5711,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1866 u99 99),(R Z6941 u118 118),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u125 (R u113 Z2937 113) 125),(R (R Z7748 u52 52) u116 116),(R u125 (R u113 Z2937 113) 125),(R u125 (R u113 Z2937 113) 125)⟩,(R Z4756 u78 78)⟩⟩,⟨⟨⟨Z184,Z4958,Z184,Z184⟩,⟨Z1281,Z6202,Z1281,Z1281⟩,⟨Z2146,Z7208,Z2146,Z2146⟩,Z3321⟩,⟨⟨Z501,(R Z5143 u78 78),Z501,Z501⟩,⟨(R u96 Z1445 96),Z6714,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2306,Z7399,Z2306,Z2306⟩,Z3528⟩,⟨⟨Z724,Z5340,Z724,Z724⟩,⟨(R u96 Z1604 96),(R Z6824 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2466 48),(R Z7594 u19 19),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3764⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z5977 u19 19),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1924,(R (R Z6969 u19 19) u59 59),Z1924,Z1924⟩,⟨Z2991,(R (R (R Z7818 u52 52) u116 116) u118 118),Z2991,Z2991⟩,Z4785⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z5007,(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨Z1335,(R (R Z6326 u52 52) u116 116),Z1335,Z1335⟩,⟨Z2178,Z7238,Z2178,Z2178⟩,Z3375⟩,⟨⟨Z544,Z5196,Z544,Z544⟩,⟨(R Z1489 u61 61),Z6737,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u125 Z2337 125),(R Z7463 u118 118),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3589⟩,⟨⟨Z765,Z5432,Z765,Z765⟩,⟨(R u96 Z1647 96),(R (R Z6857 u52 52) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2508 113),Z7649,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3858⟩,⟨⟨Z1121,Z6036,Z1121,Z1121⟩,⟨Z1972,(R (R Z7029 u59 59) u118 118),Z1972,Z1972⟩,(R Z3075 u59 59),Z4817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4921,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u119 Z1187 119),Z6102,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2048 48),(R (R Z7122 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u125 (R Z3157 u117 117) 125)⟩,⟨⟨(R u67 Z344 67),(R Z5067 u78 78),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1372,Z6462,Z1372,Z1372⟩,⟨(R Z2237 u99 99),Z7304,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3445⟩,⟨⟨Z605,Z5247,Z605,Z605⟩,⟨(R u32 Z1522 32),Z6769,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),(R (R Z7525 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3663⟩,⟨⟨Z920,Z5483,Z920,Z920⟩,⟨(R (R Z1761 u66 66) u97 97),Z6903,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7707 u118 118),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z4734⟩⟩,⟨⟨⟨Z158,Z4939,Z158,Z158⟩,⟨(R u96 Z1236 96),Z6175,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7186 u59 59),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z383,(R Z5104 u78 78),Z383,Z383⟩,⟨(R u32 Z1414 32),Z6558,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),(R Z7351 u59 59),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3488⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z5274,(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,⟨(R u32 Z1575 32),(R (R Z6800 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R Z7571 u19 19),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3715⟩,⟨⟨(R Z1015 u52 52),Z5743,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1870 u116 116),Z6948,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2959,(R (R (R Z7754 u52 52) u116 116) u118 118),Z2959,Z2959⟩,(R Z4762 u78 78)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4968,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1305 u73 73) u81 81),(R (R Z6210 u52 52) u116 116),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2162,(R Z7215 u19 19),Z2162,Z2162⟩,Z3326⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),(R Z5147 u78 78),(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨(R u96 Z1452 96),(R Z6718 u19 19),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2318 u61 61),(R Z7406 u118 118),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3540⟩,⟨⟨Z738,Z5353,Z738,Z738⟩,⟨Z1624,Z6831,Z1624,Z1624⟩,⟨(R u112 Z2474 112),(R Z7615 u19 19),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3817⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5985,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1934,Z6979,Z1934,Z1934⟩,⟨Z2998,(R Z7830 u59 59),Z2998,Z2998⟩,Z4800⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),Z5020,(R (R Z299 u66 66) u78 78),(R (R Z299 u66 66) u78 78)⟩,⟨Z1341,Z6356,Z1341,Z1341⟩,⟨Z2183,(R (R Z7251 u52 52) u116 116),Z2183,Z2183⟩,Z3393⟩,⟨⟨(R u67 Z555 67),Z5203,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u125 Z1501 125),(R (R Z6742 u52 52) u116 116),(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u125 Z2341 125),(R (R (R Z7477 u52 52) u59 59) u116 116),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3616⟩,⟨⟨Z774,Z5436,Z774,Z774⟩,⟨(R u96 Z1651 96),(R (R Z6863 u52 52) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2558 113),Z7664,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3862⟩,⟨⟨Z1127,Z6044,Z1127,Z1127⟩,⟨(R u35 Z1988 35),Z7056,(R u35 Z1988 35),(R u35 Z1988 35)⟩,Z3088,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4925,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1195,Z6122,Z1195,Z1195⟩,⟨(R u112 Z2064 112),(R Z7132 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u125 Z3190 125)⟩,⟨⟨Z353,(R Z5071 u78 78),Z353,Z353⟩,⟨Z1395,(R (R Z6469 u52 52) u116 116),Z1395,Z1395⟩,⟨(R Z2241 u99 99),(R Z7318 u59 59),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3451⟩,⟨⟨Z614,Z5259,Z614,Z614⟩,⟨(R u32 Z1532 32),Z6779,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),(R Z7544 u59 59),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3670⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5543,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u51 (R u35 Z1773 35) 51),Z6907,(R u51 (R u35 Z1773 35) 51),(R u51 (R u35 Z1773 35) 51)⟩,⟨(R u113 Z2921 113),(R (R (R Z7718 u52 52) u116 116) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4742⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4944,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1244 96),(R Z6182 u19 19),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2130 u97 97),Z7194,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z405,(R Z5122 u78 78),Z405,Z405⟩,⟨(R u32 Z1424 32),(R (R Z6630 u52 52) u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2279 112),(R Z7372 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3512⟩,⟨⟨Z676,Z5293,Z676,Z676⟩,⟨(R u32 Z1579 32),(R Z6808 u19 19),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2435 112),(R Z7578 u19 19),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3739⟩,⟨⟨Z1029,Z5879,Z1029,Z1029⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6954 u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2979,(R (R Z7797 u52 52) u116 116),Z2979,Z2979⟩,Z4768⟩⟩,⟨⟨⟨Z261,Z4976,Z261,Z261⟩,⟨Z1315,(R (R Z6270 u52 52) u116 116),Z1315,Z1315⟩,⟨Z2167,(R Z7220 u19 19),Z2167,Z2167⟩,Z3333⟩,⟨⟨Z519,(R Z5160 u78 78),Z519,Z519⟩,⟨Z1466,Z6724,Z1466,Z1466⟩,⟨Z2328,(R (R Z7421 u19 19) u59 59),Z2328,Z2328⟩,Z3557⟩,⟨⟨Z742,Z5375,Z742,Z742⟩,⟨(R u32 Z1636 32),Z6836,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2478 112),(R (R (R Z7625 u19 19) u59 59) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3830⟩,⟨⟨Z1096,Z5998,Z1096,Z1096⟩,⟨Z1951,(R (R Z7010 u52 52) u116 116),Z1951,Z1951⟩,⟨Z3035,(R (R Z7846 u59 59) u118 118),Z3035,Z3035⟩,Z4804⟩⟩,⟨⟨⟨Z310,Z5035,Z310,Z310⟩,⟨Z1348,Z6372,Z1348,Z1348⟩,⟨Z2189,(R (R Z7266 u52 52) u116 116),Z2189,Z2189⟩,Z3399⟩,⟨⟨Z565,Z5209,Z565,Z565⟩,⟨(R u125 Z1505 125),Z6749,(R u125 Z1505 125),(R u125 Z1505 125)⟩,⟨(R u48 Z2350 48),(R Z7491 u19 19),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5440,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),(R (R (R Z6869 u52 52) u116 116) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2754,(R (R (R Z7673 u52 52) u116 116) u118 118),Z2754,Z2754⟩,Z3868⟩,⟨⟨Z1142,Z6054,Z1142,Z1142⟩,⟨(R u119 Z2013 119),Z7083,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u125 Z3132 125),Z4875⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4929,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1212 32),Z6130,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R Z7147 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R (R Z3233 u55 55) u59 59) u61 61)⟩,⟨⟨Z360,(R Z5080 u78 78),Z360,Z360⟩,⟨Z1402,Z6502,Z1402,Z1402⟩,⟨(R u48 Z2248 48),(R (R Z7327 u19 19) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3456⟩,⟨⟨Z621,Z5264,Z621,Z621⟩,⟨(R u96 Z1547 96),Z6786,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7552 u52 52) u116 116) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3697⟩,⟨⟨Z967,Z5603,Z967,Z967⟩,⟨(R u35 Z1822 35),Z6932,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u125 (R u113 Z2930 113) 125),Z7741,(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4952,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1255,Z6190,Z1255,Z1255⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7202 u19 19),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3317⟩,⟨⟨Z475,(R Z5138 u78 78),Z475,Z475⟩,⟨(R u32 Z1431 32),(R Z6646 u59 59),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z7386 u52 52) u59 59) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3521⟩,⟨⟨Z693,Z5305,Z693,Z693⟩,⟨(R u96 Z1600 96),Z6819,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2457 48),(R (R Z7586 u19 19) u59 59),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3760⟩,⟨⟨(R Z1041 u116 116),Z5962,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6960 u19 19),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2987,(R (R Z7805 u52 52) u116 116),Z2987,Z2987⟩,Z4775⟩⟩,⟨⟨⟨Z267,Z4992,Z267,Z267⟩,⟨Z1327,Z6310,Z1327,Z1327⟩,⟨Z2171,Z7230,Z2171,Z2171⟩,Z3341⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z5185 u78 78),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1478,(R Z6729 u59 59),Z1478,Z1478⟩,⟨Z2332,(R (R Z7438 u52 52) u116 116),Z2332,Z2332⟩,Z3564⟩,⟨⟨Z761,Z5418,Z761,Z761⟩,⟨(R u96 Z1643 96),(R (R Z6842 u52 52) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),Z7644,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3847⟩,⟨⟨Z1105,(R Z6022 u59 59),Z1105,Z1105⟩,⟨Z1959,(R Z7017 u118 118),Z1959,Z1959⟩,(R Z3049 u115 115),Z4809⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z5059 u78 78),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1354,(R Z6418 u19 19),Z1354,Z1354⟩,⟨Z2202,Z7275,Z2202,Z2202⟩,Z3427⟩,⟨⟨Z581,Z5214,Z581,Z581⟩,⟨Z1509,Z6754,Z1509,Z1509⟩,⟨(R u48 Z2360 48),Z7502,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5459,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1730,(R (R Z6876 u59 59) u118 118),Z1730,Z1730⟩,⟨(R u119 Z2821 119),(R Z7685 u59 59),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3879⟩,⟨⟨Z1148,Z6062,Z1148,Z1148⟩,⟨Z2030,(R (R (R Z7101 u19 19) u52 52) u116 116),Z2030,Z2030⟩,(R u125 Z3141 125),(R Z4907 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24645 ok24645)
