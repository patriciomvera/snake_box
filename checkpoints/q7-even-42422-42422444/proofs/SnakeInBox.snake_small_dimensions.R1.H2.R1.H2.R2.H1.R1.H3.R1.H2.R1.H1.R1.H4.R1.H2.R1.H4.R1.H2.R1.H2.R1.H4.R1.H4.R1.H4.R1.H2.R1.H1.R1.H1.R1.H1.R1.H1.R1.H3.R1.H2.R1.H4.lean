import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s40868 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3293467) (lf 82470620020748) (lf 2113602)) (node (lf 1466419) (lf 981886979388497978) (lf 107759387836442) (lf 1466419)) (node (lf 1695823) (lf 9372080983420424912926) (lf 1695823) (lf 1695823)) (node (lf 128108608430249) (lf 88520752578582) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 47832447049751) (lf 3162439) (lf 90162369560590) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7527055287578597376016) (lf 7305793449980110340134) (lf 9076653869361651826838)) (node (lf 119311307530437) (lf 8855274920576303972398) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315699) (lf 1125990077601628196) (lf 16846315699) (lf 16846315699))) (node (node (lf 86441664234464075638292494) (lf 3441009) (lf 127550597431310) (lf 86441664234464075638292494)) (node (lf 1564735) (lf 9150296715071022415900) (lf 1098986069003436100) (lf 1564735)) (node (lf 14564384969) (lf 9372026966613175435342) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445145505848) (lf 1108000967859552338) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 128105521160359) (lf 927825091357073432) (lf 135247849947156) (lf 128105521160359)) (node (lf 47834058006599) (lf 7600815249972386922526) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 127554154201100) (lf 14967070879) (lf 14967070879)) (node (lf 17114816735) (lf 9002749773083725561864) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 109962438246537) (lf 3260709) (lf 945846087204503564) (lf 109962438246537)) (node (lf 33538661834789) (lf 1080983764853276739) (lf 1108013059601661978) (lf 33538661834789)) (node (lf 5436465225) (lf 9298275998224501112872) (lf 5436465225) (lf 5436465225)) (node (lf 9150666052578913616040) (lf 1098966829831716886) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 31337759301653) (lf 3359055) (lf 90162369609742) (lf 31337759301653)) (node (lf 12416622745) (lf 9372026932528314974224) (lf 9076743931454231822374) (lf 12416622745)) (node (lf 48934106587159) (lf 8855392017465150701620) (lf 48934106587159) (lf 48934106587159)) (node (lf 134706483601589) (lf 1157552659529269298) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1319065) (lf 3342711) (lf 134148203429908) (lf 1319065)) (node (lf 12819292319) (lf 9297933718055750565916) (lf 1107994367904022598) (lf 12819292319)) (node (lf 67626072694811) (lf 10805583886) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732002907) (lf 1126035154961088545) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 7181131823) (lf 1134992876326379548) (lf 9224110709665224228886) (lf 7181131823)) (node (lf 57729796874311) (lf 8043564129339985739806) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827033) (lf 90170758299662) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 9076680864566774104072) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1216014782356914191) (lf 3260715) (lf 1044932977064558604) (lf 1216014782356914191)) (node (lf 846777897163571364) (lf 7600761199080276983824) (lf 7305793448880598712356) (lf 846777897163571364)) (node (lf 16174948553) (lf 8855247897879028072492) (lf 16174948553) (lf 16174948553)) (node (lf 17114734823) (lf 115454224113690) (lf 17114734823) (lf 17114734823))) (node (node (lf 50029859676187) (lf 3473751) (lf 1107975676205760526) (lf 50029859676187)) (node (lf 8254873627) (lf 9297870665461944008728) (lf 9076680887656518287410) (lf 8254873627)) (node (lf 119311441748167) (lf 8855337977568157040698) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511255) (lf 107762944933956) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368103) (lf 3441021) (lf 1107976775717404692) (lf 1368103)) (node (lf 1564833) (lf 8043600157037493141532) (lf 1108013059601694824) (lf 1564833)) (node (lf 8389369947) (lf 1157522969896304648) (lf 8389369947) (lf 8389369947)) (node (lf 1144052860663513306) (lf 801715503818194952) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 103365905588388) (lf 837761894164414504) (lf 8560235088593331830806) (lf 103365905588388)) (node (lf 128107668906183) (lf 7527109338470707314718) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892581) (lf 17247862798) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1098953083654602760) (lf 3293449) (lf 3293449)))) (node (node (node (lf 114359947894920) (lf 3391803) (lf 1126008766681628684) (lf 114359947894920)) (node (lf 65424633159703) (lf 7379454313390888255504) (lf 9076743930354720194596) (lf 65424633159703)) (node (lf 133055538430163) (lf 9150485875051465343020) (lf 133055538430163) (lf 133055538430163)) (node (lf 62129722695729) (lf 801730904430362660) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85837127663781805736230924) (lf 3195235) (lf 1044942872669356046) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 9150539907251877609496) (lf 1125997771565662258) (lf 4094074909)) (node (lf 9076798002144061571222) (lf 9372080998813587701818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 1098987171535028294) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31338833174565) (lf 837748700024881168) (lf 945864778902454292) (lf 31338833174565)) (node (lf 1613893) (lf 8043708243428550230044) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 17247141900) (lf 14832738461) (lf 14832738461)) (node (lf 139105067245789) (lf 6051207670890045292552) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3288703017) (lf 1135001672419401772) (lf 1098968476816801818) (lf 3288703017)) (node (lf 14698537165) (lf 9298077834343338311710) (lf 14698537165) (lf 14698537165)) (node (lf 1892551) (lf 107762944606228) (lf 1892551) (lf 1892551)) (node (lf 3178773) (lf 135247849177100) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 40134926016521) (lf 3473693) (lf 97859890528268) (lf 40134926016521)) (node (lf 168229171789875) (lf 1144016568389754938) (lf 945864778902454298) (lf 168229171789875)) (node (lf 1504246261309030414) (lf 7600842277067709333544) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 136904835899593) (lf 747686058896179222) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1252047979033116695) (lf 3293511) (lf 115454224007182) (lf 1252047979033116695)) (node (lf 8120639543) (lf 9371765723749927010320) (lf 9002893904764476096550) (lf 8120639543)) (node (lf 134704470319301) (lf 9150485876150976970798) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 91270270517286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 104464343359638) (lf 3539313) (lf 135247849947150) (lf 104464343359638)) (node (lf 8523341883) (lf 6641584557038233780252) (lf 9224471022924181962820) (lf 8523341883)) (node (lf 16711885013) (lf 9372026969911710318676) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456473) (lf 1157560359734657128) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128104447385737) (lf 783712101566103580) (lf 1126035154961088532) (lf 128104447385737)) (node (lf 1468220762355195970) (lf 6641602572536254922782) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114587343) (lf 17247862796) (lf 17114587343) (lf 17114587343)) (node (lf 2105473) (lf 747672312182259720) (lf 2105473) (lf 2105473)))) (node (node (node (lf 42333143965709) (lf 3211559) (lf 1107975676205760524) (lf 42333143965709)) (node (lf 64324987412501) (lf 1144046255204073539) (lf 1126035154961088538) (lf 64324987412501)) (node (lf 7583965261) (lf 7527055302971760164908) (lf 7583965261) (lf 7583965261)) (node (lf 68727060930667) (lf 1157562553255018518) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84628054144109948558278664) (lf 3539279) (lf 115454224056334) (lf 84628054144109948558278664)) (node (lf 16711622809) (lf 6641530511643681980440) (lf 9076843010646034153510) (lf 16711622809)) (node (lf 65427317907539) (lf 9372080995515052818484) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641205941) (lf 1098976176418750514) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1315079681447624741) (lf 3449251) (lf 891802890870751252) (lf 1315079681447624741)) (node (lf 17114325151) (lf 7600842270470639566876) (lf 9224480031222948347974) (lf 17114325151)) (node (lf 12765696389844770185242) (lf 17247862817) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69827243499579) (lf 74768132964360) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 163834346553388) (lf 837756396606275614) (lf 9224173760060007530518) (lf 163834346553388)) (node (lf 44535120437257) (lf 6862999530218191224862) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810649) (lf 97867339808782) (lf 1810649) (lf 1810649)) (node (lf 3285391) (lf 9002902895471056437256) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9346855575561) (lf 3359023) (lf 891820483057057804) (lf 9346855575561)) (node (lf 1098981675319574692) (lf 9371648630159615164432) (lf 9002893903664964468772) (lf 1098981675319574692)) (node (lf 50033618231379) (lf 7896026213243641315372) (lf 50033618231379) (lf 50033618231379)) (node (lf 16174932143) (lf 127554154201114) (lf 16174932143) (lf 16174932143))) (node (node (lf 1270064574955225115) (lf 3473755) (lf 1098969576328445966) (lf 1270064574955225115)) (node (lf 104466222637234) (lf 6862963498122637312024) (lf 891810590002561074) (lf 104466222637234)) (node (lf 119311441649815) (lf 8043699252721969889338) (lf 119311441649815) (lf 119311441649815)) (node (lf 1684415537923154006) (lf 1157560357318737988) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 161631833489447) (lf 3359103) (lf 1044932977064558612) (lf 161631833489447)) (node (lf 1548449) (lf 7822257242551085383708) (lf 9224480049914646020200) (lf 1548449)) (node (lf 6241820701) (lf 1157533965012746248) (lf 6241820701) (lf 6241820701)) (node (lf 1144052310303523002) (lf 1044909887320080392) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 103365905588388) (lf 1134999473396146216) (lf 9224317875248083648534) (lf 103365905588388)) (node (lf 114912455598217) (lf 8043618172535514284062) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 141303753916430) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 9224470989938833129480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 29139004497941) (lf 3408193) (lf 1108000964973576204) (lf 29139004497941)) (node (lf 101717107859607) (lf 6862963493724590800912) (lf 9076843009546522525732) (lf 101717107859607)) (node (lf 64327403610195) (lf 8855392013067104190508) (lf 64327403610195) (lf 64327403610195)) (node (lf 111225898279994892218925104) (lf 891802896977936420) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120958896832669) (lf 3342691) (lf 1126007667169984526) (lf 120958896832669)) (node (lf 8389107741) (lf 6346391615862070296604) (lf 891820485607211076) (lf 8389107741)) (node (lf 1777753) (lf 8855365006862502707272) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 1107994368642302022) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 57727649128487) (lf 954842291477438480) (lf 1107994367903711252) (lf 57727649128487)) (node (lf 1459212463588810818) (lf 9298122869240100470812) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6376087631) (lf 17247191052) (lf 6376087631) (lf 6376087631)) (node (lf 1153060609606975708) (lf 738665108095582216) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7583703081) (lf 1080959575597277230) (lf 891803990382395418) (lf 7583703081)) (node (lf 14631420108) (lf 9298086841542593069086) (lf 14631420108) (lf 14631420108)) (node (lf 15503777959) (lf 115459526115348) (lf 15503777959) (lf 15503777959)) (node (lf 3277079) (lf 107756703088652) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1188989886728896521) (lf 3408159) (lf 127550328356876) (lf 1188989886728896521)) (node (lf 133603213631667) (lf 1117002666804314179) (lf 1107994367903711258) (lf 133603213631667)) (node (lf 1712335) (lf 8043618178033072422952) (lf 1712335) (lf 1712335)) (node (lf 136905372803241) (lf 891801246972297238) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118209782210711) (lf 3424585) (lf 135247849226254) (lf 118209782210711)) (node (lf 3825541145) (lf 7527172381168909221904) (lf 8560181054193896308774) (lf 3825541145)) (node (lf 990910679573217476) (lf 9298239972726016966702) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1675407239156768852) (lf 1125991177113255974) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 999903581619609750) (lf 3309941) (lf 1126035154961088526) (lf 999903581619609750)) (node (lf 4228243487) (lf 6641602571436743295004) (lf 9002956972751445442630) (lf 4228243487)) (node (lf 16711884953) (lf 9298276023513268551766) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360888) (lf 1157562558757945448) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8560118009301034123428) (lf 900805692213452828) (lf 82470620053526) (lf 8560118009301034123428)) (node (lf 126457663258823) (lf 7822194193255813709854) (lf 126457663258823) (lf 126457663258823)) (node (lf 778329) (lf 137449758998540) (lf 778329) (lf 778329)) (node (lf 1056881) (lf 801715507710803976) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1207006483456327693) (lf 3326247) (lf 945847186716147724) (lf 1207006483456327693)) (node (lf 93091568025198314593222676) (lf 6346364587667236257808) (lf 8560036937906308562980) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 6715425585324827770924) (lf 7583965201) (lf 7583965201)) (node (lf 59930564993069) (lf 141298384551962) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 101715094462601) (lf 3277139) (lf 135247849275406) (lf 101715094462601)) (node (lf 67624059232283) (lf 7895909108658213191704) (lf 9076897053841562697766) (lf 67624059232283)) (node (lf 65426781003799) (lf 9371900852629469298742) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 891820483057057825) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517413531813) (lf 3187075) (lf 1098968476816801812) (lf 99517413531813)) (node (lf 1056831) (lf 7379508363183486566428) (lf 9224416987425234813010) (lf 1056831)) (node (lf 14967070931) (lf 88519812956168) (lf 14967070931) (lf 14967070931)) (node (lf 140204713140467) (lf 891787497707765768) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 7315267629) (lf 954849988058832926) (lf 882787997585014806) (lf 7315267629)) (node (lf 99135754527527676485877768) (lf 8043591150937750011934) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777873) (lf 107760797122574) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 945830695786921992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 44531361882121) (lf 3227955) (lf 1098986069003108364) (lf 44531361882121)) (node (lf 31339772796951) (lf 7379409277394614468624) (lf 8560181053094384680996) (lf 31339772796951)) (node (lf 1522266157846519874) (lf 8043618180232095678508) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 17114456239) (lf 17247862810) (lf 17114456239) (lf 17114456239))) (node (node (lf 33537051025429) (lf 3375457) (lf 945853783786012686) (lf 33537051025429)) (node (lf 137451571470514) (lf 7822230218754297856024) (lf 945853785531105330) (lf 137451571470514)) (node (lf 122609976631447) (lf 8043744288718243676218) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204444672243) (lf 945864784204152902) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005875364007) (lf 3473791) (lf 1125997771565187092) (lf 127005875364007)) (node (lf 2105529) (lf 9150422815860589019164) (lf 9224480056511715786868) (lf 2105529)) (node (lf 14832853205) (lf 141296371859464) (lf 14832853205) (lf 14832853205)) (node (lf 68727732019293) (lf 738665108095533064) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11142112670088899641358) (lf 900814488306475052) (lf 1125982378402873366) (lf 11142112670088899641358)) (node (lf 128107132035209) (lf 9371783745845017919518) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 141297310679060) (lf 16443547813) (lf 16443547813)) (node (lf 3211535) (lf 90162369511436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1243022086335823893) (lf 3522881) (lf 1108013059601661964) (lf 1243022086335823893)) (node (lf 100617327796375) (lf 7895981161854204739600) (lf 1125990074984267812) (lf 100617327796375)) (node (lf 46734814781461) (lf 9150548925446248644652) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 1044925284308811812) (lf 16577896691) (lf 16577896691))) (node (node (lf 34636696870935) (lf 3342697) (lf 1098987168514752526) (lf 34636696870935)) (node (lf 16980091067) (lf 6862900449926877265948) (lf 8560235113882099269700) (lf 16980091067)) (node (lf 5973401625) (lf 9372026963314640552008) (lf 5973401625) (lf 5973401625)) (node (lf 9372058511608756486326) (lf 1157562556476244038) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 89464347826477860678565896) (lf 1116971880478695440) (lf 1098993765584617492) (lf 89464347826477860678565896)) (node (lf 125908377215173) (lf 9298140883638609985564) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604055) (lf 141298384551948) (lf 8523604055) (lf 8523604055)) (node (lf 1153060609204125884) (lf 1044909887320178696) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 11879702673) (lf 1116991671687995444) (lf 1107976775717404698) (lf 11879702673)) (node (lf 59928551661581) (lf 8855419026968287068190) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 10805411860) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408153) (lf 7247921164) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 110512261177481) (lf 3522847) (lf 137447140966412) (lf 110512261177481)) (node (lf 133053390700723) (lf 963883575726948419) (lf 1098993765584617498) (lf 133053390700723)) (node (lf 1827023) (lf 9298086847040151207976) (lf 1827023) (lf 1827023)) (node (lf 9150666052579048063144) (lf 1157552657650221078) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 963870386419859607) (lf 3391821) (lf 891795194289242126) (lf 963870386419859607)) (node (lf 12416639145) (lf 7600977371862391160848) (lf 9224263840848648126502) (lf 12416639145)) (node (lf 1098999269854716100) (lf 7822257255745224917044) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139104933028083) (lf 1157533967831318578) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 270361) (lf 3228023) (lf 107756703137812) (lf 270361)) (node (lf 12819325103) (lf 7527046286976412385308) (lf 9003056051943247773766) (lf 12819325103)) (node (lf 51133398278171) (lf 9298276037806919712880) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 137449758998636) (lf 2056315) (lf 2056315))) (node (node (lf 8560118009301034107016) (lf 963856087936163868) (lf 8560027923010472411158) (lf 8560118009301034107016)) (node (lf 44535120453701) (lf 9297933719155262193694) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 88520752545806) (lf 761937) (lf 761937)) (node (lf 2105585) (lf 7305793433487435923464) (lf 2105585) (lf 2105585)))) (node (node (node (lf 43432789811215) (lf 3522857) (lf 1125991174495322124) (lf 43432789811215)) (node (lf 134702859460787) (lf 6420169578360718196752) (lf 7748434241857140441124) (lf 134702859460787)) (node (lf 14027448465) (lf 7600869300864496861228) (lf 14027448465) (lf 14027448465)) (node (lf 68726792233005) (lf 141299189956634) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878685320454294) (lf 3424597) (lf 945846087204503566) (lf 972878685320454294)) (node (lf 67624193450011) (lf 7895918115857467949080) (lf 7748515314347014651954) (lf 67624193450011)) (node (lf 103366625961301253300994070) (lf 9372062982216054931510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150688575524852891828) (lf 945863684692525124) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1026919682631073957) (lf 3309947) (lf 945847186716147732) (lf 1026919682631073957)) (node (lf 96718788214909369626001440) (lf 9297969746852769595420) (lf 9076897078030818508882) (lf 96718788214909369626001440)) (node (lf 1126021967399051474) (lf 675614719553486856) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 139105067032763) (lf 1098953083653816328) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7315234829) (lf 1134993975838007326) (lf 7748524306153106620438) (lf 7315234829)) (node (lf 128106595147973) (lf 6863008537417445982238) (lf 128106595147973) (lf 128106595147973)) (node (lf 1712289) (lf 141301337702414) (lf 1712289) (lf 1712289)) (node (lf 3514795) (lf 1044909887589253128) (lf 3514795) (lf 3514795)))) (node (node (node (lf 82209907429036952849072136) (lf 3391797) (lf 1044943972181000204) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 8855148803294062952464) (lf 9224263839749136498724) (lf 30239992635415)) (node (lf 133605361377491) (lf 7527172396562072010796) (lf 133605361377491) (lf 133605361377491)) (node (lf 139654084542638) (lf 141303753916442) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 51131384569877) (lf 3490145) (lf 1107983372787269646) (lf 51131384569877)) (node (lf 4094124077) (lf 7822257240352062128152) (lf 9003056040948131495986) (lf 4094124077)) (node (lf 122609976533143) (lf 9371927876426256826426) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775440087) (lf 1157552660871446598) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 126456052383911) (lf 711647910458277904) (lf 107759387836436) (lf 126456052383911)) (node (lf 9445588753034933305504) (lf 8043681221830785957916) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 1125988426656464904) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419772) (lf 74774038609928) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1450033) (lf 963864884029186092) (lf 891802890870751258) (lf 1450033)) (node (lf 8560226109437932765320) (lf 7600977379558972555294) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 90170758299668) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 115454223958028) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1237015) (lf 3227973) (lf 137447141638156) (lf 1237015)) (node (lf 135801968320663) (lf 9297933711458680799248) (lf 7231925408891845099558) (lf 135801968320663)) (node (lf 64327672045637) (lf 9372026947921477763116) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846348531) (lf 141298250907684) (lf 16846348531) (lf 16846348531))) (node (node (lf 52231030431771) (lf 3342701) (lf 115455969345550) (lf 52231030431771)) (node (lf 12684992669) (lf 7822131141761518780444) (lf 9224317900536851087428) (lf 12684992669)) (node (lf 8120901705) (lf 9372026965513663807564) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 1157552661676752978) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 128104447402149) (lf 711652308504789016) (lf 1099005860212703252) (lf 128104447402149)) (node (lf 125358017413317) (lf 9372080982320913285148) (lf 125358017413317) (lf 125358017413317)) (node (lf 8523603999) (lf 108862456250380) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634616894) (lf 6567779555349635563528) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 16174686381) (lf 918836583665786938) (lf 97863783039002) (lf 16174686381)) (node (lf 100344827939109294114897932) (lf 9150666011339979096094) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621357445551554600) (lf 141303619682324) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522841) (lf 738672804676943884) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1122313) (lf 3375389) (lf 1098960780235292684) (lf 1122313)) (node (lf 32439284441139) (lf 1080966172667043898) (lf 1098986069003108378) (lf 32439284441139)) (node (lf 44535523106831) (lf 6641602578033813061672) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803301) (lf 738672804677034006) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1252030385236410391) (lf 3211591) (lf 97859890479118) (lf 1252030385236410391)) (node (lf 3825655861) (lf 7600842263873569800208) (lf 7748515307749944885286) (lf 3825655861)) (node (lf 134704738771155) (lf 9297996778346138517550) (lf 134704738771155) (lf 134704738771155)) (node (lf 16309182643) (lf 1157562554194542628) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572614550798358) (lf 3457393) (lf 1099005860212703246) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 9297870667660967264284) (lf 1107993268392394820) (lf 4228341815)) (node (lf 16711885015) (lf 9298122900026426048596) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955257345633878072) (lf 1157560358258262098) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 128104447402121) (lf 1134990677303123992) (lf 137447141638164) (lf 128104447402121)) (node (lf 12027664488512367419458) (lf 8043537107742221467678) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967038159) (lf 141302814277644) (lf 14967038159) (lf 14967038159)) (node (lf 17114816703) (lf 9076536749378697986056) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 109962438312073) (lf 3309861) (lf 1044925280483049484) (lf 109962438312073)) (node (lf 33538661834773) (lf 1117012562409111619) (lf 134148204101658) (lf 33538661834773)) (node (lf 7583965263) (lf 9372080988917983051816) (lf 7583965263) (lf 7583965263)) (node (lf 8255283307) (lf 1107974029086474262) (lf 8255283307) (lf 8255283307))) (node (node (lf 48929945346069) (lf 3408207) (lf 97859890528270) (lf 48929945346069)) (node (lf 16711622837) (lf 9372080975723843518480) (lf 9224317884044176670758) (lf 16711622837)) (node (lf 65426915254343) (lf 9298113875234985246772) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028069) (lf 97863783039009) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319057) (lf 3375481) (lf 135247849275412) (lf 1319057)) (node (lf 17114325175) (lf 9371720694350722990108) (lf 1126008766681940038) (lf 17114325175)) (node (lf 12765696389844770185298) (lf 10805583892) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 68727732002875) (lf 1126035157578367094) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 163831125229612) (lf 1144000075715338268) (lf 7231871356900223533078) (lf 163831125229612)) (node (lf 57730333745223) (lf 8855220868584682405918) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827025) (lf 90168610816014) (lf 1827025) (lf 1827025)) (node (lf 3227907) (lf 9224254817156718952456) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1216014783430656015) (lf 3309867) (lf 97863783038988) (lf 1216014783430656015)) (node (lf 9002857885867424759972) (lf 7822122127965194256400) (lf 7748515306650433257508) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 9150395803058917769260) (lf 14027399313) (lf 14027399313)) (node (lf 16175128751) (lf 115459526115354) (lf 16175128751) (lf 16175128751))) (node (node (lf 50031738724379) (lf 3539287) (lf 1125990074983677966) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 6641584554839210524696) (lf 9224254840246463135794) (lf 94905178124558541550665754)) (node (lf 135804250415315) (lf 9150485882748046737466) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511223) (lf 141300398391364) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30239724216359) (lf 3473789) (lf 882803388063301652) (lf 30239724216359)) (node (lf 2105535) (lf 9371765730346996776988) (lf 1126027458379612264) (lf 2105535)) (node (lf 6241869853) (lf 882794046778015752) (lf 6241869853) (lf 6241869853)) (node (lf 1144052860663513274) (lf 882780298318823432) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 11812577444) (lf 900812289283219496) (lf 945838392368316438) (lf 11812577444)) (node (lf 119310502125705) (lf 7600896314765679738910) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990885) (lf 134151224066062) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 1107960283043561480) (lf 3326217) (lf 3326217)))) (node (node (node (lf 114361021759633) (lf 3522875) (lf 1044950569250865164) (lf 114361021759633)) (node (lf 93696104730989123407757334) (lf 7600815242275805528080) (lf 9224317882944665042980) (lf 93696104730989123407757334)) (node (lf 133055538446547) (lf 9150503889449974857772) (lf 133055538446547) (lf 133055538446547)) (node (lf 13577380161132188991536) (lf 1157522971775352868) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 12617777309) (lf 3228003) (lf 107759387836430) (lf 12617777309)) (node (lf 8389107765) (lf 9372026936926361485336) (lf 9224480020227832070194) (lf 8389107765)) (node (lf 9076770979996205891734) (lf 8855355999663247949896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 1157559257941311558) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 22542605918217) (lf 900799095143686160) (lf 1044943972181000212) (lf 22542605918217)) (node (lf 46734412161093) (lf 7896161312436369653788) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 88520752545804) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 7231799291609604079624) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3288702993) (lf 1144008871808360492) (lf 1107975676205760538) (lf 3288702993)) (node (lf 1695949) (lf 8043708244528061857822) (lf 1695949) (lf 1695949)) (node (lf 1892519) (lf 141300398063636) (lf 1892519) (lf 1892519)) (node (lf 3277077) (lf 137447140868108) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 40134926082057) (lf 3490077) (lf 107756703137804) (lf 40134926082057)) (node (lf 168229171806259) (lf 927851479636181059) (lf 1044943972181000218) (lf 168229171806259)) (node (lf 1504253957957607438) (lf 9297942731852075089960) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 136904835899561) (lf 801729254424723478) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 100615985504407) (lf 3342663) (lf 127550328307726) (lf 100615985504407)) (node (lf 3825639465) (lf 7822257235954015617040) (lf 9076680881059448520742) (lf 3825639465)) (node (lf 134704738771141) (lf 8043708253324154880046) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867061) (lf 141298385125414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 122056529404054) (lf 3178869) (lf 137447141638158) (lf 122056529404054)) (node (lf 4228309039) (lf 6862945485923151052828) (lf 9224480030123436720196) (lf 4228309039)) (node (lf 14564368537) (lf 9298276022413756923988) (lf 14564368537) (lf 14564368537)) (node (lf 136905775456441) (lf 1126027458379579425) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104984289417) (lf 810733699330375708) (lf 738672804676976662) (lf 128104984289417)) (node (lf 1468220762757849154) (lf 6862963501421172195358) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14966972575) (lf 134151224066060) (lf 14966972575) (lf 14966972575)) (node (lf 1056895) (lf 7231925392399170682888) (lf 1056895) (lf 1056895)))) (node (node (node (lf 42334217707533) (lf 3227943) (lf 1125990074983677964) (lf 42334217707533)) (node (lf 64325524299813) (lf 1135043453861691459) (lf 7231871364596804927524) (lf 64325524299813)) (node (lf 5436448785) (lf 8043564137036567134252) (lf 5436448785) (lf 5436448785)) (node (lf 62129722712141) (lf 90170758299674) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 84628054252200188107210772) (lf 3162451) (lf 127550328356878) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 6862891440528599253016) (lf 1098969576329019430) (lf 1531963)) (node (lf 52232641470487) (lf 8043618185729653817398) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905641074869) (lf 1157560356110778418) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 160531650773029) (lf 3473785) (lf 945846087204503572) (lf 160531650773029)) (node (lf 516157) (lf 7822203199355556839452) (lf 1044950569519480914) (lf 516157)) (node (lf 14832853203) (lf 137449759055994) (lf 14832853203) (lf 14832853203)) (node (lf 13946306041455445884986) (lf 74768535617544) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 163834346553390) (lf 900806791725080606) (lf 7305793441184017317910) (lf 163834346553390)) (node (lf 48933166948361) (lf 7527082316872943042590) (lf 48933166948361) (lf 48933166948361)) (node (lf 1810641) (lf 141299189956622) (lf 1810641) (lf 1810641)) (node (lf 3293443) (lf 9076689871766028861448) (lf 3293443) (lf 3293443)))) (node (node (node (lf 26939175854093) (lf 3506479) (lf 945863679390810124) (lf 26939175854093)) (node (lf 1098981675520925860) (lf 6346391609265000529936) (lf 9076680879959936892964) (lf 1098981675520925860)) (node (lf 12470404365078758056002) (lf 9371765739143089799212) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 17114652879) (lf 141302814277658) (lf 17114652879) (lf 17114652879))) (node (node (lf 1270064576834273307) (lf 3490139) (lf 1125991174495322126) (lf 1270064576834273307)) (node (lf 1126004373065261234) (lf 7822194189957278826520) (lf 9002902918560800620594) (lf 1126004373065261234)) (node (lf 135804250415255) (lf 9298077849736501100602) (lf 135804250415255) (lf 135804250415255)) (node (lf 1684415537923153974) (lf 1126007669787672644) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 161631833538599) (lf 3383707) (lf 97863783038996) (lf 161631833538599)) (node (lf 2105533) (lf 7896044218846057807900) (lf 1108019656671527020) (lf 2105533)) (node (lf 8389369933) (lf 1044923633363648520) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 74774038560776) (lf 2072701) (lf 2072701))) (node (node (lf 1433647) (lf 783720897659125804) (lf 1044917584170647574) (lf 1433647)) (node (lf 128107668906181) (lf 8855274911780210950174) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 137449758998542) (lf 15638241477) (lf 15638241477)) (node (lf 3260685) (lf 9224479997138087886856) (lf 3260685) (lf 3260685)))) (node (node (node (lf 46731190542357) (lf 3440961) (lf 1126015363751493644) (lf 46731190542357)) (node (lf 105015642841255) (lf 7379472327789397770256) (lf 9224416962136467374116) (lf 105015642841255)) (node (lf 51132995625029) (lf 9150539918246993887276) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175145137) (lf 1157533966891794468) (lf 16175145137) (lf 16175145137))) (node (node (lf 120958896832669) (lf 3178857) (lf 945864778902454286) (lf 120958896832669)) (node (lf 12685107381) (lf 6420178592157042720796) (lf 9002902928456405270596) (lf 12685107381)) (node (lf 5973401685) (lf 8855392028460266979400) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957968232630) (lf 1157560357452955718) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 57727112241161) (lf 963849490866397200) (lf 1126008766681628692) (lf 57727112241161)) (node (lf 1459212463857246274) (lf 9371909845535072895004) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8523604059) (lf 90170758299660) (lf 8523604059) (lf 8523604059)) (node (lf 1153060609606975676) (lf 882780298318921736) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7583703057) (lf 1116988373153112110) (lf 945847186716147738) (lf 7583703057)) (node (lf 1679437) (lf 8043735266125826129950) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 141301337702420) (lf 1908841) (lf 1908841)) (node (lf 3293463) (lf 108856348934156) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1188989886728962057) (lf 3440927) (lf 7247970316) (lf 1188989886728962057)) (node (lf 1089973376620331187) (lf 1135017065582231619) (lf 1126008766681628698) (lf 1089973376620331187)) (node (lf 14027448519) (lf 9298059825442386935848) (lf 14027448519) (lf 14027448519)) (node (lf 132506789159081) (lf 945844442500841494) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 100066162573463) (lf 3457353) (lf 137447140917262) (lf 100066162573463)) (node (lf 8120639529) (lf 7600959357463881646096) (lf 891803992932794406) (lf 8120639529)) (node (lf 1098999269854716114) (lf 9372026949020989390894) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1675407239156768820) (lf 1157562554328760358) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1318945) (lf 3342709) (lf 738672804676943892) (lf 1318945)) (node (lf 8523341871) (lf 6715389547731715719196) (lf 9076743949046417866822) (lf 8523341871)) (node (lf 9150562459341049888920) (lf 9372081014206750490710) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302812229816) (lf 141303619682412) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8560081976655523119240) (lf 918820090991370268) (lf 7231862349700968775702) (lf 8560081976655523119240)) (node (lf 126458200129735) (lf 7895981169550786134046) (lf 126458200129735) (lf 126458200129735)) (node (lf 778321) (lf 141304022384652) (lf 778321) (lf 778321)) (node (lf 2105599) (lf 9002812823478508863496) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1207006484530069517) (lf 3424553) (lf 1044926379994693644) (lf 1207006484530069517)) (node (lf 101716973740197) (lf 7822104113566684741648) (lf 747687705345048612) (lf 101716973740197)) (node (lf 14027448525) (lf 6862999537914772619308) (lf 14027448525) (lf 14027448525)) (node (lf 68727060930637) (lf 97859890585626) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119307280507017) (lf 3293523) (lf 801730896981164046) (lf 119307280507017)) (node (lf 4228341811) (lf 8043483061248158040088) (lf 9224471006431507546150) (lf 4228341811)) (node (lf 65427317907479) (lf 9371909859828724056118) (lf 65427317907479) (lf 65427317907479)) (node (lf 9298276040563618513108) (lf 891820489163980868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 125905692598437) (lf 3219847) (lf 1107975676205760532) (lf 125905692598437)) (node (lf 466993) (lf 7822230220953321111580) (lf 1098993765584830546) (lf 466993)) (node (lf 138003676356819) (lf 88519813005320) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140443) (lf 945830694041518088) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 3020201997) (lf 963857187447791646) (lf 9002893895968383074326) (lf 3020201997)) (node (lf 99135754527527676485861384) (lf 8855247890182446678046) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 141300398063630) (lf 2105561) (lf 2105561)) (node (lf 3416479) (lf 9002956938666584981512) (lf 3416479) (lf 3416479)))) (node (node (node (lf 44533509398537) (lf 3277107) (lf 1107993268392067084) (lf 44533509398537)) (node (lf 65424767508519) (lf 7526983229984559317008) (lf 891802893421166628) (lf 65424767508519)) (node (lf 120410953392339) (lf 8855274919476792344620) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654084739278) (lf 134151224066074) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 51129237069845) (lf 3408225) (lf 1044932977064558606) (lf 51129237069845)) (node (lf 137451705688242) (lf 9150395792063801491480) (lf 9002956961756329164850) (lf 137451705688242)) (node (lf 135804116164807) (lf 8855419042361449857082) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538391) (lf 945864782056669254) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100067236446375) (lf 3506559) (lf 891820483057057812) (lf 100067236446375)) (node (lf 1450145) (lf 9297996768450533867548) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1098966828892192776) (lf 14832853197) (lf 14832853197)) (node (lf 68727732019261) (lf 801715503818244104) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11879702695) (lf 918828887084392492) (lf 9224470997635414523926) (lf 11879702695)) (node (lf 128107668906121) (lf 7600959365160463040542) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 10804740116) (lf 15369543845) (lf 15369543845)) (node (lf 3244303) (lf 97859890429964) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1243039678521868309) (lf 3547567) (lf 1126027458379579404) (lf 1243039678521868309)) (node (lf 135801968418983) (lf 8043555114444149587984) (lf 9076897052742051069988) (lf 135801968418983)) (node (lf 64327135158293) (lf 9298122878036193493036) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 1044925282161328164) (lf 16846332147) (lf 16846332147))) (node (node (lf 52228882915351) (lf 3178861) (lf 1107994367903711246) (lf 52228882915351)) (node (lf 12685058221) (lf 7379409283991684235292) (lf 945863681135755332) (lf 12685058221)) (node (lf 5973385289) (lf 9298276015816687157320) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 1044950569250865185) (lf 2039929) (lf 2039929))) (node (node (lf 97318121824421) (lf 1134986279256612880) (lf 1108000964973576212) (lf 97318121824421)) (node (lf 125908377247941) (lf 9371927859933582409756) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 97867339808780) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 74774038659080) (lf 2089087) (lf 2089087))) (node (node (lf 16174686383) (lf 837769590745808950) (lf 882803388063301658) (lf 16174686383)) (node (lf 12249124504285802504260) (lf 9150566932148176764958) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 66527500509225) (lf 17247862804) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424537) (lf 134148203380748) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 110512261243017) (lf 3178789) (lf 801730896981164044) (lf 110512261243017)) (node (lf 1482805) (lf 1080977167783411779) (lf 1108000964973576218) (lf 1482805)) (node (lf 14966972615) (lf 9298113868637915480104) (lf 14966972615) (lf 14966972615)) (node (lf 8855486620552901755048) (lf 82470620110870) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117659959279767) (lf 3457357) (lf 945838390622994446) (lf 117659959279767)) (node (lf 12416639129) (lf 7822338300747308433424) (lf 8560235097389424853030) (lf 12416639129)) (node (lf 1761367) (lf 8043618184630142189620) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 945853789087875122) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 270353) (lf 3252619) (lf 108856348983316) (lf 270353)) (node (lf 12819325087) (lf 7822194192156302082076) (lf 9076843028238220197958) (lf 12819325087)) (node (lf 67626206978075) (lf 9372063014101892137072) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979499) (lf 141304022384748) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 3959808045) (lf 981870486714081308) (lf 738672809508896790) (lf 3959808045)) (node (lf 48933166964805) (lf 6641611579735509680158) (lf 48933166964805) (lf 48933166964805)) (node (lf 1056857) (lf 10804740110) (lf 1056857) (lf 1056857)) (node (lf 3162371) (lf 7748515291257270468616) (lf 3162371) (lf 3162371)))) (node (node (node (lf 43433863553039) (lf 3162411) (lf 882803388063301644) (lf 43433863553039)) (node (lf 134702322573477) (lf 6641530507245635469328) (lf 8560090981101837107236) (lf 134702322573477)) (node (lf 14027432137) (lf 7822230229749414133804) (lf 14027432137) (lf 14027432137)) (node (lf 13429788193594314407980) (lf 107762944606234) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7969822190145161576584) (lf 3539285) (lf 1044925280483049486) (lf 7969822190145161576584)) (node (lf 3959840795) (lf 8043492068447412797464) (lf 8560172053591711318066) (lf 3959840795)) (node (lf 103367511432038939215151126) (lf 9372080996614564446262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 1157540566109143108) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125355869667493) (lf 3342715) (lf 1044926379994693652) (lf 125355869667493)) (node (lf 1564861) (lf 6863008536317934354460) (lf 9224471030620763357266) (lf 1564861)) (node (lf 1810525) (lf 88519813054472) (lf 1810525) (lf 1810525)) (node (lf 140204578857179) (lf 1107960283042775048) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 59926403915789) (lf 1144001175226966046) (lf 8560181045397803286550) (lf 59926403915789)) (node (lf 110514274869385) (lf 8043600158137004769310) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445732885817342951584) (lf 127554154201102) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 9003056017858387312648) (lf 3547567) (lf 3547567)))) (node (node (node (lf 82209907429036952849055752) (lf 3424565) (lf 108858899480588) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 9150296708473952649232) (lf 8560235096289913225252) (lf 65424633258023)) (node (lf 1089990970954121427) (lf 7896107278036934131756) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139653413453998) (lf 137449758998554) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 85835946946058649289785356) (lf 3514795) (lf 1125997771565187086) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 8043618169236979400728) (lf 9076843017243103920178) (lf 4094124061)) (node (lf 135804116066455) (lf 9298239979323086733370) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 108858899480609) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 126456052433063) (lf 774698305241579536) (lf 1098986069003108372) (lf 126456052433063)) (node (lf 565315) (lf 7822338307344378200092) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 10804641804) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658288700) (lf 1098953083653881864) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3288719401) (lf 981879282807103532) (lf 945846087204503578) (lf 3288719401)) (node (lf 8560262138234951729288) (lf 7822338308443889827870) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 141298250317844) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 127550328258572) (lf 3457297) (lf 3457297)))) (node (node (node (lf 30238650343447) (lf 3260741) (lf 1108019656671526924) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 9371720687753653223440) (lf 7305712385186817523750) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 9298276000423524368428) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 1098968479837356068) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696838159) (lf 3285391) (lf 1098993765584617486) (lf 34636696838159)) (node (lf 16980091053) (lf 7895918118056491204636) (lf 1044942872938086468) (lf 16980091053)) (node (lf 5973286937) (lf 9298276018015710412876) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943320) (lf 141301337915474) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 97318121824393) (lf 774702703288090648) (lf 1108013059601661972) (lf 97318121824393)) (node (lf 125358554284229) (lf 6346436652957855711262) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967070935) (lf 141300532297740) (lf 14967070935) (lf 14967070935)) (node (lf 14093889002893577273406) (lf 7305649318299359805448) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 11879653521) (lf 927843783054745658) (lf 891820483057057818) (lf 11879653521)) (node (lf 14027432133) (lf 9298239963929923944478) (lf 14027432133) (lf 14027432133)) (node (lf 1621361843598065704) (lf 135250735710228) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195163) (lf 891795194289242124) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 22541666230281) (lf 3391773) (lf 90162369609740) (lf 22541666230281)) (node (lf 1378133375436881971) (lf 1116994970222878778) (lf 1107993268392067098) (lf 1378133375436881971)) (node (lf 52232104501263) (lf 7895981175048344272936) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789388489) (lf 738678859641421846) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1252047977422454807) (lf 3227975) (lf 107756703088654) (lf 1252047977422454807)) (node (lf 3825655849) (lf 8043564121643404345360) (lf 8560172046994641551398) (lf 3825655849)) (node (lf 121510330785989) (lf 9371783754641110941742) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056519836713138) (lf 891803996489564198) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572614550798350) (lf 3482023) (lf 1108013059601661966) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 9371657643955939688476) (lf 1126007667170312260) (lf 4228341807)) (node (lf 14564384921) (lf 9298140914424935563348) (lf 14564384921) (lf 14564384921)) (node (lf 136905775554793) (lf 141302814310504) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 97318121808009) (lf 711654507528044572) (lf 1108019656671526932) (lf 97318121808009)) (node (lf 12027664488512367419458) (lf 9297915704756752678942) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587351) (lf 7248027660) (lf 17114587351) (lf 17114587351)) (node (lf 17114783935) (lf 9224110701968642834440) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 900812294652559497) (lf 3326245) (lf 90167201529868) (lf 900812294652559497)) (node (lf 29140480991253) (lf 1117024657037197379) (lf 135247849947162) (lf 29140480991253)) (node (lf 5436465169) (lf 6641611587432091074604) (lf 5436465169) (lf 5436465169)) (node (lf 893035) (lf 1157560354231730198) (lf 893035) (lf 893035))) (node (node (lf 31337759285257) (lf 3440975) (lf 107756703137806) (lf 31337759285257)) (node (lf 12416524441) (lf 5829873772398985314328) (lf 1044926380263669798) (lf 12416524441)) (node (lf 65426915254295) (lf 9298239976024551850036) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028053) (lf 97867340283954) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 3408249) (lf 137447140966420) (lf 1351717)) (node (lf 12819226783) (lf 6862972507520915324956) (lf 9076897071433748742214) (lf 12819226783)) (node (lf 12765570287955625000986) (lf 10805583898) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 68727731871803) (lf 1126035155430883446) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1342130966965370924) (lf 774706001822973982) (lf 7231925400095752077334) (lf 1342130966965370924)) (node (lf 48933166964745) (lf 9150368773764572102686) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105567) (lf 141298250317838) (lf 2105567) (lf 2105567)) (node (lf 3252619) (lf 7748524298456525225992) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1216014783430770703) (lf 3326251) (lf 1098976173398310924) (lf 1216014783430770703)) (node (lf 1098981675520925874) (lf 8043483056850111528976) (lf 8560172045895129923620) (lf 1098981675520925874)) (node (lf 16174948497) (lf 9297969755648862617644) (lf 16174948497) (lf 16174948497)) (node (lf 17114734799) (lf 115457378631706) (lf 17114734799) (lf 17114734799))) (node (node (lf 50031738740763) (lf 3359067) (lf 891803990382395406) (lf 50031738740763)) (node (lf 138001394393267) (lf 7379454317788934766616) (lf 7748524321546269409330) (lf 138001394393267)) (node (lf 119311441748119) (lf 9298059835337991585850) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 1098986072023400516) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1324087980348211239) (lf 3506557) (lf 891810587452260372) (lf 1324087980348211239)) (node (lf 1548473) (lf 7379535384781250838556) (lf 9076897090125446414440) (lf 1548473)) (node (lf 6241820749) (lf 1157532865501102088) (lf 6241820749) (lf 6241820749)) (node (lf 1144052860663316666) (lf 891787497707782152) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12617908397) (lf 1080956277062393896) (lf 9002956946363166375958) (lf 12617908397)) (node (lf 128106595147913) (lf 7822257243650597011486) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990887) (lf 141303619682318) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 1125974681821478920) (lf 3178765) (lf 3178765)))) (node (node (node (lf 936845490254913672) (lf 3350935) (lf 115455969345548) (lf 936845490254913672)) (node (lf 101717107957927) (lf 6420241635954756255760) (lf 1044925280752042020) (lf 101717107957927)) (node (lf 1744981) (lf 9371864818334892130348) (lf 1744981) (lf 1744981)) (node (lf 13577380161132188794928) (lf 882795697723179044) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14765260957) (lf 3260771) (lf 1098986069003108366) (lf 14765260957)) (node (lf 4094009373) (lf 9372080980121890029592) (lf 7748524331441874059332) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 9298077857433082495048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 1107994367903711265) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112241189) (lf 918813493921603600) (lf 108858899480596) (lf 57727112241189)) (node (lf 11953868503918762827842) (lf 8043735265026314502172) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1826911) (lf 141297310679052) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 7748308125674411048968) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7583703085) (lf 837765192699297838) (lf 1125990074983677978) (lf 7583703085)) (node (lf 1794253) (lf 8855364983772758523934) (lf 1794253) (lf 1794253)) (node (lf 16577781959) (lf 108862456250388) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 1744994316) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1188972293469110281) (lf 3522845) (lf 108856348983308) (lf 1188972293469110281)) (node (lf 102816619602099) (lf 963880277192015939) (lf 108858899480602) (lf 102816619602099)) (node (lf 12322848423588720590862) (lf 7822230227550390878248) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 128108474212521) (lf 1157522970835828758) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118208171548823) (lf 3375433) (lf 7247921166) (lf 118208171548823)) (node (lf 3825639449) (lf 8043618164838932889616) (lf 9224254833649393369126) (lf 3825639449)) (node (lf 134705007206597) (lf 8855419035764380090414) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 1098969579348983846) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 999903581619609750) (lf 3195253) (lf 1108019656671526926) (lf 999903581619609750)) (node (lf 4228309023) (lf 8043537106642709839900) (lf 8560235114981610897478) (lf 4228309023)) (node (lf 16711885001) (lf 9372081013107238862932) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238745) (lf 1126027460996972648) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128105521160329) (lf 819740898585133084) (lf 882787994900316182) (lf 128105521160329)) (node (lf 118211393167559) (lf 7379472335485979164702) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 141303619682316) (lf 17114587295) (lf 17114587295)) (node (lf 1056893) (lf 7305712368694143107080) (lf 1056893) (lf 1056893)))) (node (node (node (lf 42334217805837) (lf 3260711) (lf 882796790993436684) (lf 42334217805837)) (node (lf 64324987297813) (lf 1144052852273938499) (lf 7305658340891777351716) (lf 64324987297813)) (node (lf 7583965257) (lf 8855220876281263800364) (lf 7583965257) (lf 7583965257)) (node (lf 68726792478797) (lf 141298250317850) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84628054252200188107210760) (lf 3195219) (lf 7247970318) (lf 84628054252200188107210760)) (node (lf 4094124083) (lf 7600761203478323494936) (lf 1107976775717978150) (lf 4094124083)) (node (lf 65426781003847) (lf 9371846809433940754486) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 1125997774183022642) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 160532187643941) (lf 3506553) (lf 1044925280483049492) (lf 160532187643941)) (node (lf 516153) (lf 8043564128240474112028) (lf 9003056058540317540434) (lf 516153)) (node (lf 138003542139091) (lf 88519812939784) (lf 138003542139091) (lf 138003542139091)) (node (lf 13946297033705294348346) (lf 801715503818178568) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1417261) (lf 918821190502998046) (lf 7748515298953851863062) (lf 1417261)) (node (lf 57729259970569) (lf 7600869293167915466782) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105565) (lf 107756703195150) (lf 2105565) (lf 2105565)) (node (lf 3318163) (lf 9224263824355973709832) (lf 3318163) (lf 3318163)))) (node (node (node (lf 44531361898509) (lf 3162419) (lf 1044942872669356044) (lf 44531361898509)) (node (lf 1499191) (lf 6641539514444890226704) (lf 9224254832549881741348) (lf 1499191)) (node (lf 1522263958689046594) (lf 7379535393577343860780) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 17114652847) (lf 10805411866) (lf 17114652847) (lf 17114652847))) (node (node (lf 1270064576834289691) (lf 3539291) (lf 882803388063301646) (lf 1270064576834289691)) (node (lf 1126004373065261234) (lf 7600842268271616311320) (lf 9224263847445717893170) (lf 1126004373065261234)) (node (lf 122609976631495) (lf 8043708259921224646714) (lf 122609976631495) (lf 122609976631495)) (node (lf 1684412239320891446) (lf 1157562556342026308) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100617059377319) (lf 3408255) (lf 1098976173398310932) (lf 100617059377319)) (node (lf 1515697) (lf 8043618171436002656284) (lf 1126034055449444460) (lf 1515697)) (node (lf 6241755165) (lf 1157552656710696968) (lf 6241755165) (lf 6241755165)) (node (lf 68727732084845) (lf 1098953083653832712) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4228243495) (lf 810742495423397932) (lf 1098960780235997206) (lf 4228243495)) (node (lf 119310502109321) (lf 9150422816960100646942) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 141304022384654) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 1342291980) (lf 3293453) (lf 3293453)))) (node (node (node (lf 46732801155093) (lf 3473729) (lf 127550597431308) (lf 46732801155093)) (node (lf 105015642841239) (lf 7600833256674315042832) (lf 1098968476817391652) (lf 105015642841239)) (node (lf 64327672045651) (lf 9298113870836938735660) (lf 64327672045651) (lf 64327672045651)) (node (lf 16174948529) (lf 945846092506480676) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302559) (lf 3211625) (lf 1044943972181000206) (lf 1302559)) (node (lf 12685107373) (lf 6641539521041959993372) (lf 9076689904751377694788) (lf 12685107373)) (node (lf 5973401673) (lf 9298113886230101524552) (lf 5973401673) (lf 5973401673)) (node (lf 9150697582724241866934) (lf 1126008766681628705) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 57727112224777) (lf 981863889644314640) (lf 1044950569250865172) (lf 57727112224777)) (node (lf 117111747322053) (lf 8855419025868775440412) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087583) (lf 141298250317836) (lf 6376087583) (lf 6376087583)) (node (lf 9445872513900345000124) (lf 891787497707880456) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11879702701) (lf 1135002771931029550) (lf 1044926379994693658) (lf 11879702701)) (node (lf 44535388872717) (lf 9298113863140357341214) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 127554154201108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326231) (lf 115454224007180) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 92919001391241) (lf 3473695) (lf 134148203429900) (lf 92919001391241)) (node (lf 133053122248883) (lf 1080976068271767619) (lf 1044950569250865178) (lf 133053122248883)) (node (lf 14966972615) (lf 9371846801737359360040) (lf 14966972615) (lf 14966972615)) (node (lf 136904835670185) (lf 1157540563022135318) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117658348617879) (lf 3490121) (lf 738672804676943886) (lf 117658348617879)) (node (lf 8120639513) (lf 7822320286348798918672) (lf 9002902911963730853926) (lf 8120639513)) (node (lf 1098997070630109380) (lf 9372080992216517935150) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675405039931916340) (lf 882803394304573490) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 270367) (lf 3162487) (lf 891795194289242132) (lf 270367)) (node (lf 8523341855) (lf 6862963500321660567580) (lf 9224317901636362715206) (lf 8523341855)) (node (lf 1794139) (lf 9372026973210245202010) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 135250735710316) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8560118005452542083208) (lf 927827290380328988) (lf 7305649325995941199894) (lf 8560118005452542083208)) (node (lf 126458200178887) (lf 8043555122140730982430) (lf 126458200178887) (lf 126458200178887)) (node (lf 1056863) (lf 10804690958) (lf 1056863) (lf 1056863)) (node (lf 2105597) (lf 9076599799773481287688) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1207006484530167821) (lf 3457321) (lf 91266713174028) (lf 1207006484530167821)) (node (lf 134702591025331) (lf 5829873768000938803216) (lf 7231925407792333471780) (lf 134702591025331)) (node (lf 14027448521) (lf 7379508371979579588652) (lf 14027448521) (lf 14027448521)) (node (lf 68727060930605) (lf 97867339808794) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 828750302635278472) (lf 3342675) (lf 882795691481792526) (lf 828750302635278472)) (node (lf 4228341787) (lf 6862900447727854010392) (lf 9224480013630762303526) (lf 4228341787)) (node (lf 65426780905495) (lf 9298239977124063477814) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513076) (lf 891820487016497220) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125906229502117) (lf 3244411) (lf 882796790993436692) (lf 125906229502117)) (node (lf 1056825) (lf 8043591149838238384156) (lf 1108000964973789266) (lf 1056825)) (node (lf 16846151899) (lf 141296371138568) (lf 16846151899) (lf 16846151899)) (node (lf 140204713140411) (lf 1044909887320064008) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 7315234853) (lf 981871586225709086) (lf 9076680872263355498518) (lf 7315234853)) (node (lf 114912455614661) (lf 9150395795362336374814) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 108862456250382) (lf 1777825) (lf 1777825)) (node (lf 3449251) (lf 9076743914961557405704) (lf 3449251) (lf 3449251)))) (node (node (node (lf 82209907356971112272592904) (lf 3309875) (lf 1126007667169984524) (lf 82209907356971112272592904)) (node (lf 65424767508503) (lf 7895918111459421437968) (lf 9002902910864219226148) (lf 65424767508503)) (node (lf 133605092925651) (lf 9297996777246626889772) (lf 133605092925651) (lf 133605092925651)) (node (lf 139654084739246) (lf 141303619682330) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 33537051025421) (lf 3440993) (lf 97863783038990) (lf 33537051025421)) (node (lf 1548349) (lf 9297969744653746339864) (lf 9224317890641246437426) (lf 1548349)) (node (lf 118211661586583) (lf 9150566947541339553850) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672215) (lf 1157540566243360838) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1035927981531660455) (lf 3539327) (lf 945863679390810132) (lf 1035927981531660455)) (node (lf 2105521) (lf 9371783744745506291740) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 1157559253780561928) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 882780298318872584) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12819226791) (lf 927836086473351212) (lf 801730896981164058) (lf 12819226791)) (node (lf 8560262142083443769540) (lf 8043681222930297585694) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1099005867796758692) (lf 8657256468) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293455) (lf 107756703039500) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1243039680132481045) (lf 3178821) (lf 134148204101644) (lf 1243039680132481045)) (node (lf 135801968418967) (lf 8855211853688846254096) (lf 9224471005331995918372) (lf 135801968418967)) (node (lf 64327403610181) (lf 9371909854331165917228) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 1157552658589745188) (lf 16443662547) (lf 16443662547))) (node (node (lf 34636696870927) (lf 3244397) (lf 1126008766681628686) (lf 34636696870927)) (node (lf 12685058205) (lf 7526983236581629083676) (lf 9002956971651933814852) (lf 12685058205)) (node (lf 8120901717) (lf 9372081006510169096264) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 1044950573076250706) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101716168335525) (lf 1143993478645571600) (lf 1126015363751493652) (lf 101716168335525)) (node (lf 1026937276964864197) (lf 9372026939125384740892) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523604047) (lf 107762944606220) (lf 8523604047) (lf 8523604047)) (node (lf 14093889002893577470046) (lf 1107960283042889736) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 11879686313) (lf 1144014369366499382) (lf 891810587452260378) (lf 11879686313)) (node (lf 12249052440094493409292) (lf 9298140884738121613342) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621361844068098120) (lf 134151224066068) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473689) (lf 135247849226252) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 92369178460297) (lf 3195173) (lf 882795691481792524) (lf 92369178460297)) (node (lf 31339638579237) (lf 1135020364117164099) (lf 1126015363751493658) (lf 31339638579237)) (node (lf 1712209) (lf 9298239969427482083368) (lf 1712209) (lf 1712209)) (node (lf 9150634525732254580904) (lf 88520753250326) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 3490125) (lf 1044917583901540366) (lf 1253401)) (node (lf 16711622839) (lf 9371864802941729341456) (lf 945847188461338662) (lf 16711622839)) (node (lf 48934106587207) (lf 7822338320538517733428) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576213) (lf 1157540564901183538) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1319071) (lf 3277175) (lf 115454224056340) (lf 1319071)) (node (lf 17114325179) (lf 8043555121041219354652) (lf 9224416980828165046342) (lf 17114325179)) (node (lf 52232909905947) (lf 9372081028500401651824) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979483) (lf 1157560360539963508) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7181033517) (lf 1080949679992627228) (lf 9002749780780306956310) (lf 7181033517)) (node (lf 57729259987013) (lf 6862972508620426952734) (lf 57729259987013) (lf 57729259987013)) (node (lf 106390194915959185433296928) (lf 17247191054) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3187075) (lf 882780301003620360) (lf 3187075) (lf 3187075)))) (node (node (node (lf 43433863667727) (lf 3195179) (lf 891810587452260364) (lf 43433863667727)) (node (lf 134702591025317) (lf 6862891436130552741904) (lf 801730900873592868) (lf 134702591025317)) (node (lf 16174948557) (lf 7896017206044386557996) (lf 16174948557) (lf 16174948557)) (node (lf 13429734148749316948012) (lf 108862456250394) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 972878685320454280) (lf 3359063) (lf 90167201529870) (lf 972878685320454280)) (node (lf 8254873651) (lf 8855148807692109463576) (lf 882803390747803698) (lf 8254873651)) (node (lf 103367511432038939215052822) (lf 7527172404258653405242) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298276040562678857908) (lf 1044942876494856260) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 125356406538405) (lf 3391869) (lf 91266713174036) (lf 125356406538405)) (node (lf 1564857) (lf 7822239228152575868956) (lf 9224480037820018114642) (lf 1564857)) (node (lf 6241869909) (lf 747686057956655112) (lf 6241869909) (lf 6241869909)) (node (lf 140204578857147) (lf 74768132980744) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 90673421238059478307602444) (lf 774711499381112872) (lf 891795196839772182) (lf 90673421238059478307602444)) (node (lf 128107132035271) (lf 9297978755151535980574) (lf 128107132035271) (lf 128107132035271)) (node (lf 876611) (lf 141302814277646) (lf 876611) (lf 876611)) (node (lf 3178761) (lf 9076842994153359736840) (lf 3178761) (lf 3178761)))) (node (node (node (lf 114910844559497) (lf 3359031) (lf 1098987168514752524) (lf 114910844559497)) (node (lf 65424633258007) (lf 9297870661063897497616) (lf 945846088949710884) (lf 65424633258007)) (node (lf 119861130461395) (lf 8043681230626878980140) (lf 119861130461395) (lf 119861130461395)) (node (lf 1974385) (lf 141304022384666) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736280084) (lf 3539297) (lf 891820483057057806) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 7822320290746845429784) (lf 1098976173398786098) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 9372026955618059157562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421719) (lf 108862456561734) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1384489) (lf 783705504496336912) (lf 1107993268392067092) (lf 1384489)) (node (lf 581699) (lf 8043699236229295472668) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 17247092748) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672121417788) (lf 1107960283042840584) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3288719377) (lf 1080958476085649452) (lf 1044925280483049498) (lf 3288719377)) (node (lf 8560262142083443769480) (lf 8043699237328807100446) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 97867339808788) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 7247872012) (lf 3490065) (lf 3490065)))) (node (node (node (lf 47830836387863) (lf 3293509) (lf 1126034055449444364) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 6862972500923845558288) (lf 801732000385220646) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 9372080991117006307372) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1157559255659610148) (lf 16577880243) (lf 16577880243))) (node (node (lf 52228882882575) (lf 3375473) (lf 1108000964973576206) (lf 52228882882575)) (node (lf 16980091037) (lf 8043492070646436053020) (lf 9003056050843736145988) (lf 16980091037)) (node (lf 8120901657) (lf 9372062994310682837068) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950943288) (lf 1098993768604794962) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 128104984289447) (lf 810731500307120152) (lf 1126027458379579412) (lf 128104984289447)) (node (lf 125358554316997) (lf 6862945487022662680606) (lf 125358554316997) (lf 125358554316997)) (node (lf 14967070927) (lf 115459526115340) (lf 14967070927) (lf 14967070927)) (node (lf 14093889002893308837950) (lf 7748371176069194350600) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 16174686377) (lf 954865381221621818) (lf 945863679390810138) (lf 16174686377)) (node (lf 14832738501) (lf 9372026940224896368670) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803303) (lf 141303753916436) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244315) (lf 945838390622994444) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 40133852274697) (lf 3440925) (lf 91262015455244) (lf 40133852274697)) (node (lf 168228903354419) (lf 1135009369000796218) (lf 1126007667169984538) (lf 168228903354419)) (node (lf 1504253957957607494) (lf 7379481348182792060968) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 132506789388457) (lf 1157515274254319638) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1252047979033067543) (lf 3260743) (lf 108856348934158) (lf 1252047979033067543)) (node (lf 3825655833) (lf 7822230214356251344912) (lf 882796793678037030) (lf 3825655833)) (node (lf 134705007206611) (lf 7600959373956556062766) (lf 134705007206611) (lf 134705007206611)) (node (lf 2007157) (lf 1044926383820439590) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550765582) (lf 3506545) (lf 134148204101646) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 6346436651858344083484) (lf 9076897070334237114436) (lf 4228341791)) (node (lf 14564368585) (lf 9298239993616737894484) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554777) (lf 1157559260223012968) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101716168319113) (lf 774704902311346204) (lf 1126034055449444372) (lf 101716168319113)) (node (lf 1468216364308684866) (lf 6420241643651337650206) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967038111) (lf 10805411852) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 7231871349203642138632) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 24740957921293) (lf 3162407) (lf 1098968476816801804) (lf 24740957921293)) (node (lf 64324987412517) (lf 1135039055815114819) (lf 137447141638170) (lf 64324987412517)) (node (lf 5436448841) (lf 6862972516317008347180) (lf 5436448841) (lf 5436448841)) (node (lf 1007723) (lf 1125988427595989014) (lf 1007723) (lf 1007723))) (node (node (lf 48932092846101) (lf 3457359) (lf 108856348983310) (lf 48932092846101)) (node (lf 16711622825) (lf 6346382606463792283672) (lf 9003056034351061729318) (lf 16711622825)) (node (lf 52232641470535) (lf 9372026952319524274228) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104933028021) (lf 141299190431794) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29140078370853) (lf 3424633) (lf 882795691481792532) (lf 29140078370853)) (node (lf 17114325167) (lf 7527055294175667142684) (lf 9224471024023693590598) (lf 17114325167)) (node (lf 104576584825608357357961242) (lf 141302814277665) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243630651) (lf 74767730311176) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 163834346455084) (lf 783713201077731358) (lf 801723204292198422) (lf 163834346455084)) (node (lf 57729259986953) (lf 9297942726354516951070) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826977) (lf 91270269943822) (lf 1826977) (lf 1826977)) (node (lf 3260675) (lf 891787500258377736) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187857) (lf 3506477) (lf 1125997771565187084) (lf 1187857)) (node (lf 1098979476296319140) (lf 9150287701274697891856) (lf 882795694166409252) (lf 1098979476296319140)) (node (lf 1728595) (lf 9371756731943835041836) (lf 1728595) (lf 1728595)) (node (lf 17114734767) (lf 141301337702426) (lf 17114734767) (lf 17114734767))) (node (node (lf 1270046982769180699) (lf 3391835) (lf 91266713174030) (lf 1270046982769180699)) (node (lf 138001528610995) (lf 6641602569237720039448) (lf 8560181060790966075442) (lf 138001528610995)) (node (lf 135804250415303) (lf 9371846811632964010042) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 1157559257807093828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 161631296618535) (lf 3539325) (lf 945853783786012692) (lf 161631296618535)) (node (lf 1548465) (lf 7600896313666168111132) (lf 9224471042715391262824) (lf 1548465)) (node (lf 8389369941) (lf 891801246032773128) (lf 8389369941) (lf 8389369941)) (node (lf 1135045111048782010) (lf 945830694041534472) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 12617883812) (lf 1116985074618228776) (lf 9076743922658138800150) (lf 12617883812)) (node (lf 128107132035269) (lf 7896044219945569435678) (lf 128107132035269) (lf 128107132035269)) (node (lf 16242229476) (lf 135250735710222) (lf 16242229476) (lf 16242229476)) (node (lf 3195149) (lf 9076897037348888281096) (lf 3195149) (lf 3195149)))) (node (node (node (lf 936845490254913672) (lf 3375425) (lf 1098993765584617484) (lf 936845490254913672)) (node (lf 135802102669491) (lf 6641602564839673528336) (lf 9003056033251550101540) (lf 135802102669491)) (node (lf 48933972369477) (lf 7822347323339725979692) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161131920359472) (lf 1157532867380150308) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 120958896832669) (lf 3309923) (lf 1107993268392067086) (lf 120958896832669)) (node (lf 8389107757) (lf 6198817663272125448220) (lf 8560181070686570725444) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 9371864833728054919240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363734) (lf 1107994370789785670) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 26940786663433) (lf 927820693310562320) (lf 1098987168514752532) (lf 26940786663433)) (node (lf 1459208065542299714) (lf 8043744272225569259548) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 6376087639) (lf 10804740108) (lf 6376087639) (lf 6376087639)) (node (lf 139104664395965) (lf 675614718144200712) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3288670225) (lf 918829986596020270) (lf 882796790993436698) (lf 3288670225)) (node (lf 1794255) (lf 9150512888952648220702) (lf 1794255) (lf 1794255)) (node (lf 16577781927) (lf 141300532297748) (lf 16577781927) (lf 16577781927)) (node (lf 3211543) (lf 90162369560588) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1188989885655154697) (lf 3359007) (lf 115454224056332) (lf 1188989885655154697)) (node (lf 133603213615283) (lf 1080973869248479299) (lf 1098987168514752538) (lf 133603213615283)) (node (lf 14027448519) (lf 9371765736944066543656) (lf 14027448519) (lf 14027448519)) (node (lf 136905372803273) (lf 882794047717539862) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118209782161559) (lf 3408201) (lf 134148203380750) (lf 118209782161559)) (node (lf 8120639541) (lf 9150422809263519252496) (lf 7748524314949199642662) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 9298140893534214635566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 1107976778603741222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 122058542678175) (lf 3277173) (lf 1126034055449444366) (lf 122058542678175)) (node (lf 8523341879) (lf 6420241642551826022428) (lf 945864780647383110) (lf 8523341879)) (node (lf 14564270233) (lf 9372026971011221946454) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360920) (lf 1126027458849489000) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6789194545579406164104) (lf 837755297094647836) (lf 945838390623027222) (lf 6789194545579406164104)) (node (lf 117661570236615) (lf 7527046288075924013086) (lf 117661570236615) (lf 117661570236615)) (node (lf 778333) (lf 135250735710220) (lf 778333) (lf 778333)) (node (lf 1056889) (lf 7748434226463977652232) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1206988891270283277) (lf 3309863) (lf 891803990382395404) (lf 1206988891270283277)) (node (lf 93091568025198314593337380) (lf 5756068777307456864272) (lf 7748380198661611896868) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 9297942734051098345516) (lf 5436416017) (lf 5436416017)) (node (lf 68726792478765) (lf 91270269943834) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 84628054252200188107194376) (lf 3227987) (lf 134148203429902) (lf 84628054252200188107194376)) (node (lf 33539064487963) (lf 7822122132363240767512) (lf 1125991174495895590) (lf 33539064487963)) (node (lf 47834326425623) (lf 9371864823832450269238) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 1157562555134066738) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 160532187676709) (lf 3539321) (lf 90167201529876) (lf 160532187676709)) (node (lf 516145) (lf 6862999529118679597084) (lf 9076843034835289964626) (lf 516145)) (node (lf 16846135515) (lf 141296371073032) (lf 16846135515) (lf 16846135515)) (node (lf 13946306040904549089338) (lf 882780298318807048) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 3288702989) (lf 927828389891956766) (lf 8560172038198548529174) (lf 3288702989)) (node (lf 99135164195684672269221896) (lf 7822230222052832739358) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1810593) (lf 107762944606222) (lf 1810593) (lf 1810593)) (node (lf 3326211) (lf 8560235080896750436360) (lf 3326211) (lf 3326211)))) (node (node (node (lf 26939175854089) (lf 3195187) (lf 107759387836428) (lf 26939175854089)) (node (lf 31339772796967) (lf 6862900443329807499280) (lf 7748524313849688014884) (lf 31339772796967)) (node (lf 1522266157712302146) (lf 7527109346167288709164) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 15503843503) (lf 8657928218) (lf 15503843503) (lf 15503843503))) (node (node (lf 15944730714125) (lf 3318163) (lf 891810587452260366) (lf 15944730714125)) (node (lf 137451705696443) (lf 6862999526919656341528) (lf 8560235103986494619698) (lf 137451705696443)) (node (lf 135804653068499) (lf 8043735281518988918842) (lf 135804653068499) (lf 135804653068499)) (node (lf 1684415537855774774) (lf 945864778902454305) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 127005875314855) (lf 3441023) (lf 1107983372787269652) (lf 127005875314855)) (node (lf 1515681) (lf 8855274910680699322396) (lf 1126035154961088620) (lf 1515681)) (node (lf 8389369885) (lf 88519813726216) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084797) (lf 1107960283042791432) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3154436111) (lf 837764093187670060) (lf 1107967979624955926) (lf 3154436111)) (node (lf 128106595131529) (lf 9297996769550045495326) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 88520752545812) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 1744945164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 46732801187861) (lf 3506497) (lf 1099005860212703244) (lf 46732801187861)) (node (lf 135802505322675) (lf 7822194185559232315408) (lf 1107975676206350372) (lf 135802505322675)) (node (lf 64327135158341) (lf 8855401020266358947884) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011328954544) (lf 1157540563961659428) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 17044242358287) (lf 3309929) (lf 108858899480590) (lf 17044242358287)) (node (lf 12685107357) (lf 6715326497336932417564) (lf 9224263857341322543172) (lf 12685107357)) (node (lf 8120901719) (lf 9298239987019668127816) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957162926262) (lf 1126008769299300422) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 89464347826477860678582280) (lf 1080943082922860560) (lf 115455969345556) (lf 89464347826477860678582280)) (node (lf 125907840344261) (lf 9150566931048665137180) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054863) (lf 91270269943820) (lf 6376054863) (lf 6376054863)) (node (lf 1153060609606779068) (lf 945830694041632776) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11879702697) (lf 837768491234181172) (lf 91266713174042) (lf 11879702697)) (node (lf 51132458639373) (lf 8043744273325080887326) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642281) (lf 141302814277652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 127550328307724) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 110511187435657) (lf 3490079) (lf 135247849275404) (lf 110511187435657)) (node (lf 133053390684339) (lf 1135019264605519939) (lf 115455969345562) (lf 133053390684339)) (node (lf 1695943) (lf 9371864816135868874792) (lf 1695943) (lf 1695943)) (node (lf 9150666052579048063176) (lf 1044923634303172630) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117659959230615) (lf 3539273) (lf 882787994900283406) (lf 117659959230615)) (node (lf 12416639157) (lf 9150485859658302554128) (lf 9076689888258703278118) (lf 12416639157)) (node (lf 1098999269653364932) (lf 9371765743541136310324) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1675407238955171892) (lf 891810593559330866) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 270365) (lf 3211639) (lf 90162369609748) (lf 270365)) (node (lf 12819325111) (lf 7379472334386467536924) (lf 1044943972449714246) (lf 12819325111)) (node (lf 67626206978131) (lf 9298276025712291807322) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445854496202495295672) (lf 141303753916524) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8560118009301034123400) (lf 954848888547205148) (lf 7748371183765775745046) (lf 8560118009301034123400)) (node (lf 1646665) (lf 9150359766565317345310) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 17247141902) (lf 761945) (lf 761945)) (node (lf 2105593) (lf 9224173752363426136072) (lf 2105593) (lf 2105593)))) (node (node (node (lf 25840603766799) (lf 3506473) (lf 1107976775717404684) (lf 25840603766799)) (node (lf 103915996995749) (lf 6346382602065745772560) (lf 7305712384087305895972) (lf 103915996995749)) (node (lf 16174948559) (lf 7527082324569524437036) (lf 16174948559) (lf 16174948559)) (node (lf 62129722466349) (lf 97865192325146) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972865490711134344) (lf 3391829) (lf 891802890870751246) (lf 972865490711134344)) (node (lf 8254906427) (lf 7822131139562495524888) (lf 7305793456577180106802) (lf 8254906427)) (node (lf 103367511432038939215151174) (lf 9372026953419035902006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298276040563618382004) (lf 1157533969039278148) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 98967590600869) (lf 3277179) (lf 891803990382395412) (lf 98967590600869)) (node (lf 1056817) (lf 9150395794262824747036) (lf 1126015363751706706) (lf 1056817)) (node (lf 16846119123) (lf 725162012505718792) (lf 16846119123) (lf 16846119123)) (node (lf 139105067229403) (lf 74774038544392) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 4094009357) (lf 1116979577060089886) (lf 9224254824853300346902) (lf 4094009357)) (node (lf 119310502125765) (lf 9297969747952281223198) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 115459526115342) (lf 2105553) (lf 2105553)) (node (lf 3482023) (lf 9224317867551502254088) (lf 3482023) (lf 3482023)))) (node (node (node (lf 82209907429036952849072140) (lf 3326259) (lf 945864778902454284) (lf 82209907429036952849072140)) (node (lf 34638307680295) (lf 8043492064049366286352) (lf 9076689887159191650340) (lf 34638307680295)) (node (lf 133605361361107) (lf 9371783753541599313964) (lf 133605361361107) (lf 133605361361107)) (node (lf 131956832059566) (lf 135250735710234) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 51129237069837) (lf 3473761) (lf 1098976173398310926) (lf 51129237069837)) (node (lf 4094124085) (lf 9371765728147973521432) (lf 1044932977333436466) (lf 4094124085)) (node (lf 135804116164759) (lf 9298140900131284402234) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672183) (lf 1044943976006484038) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 126455515512999) (lf 702640711203520528) (lf 1044942872669356052) (lf 126455515512999)) (node (lf 2105505) (lf 7527172387765978988572) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 1107974028146950152) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366077) (lf 891787497707831304) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 104465417232550) (lf 954857684640227372) (lf 882795691481792538) (lf 104465417232550)) (node (lf 7969930299079227113608) (lf 9150485867354883948574) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908967) (lf 17247191060) (lf 1908967) (lf 1908967)) (node (lf 3408145) (lf 108856348885004) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1243039680132513813) (lf 3195205) (lf 135247849947148) (lf 1243039680132513813)) (node (lf 105015642742935) (lf 9150359758868735950864) (lf 9224480012531250675748) (lf 105015642742935)) (node (lf 48933972254741) (lf 9298140892434703007788) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 90170758889508) (lf 16443662515) (lf 16443662515))) (node (node (lf 52228882915343) (lf 3309933) (lf 1044950569250865166) (lf 52228882915343)) (node (lf 16980091061) (lf 7600770212876601507868) (lf 9076743947946906239044) (lf 16980091061)) (node (lf 5973385241) (lf 9298113888429124780108) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393817) (lf 1044950570928767058) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 92919941079177) (lf 702645109250031640) (lf 127550597431316) (lf 92919941079177)) (node (lf 116561924391109) (lf 9298275991627431346204) (lf 116561924391109) (lf 116561924391109)) (node (lf 6375989279) (lf 107760797122572) (lf 6375989279) (lf 6375989279)) (node (lf 14093889002893577470014) (lf 1125974681820807176) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 11879686289) (lf 900822184887869498) (lf 945853783786012698) (lf 11879686289)) (node (lf 12249124504285802504204) (lf 9371927861033094037534) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1621361844068098088) (lf 134149076582420) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490073) (lf 137447140917260) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 109961364504713) (lf 3227941) (lf 891802890870751244) (lf 109961364504713)) (node (lf 31339638579221) (lf 1080981565829988419) (lf 127550597431322) (lf 31339638579221)) (node (lf 5436465229) (lf 9372026945722454507560) (lf 5436465229) (lf 5436465229)) (node (lf 9150666052579047833768) (lf 82472030011414) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13745439023113) (lf 3539277) (lf 82470620020750) (lf 13745439023113)) (node (lf 12416622761) (lf 8043708236831480463376) (lf 9002956955159259398182) (lf 12416622761)) (node (lf 65426915254355) (lf 9371864822732938641460) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664576181) (lf 1044932980890206258) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1319069) (lf 3309943) (lf 7247970324) (lf 1319069)) (node (lf 12819292335) (lf 8855211860285916020764) (lf 1098987168515063878) (lf 12819292335)) (node (lf 67626341195803) (lf 9372081032898448162936) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827377979451) (lf 1126034058066739316) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7181131821) (lf 1116978477548462108) (lf 9076536757075279380502) (lf 7181131821)) (node (lf 40136939708425) (lf 7379481342685233922078) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827037) (lf 90162369667086) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 9002893888271801679880) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1215997190170869775) (lf 3244331) (lf 945853783786012684) (lf 1215997190170869775)) (node (lf 134702859460773) (lf 7379400270195359711248) (lf 9076599815166644076580) (lf 134702859460773)) (node (lf 14027432081) (lf 8043591158634331406380) (lf 14027432081) (lf 14027432081)) (node (lf 13429788191944845393964) (lf 141300532297754) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 32437673631771) (lf 3424599) (lf 1098968476816801806) (lf 32437673631771)) (node (lf 67623924949019) (lf 9150296712871999160344) (lf 9002893911361545863218) (lf 67623924949019)) (node (lf 103367511432038389123694614) (lf 8043681238323460374586) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1157552660737228868) (lf 2023543) (lf 2023543))) (node (node (lf 125356406571173) (lf 3416479) (lf 1098969576328445972) (lf 125356406571173)) (node (lf 1564849) (lf 7896026204447548293148) (lf 1099005860212736104) (lf 1564849)) (node (lf 6241869901) (lf 801729253485199368) (lf 6241869901) (lf 6241869901)) (node (lf 140204578660539) (lf 738665108095483912) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 103365905588388) (lf 783718698635870248) (lf 9224263832052555104278) (lf 103365905588388)) (node (lf 114912455614601) (lf 7379535385880762466334) (lf 114912455614601) (lf 114912455614601)) (node (lf 23757406274) (lf 10805411854) (lf 23757406274) (lf 23757406274)) (node (lf 3211529) (lf 9224416946743304585224) (lf 3211529) (lf 3211529)))) (node (node (node (lf 96767761850504) (lf 3359035) (lf 1107994367903711244) (lf 96767761850504)) (node (lf 65425170161703) (lf 6346436645261274316816) (lf 9002956954059747770404) (lf 65425170161703)) (node (lf 133055269994707) (lf 8855337969871575646252) (lf 133055269994707) (lf 133055269994707)) (node (lf 62129722695761) (lf 747687708901818404) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85837127663781805736280076) (lf 3162467) (lf 945863679390810126) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 7822338305145354944536) (lf 1107983372787744818) (lf 4094074925)) (node (lf 8191327264458147414166) (lf 9298276008120105762874) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 141300532609094) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 26940786663461) (lf 819734301515366416) (lf 1126007667169984532) (lf 26940786663461)) (node (lf 680003) (lf 9371864809538799108124) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 10804690956) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792886373586534460) (lf 1125974681820758024) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7583703087) (lf 1116987273641484332) (lf 90167201529882) (lf 7583703087)) (node (lf 8560262142083443753096) (lf 9150503881753393463326) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2023655) (lf 141299189956628) (lf 2023655) (lf 2023655)) (node (lf 3522833) (lf 134148203331596) (lf 3522833) (lf 3522833)))) (node (node (node (lf 47832447000599) (lf 3342661) (lf 1126035154961088524) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7379481334988652527632) (lf 9076599816266155704358) (lf 9076653869361651925142)) (node (lf 102762974726248130400518164) (lf 8043618181331607306286) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315731) (lf 1157560355171254308) (lf 16846315731) (lf 16846315731))) (node (node (lf 86440483642843358226989070) (lf 3408241) (lf 1126015363751493646) (lf 86440483642843358226989070)) (node (lf 9298010295745849426076) (lf 8855148809891132719132) (lf 9224416979728653418564) (lf 9298010295745849426076)) (node (lf 14564384981) (lf 9372081008709192351820) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445950812216) (lf 1157559258746617938) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101716168335497) (lf 837753098071392280) (lf 134148204101652) (lf 101716168335497)) (node (lf 1630279) (lf 7379454321087469649950) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 141301337702412) (lf 17114587355) (lf 17114587355)) (node (lf 17114816759) (lf 738665112927502344) (lf 17114816759) (lf 17114816759))) (node (node (lf 16174686353) (lf 963872580610580538) (lf 1044942872669356058) (lf 16174686353)) (node (lf 120960239378628) (lf 9298275992726942973982) (lf 120960239378628) (lf 120960239378628)) (node (lf 132506789404873) (lf 137449758998548) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277083) (lf 1044917583901540364) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p40868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x303c00c8a890b6e16b41ff836d06de51e472a8c4b004e2d0ea348b429cab1e4c3cc8cb70f2e32e42f78c0f0f2a0d541a581c91caa04c435e54798f2a1e4c65d8797197232c43448799196e0d541a58d891b1a18d435e94151895198e3c98799196e1e5465d85b70b5a198c3198caf28f2521ca4283fea8f31e4c3cb8cb90b660d5c1a88295291651e2a43c7930f2e32e4658879519761a243cc8cb70cc618d462583550696521c6a68d550b921af435985c5039204c430c54878f261e5c65c8cb109ea1e5465d86890f121c0c49587b7106a1e6465b86630c6632bc31a8c4b0b6e16b41aa834b290e0ffc0e4836f079e049478381710d7a04c460746638f261e5c65c8799196e1e5465d87891aa2521c33189010f6a249ca45948919621a2427a8702a9131e4c3cb8cb91aa2522c78283c5079e3b0c76f839713ea1194a4484ef07120da4a46d37f1101522e1498295181e006c56b54899aa23c141e787930f3232dca43866312021ed4493879719721e242d985ad0e061a1c24c46638f261e6465b87890cc5521e0f481eb181e006454454858f261e6465b879519760db465786331aa20f3c782548385c61d7aa40c0eb168551fe492947d927e24f2a3dd47715120014a3cc0bd15ad51de2db835706aa019aa3ac87f104a04baa39c82310fb233c43e4e558f2a1e4c65d8797197232c43448e54a8e31eec3fc4dfd9bfa1bd46f7546f86ce51b62df887528d724c446f4e799b1206cc73c4e558f260d2c2d6835701d62d0c6c68df9019e3952a34c5ad06ae0d2c07554678cfe0b2aa32c5c30431518e2e88c918cee3242458c4510f4f000445888fb0f4d51862ef8652a8bf17841ca53c9828e004441387bd92621ef2418c83127920e22a2ec2590f41516e26a8394a8b308b409754578f2616242dd54558636043aa29c4ef0f1e0a2418586c506721c04a1a886aa88b10eca225405a80a0382a28c7930ca9513e1a185a5021d50c62ce943108fd51363c5853d0e5251262ce94490ef1512e2ce93eb28932524468544783da0712a22c36d07ad510e2838492a88310d42be935b0b760f84283837c8cdf1e64220866ea87f19e413f542d8f3219ba9adc5510aa60df2643c86906712f4e2df935b034d2e7e5e9803b00722e7a5e9cbd3006e321a377d42d06711bae37585c50ddd50f633e8216a87719e4373543989de5012a1bc7bb11b950d63da8926a80b1674402893f11a5036ea0280daa867047c2b080e8a863234c46cc93f116d211e3dc88d90b3906f62a58639037a0fe4423889d91b62272a17c33927d650b64338949929625223f3c9330fcd50ae49f8858a853143438a5427819a22bc3fec91b0ff9399e7338e6506b150962d483dea847172c1bd5421858e09aca0fc6810431507630a8716a83707d41798131283335b46b58358a82f07d41799415826206faa09c36d091d3a0e7408e8306b150460708231100e216e494885aa81f19e42e3540d82620bcc121540b8bba171aa04c2f303ea0d6205ac1210169042608e8108a80f0db41ef540590160ce43dc886ea807157c3b85401862e0b229ffc7ff27fb23ec42053fb8d02171a9fcc559093102ee09080baa7ef047418d8108a7eb17842e353f38bbe171a9f8c91b0fa51df63c585710ef912ae25584a10b394fbe3bf85df0de1217e4a5885ea7db1e2c2ba877ca7d71e2c3be53e98f1a153c19c80e110d24f9e49f8804a7cb1e4433383391206241443653e3915e246c49a53e18ba2171a9efc67d0b8d22f64a588bc91fb23f4450c94b114118ee31d93dd907623ce49888f2a7b720ec3ce88f30c7d4f66414814691c323842df48898bbe1bb23f4c8fb0fd120fe46788888f4b1e9441f81a88f6320c422887b111694f5e0e781aaa7ab0d7436285f307114f4e9c78826a7a31e8c3fe53cf8f6221129e6c7ab10854f2e3d88830a7931ec444553bf86be4efa3fdc7fb0fa324cc3e847a18f42052a9e3c889119e20ba9e2c5d70c2d1ea642987a927871e9c00053c186be12b49dfc38b08a24ef6441893311594eee1b593b990ea1e743cdc79b00014ede41f812b0f4a207a9dac35f08de4eaa412c7b110494ece9ae81a4889f0d7c22753b1a71e20ea9d7d37f11554dd60009375025d1f8649887e0a75b033c06548b3919e22ca472c8e50b7d4eae2df844f11cb23949d4c8fb116120a62df8829126623829d3c35f08a2082c9d2c8b3119e21529d1cf1d08de3b229d0c16502914e2e2df938b04151e8641487a1109e082a9cfc0cf00ed4e769ab884ea737081c9ccc84f272f1e844148148a72b096c105539391ca16fa9c8c84d271f24c440d538d844e08223e2c9310f894e2e472938991f6214a3d1c91b0f454e1e0d69385a6ba06a2648c7970f2a08ec35a4c2d8f321e546488c2ca70720f43d08829028d4e063d18000a6ff24c443a537d8f2e1e4c26986e6a6f70aec1054c918f321e5431b863919214db60a58c2fa6da20a2616cc2f0c6630b23d6c5bf11ce1eae3d687ab00014de6096937780024dd640d89310f354dce0678034a6e30e2c9b7c88326db1e843cfc79f00014dae2df838b26d323849b3c93311054d962df935b03554d8e48d883ea6c31e94471c8e30b7d4d7e373827509bd4d762df935b907e246c4715359907a4d5e499882888970d7c2255355885a07a42f88666a6a716dc2d9838d07a9) (ReplayFast.packedGroup 6 0x16dc1ab83550d8a0b9c0458bfd0ae61674080804d1513018c550488f8f261e5c3cc8d1b051e1e5468e868b0f12249437f87030fe252fc571821b1ac237e43ca87970cc60d5c1a885b3017a000c35f88d3111e1e4c3cc8d1d0a9e045c68d87890b4a2a241b085cf091237ac60b836d19e2305400a8aa1085e16741d784a906fe13746874c178f261e6454e83790052005c5504a89982e52ac2e88a9d151239546f954bf851e045c27e8069015537f66fe8df8a97b1e5c3c985e704e619f43744835920a20d2a5dc7970f2a122433a86b28fe724a43f9486b90d60ce2a5cc5cb0c2d52de2f08652a96b1e643c983550686075c0e78c92a9671e64a2854b1823202bc02d94af8fe624a43ec485d92962172a56c35706a216cc05c54ab8f321e4c2db85ad06ae0d541a583e507c6345403180e9289e34045508b7517fa00e40608d9ca95324b4a53c8db0fed52961ce8ec9095a3aea334c1df0cd152262f89488a9230ba407054838d16520aa3bc28f0e051e76a3b879d1d6e0e9c75f4c158f321e4c60a85ed292130563cc8793182a33c2a51d49d11a152863f9892911a91ede3db87daa93f1eec466549d9296203a48bc933122d526e0bb948ea9334e94103549795123952a4ac7970f260d441a1827b04fa19c42f284db0dcd51de3ce83ad28ed520676f8efb095a3c5a72ac7990f2a1e4c72a94811a39524e0338aa0a92317cc60f548f8ba204f260ac5ef182952260048d4ca90f137c37354858f2e1e543c98d1f0d8a344aa40c63718f951ee3ca87930f3234742db835706aa0d2c03381c9154631f401586371b1139563cc87931ca951de1cf8ed8a8231e643cb861f0f26346c5718c1f19e217cc0058d4c9cab18cc31c8c789a930d441a582409a8b0f3c1bc4cfda8e604b267cc7990f2e17740c1861898cb1eec3ef4a9d86aa2a743c9879519fe1e6467c834b0392319431a8e7887070e0c673d3690b7d327e3408244982f1e5c3ca85b30b5a1ad4331867509212d7e08b9410953b0d541a581c50f261e5c67e879919f2327c2f68ce70bde305c6598a9d0f2a33fc2d683570696319431a8d89004e2d7a659c5b706ae0d5400c806696bf03ac5af4c9f99661e4c2e687970f3216b41ab834b01d62d7c64f8cb98bae1862657c92b0e05327e3c98caf193e32cc3ca8cff0f3233e42db835706aa04c40c48c6500ce27d454e4cb78b9a1e643cb85dd02f21862657ccb30b9a1e5c3c98cfd0f2a33fc3cc83510686086c3458caf1e26518c35a8ea70b8a19c430c8f1702f232dc7454caf8f261e5467f879919f20d541a58cae996f09f412d82e699670d2c1aa87930f3233e43ca8cff1e0a32be31a81c518c932b6a36836a91bf237c2df4c97900a24fc3f84c4b8f6e240a607c35106961a1c1254ad786a20d2c1254a8986aa0d2c0e049f58c6a009c6c446218f321e5c7838e7d0312187e31085c10c3d1e766a48d45073a353235ec703076624ac35bc9051125198e35e85c30d6d0b9e3cc87970f2a1e4c3c485b30b5a32ec65b8cb90cc632b421684f90bda1e7417389f51896079431a866912021ed44488a8915ae0eca5a1c125049527d63c982e70f3232dc3cb8cb90cc632b42f6879519760d441a58b430d16325c4fa8caf0c663c1412581358f321e5c09a81310c412b5e1b0849893eb2a243c9879719721e5465d8b430d16325c4fa8ad7052a1e6465b8663195a17b427c842d0b6e16b41aa834b07fe07241b0812502620ecc607889703d205c4658c7bb10712d0e3c98797197227d456b829505ce1e6465b8663195a17b427c842d0f2a32ec3c485b70b5a3c4c3818633125632bc3db889315120ecc1b083fe95131e4c4fa8ad70cc632b4001800728ee2a224facd5105ce1e743c98799196e1e5c65c8663195a17b43ca8cbb0b6616b41ab83510696312c31a8f051e261a2c64b8499049602f42e58875831204ea173c7930f3232dc3cb8cb90cc632b42f6842d0f2a32ec3c485ad06ae0d2c34388751896079431a82e70cd223fc3d9893d0ebe153ca40487590ea17243cb87950f32198c30b85c50d6a18841aa834b282921d63c98799196e1e5c65c8663195a17b43ca8cbb1caa3c123cec7930f3232dc3cb8cb90cc632b42f68795197632c4344879d06f6508c2e78f068f3b1e543c98cbb19621e6465b8663195a16dc2d6879d07fe32ba3cec63306c63b0a331c7930f3a32bc33180030b6e0d5c1aa806716862a223cec7930f3a303c33180030b660d5c1a8947a8f3b198c00187930b6e16cc2d6835706a20d2ca42879d0bd60f7c1b68cb1290e37ca3ced48529123c4c1f58f050c1a523c1cb879313ea1e5c3ca85b30b4a1af4359821b0ce219d433b8f171df63a9c103884d0f3a21d41b38ec307723b7c26e84ad1965523ea428f050c1a1804a448f130b6616b41b68491291719d42e354898f261e5c65c8795197616cc2d686870d1232c41b68498a90f02f456b806b290152163ca879319761e6465b8e558c6a312c6a8c35506960712331c7930f2e32e43cc8cb70f2a32ec2db85b306aa0d4433185eb0bde303c72a8d5107be066431a86330ba6312c657813106da325c35e868b1aa939563c98799196e1e5c65c86630bde303c00c8a891caa2d0c65754798f6622641fb4b438f261e6465b8795197618cc6c48029168539563c98799196e1e5c65c86630bde)) (q (ReplayFast.packedGroup 6 0xd0c2d2804f00f20d5c0868bfd017e33742d98351020206f605c8ae282031e4c3cc83430b4a013c03c8357021a2ff43ca8d1d0f2e346c3c485b30b5a13f414a807d00f6343c173845309c214e435f86e50dbe1c642e381010d0e1a2c2478ca70ba608346a4410185d2153c3ad947f0dfd03fe3ca87930f323474174854f022e1e5c68d87890b6e0d5c1aa868909ea1d6c49e8941128a1ecc3da87b90fe2234c45c880b0b3a11fca4883ed153a0f84680842508422a8467880671966005c0018c1f15c60a4c057404f81fe1e643c9835506a20d2c1a181c918f2013c08081b52831040602787930f320d2c1aa80ff039206f2027c7930f3203fc02787b3127a1e5468e82e90a9e1e5c68d878929061d7c6078ca681ff040407f804f0f6622dc3ca87930f3234742a787971a3616dc2d6835506960fe41ff836106da174c684868909ea11fc0358ae30036071409d43f9953a0d541a5885907f2362242cc7990f260d541a5802d111d0fe60e28e548203013c3d9893d116e1e543c987991a3a0ba42a787971a361e242db85ad19e213e40808d090d121d7c09a83ff153a0d8c72a8ec708fe198c09883f8826b174c1bd4101824a013c3d9893d10b21e543c987991a3a0ba42a787971a361e2408083f9026a329c345828f0eb621a4117488f838a31e2434c2010e321e4c3cc834b06860b3415e8cdc87f31e643c987971a36305430f8d83019e392a09ac0ff0f261e64098817718f21e4c3cc85b706ae0d540318aa1004e35c4a5a8d5c820303fc092804f0f6621643ca87930f32347417487971a36040465381350d0e0fe40c487970f2616cc2d683510696374412284931bfa135c13a86ea87f31e643cb8c150c3e37ba09ac7930f321e5468e804f0f661e5c68d82e910b204940808ca707f204d40988c151bdd0fe63ca87930f323474174804f0f6624f42a787890ebe045c4029491037b06e463c41018d160a3c11840ff809e1ecc3ca87930f3234743cb8d1b111e1a1c3458ca707f206f43c987990b6e0d541ab806715421e5468e854f022e013c3d98805111e1a1c3cb8d1b0d16329c1fc949100522a740808d090b6603fca0343f98f321e4c0808d090b6e0d541ab8067154222643ca8d1d0a9e16cc2d6835110d202f424c8ae306c20db454e802908562a241fc488f8f321e4c02787b3020234242db835506ae019c550893d100a1e5468e82e90a9e1e242d983510ebe223c05e8ae300d2329c43480ff07be0db454e8029151339546978131000a307a434c7930f320d5c1a885b3017a2b8c0348ca70b6e0d540338aa119e250444348131004e31e2447c7930f3216dc1aa835700ce2a843ca8d1d0a9e045c2d6949100522a741ff836d037b33c43c987990b6e0d541ab8067154216cc1a880bd1a6a001c57141018f261e642db835506ae019c55088b7100a1e5468e854f022e1e5c68d85ad0d1213d40de949108fe00a41b08100837b1e643c985b306ae0d4403581bc90d31e4c3cc85b706aa0d5c0338aa10b660d446978007037b02f457140ff8f261e642db835506ae019c550804f0f6622643ca8d1d0a9e03fc1b0836d153a00a421583f481ff32dc3c987990b6e0d541ab8067154216cc2d683d701fe00a4080c3ff153903fe2d985ad06ae0d446b280bd0922126426a9463292a025a027c7950f261e6468e82e9022e1e5c68d87890b6e16cc2d6835706aa1fc4492804f194e03fc57184fd052a02b4055800300d6019c6848aa1000a001c60f8cf110d204940988c79004e06f41ef8101093106f60f1836106da2a7421581bc90d31e241aa83510696092c0cc81018d0e17ac38140ff8b660d5c1a880b9124a1e4c3cb87991a361e242db835706aa2a2468784ef01fe2a84033888f002a005c60f861f0526360c6f78701019e040207fc7930f2e1e6468d8a891a1e03fc1498c17183d03fe3c98799009e329c5448d0f10d2045c3ca87930f323474174878901fe0ce446987930f2e1e6468d84ef0f2a34742a781170f1237cc5fe8573192616726f9c7990f2616941ab808b05ce0c0ca2a8cdc982f0d5c1a885b3017a1e4c3cb87991a3613bc46987951a3a153c08b8789003633c4217859d0ae6513c5fe4a898f261e6443487951a3a0ba408b87971a361e24046808f17fa0b9c144830d06721e4c3cc804f194e16dc1ab8355151203fe3cc879303ce078c60f941718f1013e43488110fe21e543c987991a3a0ba408b87971a361e242db835706aa0a3ca5f8ae301fe164427784f91a1e33c4a56808d011e2ff4173830d0672018c550804f0f321e4c2d98351065e079c0258c1f020e006c5fe808d0175013e3c987990f2e346c07f84f919e213bc68785910fe252fc571828f10d220443ca8d1d05d2045c3c48d65011a023c5fe82e7061a0ce408381e7009e307c00d8d2e81ff1e4c3cc87971a361fc4a5f8ae3051e1e5468e868b043624943eb81170f1216cc1ab83510e0602f400180ff111e2a846498d8d182e016a649c42b29562a7260bc7990f260d541a5834303c6077463c8c93037e526c0eb488f802a005c60a40ff86ae0d443c987990f2e346c3f894bf15c616cc44780b9051e1e5468e868b0f12249437f886910220ba408b85b706aa033c0808d0f011a023c5fe82e7061a03fc19c804b1511040646988110f2a1e4c3cc8d1d0a9e045c3cb8d1b0f12) (q (ReplayFast.packedGroup 6 0x11ee07e81150f2a1e4c3cb8d1f09f2013c2f6842d00a21e242d985ad0b4a0a5403e8d1309ca1afc3808927125624b4494890511b6235444987f70b3a0ecc057847b06c212ae24c8d0c8953236c3ee406783d610c402b4051895217ac49e86870f2a1e4c3cb8d1f0f321e241ab85b30b5a16941a8834b068601440018cf909560f140758b79022e1d7c572829509fa1c0c493892d1252236c3ec87f7015a01e40338cb30c3217642728281183d019e08b8003009e1e543c9835506962a8c00e81eb08620624033475f8f2a1e4c1a585ad06ae03ac5bc81170952014425583cf000617ac49e87971a3e0d5400b801b1546308c149875f004e00a463e8cff10b232440df475f809e10c40f585b70b5a0d541a5805b0fba236c41b8171024a07241ff81bc8dfb241c333466989ca344a255c93d0952039e3cb87992789019e02d8027039231f2028c5b70b6612ac028875f07ad01463ca87930f2e347c1ab83510b6602f457284fd052a1a1c25485eb0f121c0c49688db0fee04640288079015a12ac2db85ad06aa0d2c073836d19fe03ac0338b79154652fc00280291952308ca0b81bc81cf1e543c987890d0e12a42f5835706a216cc05e8ae50f2e347c0288079164616b41a58d0d00d6039c5bc40518ebe12ac3ca87930f2e347c343835706a216cc05e8ae5052a12a42f5878909fa1c0c4938929120224f402787990b6e16941a183d716aa137c0288c910cee1acc1b68cff08521bf45248cbb0502177430c814d192a525c33446fd8f2e1e4c2ec86e680a316cc2d284df0f2e1e4c02886fd0ce21b9a37ec7950f260d441a18b7289571e543c987971a3e1a1c1ab83510b6602f45728295095217ac3c484fd0e0624b446d87f7127a1e642d28355068633d430f86170bb2176c2ee818f192209f465d84ab09ca2922255c7950f261e5c68f8ae509fa0a5408c83570b6e0d5403c86fd015912a61ab85ad0696039c25485b70b6612ac3af83d489571e4c3ca8b790f2e347c0278cf50bda223a254c7930f2a2de408b86870f2e347c027878906ae16cc1a8836116aa12ac67a842d0bda13e46f78ef918f2000c35e83b3065a0ccc1448293052a223444a88911976308c572894b11b624a400a80b9101e24b43ec8aa300f2023c04586fb00b6344c60080cf0952040a63cc04f0f2a1e4c3cb8d1f0bda0d5c2db85b306aa0d4405e8d4d15ca1bf60038067154512ae3c9879516f216dc2d984ab0ebe0f72255c7950f261e5c68f84ab09670a4c14a8c2300362b92255c3bb00062d5434387950f261e5c68f804f0f1216cc2d286fd15ca13f425585ef1846006455181eb0862324c37f86bf09ba344c2598cff06da34340358deb18f2379a259c1170a9a00a402d87df0fb621cc48288dd0fea167425980ac9927013c21881eb0f2a1e4c3cb8d1f09fa045c493892d1252236c3ec87f700b602bc014806b19fe0db468644ab8f2a1e4c3cb8d1f0dfa2b9427e83bb00062d5408b8687009e1e242d985a51bde3be4381806b124e24b4686892911b60db446a87f719fe02b4214854d00f212ac26f8d128dfb0eec0018b55022e24f434387950f261e5c68f804f0f12005c00d8aa3184607ac21885ef1df23b6463c8f090dfa19c449386b312520db43ec8cff0052016a63cc7950f2616cc2d286bf095a137468946bd885a17b427c86bc96e709fc60f493d8b9e1e543c983570b5a0d2c49e8b7301d631f467f81bd005a2de2375ce75036a3c12028c7970f2a1e4c2d985a509be014465d86eb1491307e5248cba90b31e543c983570b5a16941a5834307ca0b2408780e919c21d1442c8b78982f19c42e485d90b8d305630085c6981f522467a4a9d89aa02520dec1bd15392ff602787950f2618d40138b7896eb0eec1bc4b738b6e16b41ff4b558b9e52ea524c7950f2652145248d129647046414a84fd015652a43814b05928a202e46d880a95c70d6ca374aa18ce2171a544c7990f2e176c30c4a7b8776008a524c07f1c4925062e785c68f6b1ed45b98b55018a2c123dac7b517a2030466c493d86aa0d2c45bc5d10391223e6c18e4b019e37ba434c36d07fd201640282c105763aba3ddc7bb103121663c987b5100b397415e8e388ebf16b41a5835701d216dc1aa80631aa20fe41f1875e87f32a7472a83f88f730eec01047b5818602fc5fb47b3858206a23afc7990f2652da1fcc79306aa0d2c6c481c507f229240168a7a87f300a40158b22809f1e643c985ad06ae0d2c02780eb16e90b9e1dd801e837b39546c440ff822e03fa080c4f5022e0a5403580ff815e325c06e405186a20d0c13d85e704fd013e02780790f321e543c985a506ae0d441a1810d17fa03fc68a80c10ada35a43af8ae300f60b9c0288069194e040472e87450e820834a1f41018f2a1e4c3cc8d1d06960d0c38c872519ba083416640518f261e5c3cc8d1b052a13f43ca8d1d05d2153c08b87890b6e0d5c1aa80dd100a1ecc3f888d3015e16740018051292503fe02780790f261e642d9835706a206f407f87930f320d0c2d2804f00f20d5c0868bfd0f2a16cc2d6807d00f6343c173810107f23424229853909c21b7c3a141018f261e6407f81011a120fe60358dd681ff1e4c3cc83430b4a013c03c8357021a2ff41a580f3017e33741fc8d090ebe2b8c03580ff0e320b3a3afc04f00f252b21fcc7930f32) (ReplayFast.packedGroup 6 0x7dc0e247df8cfa118a3eec2e90eb91f6e2e58d448f13023c14d80e68ebf14042c184350b751bf62ce94a3020d1af608b82db01860372334c1030a4e527c40c462189e201f405544b3823600a42a680e08957045c172802701c111ee00093d1018d03f614a84fd0b3a528405540e78a0a02e206cc6790e8501464188148809f1e543c987971a3e013c1aa835101b2039c07e805108f636f42f685ef19ea308c1dd819888f71e643cb85db077252e2028c05101fa3714073862081fb039c06c80fd09560f141dc847a895703f407380d900a21e543c987971a3e013c2d985ad06aa0d441a5824b096632a42f78c23033206441dd801b0cd21264572806d1a1903f607387950f261e5c68f804f19ea17b407e84ab096701447838e750f2a1e4c1a8834b0d7912ae02787950f2633d421687971a3e13e406c837f0bda0ec444a88db125a039c02887990f120d441a585db0c2e172c125862128ee32a207ec7950f2633d41ab85b706aa000c0328aa3009203f223ccdc51b7a1bd46e441bd852605c2073c7950f260d5c2db83550ebe036402887950f261e5c68f804f06ae16cc2d6834b01ce03ac5bc847907760f1424c81bd1a1a3c1c6fc8d8d00de17bc0138ca9184604c463e44798f2a1e4c1a585ad06ae039c0758b79009e011c3cb8d1f19ea00842f68189111d06f63ca87930f2e347c02885b30b5a126468681bd06a20d2c23984ab0d1a3aec75f8ca90dea091476486830bca4df20decdf91bc637f423785e51bd619ec9be40fd8f261e541ab83510b6602f457280510f2e347c027800701fa35542558d3481cf1e4c3ca835706a216cc05e8ae5024a0364028804f0b5a0d2c075847916f201ac0348d0d195212642e980e7004e00a463e8cff02620db46118a89181d039e1b087950f261e5c68f804f06a20d0c69780fd000a33d4611836d283606f206cc7950f260d5c2db85b30b5a0d541a8834b01b2019455180bd01d62b945bc847900d612cc68680e7288a0f7467f8029037a175ca2394b281cf1e4c3ca85b706aa0d5c06c806515461e5c68f804f19ea17b40738dbd1a9a01246c140e78dfa174c07346fd8f261e542db80d90f321e5c2d983d708f633d43ce85cd278911ee2db87950f2616b41ff947b19fd11e66b08d350092365a07ec4fd086207ac08d85ed000e016c1d987df01f721cc44b40d98f2a1e4c3cb8d1f009e000c23c85ed0bde33d4611847b003600645728aa302320a5427e84310dfa016ca5887dd0fbe1f6c46d8873120a21bc46e87f5015a1e543c985a506860d5c03c811118021e242d6834b1aba03ac07d80fd16f20ce406c859c8dfb1e4c3ca804f0f2e347c23c85ed19ea17bc61180191546006c57285b70b6617ac1ea847b00060d5c2d6834b0dfa1fdc0758b79004e01a463e813119511fde02784310f2a1e4c3cb8d1f15ca13f414a811900a21e2405787f711b6241c332946916f22ff40148c7d19fe04c41b68ca91a1a1a346fc46fd809e1e4c3ca87971a3e11e42f68cf50bde308c00d8ae50bd60d541a88191096619a602887950f261e5c68f8351069637f46fc824b1bb652f465482271bbd12ce02887950f260d5c2d68351069603ac1258b7900d232a223cc7950f261e5c68f8479096611e423d8669079e203c3c9879510b22a8c08d80030dfa236c3ee805b124e242443988391206241449587971a3e1e244498c230036062457284fd0c421c0a493c04f0f12199a449c7950f2616dc2d68355069605c409283ff039233fc0158c7c8dfb11e4407847b009e1e2437e416f852605ba42cc3570b6e0d54031480f8f2a1e4c02783570b6e0d54407466988f211ec02787950f261e241ab85b706aa19a4333880f88621d7e0318aa28cd311e40288f0708f6000c3ca87930f2e347c1a8834b120624244828873107219a4572801b18460a4c0b881250d7b37bc125822d195119a63fa892b1a4e3b643ca87930f2e347c3c485b30b4a0a5427e8701015a1afc25a80790cd111ee02787950f2607a40f58c2300322a8a23cc00300a21e543c987971a3e013c3c48cf5085a13e423c8ae508f63c1c6f784ab0766225446d89070cce4d540f58c23002a2a8a255c0510f2a1e4c2d985ad06c211f4255447b8f261e5423c8ae50f2e347c67a84f9009e10b402887990f120d441a5861f031200541258aa3195207ac14785d70cce185c48185cb120a1884657447988f601e43ca87930f2e347c67a84f9009e10b400187990f12046414a80ad0fee1fe446d8873125a225c38183b306c211e430f81890c4301443ca87930f2e347c2d985ad06a20d2c125849919521a3468644798f2a1e4c3cb8d1f0f120a5467a84f9000611ec03c8119015a013c21687f910e623741ab85a5068611e42ce8621021e3002310cdbd01ee392a23cc04f0f2a1e4c67a842d00061e5c68f84f900f2046414a80ad0ff221cc44b83b306c21e243fb88db125a1c0c02885b30b5a11e4255447b8f2a1e4c67a800300a20d5c2d2834302223004a568ae50c423c1c6de847b1c3118863c98795295a2b9467a80030f321e5c30f81890c421e543c987971a3e0a54028804f0f1216cc2d683510696092c654875f0d7a37e41b0806d095518863c98795295a2b942d2834306ae04446008cf5000601443108e0708f636923afc7950f2616941a18357022230041168dd11b2e)))) (q (q (ReplayFast.packedGroup 6 0x377e126815a9bb7126c200839492534e043cd9363271e06a409782ab1251375e0ef886a9ba322cc4114dcd8f9a210a6e2c473045252642264dbd849a36960ad8159039605749db81a69b3b19cc3b087469b2f072c32e86569b1b11c44a54d8980924e043e480329b07208c4218d609ae34e440974d698d0209c410c4d65857633e26b0c12b1abb069c0ae81cb02ad250633989409aab0aec6a6c2090352086c0d6813e9a931bd46a2c8e1122e1b3269ac2ed038934be237844c9a4f211c4a94d1f8ba60df268ec6f508e61a525bcc8b308992d7e3cf8b23a6ce0e224a5c44d275e0daa49fc67327c124ce32b865d0c7924c610d812e9253086c10b491b86be1eb2487c6cf08a21dcc28a87488f630d7c3d840fb89f603ea485c35f16f119a608a8668920b045ca0240db822e036a47dc3092899224e217889281fb046407e48f585c22d7a476c11727d104062a4810091b703a4a2847f989ee1fe2467c78f1645188608c86208fbb1e343ee48cb853e5022439c79728390dae1ad836a8e071e3c38147018f1e1c0237dc78f0df5037e08b80de81bb045c06e40e1822e03823bcc78b0ef11dee3c5877a8eeb1e2c3ba47778f161dda02ac11b00a90d961ad836486d30d6c1b4436786b60d9a37fc78f0dfd1d663c68758870b0d741c2438986ba0e2202dc11b00b5015e08d8056815f046405740a9823202a2055c119015502b608c80ac8eb71e343ad475d8f1a1d72332c7910cc9218e4398862901b21cc406489591b6232a432c8db1129205e46d881680032194000485790ca215a3f6c8650fd91f9643287e48f9f21943e747c390ca1f0a400c8cf10011fae46787ea8f9b233c3e647c1919e1f02453c905114d226e482889a917f24a445f48b9925222e2448c9291121231e49f88c6913324fc44c4861927e2182462c94b118923ae47d890e8fff23ec3ff47e391f61f8a473c91b11e91f2648d87c891bb24cc47647bf92661efa46bc9311215235649888ea8b7f239c2df459d91ba1672469c8d70b39234646a859c90df234c2ce486d91a2167219cc86f06711ebe436833880031ebc0004c798f1a15ac38e854118f111361af844c88a30d7c2284103822a040a082c1150209016608d805887170d741c54107822a041a088c5870221346e3cb942890731e5441c488f8246223a40cc1231031039e09080e69a2b0bb4a2340678236019a35ec5430d79344e07494b29a1f141ca224d0d8f2a500a684c29f28190186091806080bf048c02f406582460192031c12300c5039608f80e481c7047c071410d823a0432680c79126a902f609080bc816f048405b40b9824202e23b8c7950ee11c5e3cb87168e2b1e5c38a47138f2e1c4a388c7970e211c3e3cb870e82170474085410f823a043a3c3c7930f0d1dbe3ca876e8edb1e543b6476b8f2a1daa3b4c7950ed10f6e09183da8f1304843c44cff85f250ca419c929106533e61058853035121c619c859d286e21c2433c3390586217c4334cf590ce0ce2678c33910e621c2670c20b0356214e9fe885299bf197432a405186ba0142424c94b109133769b3881c99b31ba413c9486992f03a43cb87930b66169464b4cbb86ba339a06cc7950f260362659c68f1a210e1e9b78386995f089c09447d5919e1f52654c4b50715329e2db85b306e20f5264bc67d26be1ba264ac35d06be3b52649c6f50d99303e3ca8793181d32463668887123b23ec48e493791f624da647c03b007a2952644ced91e1212b477c4bd7a6ba4f5a54bcbd7191200dc54b48839266220c646c35d070d32061ae835b1d6d31f6097881b8b7e51ac40d4c798a461de446588db12a531de256936a985b4d5c43b4c278e5e24d69b0893491cb14844724bfd97fa12b425a8e14984709c404d4c1f895e1c9a607c5370e812a8e3cc87970f2a2a8a5fecf03095e38925bcc72f27c61142562c09f15892dce126938a908b2114397886512752d5612682188e4f0d749b847238e461c9c02748e591ca1142572c829029123a647485be9547346460e85f319dd2a663948725009d29f63a686f519bd27d61af935c8c9f03046284357989e2c540148a6881d32a8c2e287990f2a1e4c1ab85b70b5a0d541a583430bc6249c32783e307ce018c0748741038a0b3c1fc8a9915ca073c5aa8c81164a320c4fa8a7c96ab2a8c2f18795124e0f8c32783e70f2617143a08355069607141a182cf06ae16dc03185ad01d20fe454c8ae5039e10044028219049a052c41788cf0faa010c0228b55018a1ca472e4b558f321e546468c8f13ea2cb2572cd7103723a2a54cc357289e2a640e78c2918562e1c6138c2d018a394254cc7951d262a647184aa3924e17143ca879306ae16dc2d6835506960d0c1f183e700c635740748d9d0e8207146e08dcd059e0fe40dc8a9985822a24549c71d18a92a26628871f18ed2a065408a99007a294a542ca4914ae00f45424a49807200ec5d0493d8b7e4da41c347d3973e2a4a3d1c0ef008a00043d187d2924f1e643c983550686196432989038bc6075a3fcc11700d60a4405740fb815e0ec407d87f89127001c0f1802729611a7634e86ad0b8d223e0fb806290b34d640d243db888a07fc03243d987b216c41ed483985fa1dba418c43b0aa616ea333c7910ccd0446090808d022120662218062901f1e5415186a70e2503ae08f80ea8fef) (q (ReplayFast.packedGroup 6 0x2a4e38c879506aa0d2c1a182cf038a2a2454c8a92997b3b0c2378f12900b0d743d643f9924e0f9c1fc47d58c4a33821fcc92708020fe460785c301d21e5c3c985b30b4a118c20b8d1309ca072caa486e9100a52f41268cbd19823c6c7148e5d0c4a03bc0d587d5008933063138cc119c23832660c627035620f43e8804501de338471c480581d21e643c98805297a55c265ec79701d21e4c2e186e9049a344c6e081cb2a921894a5e8ce11b5531561f1892691b72f1c5dc807f156919a673c82c11ca206d471643f9924e01e460784470f321e542db85ad0b4a0d541a583432ae6135426b946505960f8c1f3880511b6043c031944701d60fe43348d6d0ba635b42e6880506960d0c16587990f2a32046608cdb19a64d4c65e871d1d9919a66278c55162a31445c5854b0ad61c7406083150cd13306640880506960d0c16587951ada33042e68f051dbe3b0c9a9839d1979330631b8635199532f6402834b06860b2c3cc87970f2a1e4c6608cc5198e330c65e86331e2e3c6c75386c30c4e4e2aab9c5c307ce118aa32cc0f01d21e643c9834b06860b3ca3282712ae3552432a4ce58eae21c264bcc972901338e3cc879519c618d467243838d820e0aab7c2bd2715351612e8d44aa4b1e543c988e927264f3c9d481ab2a4a114273cc35506a20d2c1a18f1b036a3a0a6b6ce79036a06e46b64eeb9dd63b8aab6c92312921de2ab5c177004555a608187bb0b39559e34182caa92f525c31f556591ae237aab1c165028d30861cb87970f2a2a8c2f885ed184155860bb813aaabf08b4096555d86ce556e9bf883aaab30d9c9d7844caaaf05343745531aa6208229e9c16502564f4c0a35555a79623c2aa9c24d2aa3086c10a554f82ba538268bc7970f2a345c38f8cd4aa9b0d7c471554ba6fe0da2aa4c3550686075a06cc34b06860b2406c493d873a24f2aa3c1770f39551637a86c8981f19fc607554381de0112aa0d47506cd54fe07487990f26105c3294845908a06aaa9ec3eb06cd54ee237844aa8db51b41b453b7a76e06a2a9cca9926c954dea3e886eaa6b312c40455338d9624749c94f079df211bc7835531a74a113aa97c12b272f4e5c40e552d91c223742fd552b985e0522a94c21526ae536aa93cc4b12a1549628a952385561d12788c17702ad3bae37a8eea9d9b3bc4766839d1e21548614e8714aa3f046c46988d10f6e1fcc02c8333015d5476031806103f6008a177c55d05de03aa192c325021d546e00d82a5017936ce6d78db30b7517de37a85f69bbf22cc2284b738396377a0cdc1cb03362dcaa8cc4ad0715386610d81ad026d385e70c8e1706b1545e16e875b28fa321aa8ac4b10899544e1268158aa23033c01a950f8f924e02a86cdcd0069542e12d814896e72dcc0ad550984c20522a83c49b2a0b119422f55038b16043a9e8c1ad27a15406200838aa9ff0d1c1a68244a9fb07d40e254fb84ba082a064d3c30ffe0322a7cc2f303da0d62a7bc5e1072153d63a487430aaa52fa6bfcd7f1afa0d62a79ce471c860d6247ec40d11fa199aa78c6f50bf553be33986b10e8d53b612d82068d271bd434954eb8ba653440fe837929d310f4a1654e789ba0252a72c46f227d3b2634082371d91538e28580b8a9c3086c09e548584b605240ae9484a9bf24744165485a90a04f2a6ac5dd29a953760ae94db849a0522a6cc4ad0711535e21b8390a9ab05e40ab46ef8dde1deaa69c23b042953462e9866f03fa07e409d423d847a523aa67c1b900655336226839709360e4aa65c49b071553262e08390a98f176c1c854c5879e508a299c67f08c2117c2608532a9874ddc09554c18e921d041788770a97f0bdc3b84413853a1c4a1dec413077a0e42a5dc5e302ae184c32b54b986ce51cea39812aa96b1e9440f54b390a60822a51d4a3035152b615d9394a9570e741b344a38736128c1c454a984ba4e2aa51c2ab0e9152862f986cca93f05ac0a4549b8b9e5266244837c9e9b1adc4694f3d9e9a516479e45338a5a14cc2dd549791e6237aa4ac5cf06f1524e244845ea92319fc2315489872e0e420c0c5dd0301521e9dc8366830306041348158a90b086c103417d8bba074c0be8156a907480c2399118a8ff11cc226547b8ce651de2e485c68fab1f54421546f8f9e21faa35c3bb06f551a614a8870a8c7176c1dc8390a8ab058c0955451a7521132a19c5db2865513e0e78261029551365bc891ea88b50d44a7543f8d02505a12fc1cf0295094e12f825310e150de45388d2a8670ee41c9542999ce0e22a0ec5030e25506e28a8450a8334ec40d354178b96171aa08c227040d50361cb846506f52d561558b54a813086c1558212a80f073c0d35405836a04baa01c39d07114ff636686c927d31e2c18793e39a4e1dea686c2f71a194f861d38388a7a3057409d53c5849a4df60ae8158a6e305dc09b53698dea1a529b0cb790b7d4d7e1c4935da77a11329aac09f010e1fa49e14f098f5621541034f038e9618fa764c2c5042d3b1e46986b707613ade11482069d5f174c09f4e93838a04fa745c56305fa03aa73ac2ab03513956492947d0eb5392e2f181d302e6055a718c8d71099389610d81369c2b01240194e07836a378a6fec21b041137e61cf83889be712b425891949bcf10dc6f34def88de11cc8934deba49211c48984de783fa50b26f1c16d0255) (ReplayFast.packedGroup 6 0x1e540d582ab0e8a145423c8e9927823aaa23cc04f0f261e6407486550396049c1aa835f01b2238c9b181ab2a7e0aeca928e59095a38fa1aac04f181e049c07487990f263bec74e862506aa238c9b18655039606ac15d8e4686ab013c607953f19290d2e0da8cae86874ee41b4420f8f2e1e549c493a9041211343468cb2824f013c09380e927f5013e1a187990f2603a432a9549009e32dc334820e868732143cc879301d219540e58cd9041e1c8c0d393632a7e0d0c3418c9511c50d0e3cc879301d21954aa48797024e013c30c814d196e083c66c82bd06861c8c6388e62809f083c66c82bd06861c8c3cc879301d21954aa481cb124e1004a9f8127009e3a8474c835d11c2238c9b39363191a069c1d381ad036a3504ab08e62809f3214a9f8683192a19f433b8cd9041e1c8c4938401009e3b8c77f8c771e39013e642953f0d06325433e867706863364107872315320aac3cc879301d219540e589270f2e1e543a6804f11c2238c9b3936306960d547758d191a2e069c31b83e1035a30121aacc852a7e1a0c64a8cd9041e1c8c1a188e126ce0d2c3e8874d0b4a16cc33e84dd0cee1e5c3ca835508f237246dc84ad1a210d562d28c850d0616cca9f867d09ba1e643c980e90caa55240e5892708020114646838b01da30845fe814d01350d2e642867d0d06249c200953f1db232241c5434399b2083c3918c85124e1004a9f8edf057a0d747538683192e4daa107c20f06aa3214a9f879906960d0c64a956714050d5666c85b70c461e643c980e91891083e10785b719b2188c3cc879301d219540e5936506960d540e08c852a7e0d0c1ae8c951cd61a0c0da82cb139d16de3cc879301d219540e5953f0b6e3362107c7990f2603a432a81cb2a7e336410785b79dbe189c2d6c35d26c9083e3cc879301d21954aa48cb72a7e049c2db85b3041e06b431b85ad07aa315467195610f3916b63cc879301d21954aa48cb7124e54fc09385b70b6655841ee83e306f1083e62b8cd90c46083c3cc879301d219540e58cd9152614543968ceb1275083e62b8cd90c461e643c980e90caa072ca9f871d190232143cc879301d21954aa48cb72a7e336409385b70b6616b410783791a3e2a4c1ee845702ee04f43508492841f32144938cd9024e1e541aa834b06860f840e2820f1511315e6428793024e0d541a58343009e18d40e28c57041f04fc10782ca990332049d94b3998c62fd256acca315aa01ac59c4cef81822d4a642c12701d2171a0d2d3d10349320e6418c850e3a31fa676c8b3122133ae9e781a499b733f41b44cd9aa7e3bc41ae8f1b0c4a23a49e780e90f321e4c6c981b9034e072c32a4ccb82ee0562664c15d0279331e1ad87ac998b15e418a944897bb2bec03d8ab096bb2d745ee80bf19912c666278b19017e2e3a650cae9172a030c5c54b1f8c662c7a60dcc1b1941330e46e89170bf64f143664cbd852a13f43808667189624aa65ac16b028d32c616081aa994f06d40954ca584b2081a63ad3cf035131ce9bb945498e306d46d24c6f89b609f2631ccd7017e2dc2624c65503964d9260ec7d10085306e31a8c3a982709c40494c058f2e1e5467d863518c52b5ea1a88d0954752241b4493d88de0da2442d3930dd74e2410341279aa254fc09343f98be204aa1a8c51507d105bea398368824f24f41af80e90f321e4c0938edf0c4a19540e58bd31dbe06e46bd412781d21e643c98655024e24f41fc85c30f3216dc2d985ad2a922a8c0b78351290212b40da86351cfe174c2e885cd07aa123c9d18c89294a33aa1a8c5c3127a0d7c07487990f2a1e4c1a8865308020e2c4439367275223843138f1b28361d021a8c7990c4a24f41af80e90f2623849b395010ca505be2d285b307f2170caa48aa309ba072c093816f290218940d393632a9a24f20b7c79301d21e6432984012a92072c49e835f02de06c63128bd282df1e5c638879318ea1e6463781cb1a52370478b86c307163124442814d27e24d8c6028043008a068c14985ef03d210c418a82dd27c9049e1fc85c301d21e643ca87930b66169409386552a9205bc551862509ba5204639416f824e24f41af81cb17a5049e1fc80e90f321e5c3ca87930b6e16cc2d6812706a2174c2e885cd1d7e0f542478f051e0e33b432a81b11a16341c1cc839f0f3a552433381770282242460d8cb102dd0d4607487990f261bac2e585c90caa16b42d983f9091e24f42e187950b4a55241a88ec31e2611bc55184dd2902340a551c0e90f2e1e4c2d985a519b10d460e585ad0b660fe4247893d06be170c07487990f2a1e4c1aa835106960d0c31281b51cfa399c329846f1a0e18dc67b83e10e823414a9c8e78824f03a43cc8793024e194c32a84011ada55242f5893d07f21e542db85b30b5a174c2e8848f07aa2b5c6768aa30c4a32f256bc5eb2a8e3082551c04f06be170c07487970f2a1e4c6798ced070617bc9d195571825049e07487990f2619543ca87970f3234642f585c30b6e16ccaa48cc5196a05345518c1d07aa329c2e78d0715ae3294093868d1cf932d63ca87970f32346402780e90f261ba465a86c319863c5a662c5eb0f321e542db85b30ba60f546779547154524f61fc953f1daa1e4c07487990ca63bec31286550396100464a8bd3036a39bc2e985cd1d7624f477c4cc3836a39fa660c8e70c79))) (q (ReplayFast.packedGroup 6 0x33543078cbf085e13ec4384383823e2d342d783490e321dbc66b854f0e3604745e4857902422b6c0918a8d14021e2c08986c109fa33444238703085e10943a68cbf070633341c68edcab23044c678890902422b6c0918a8d0b6a0d3c218936b10e217ac27e871519a9563e08e8bc90af20c540908adb02462a343c585b5069e044c1488287052a0a346088cab19aa326cac68cd30862563c38a95750d7e1b6c66793eb19a213ac693558f8bd618543338cbf120e13ec423558d8b720d4cac5c61128591ebe02c87b70f5d2ce608e811f0e521c7c59c5589823a047c38e8cef99de2f3aac3c34906a60702ac2c2730cfa085433e82730efe178c37482a32b0e561435485c6ab0f178c0ac55858bc609cc33e877f0dd24fbc28187170c16171aac1c297050137be256947e9bd737bc6f555818f4e113aabfc1b3025550a61ae839d285155f608b811b005d1fee08b811b022a067c0ce80c70ff600faabdc4f50d121bfaabcca990f0d55de276856f0b3955d615186ab0e2d12360fb80648917122c246820eaae706d4a6b5571a8be33f4a7b556f872610d41ca462f8c5e1a5aa13d3b30a42509aab5c1110a0a023419e80b8aacf237440e5561a7861f8c9c4807701860822aabc3bb072555562c687869c73154c09a843b1c71553611d86770d7533de18b813f19ee523a62ac4330cfe0d6433f949118aa1182aa5c48128455526238844eaa8f06cc9cf812f0fc62082656c35b195954fe2ec9416a7570d7c9d5553b8bb60ee42e5861a98df0d3c08e83410242024c6378094aa731dfca304db39b66365277dc46f1df654eaa9bceef1dba549631185beaa4712c49d3551b89360e52a80c5b90b5e505c1ff54f9872e007aa6bcd7104112a7608e81211539533e38286b4a97b19ec3784db38b6a169c2dc85af1b6611c46db54af8fe621aaa52c579062a0412a44c2e90eb552062da85a70bce17a427254738cee0852a32c7a904155126aa58880a88319dc2e3542b875a0e746a35425853605629e2c4391cf10a7e14f829702b14f061ad87aaa77f0eb437a83691df217ea9d9c52108a103ae2ab80eaa75f0f141c8469b8c32186c28682a30d361c4c33e8244a747026c049850509ba1a0c0e3c21505d608620e1c1c3068e071a9c5c1c5026d4dae0f584310ccd139e14a84fd015a52bc02c44e389ce168427153538b62137278ec50109b93c6e01b8311020d3c5e14c81ef029a065a789c2950dfd3c1e2c6810c86371a0c789821927ee0c6c08784d11e0d3c4e34183210122043c783c58108c53c1628384ff0725131e37886e9098e1c5a77fc44d1df74ebc1b44ef990fa23ba778c66f29ae50b2775c5e919020e5428083de9dc7179ca074edf8a061c3a76cc7bd002109de13b815a9dab12bc2264ecd9c96017a761c5e31d7f05dcab08f111c9604f40ea8ea1009d3aee0bb85cd0bba535409e95611d57056418f8297009d3a9e2e9813c9d433a84150829b1aa3354409e4ea1803a2064ab54e9d865216340874e998aaa1dba73fc43b284a0ffa60ac5e3182939f62e88aa09cf307c40314e6f8afe1cfc3c34e6b8a1a142409a4e678e8a398e3a486730ee139762c48e5986461e1a728c6531c8f196c71fc1f3285938e62bd820f0a0213fc09a4e2d85a2160c09a84ff041d33f62bd8cfc9c53161c1924e0daa6e1d6a6f3c5e10cad376e09f829f027533b667693689b9b061c09e4dc989fe13926e0c049002136e60bb8d7a9b574b1c1cf92ba9b2715641074d7b82760bcc09e4d6daac205dc6a8c5c102b1350637486f10a061c5a3e1c7c310fd34a615280929a3317a40ad4d17813e004a689c6f5190a17ea688c50f2a35342e30a81989a0f0e741b44d058a6e5242681c18302ad33f628082d299f70ff41db820e99ef0a646754091864202442c3810c99e7162c2c6865a845f50ac1174ceb83ea0bb40934ce388fa0da266cc1790bba187265bc7e5116932ce7028d37192f048c0908c96995f373c651c0cf1c01304e08e81211825325e0bb801c8cd317943344c95916a1132644c68308bd321641f88ee990317a41c84c778b7a1e7a62bc5870215315627f8583041d3126313956e9843177c3bf86e6982b195432d8de702ad303e34082168d8b4d5c9b383890d8a0522606c6810429301612c952a97fb1b6c20949278c6a249a584c5030e292b0e27f845309c12a662eb947a9527135c544c67b08bd21ce153887285070c0c1418c86947f022c05c493b851e1a2c37f492783ca1992465c58506461b8c3c348318c4a069a3cec2fb0edd1e663cc8029005a29aa3cccb17005628fa3cbc16b0bf655540a447958a2202e23c9c60d18291d7e302942c8bff50b43b785ff0e4751ec3b8469f817202f43ed84950932135c33d855108c519a626d83948b7706e4a678dcd034d16de28887168b672b0c606806b1611169634f85c68a6714dc33f846088f319e49f943598aa6156423040458fa21f9c0228ddb0111013e02794f886ab013c29942d3809e20c2168c04f0ebd09260279440848f013c465420f809e16ea093c04f06b103a6168833b05a503661248345048d013e02789270802169460785b3024e0364a9f84dd06aa321433987950f2603a476f8ea729023c4c1c593bf110e1454a91820e81d31894093835506be013c06c88e326c61e643c980e90caa072c49384012a7e) (q (ReplayFast.packedGroup 6 0x47405f89b51576048c52b800110fe001c5ea800300d20b6c02985b50226047c2dc85af0672202c2598b5d01c22fac1b2836d1d960f7c30686010b8e51ec33f848e81c312cc2a484ab01c236246ca405595760d3c091811d0226047c1a485af06a62bf4522830700aa2dc43b88687055e1a9c3528b3516ca0b5c146806d09ee348c16c8b0d2b1a2db40f5886b0fe6216c05782310006001c0928d0b16b10b6600281e7295e02ba157c5af0692047c02a8b710ee2047457e8307157616e41a98b6f0eb250b45b688c310920b6416b82af163a2cd446d8b0d0bde3a7c11d81c891b70d241a994149093047c0918a45086207ac27e82950f1e1a1c0898cf119ea0ce44978909293a212425487031e2617b42f78b590cca236c08f8123148a047457e85b50b7215dc2b980f716c22d9c02c838d00060f7246dc625023e266c46d88e8956b0d3c1a9864d029a24fc0c848db8c4a047c0918a4503d6047457e93cb279e236c59681a70ca206e45b0803900cd236e78d80372a120742461c11f00aa2dc42d783491cc61dba3acc5af06921dbc3a9ca990ee1151e2d38341182e55e202ac11d023e2bf41838123148a2aec3a582dd00aa2dbc14a84fd0ea61d142a385eb0eb207740f58b2d0c8e2db23acc74b09fa0a543c6811f069e044c1a48cf1125e1c0c343868b166a327c3a34547852a13f43a9878d023e048c52281130b720d4ca168b6d03d610c467883390952529c9f289470e96014c2a387590dea3c543efc6790e8d151e08f83530b7250b45b685ed16b2251c0918a45086213f414a878d1336047457e8053022618cc3148b5d0a8e1d6c2ce86890d1603dc07988e900ce02ac3f2939e8a8f047c2dc85af0a8e21a45b247538f1a047c0918a45023a2bf402985a7022616e41a983411e321d4c3c387b50af21f7c2f5942d16da07ac37747df823a047c57e85790f1a048c52281130fbe2db40f5843119e221c449787550e051f7e08e811f15fa15e43c68123148a044c3bd894f12a62554a1a8cf10e0607743aa8b2d108e19242128b608ea71e3408f8123148a014c08e81130d7e1d4c2f58701124624bc4a48cf103ba07ac5968b6d0c8e1ddc3da47538d7e014c78c878d023e048c52285b5023a044c2dc85af06a650b47868b6d03d617b42f786330c6a33c45ac8b0d16ba2c744aa892f0eee1bfcabd893b0f6a1a1c5b28b351a120db4247867d04321b8c3ef405585ba1e343a5811d023e2bf41838123148a2aec02985b5069e044c2dc835300aa1d143da8753285a1c5438b8b6d0d7e1a1c0f58777129a2554a3e8cf10eb60a342a38b350d562d923a9c053023e048c52287531ab2001c0028b590c2a2c323a9c12302420cc430a801c8663048c090801e856300940028d5880ab1d2c2da85a7069e0d0402a87870e2619cc3a34055823a047c57e8abb00a6048436b86d51682026403d877f1c4d014e2d383410e3201543c382b10dae1b5402982c1023a048404c85af06921c643b781230226047c2dc835317922a3466b8b4d15b63344655878d0a9e0ba404084f10ae60a1c1868e1d0e9a3884382942d19a607ac218887080a71c642d383410f0e1afc2d783490ede047408981210a36148428f8331070633bc3c6805301822ad446d8bc709e21d3e46888bf0975014e3c6811d024202640918113023e2bc451e8b3b169601ec143830d09e212ec70e88c3117a1d4ca388cf510da014c0564331823a047c3a742b180aa16bc1a487190ede047408f82b106621d3e06280c30e4a2c0a198c7190b4e0d043c386bf0246047c5a883310e9e2ad40608a3d086210945a78645168d1d3e1c184fd052a16bc1a487190ede33bc3c6851f0a36048c089811f0b720d4c49588470bd624b4a1686ff0e9e21c464180c1147a07ac5a74c838246047452781eb17950cc62d783490e321dbc67783830b4e0d043c386bf19060cc25a8c11d023e2f340608b5099df047408f8cee9907048c08f8ab501820c4451e8b250862191c5a74ab5824604745278431084a2f2c3228bc28707047408f81211556030455a4331865e0cb4198851f0a360474089811f0b720d4c27e892b108e17ac4968907285a1bfc3a68665179603045a742b18e32169c1a080550f0e1afc2d783490ede048c08e81130b720d4c0908383285a56241588bc9151a335c56d8cd519a61e34174829509fa07ac2188c8318ca51c467880f501e20ae603380cf01550ac6091811d02260ac415c8abb017e2fcc5fa8a572a3e2fc2ac4c1230226047c0908b4d16e22dbc5228ab316da0ac415c951f8f1a0a5427e81eb086233c4641c92f12121bfc3a6866487071c642d3834100aa1e1c35f85af06921dbc2f582c107052ce605f854f17e92aee08e811f02422aec05f8ab292571e3c14a84fd15ae1c021c1c123023a044c08f812117922a3466b8b4d15b633543c6854f052a13f4380892b125a312c9b58cd30c8a33342bb8425108d01562d783490e321dbc091811d0226047c2dc835302421ed43c58b392b122f245468cd7169a2b6c2bc854f070607ac0f381dd19a63044641942d0c22184c3248cd5197e333427e8007085e00e4469951f0f6e033c02a4383823e2d342d783490e321dbc66b854f05d204745e48579062a048456d8123151a1e2c08985b906a6563c19c8cf112aa24bc9f586bf2b22334ca1685eb0706) (ReplayFast.packedGroup 6 0x7743248b2481a7019c091811f00aa030451e856d00a616d41a781130b720d4c0698b4f285a191c32086450eb22c945a380e119de077401b84251b7e372c3c6877f1532371c3898dc316a21bdc37c8ce481a7019c08f805501820e0c02985b50b4e0d3c08e83410242034c0788b510dae1ebc59d809900f6389c3bf832c81e3048c08f80c1147a2c9401b843103d61e444c7856d0706044c27e80f1108e21b44258907293a07443338f1b0bde01eca9540f1823e16d41a485b90b5e150429e851916a62d243b8875901c217846dd8db70bda12241ea8b4481a7019c02a8123023e030451e84310f2215b41c181130c9a19445a3803901c2034c5a886d70f5e2cec5a5807b09e21bf2069c4fd01a5038608f83490b5e150429e8b531692035634e877081a7048c08f8a3d086207ac3c885b5022616e4423886d0b3a241c4508c650cce103402c85eb0bda0dfc00183dd1689019e091811f00aa030451e898f0706014c08e832f062a03d40788311061a1ed45928b3b0c8e1b5c5a78b510862139c00287ab161620bc42d814d028a3a443bf890880ab047408f80551792019c66980d3062a0c443da864718fd034e08f8055169a04745e485b906a6019c669942d0eb2318c174854f02422b6c0708cd509fa0a541188123151a014c08980d30f6a15e43bd895312aa211c678842503ba33343248c7e81a7048c546811d1792044c323864518fe33340ee8577084a21c2068ce550e05019e090805515b6038466a84fd052a08c408f8b4d02462a3408e8bc902260d242d7835303d610c415c8c630ee2034c03382e105ca034406a8c9b18a252c400294151821034e0908adb02462a3408e8bc9023e0c5407a80f106220c343da84e718fe32ac2a38003000a3c5c608406781f210c40f588710672034c06b84a9294e019c07780aa81f307ac07c42b983d613f414a82e90b2e03e607c80f701e60ce425494a70571165e174854f086207ac27e829510e2167407a80f118ca019c06780fc81c308c402a812115b6047c5a68123151a04745e480530b6a0d3c08983490b5e1f640708291050e0a346088cab1936563436b8cd30f6a10c42bc85970ee21c4c4398c630d7e32fc2a784fb1989165e0908adb023e2d3408e8bc902261a1c35586a7199e318c2a484f71c1908c602a811d1792014c08f83490b7216bc1a987910f161e346958cd30f6a318ca1686410e45038602a87f50fb203840908adb023e2d340918a8d023a2f2402985b5069e044c1a485af06a60ce4643886b294e165ca3e8833197e166c60880050ff2333c11887710e2e318c2f5860f0a9e1f740b88cd3024a18d40e48c508b3701543fa87d901c2048c54680532b1a166c2188cd28feb04745e4811f062a0c343da86d719551f6608f8055169a04745e483490b5e0b841748c9b1286318a2cdc12115b6047c5a68123151a04745e485b502260ce464394a728fa165c65f88730462333c2a484f700d621c407980aa8b2f529c25484fb0c0108c634386a518c6153c3ad40e182462a340f381eb18225634669405580a6048c08e8113023e2aec02a80bf05b6295c07085910b36165c27b84f109f613f45f58bef17aa2fcc11887af0f6a1f643fa8cf103ce07ac5c1884917e11fd62da811d05220a345c18bb10d5621ca3ecc5b5069e04744aa89470ef21afc38986870d4a22ea3d7c5b50b4e0d3c1a086d5065b1c54157d5790e2508c608e811f06060c245dd86d70f69038608e8055017e048c52b82db1576014c1a78113023e0d240708b83000a079c14882310f6a0cb45f8879108620abc1818bbb0dae2fcc2f787af2962016c03487d9176250d44198703037a1a1c5a147af8522079c002811d023e0d241a98027019e328405781c90fea049441a81bc855f0a440f3800506720b6425482ae865b048c08e8a57022619143238be31742109452483051a421eba118cabb0522048c08e80bf14ae079c00282db02261e2c18482d919e20ce406789550952016c2c9877a81c3047402a80bf0246295c55d80530226047c1a485af046203841968287052a0a345dd8bf3176256345f884310dae1ed440786bf0db62fbc2b8877912a6211c59c89438d4e1dc2407c11d017e048c52b82db0b6a0d3c407871508262ce45fa85eb0d0e1d6c4a1892f98964daa36bc5b50b4e0d3c1a086d70e2a55e420940e1856a0382484c5a7069e0d043c3827d11871a043a3485b869216bc3b787710a8e2ad2070c055017e08c4091811d14ae014c089811f069216bc07081dd03d62e845f888490c92191c5ea8be30f6a399c21785750ede1dec59c8d2681c3015405f82310246047452b82db1576014c2da811319e221ac19c89470fe612a43008bd501c22ec442d8bf310e61a1c3538b3911771d6c5fa485b80aa02fc08e80e117622aec0918a57022608c416d886b0fe60ce4254860117aa21245f8880b19e222ec4a389b5069216bc42d87710d0e1ac45f58549096503860898055017e08c416d886b0fe62aec03480e1015d12ce03584b3290e11fa42dc05505b602fc029811d023e0d241a98b3917ea1f743ad868b0c6a2ec4a0a8ca0909316e41a9861328591806003842f095702bc157c0cf00b508c608e87910f1e2fc4ac68bf281c3047402a80bf0246295c55d83490b7216bc1a9800717aa03843c8878d17e217fc5fa40e180aa))))) (q (q (q (ReplayFast.packedGroup 6 0x15402b80c501860384068811f0246047451a806715fe10c40f5879102422a9402985b5069e044c1a485af06a617ac07c86bf0efe1dbc78c8b030a820b7431a886f11a2211c650947d286a1d6c343871716020a542f7893b06722b9c5768303026234245778273032103e62f580f101c2047c08e8121154a16d42d3834f069216bc1a087870e2a2c0414a85ed15e603e409980d58a8214f458180d515f104ce07880e1023e048c08e8a35086207ac3c88121154a261408983490b5e234446987f30f6e312c057805b0cca4e043e4813316061dc4069869d15da01b457c4133924e18cc01a40f9823e048c08e8a3508621e444c285b502260d242dc85af00060f7c3d589410ee22c0c2a082dd0b7e21bc314947d0eb903c608f8123023a28d44c285b5069e175c2f085e30bbe1934325871515d62bdc580803b1b8e36d46dd8da70bda17bc362879e81c3047c08e8121154a13c427e8afb0f5e2c02068c11f00aa015c06180c5023a15a457b856b0f6a0d242d7864b01a20b7416b8b0315da1dc4069c6af0b49034602b8055018a030c08e811f0ad61ed42b48af70ca22bac182864b02422a942b38afb0f5e2c0414a8123146a019c57f843103d62614029811327ca17b4579838d01f23bbc9b7838480cf015402b80c3018a047408f80670ad615a43da864515ed019e02a8057018a030c0688067023a047c2dc8353285a1d6458182dd0a821e342f58123146a048455280530b6a0d3c089884711a2251441b88910eb61a1c0698af3000e0ecc1b080e11602563438980250fbe3562070c687023a047c2da85af0d12126457c40d38d0e047408f85b906a650b43ac8b030bd6048c51a8121154a0d3c1a480e110922c04573868b000a079c0de8b4315d9034608e8121023e2a9427d84fd15e60384580406780ae047402a80c50186047c2dc8353285a1d6458182dd0f1a048c51a8121154a014c0898593084a10bc57b8af30c8a192407087b515d62c0418481dd052a1bba02bc05500a6048c08e8113023e0d242dc85af06a60e0c0338af1149e07440698b51052a015c2c98431084a10bc5e58bc3177e191432485ff0f6a2e74677831303ba0ba4377405780aa0e0c0698b5109fa0a540e8811d023e019c57885430246293c029811300ae1ed42b588470b3a254c632947101a21dec197860102662efc002884916f9034602a838301a62d4427e8113023a047c0338af10a86074402b87b50ad6211c483894512a6048c5278053069216bc5e5936b01ea1dec3ba876f06561bd43ad8cee80af074402a838301a62d4427e811d023e019c5788543022603c42ce947118ca211c49682950246293c2dc835304622f0c068942d0c8e17ac3ac8b9d0e0633bc0ee803b0d12180402b8bc502e22efa068c11d00ce08c45e181d100aa0e0c0698b5109fa047c5788543022603c42ce947118ca21b445082950246293c2da85b9190603443008133177e000c1ee837f080d08c60e880550706034c5a884fd023a047c0338af10a86044c078859d28e2319414a8123149e16d42dc8645190603443008bbf0266000c0e4c41707b904cea388c65095503c602a80d316a2047408f806700a6169c1a485af06a60d042b38569178e2f0c3228bcb01e2192c20b80f90ede3c643c38f0d19de18d436e85ef1942171c5be8133038103e63bf85b50b4e0d242d784dd0cfe1d1c06a846081e3019c08e80550ad22f0c32280d18bd6019c08e8bcb00aa0e0c0698b5109fa0a5408f8af10a86048c52780530bae1d649b58cef11fe0ba4a3e80d10fba1a2434586330c6a2f145d48bc101e23282069c1d1023a019c02a811f01f2072406985670ad62f1c3d787b483a30474033811f069216e42d783530f221e2c3c68bcb0f6a2f3ca1685470ee1072608e8067023e2bc402a83830b6a0d3c27b84f109f62f145e38bbf0f5e1ed40708c8302e2072438a87172aea1b6c3528ba9177233bc1718069051a0c3c47641c981c2320c08e8bcb01f2048c52785eb0c2a2df4002805b0952241c3334171823a048c527811f15e216e42d7802910d22f02070c5b906a6038207cc11d0246293c2dc8353086210bc5e58bbf01c3183ca1640d380aa047408f806715e2150c0918a4f0706044c2dc8353108e21bc2ce8945106e4f9c46c8c6528e2034c5e5942d2b1a183c5be8bbf03ce0a4430040d380aa047408f806715e2150c0918a4f0706014c2da834f069216e42d7865d03d6034c34387710e2e1c4c67785eb0bb21f743198635178232840708bc501e22ea4146860110d22efa078c3490b7216bc1a981c907fe1734098836d0c35038608e8123149e0d241a9868f17520724092813116fa0014148817081a704740918a4f023e2bc44d483490b5e52245e787710d4a1a9c5e28ba9051a0b8430084b280cf048c08f8055018228f40708b4f086207ac08e80d30f6a1e2c033856d0706014c2da834f02260d242d7877b12a2254c62586670bd603d43b78cef0a82211c27e8b5101e21c5a07ac3490b5e399a078c687129a51f44a98113023e15043ad884705c613dc59786ab1691038608e811f01a61ed43c58067024601540608a3d0ada0e0c02985b906a60484a1685eb0eb21dec6778745129e254c4aa85411e3250d40708b512b1a183c1588b0a81c3048c08f8a3d02260a5427e8703108e1d5c2128cf1168e) (ReplayFast.packedGroup 6 0xe5236bc5db275d0ca619495548d970ca478346c58bd20e4a357cc971d7516de15485b68d4f140c5fe466185521e5232fc31d1cdd18662af879c8c2b1a0c10c46018ba60de22ffc683042d158e2b188388b4b1b142fd459b88de5364256935c8b2f19dca694593875a0da22a3c43900c5139e2ad876e896717a42e344ab8ba208fc09c44a986f20ddc197c5cf09250cb623993aa8657178c18ac1d302b50c4e25a8388862319f413a8214861b13e42f6870085cb07b40eb42e383be199a170c1ef063e05340eb4263815a098c42e87ee85bb16d42dc839507b90b6e3a68e2685b30d242d787350edd0ae614a8700856f1674632805885631ca418487788463033c59241d1817e2cd20dec8d70d2d06c637a8cc282e3179c2e3413391c64d8ca0340f98bae505a078c123023a2f8c54f80371915038633d84d308c5034e1a983411205015627e946880a7047c02980d306a60d240e28e4d1ace06e40918a6914e6038438c8a3705b6150c02a856d060e0484518834f0a522334431880d05860374100806900d6299c53794ef0489038609183490b5e1dbc72d872514f1034e02980551c9a048c09080d301c2359c6cd8d3b03720fc401b8039003e38ec418839705ce20f44418e3c81c3359c0248d9a81a7014c72680e106920d4c0e280531c9a189402a80f101a6273c9c240f5800e3132078c9db1b3600dc0d840d380a6034c6cd40d58a821c9429440d380a6359c02a856d1c9a189401b804d034e210c41d88b311e618fc3928e5b1a4a0d3c089834906a60d043a585410e8e14a4339867f0cf2231472994f31cae21b4234849f0899034642f880280cf0a4416c40578b921c1430b405580a6015c03380d101a601542d783490ee239343ac80d501c306e46b340d58b6a1dfc1a78715023a0d241a980d5127e178c3268e2f1b3607140e78b8681ab39241a78123023a0d241a98e2b0382292c5cb85ed0bde2dec0c88d670bc600a44a094b91c75015602b805505b6034c3b980d100ce04740298e4d1a4a16d41a7811306920d4c1a081210efe395c3a385c50b861a0433f867329e61c4c729835f01aa392437a86610cbe2fcc55f8bff0a8618a447089170d96551418182870ace13c443840d59ca60b6c32e8123023a04842f5861701c203545f98abf176a296c2a1806926d654d406e40e1869e0d2412240d58246047409080d517ea29745608bb726d601a4483880b0d7903562da811d0b5e18cc34586891756504c5d7405581a60344033865d023a014c72685b5069e1dfc72b80d5179e1d1c31a85c50b861a043398b8b0e26394c5e6868b0dea01545d440d581a2034c3bf811d0246293c033805700a616d41a783490b5e1dc439887591c921c545e685ed0bde2efc5be8d6700522f0408e8123149e16e42d7802702e20ffc5c585cf11b61ae2069c0f501a304740298e5b1c9a034c3a68e5300ce18d42d3834906a60d0406880e117922e2c5ce871d01aa2f42070c5a7023a0d241a983410e4a1c7c5ca8ba117ee03563c3864d01a9034608e80531cb63934069874d1ca6019c31a85a702460d241a9834101e21c9438f8a57172a2fdc068878701c22f8a078c11d00a6396c72680d30e9a394c03386350b4e048c1a4835306822f245278b8b0e3a03445e88bc30f0e038632580d58ce222dc2e340d3823a014c7268e5b0c4616bc1a4876f00ce015c6928bf5179e150c39482db1802034c15b811d024629740f589b902260ce440580df004e00a4a4b40d3824204745608287052a2ef436b8bfe80cf014c08e8123069216bc033876f1cb6034c06a8bf5179e29743948c010c8e03840688ba681ab0d4c2dc811d0b5e0d24033876f00a6396c069942d1c9a169c1a0874d1ca603c45e4871d01aa2f42078c5a7023a0d04392871f17ee035660b878681a72f2c5f8872517f5019e07a806700ae014c08e83490b5e048406a80e1157a2f945fd864b01a61dc2070c11d0b720d4ca1686450eb22fa206ac77f023a16d41a783490e961d1c34086730e26394c06a864517ce1a2c1228bac80cf015c02983490b5e019c7338123023a16e41a980e1285a191c6cd80f114ba00ec5d340f1869216bc3a940e18246047452c80e101a22e8a070c5af069204745fd877102422af432680d381a62ecc0348dd280cf1d2c3a280530b6a0d3c3bf87470d0219cc3898d9b00a6394c1a7811d0692019c06a8647174a1a2c1228b9a81ab0d3c08e834917f21a2c1228bb280cf0d3c091811d069200ec52d868b048a293202bc053023a047c09185b906a62bc457e8a3500ae2bfca16875916061c9472d87450c8e191406a4057823e048c08e8a3500a60d242d7805716061dbc07a80670c9a192c06acaeb15ee034601d8d9a80cf16bc1a48771023e04740908aa501a61a745768af900da374a02bc65d023a047c57e8af100a639342da834f0e961c9431a8e5b15d21d143bf87471cae17142e186810ce61c4c7298b010d161bd457680559c92342430c40538b6a0d3c091811d0226047c1a485af0242014c02a8057018a030c5528a3500ce2bfc3c881eb0862034406a87b501ea0c243b7877b160625344a889490a820b74a3e8c4b10da1d6c33384fd0d0e17ac38b8b0081ab034408f805500ae0314091811d018628d40338aff08621e4408983490b5e038407880f926d6241c06a884681f3)) (q (ReplayFast.packedGroup 6 0x2ed61ce8bb4a95f52e4a5754d3a86a0ae2a65d2a50b924aaaa5cc5cd0ba24cfaa57d26d0b92499263fcc7f22fd3bde1ae936f17693bce7798ef711a152ae3bf8742a94f40942e9904ea92f17442e791d6a9270d745e4923ca91b06e40d45489a48e173c9364ec388fa3b0a691c0ef1a45521e23e93ba99233244189547da2e217448955475a0ce1744810546fa8de00d2a36d2d70b924b72a34c1b326e951762e7904ea82b4bcc2e79332a8271004a654c9b99360594413938f1a155016a02904d0b9e41baa02c5c90b964142a00d2150b9248628ced4010ba6173c8ce5401a32617448d953ef8efe1d229ded01b0ba640ea9d7c1652afd4e9e89785d322b14e9691e85d325794e768f085d324054e5e0dc9372a70b0d745e492bc87f306ec1fc5361845a4b729aec1b328b13c6e116954697ff06cc1f88bfe9e2f11bc76a4f1587e24eea789c1bb28b13c3601a87cf11d1151e0fd8546926b188c49a8b829e0f007440c80229d9b11c4237917e9d8708a49cf4cbf88e232fa4a2c89512893aee2e890249d4307e4a164e6f88e211bc7f94e639802174c97d4e55a176174c8704e4988e63b52723c3f1295538c6239939e9c1b11bc68346318c624e7464d4dbf8fa201026c1c0cd100221526acc855041135161148b389a7718944024d2b839e5172694c625035134969cb8d0a9a4712d4044462d88fa08b43164d0b844a04b2684d397025933ee312862724e133de1ce884499df2d748bb4ce5836a360a66ec6f30bf533661ae87aa99ab05940964b5d8c4a06d45ae4cd3a602172497d4cd1a40e0aec9614ccf844a2422666c627260928c61ae8a30998b170455f4cc3844a501264dc165193533060ad829902ad32fe23791789957072c654c77f0ca9329615d81a8993f0574a854c9b84b2052264ac09d010d321e2ce8085011251c46434c8b843604b2643c287015d320e2e08e5097f312bc5fc8bb498ff17248bb4c638c4a466a610c15702b60a640cc4c118c4a2382600d2470b9649925ffc5bf11c6237c43e88e7271e0fe41b34b7b96f618f25fec27902b12fe69de845097ef08a403a4bf5879a0dda5f9c0012ac222d42274bf19ba2557a5f7c39f19c52fae412955e97cf0d744354be5873e32325f1c47d26652f5690b8e071edd2f466608878979707c40934bc98c4a1eb25e3c47102da1f0e04f83ad0b261f0c00943f987f218f25e1c5c10efe391ca9c4bc190fa28c25dfc62522ed2ef6237847122cd2eee9dc8592977311cc4244bb786d252345dac4af07112ece3129100976302d405c850f00412eb63518742975713fc2484ba98b3e16a426f4ba589361bba5d1c275012d2e861518716973b0eb40b68cda973713fc24c415584e605525caccdd07112e0e3a6872c96fb04bc31f8b7b91ce207a5b8c62711bd2dbe1ce8b6d86b651b2560c5c30b822b025b3d4ed16cb4e942264b61a8ea0daa5aec2bb27092d661cf884496a343c423790ea969f093467c4b4d857655ca5a5c5c30dc61d243a082f128012d0e18b8b429683170c2e08b40968f1bd46a241d1968e074457680c31761074606281d0968f2cbc64d80c117512d16164940116870c6468c4343872e0d0a59dc73916752d062608f0508bd2cee178876c96730aec1044b2d84d234a40ac4b258b3e168424c4b1d8b5616c424c4b0d8efe1d02585c17f02b12c0e43f8368960316040854aff8f520822579c29b01712b4622f8af308c502de05b8ad095fb51149f54afb83e20192573cae7211e089486b4af38aa21262578c12d0dd71bac4104aef8aaa1da2575c82510ae2af2573c227045a420a56dc22715792b0e718869695831dfc3744abf9046215455ec12d02ba544c1034abb84e60852265c5c30b8209e43bf875302b21ba4265860b054f0a9c38b4ab5855617fa54fc4ad10912a360b28a5894b714243874a5984c20524a6f8c929127130422f485b9126216c87d489388de224a52bc5c1149b105c1ca4a4986b60002522c62521dd28fe04e8012947b0e741b4948d29b128c631285be936b0e7c4aac369291a0e224a3c39d0b35250e2a8820e92571bcc39a43c5878a0e4a318c2271949125e26d8392892b125c2d484948c5f30b41b4462d928618b41b5887f10f62094475862f025d18b6318862d025e24ac34b494386b64e4c4748cad11d6209434b8639025d24ee3ce88e8925723ac410492789361d4a484c2bd2ae5240e15d88ff8f524e3247dc165073a336a476c5c30b82194c30186e891b7126c12686f30dd923661cf816319b522ee15f8521274d22de29c8052912711f484448838c4e1eb2439c6270c4a442a435c4af10bf000464a485d872e211242dc46f08e2423a425c6251b49015608c805490930d7c9b0484586b6521a033c11b00cd1a6e2e2869a898f1794263469f8a161a7a41cc627108903ee08c80fa906f15ac47d4835823224aa419c4212aed203e0bb8ea08feb3b3464b8ec28fdf174467b428385ae0a0a3efc3b519f51f761ad93808fb313ec44940fd8f1e03f23d7c67529251e761ae80008f2b0d7465442b989fa0ae202bc5d900ad1dd62a794888ebf1744aa641958d06118a0c9c195069a064a1e5c3cb2a951d7614d8a3e8eb715ec5614759837220c23abc5cd19b11d4e33c93ee8e6b19e4610472388821d7a1dec5e107791be62a787dc8def1424aba46ef8bd2) (q (ReplayFast.packedGroup 6 0xd6caf284af00022f9c458888b08de14547e3839f070a211213fcbf906b61834af28dfd0bba01e410086af0306055cb0a87d5063e09fc14e861d072e2edc2389616a4eb1eac42a937a97f337f42ee860d17f21734357940f2c32305c257835b2c3623947e44bf98c1a0d6c5fc85c90faa57bc1ad961b24ea3e021c2c3eb070a10041f4527596ba3f023eac5c91bfa1774306818302ae58540e5824d2c3249d43ea926ca4eb0d6c4358b5d1d992fe66fe85dd0c1a503cae28c17095e0d6c5fc95ef11ca49d25fcd619095e57241cf835b17f22d749a64bf98a422fe2ae4d5f11f9157166fe85dd281e1834257835b2c2a0934ae588bb2c32305c8874dfd9bfa1834ae2835b2bca2f2495655c586b657ea6fec60d06b657242e4867110d60aec3d5846510aa37f4ae255fb84b212bc9e188b12bf65192b0dc39f1ded572630695c92c330d6caf7c46f10d557261ad95ef08e256ac89f4eab8b9a3aaa306c60d2b2b0d6caf2460dac321834aca85dd2b920d6caeb961b2bb357648885619ab2a57242ee860d06b65862b0ec35b2bb64432b0dc0012b9e57048c456198002552cae0961788de4612aebc5dd28f557261ad95e52b92183415d95950bba575c290947b265158562ee818302b15726306835b264a0aec3d58855041208a48b45595ab2a18341ad95c92bca579c15d85db2bae1484a3d92b4ac2711c48c455c98c1a0d6cb09825d0962572cad590c4ab2b57242ed959508de5852ae4d59508de18341ad961305765722b09d5ab252d5656306835b2b29583e2389184ab2b5794aca559f8b9a171aacad5ab25611b7e23891868c1b1b7c30647d585761f52a9ac1890279236e23782270d2a113446d82068dbf1b7c5b284172a721814a7b46df96ca173436f846f2b3e494cabc83f1203d1b7e5b285eb06b656545ae95348c1b576436f85c90b9a1764b0784172c261bbc640860d0c0a05643718652ac1f4c9cb0792588dbf576460b86deac2356ac94c46df8bb2584420b86df2c2758542379612ac2b546c52488b4aa37105ca8d844cac270d6cad592b2ac23579c94c8eef2c223aac92c5611a64e583e99f93228dbf12cc64086ef0dbe1b740ac861328c1533e33894ceac1b096c12f545188de5142b05c39d25b558261ce92d6ac0f027404c56058f5252b2b01c88711164e249e5948490a312b4428560196ba4602affcb5d22c957f63129320abf71fa4062808896cb1764a07485190a2113445688b526ae215c5b294ecab770e740b280509a9b4d8c9c48d4c90b3045c42c4b658436080cadd4859823201ca428c4ad16ca4e520d2c85904360824427885126ae4d8c0d2814690b304f409f815d035a21640a355f989fe1bb2395c78b0f1a1caaafbc4ad089957d63129182abe718949914aa18bbe2a82755c5dd1d552e0e3118b8282e319c40b8552384ba548a581c79d160557c61ad88e58c4e2392af7c35b10d557b63138cc6a757189c9d5542781de509aaf5c515275957a623e9368a737086c0ae939aabcf0d6cad555e5896209749e188b10fd24e2404480c529f5578e456844c95d711bc575954a8f430aec3d0559198ae564408547a184b61e82022c0ef008957860bc813aabbf089410388572b8102de03c8003013e02daaeec0ef0199576e23795beabb30afc29095d786b61f749e188b10ffa4e24aba55d5854a02ea575c22715d5337610d8cdd0d71533623794ccaba722f425e4bd78c4e0af45eb48b7868216bc1a482cd116d19a620b866896f72dec09546eb8dd6342aae8c8251985377e41785151bbd572e07795cb2785359631281b51ac924261138908ab9f148415f956181de55849e155cd8f164f8aae5c7e90111555623795549aab210c6aa55c989622d94a7d4ebf992e3afaae3c6712b8b1c1435c55c3813e086c03a55c188e2552a781c23b0ebe3c0c09f4b7989622de2adfc0012a95355642a8d549d5753540bc813d1d5604eaadec43b1dd556ee6648148809f0a7c02755b98d761acc1518b08833723a49e7819aab6f238c474936310ae3552a9ec3972a7956d633f85c6a6db09649b65535aa6a17442e69318994f213446b936896170594653426984d22c2aad9c15d2a26082aad8c22906b62bfaad7d0bd0ba2441a5ffc35b17fd56b6155820aab570aeca32c25928c956a61ad87a8ab4f11f45dd55a580522ccaad1cc831786161427053dda7ba18f2ad0c1b5034d35766ae957eab3f0d6c481559d88fa164aacdc47d273d566604f80749a2f0eb468b5597a20217248835595a62e172498f4a4d893629326c1cd830415564e0e79562905320a412f559188360e529d5c5212755563e2978d9cab1b11c48b25589837655ee1f880cf28de0daa78ac35b1e293c0e0d68f02aaf30d6c9dd5577857a082aabac0cd0102082aab0c7ff01995136258944caaab12c412e944da89a324aaa6c31f03ad552e45a887f2999551e43e88b3299b53341b4425181de0aec31287ab270211ec42188550ffa32941058209019a06e412847a1839e1e820cdc2bb194a066c0d548f5a86e101a128c2510a3223d2a9ad2510b924952911d2010b9e488aa8fc473089d537e14e8716a9870594a614e6384522bfa351c6a3158119b6a9c8bc30cda19ba600cc010b9a398aa5cc86d1142102a99fc6252971334e66985cf0b964cfaa5cc1b510a70aec65288532719) (ReplayFast.packedGroup 6 0x2b3608e811f165200dc57b4a8586b604ca541c12302422b345418005181103c6091811d150a03c29e9c1cf27a5586e116816d0b65521e1ad9486961b19e4586561982da05ac72f542b86920d4c0e24d4b9ae6358c6b382bb2ac12e7e0058a328fa7048c08e87d2952f16d41a78717024604746988d4b1aae354c37a8a968bcb51042f293de94ff073c0a34a51a856352c1cf8ed68fa72e7c3e98a7f007a29423e9c123023a1f4ab0bc5150556014ab09d4552762501ab08c2c900a554d62e69534ac0319f410a55ff83ea065aafdc31d059d579e1dd83b9032d579615280e69aa31564249417582ea08cc6a855d98b961872ae7c58309c157267358714990b0e9c2fd8c85071107de2e9818503ee0092ae2c39d12a9570eaba80b882ab179c0aa55bf832a519427f858309c91dae3b587710a5a156ca3255a38e2a2c24284845eab2b074c0ab81fd1bcd560e2ad87408837195420d8786aaeb1414285845eaab7140c5d0555583f6019243ac5cd10e9552e27f855b041d54f61908097021550be2ba878b03d650baa97c245048219d42e886b2a92b1244a4a8492aa4f0b1460755238a7e546e43788c70a5110361c0840ca9cb199ca93877aa87b09eca1e828097970c7c5e554cf8892149a0ffc44503fd1fbe33b823b0fdd07de0fb813a85f317a475f40e385f2038aa59c487256552c615d94b319494f761af87aa867318940d542ad83aa09da13fd3dd034d059e0e7835f009204cc3d5938104fe20bc42193f104be051c0d18043007e093c12b816705760ab42bb8339102e040a9aac677042d0f463419355278609343f195c30429062e2a8857f041d017602e818b07a20092a54cdf3095e495aa4bc68308c62e6ca32415384d6054aa32c68308c1517e1198267273504e611d85d10271510630a95830bfd4eee9dd9283251211cc89a53bba776539489c53bb88fa11c494f535ba6b614e2271c4e309c214041c8539d8cb619642eb942ca7371a0c10a41ff83fe018a3f7c7ef042d4ace33a8460a4eb0c7c0f98126a197143438750c9899202f404950c58e6a11e43a9829d0b961c5a71cc55109fe15ec1074dfd86f60df467e84609b270dec1bc84ff1b2537de2e4944099df0d6c4354cb1873e058c02848b186be22c21c3c35d070d1a6e2e1869a8b7718942dd4bf9a92e4e72407c34d101d2efe71c8d1e975b1724a6747b38c4e1eca5a8c62719612aee33d8aba878b176c1e244978bca125a575c79f26ae097a435c7ad04ff51940d0936c80830104472835b008221ac238800104fe2efc47448e5976a292444548bb827e4e6c09d44c78bc6055a128c1fd1de108860fa82fb038905c617682c88107527c61685928083131c020808306b605c400085e92b82552c23782211176239449f825091cb57948c248bb86b617a400095c12bca5802110d5e52b9e46220b8c5e906b605c411095e5218224fcaec4221ab2a17a4b0e417186b608840b844a18b46568a110c2bb2a4653ec28a885510fa105ca7b953d07d105c65ae910881070104263835b0106573caf2932902e2495c2f184a1127e2ef2041c4c70bc601041ad817104420aec041893f24ae52a442dc62524a50886020827f21e643b4aaa90f082e30d6c5ae80412bca4c82041c2bb00820d6caf2938127864ca43fe93890a4255d44724041898e020c42d835b008208842f380012b82552c23781710ba20946128912e90b70d6c02082210bce0004ae0954b08de094476646a3849a4dea110c04104421a1c0b885d12b5e189420b94f71fa20e5c1f881b906ce556c65242218bce111c1ad885b2b7d01062f3835b11762d4400095cf00825704110817105762d743519182920b105ca7b422186b61e6c9c7938127e2119c23580012b8203bc5759275049a34640ac81cb02ba1e8c01f812b025a109411082032ac211ec28e8df7004e24125a8c5e704fe0d6c5ae84170faa126c472910b0efe54e460a81f31de122ee2f3827f06b60004ae08cee8107131c2f38083088e0d6c250847108de22ec1289164917722ec85b44a186b64f0c9c482bb041609349c09363000222d426393bb089e11341f5851501020fa423d840102b6072c3d181a3005a3f5a041c35b04fe131c5a885e717f22eb4020c35b0f3e1f9c3cd938f27024fc4000887f116a03bc5dd93bb07d6113c22683690a2a128421383e908021e8c02081cb03ba055c0ad815d049a342c095812d010600ac10e94b097f32d748774bad88e257fa5a8cb5d262d22ee5a885d102e1131e26395e711760d6caf2835b0002178445a951b08e2450245dd5e7098e0d6c94b84b104ba572c862460d82ca54ba263c27f1176579c30684c706b62eb4ae787ad176f1894957460dabce22ec2f2835b281e000445a8aa12a3611bc3064bad86b6220c86548bb91762eb4af3922d0ba24a4c94a846f2af20fc48174bad86b6220c23c9610917709fc5fc88bb176e131e2e085c3082e1dfca9c865b03e6075c19e831f0632131c5d68ac08d471dfc9e193890b8655841058515049a1a8c3a04bf991762edc2f2940e976f579c1ad8b5d252522ee1ad95ab2bda2d7495747d5882e517a306d2b32b9e43221c2c6251f8909fe5fc860d1bfa09fcaeb838506b6579425788b10a42586c7e543859bfa09fcaeb8bf906b61834af284af2c2a093445d961310d509fe5fc860d04fe)))) (q (q (ReplayFast.packedGroup 6 0x16d42d3811d02f20d4c1a08c1303ae145404a84dd07ca0f9c3d88db708a222b448b86cf0ee6178432d47b194721ec46be4a398246047408f8a3915022ca46148027164d2ca601b803b17b12c7e0bc8c131e023a3c6e38ddf04bd1ec63d8825e954f34c41c48df9072e136ca118dae8b673a1422ccb2927ad05e60bc8b311d36145408e812108b23a5452488b50362114222cc1791ae638d45988e9b06be169c2d785390246048459a84591d2e0b9c6d48d3f00924e043e4802f019e377222cc17908b239846b9834906a607142e9834f069204fc12281791c6a2c7c6ee80cf023a047c5748123146e36a4069c0d3006e2c3a22cc1791ae60d241a082c906a604940df812506fe05e471a85b5069e048c08f83490b7204846ee8241019e2c4451b8aa7045a3aa458f86730b6634fc003800508b22c1c3c983dc8b670dfc2da85a7069e048c08e8353024200741988793032216cc0a784dd01312cc60bc8b311ae52cd60dc8ea4966305e454e8e971c6a14dc75682c106ba38d428a8b179bba2a469d687fd2701116608e811f189a2e3405f8b1682f311640bc8a9d023a04840498db5049a38f4100812306920d0415d82c90416014c42a85150f56360c2de8961006e338222cc5b90b6a11640bc8a9d16620f541988a5115212bb624d8b5e952304740908aed01291e66091811f0f322d5c548802718b12cc60bc8201069e04741a08121012a024c26b824d04fa50ac5548b238b9a578257fc1d70cb52ab61a483410591116622c8201069e05e4090811d01260d0404a84d704fa325c24d824d155a0e5c5518b23109d1bae11286ea88b305e408e812108b22bfc229809495ff0804559c3490682584222cc17904022acc100817915262ab41cb834f0682116413e811d02420264576c49b15b30d745af44598b6a05e454e85b9155a0f7408e8121012a116430e4ab386920d04029946708c12ab60bc811d024202541008aad15652ade3d48eb695670dec1bb85c307ca1182556c3490682114cb084aa995462a9666c88549547081c10582ab00a614dc55182251bfe0afc6e94aa3869e0d241a983411d060afc715461d8bba505a118c3a71d0d05e60bc820104623bf42da834f069216bc24982451bd208a430e46e5824604740908093012a0074126849b03124d620bcc179023a04840498095049a126c1ae88b10f56145442a95ad00a516ce08e812104f2024a26dcd31074e36ea118c17906fe08c426d8201116e04740908093012a09e42d983530b7250b43728b4b2a9a0f9c32b45b3823a048410088b701260254372940e89b7080445b85d90b92503a1c1c47909b908c62da85a7023a0484a7341b1893602520bcc1791bca16d42d3811d0242024c04a84dd04f23a14100811f06920d4c1a08e3d1b6a0b24aa68d790576073c11841798362080408e812118de024c2f4824d070622dc0bc8ec11c7624fc6b28e6482f308046378179023a04840498095093609342f484db08e2113445588b526fe215c10582ab00a60f9c55144db9be218946e98d5f057606e467c43838bd2080458f41b182f20d7c10085b5069e04741a485af0242124c12283831bca37d46e985b318de02542f484db093637ec0d895db1bc106c664b8d330bd2347c09a85d314760fac1cb813f1bda06b40d88d951abe1f1c70a45b39bea08041a4834f048a37641138b3708de16cc6f04a3b8772508a2d9c12102460b9c6998df5044e080408e8c6f012602542f4824d0d4e2bc40ae816d1bda0ee4aec4383840205e41c18e5308e60d7c1a483410592014c28a9580870716bc2da849302f2080408e8349068204842d982291dc20e0c034806f156e02fc1648ad8870708a41128e7b04020d241a08383145e1454b084a2f86be56021c1c349069e09142d785b50926048c08e811f06a60484238806d1d8a28bc5528d1f026a3a9caf3838315660f8455680391b850e0e090811f023a2a941a480c5168a0e0a2d9c20106920d3c12285af0b6a124c1af8123023a047c1a98121166e11c42398ec51dc20b9c6a98baf155228ec5768005000e16cc59883b92bce066468f8b35018a2bfa59ac11f166a0f845d288b0975f033c6c54b37823a047c5998baf018202fca984179823a04847688179159f09340494acd8246047c02480cf147518767218201023e0d241a0812105920aec5678c9900d62cba0bccde90c3a2b3475c8b372b52081c10d85b9040e082c11282ab1cda014c2e88c97027a05e41f38eea966f3ae410085b5069e048c08f83490b5e3bf42478de9048a3adc114847d10aa2ccc543887d06d600a46be461d9bd2048456684db0402047404a849b0c3a22dc2f489408c3b3c042f485b5069e3bf43898eb7109e213448b938f19263bd41dc85cb0eae1874736815d2abd2c7e4a088b78b4e22da569cb3700d62b4a566c20118dd29b658f8b2094cb04740908ebc9483073c9ec4a39824604745208a6d147200b4525803d14c928e6091811d023e28e401e8a3494db047408f802b007200a45744a41948200a45664a418246047c536802d1481136e08e812109b60252528cd4314a23aca562c5b50b720f740908e971a7e3a7c6ee83a702d62b12a7cc67d1b1d3af613a80928f2f1bd43cb4d4394a23af41d38d42a6b30d3c0918353024205740cb94f900a13026a038b29a6b2097a57bc5151161) (q (ReplayFast.packedGroup 6 0x8ec7058e090b6622ea1a1c0f1026238842e78e05154236646b1812302420d0c3538d3705ce38441ae879b0f8a00d43b6c0f1195e358a353c34f068203c414081311c42173c6b181230092362470a85bd06be257c3e68e130b6623dc2448f031c390d0e0788d63026238842f18cb30b8e362433a835f1c250b6e1a18d62826303c46b180f11b3204c4353868701e20d3c091811f0692092c6e782db08ca11f47078d1f1c020fac06789572a1e00c216dc6a70262086c0788dcf0246047c70082db019e255a1a1c1b91c3904c607880491a6e1a9c10d86870b6a048c2d781210262119424c82e71c220d7416dc0f10eda373a098c0f1009234dc343834f0d4e0d241258dcf048a048c090813105ce531409a8e11072e0d7416d84731c262bb464442db81e238441a98341069e03c41a48e1706ba1a1c353824b026a0e5c10d811d0b7216bc000888b12261dc470e942d191a4da420080391c4654e416d8bec826303c40248d371b9e047c707835b08fa04c4000887f06d600a40158b1a826303c46e7847d06b61a1c1a786a70692092c091812102620d0c01246a78d0e03c42da811d023e16bc1a983410d4e25f46cc8a811ac62a0c09284990fa600a40248af9196600dc0eb8b2a8fa703c42da85af1b9e12643e94a8381e238140788d63150225f435386870b6a047c2d78dcf093208b4ad287d2950325f407886a71c1e0dac43f80f10d4e29247074a63823e048464e8b5b00d22b7a519c3f11c39262e16785fe92fb03c43538e0f08fa373a353c0f10d4e36623c9c0f1023e014c2ff8b2f0a6e382c15f8e268d4f03c43c98e131b9e048c08f81210d4e08a41168e0b1c0a17fc9cd8ea70ba604fc155824d02ba06b46b18e01019e25f41ae89571c2201241738d3692fb033c07887ab0f3611ec41787c5005e012401b8cb3028a3822353c6a708ca03c46e7811f1ac638049cf80cf0fc6262c9e148c9a6ba06cca5a476d8f361f849cf8e008d4f03c43c98e131b9e23243538e0b045236643b68d3701e2358c5668e008edb03c46e787931c2623243538e0b045225f451986870b6a0d3c1a485af298a1c5c53285370ed91a9e343811f0bfe4e6c64494650d4e298c532868d00de1a3c5bb4a65823e048456a868915a5298e1a485af0e721db24bec11f0242262c035897c919303c44648d98946703c402994650556398c70548c981e2373c6b18ca301e204840918dcf0fa6012469b82e71c221e4c709811d023e2be4599803904521c9c705849b19111e4e0788dcf0d0e16d4091811d023e16bc090835f088e11cc24987930fa6232469b82e71c2200044458a3315f22ccc01c822d191a3814530c397026928ce0788ca31ac5232607880491ac51f4e091811f02422a1c521806914651e4e0788d988dcb0fc4422460d88021c9a2d9c0f11c46382412d8e0a8a8303c470084b51cad148e29088b088a311c477f43dd88ca32221d2c67508bd0b661ae8211985e051a0d8ce3d031f37940678d7882f3175c9fd40f18362304c0bc80530b6a169c08e83490b5e0d040908a65012a024c126820d04220b3c07883e905b20e940c785d7282e51ec24c8461082e13720c7c05307d2126c155818f1b4e36846dd8d5b036618320c7c353069206fc1a7818f02460f747448d3d1cbe3a1c6b781b52c32012452f43dd8802105c5308451029220bc415883f26c60e2c76e81cf06710e961a7834906a60cc40cb938a8663175cacf42d982f2014c07883e9080206c408e81210126084412680950936299460982ab0b6a169c1a781230b720d4c198801d072e0e343c9819109ba0f54a32848905b20e9474285b304be16f461743a5a6b232347478e871d1a221c48e8c9285b3369c3728db481e305e402981b1023a04840498211012a29942da85a70b720f74078833105b213741ea836d28c90b6609185b90b5e048417383fe81e305e40d88a650242047404a805301260844106834106920f741f1824d06a6304c0eb85b50b4e0d3c2d782d9072e065ca7b84dd14a2111ca328ea709121dc411880f109b636d2078c05306820d241678719074a03c2118ce85046234f21d2c11d022629842288a630fa61e342a085690842148c46488c5114e21b41d2840694c7302c60c803d170929865678d468fa7048c08e8a8314c600dc5c042d987c605e40298341036204740908093041a084453283531826075c16c83dd8bae540216cc11d0242024c04a80530b6a0d3c38a83dd0b7216bc1a983ff273a173c16c86b487bb0d3c1a98197049a126c2da85b915023a9ca168de707ba1f4c54b8a611b4d2a062da85a70b7216bc24c83df08c253dc26e4a6182460474228805114c2301c5bf80371b6911460b1816b1ce106c6559817982f2304c2288a9d0a6e1a0c1a08349059e08641268a810a2a06c46cd8dcb05820d746ca8a911ab506c622881790362304c54e85370d060d041a482cf043209345408acf86ba2baa527c627127506c60d8817908a2304c54e85370d060d041a482cf043209345408da71c5e3a44160835d149e4f345a84a4f824604745678a4f007a1c9a567c03b0e4d06c608e812103612a0671e8db51dde0b045404451823a04840d8845095033bbc31385b28f632c6c0148a6e88a304740908acf02f22994a15817906a60d0460981d708a2369c6b783e707ca28e2228cb1f0242) (ReplayFast.packedGroup 6 0x195c3b988cb039606fc7308ea51d5a35cc0d986231b4906fe16581bf10710b2e03d85d30b9e3bbc72d8f1f1d020d74481427b8b821dfc560814d0ca9090e1a985b900f60adc2e5942d0b9e03c42da85a7116e54e4118d0c5082e137a0e0c3490b5e01ec15b85cf0ee20d040298b0d059902de0c8807b056e172c1a785d30b9e16d438b85c30b82034c28a80b708be1bb41b98371049a561c362823106ba1eac353885505961e6426d80ef154638d205bc19100f60adc2e5834f0ba60d4c0cc83490b5e173c3b885c30b820d04269845305ba0b2413d80b729563a0a05bc07b056e173c2e985cb08a60b742e184d303220d3c1a981990b7250b41a485af0ee216d438b82430b820d0416481c104f602dca558f1e816f089c05b8dd3169a37c205bc0d30b6a047c0908a6515aa02dc60d8d4e85bb0d3c1a981990692090c08f81211a7e398474f8ea92c36377213dc27b1cd23b8471e8d790c4e0b7213dd513155108c67708e691d2e3b5c6a3822702da2bc20c8c34106920b2402982b70b8201ec2e585b5069e173c38b85c301e20d0413d86ed0936174c1a981910b7250b406985a70b5e2b0429c84d304623b847348e971d0a18c476b423181a6048c090835d15b21c9c1cb8401004a195c11881cb26da2b1215bc2b7066319ec9f942b788f222da098c7591c99044e2e9940e80f701ec2d785b907fd03ce42e83908193073c9c1940680f750ac03d8e3b01a603240778dae819301ec1658d748147034c9e187ff019101ee069834906a60cc403d80a301de071416540a3866204c4051853308ca3c5472640a386b60d3c1a48353068253cc00088b50146374c238844c8147034c24d84af0faa38f203dcd9b066204c40698123023a044c08f83530682048469087931b6e01046d48db30fa601ec6ca81d7019e290c5578af916b62cac051809f01e60fb41f781dd056d1f4e2da85af092101ee06980f10b6a169c08e811f024236540678aaf15f201ec03e8b3d16c609cc27047938a6e34141f4849b0f251e8e29b84172b0a56fa3c9c401082e1c9c6da472f82ba55fa198c1311ab60d6c1a7834906a60d0400088b50662145429b8d7f2a92357a198c05305562ab4340872f0c4a361a165c2cb0661032607780c72c2e0322165c123023a047c1658af5004e294a165c123023a047c016802b146904c609882cb1ae91cb625888b08663048c08e811f171e2ba40148a4a859704c416580d3023a0d241a08daf06620b3c71d80ef13510cc609882cb1d96189c9c09363035206e47604131859604c41ad936501a6189c6e5833107d21454ab08e5a8663034c20087a31cb504c609886250c4e3c62098c1cb0e5a0d6c165813106620d241a082cf00a614546cd8a911b290cc69c38a3882631cb41ad82cb082e1e4c0e787d302620b2c1ad872d082e4e1c00087ab1116210c0d481b303723b7420080d30f2a39dc2da85b9192e0f5c3cc8a51073e0cc433e8d568fa71eac42181a903723a223c9c35b127636d23b6c39f070d1cb66ad835b00020b2c098888b01a60d6c6c886270e5a100420b8d790e5e1e54a7c472f86b61eac42193d71ade178c0d48d87036a35ac64b8d2d0b8e357c2e685d11b02569c6c5472d81a60fa428a95611acd0b2e165835b0556014c28a80d30e5a0b046c88dcb0192033c6ff472d86b6220c72d42db9d020b0471542cb9c760b0476540c981de03220e4c4af116104c62da834f069216bc1a082cb039204c412284990e5a1cbc08f8121037e0b6c7298df5019e2d24555806d165d0b6e0df876d05b6374a3b6c11f2bda37fc067847d16911cbe08f8ec51c76378411481bf019e2cba396cd7506b60d241a082cb00a61454353c0f11a96356a16ec1b310a504c60e485b50b5e12641a4834f048a377474a8ea908fa298c7568341059638d46b982c102610b6e23e82291931072645b834906820b2c0e48d73037e35d46c880d30cea014c28a862705b606ac0e593c110aa24e4abb94fb04121cbc396824d04b2363c10d87730e9635bc2f38bad1a321bc46c08d79093650a216dc35b279907261a483410596014c28a81c91d2a3ab471a835b05822c5a0e4c1bf039238ec1a48353038a0b6c72641c9837e014c28a82dd1d9607240d687b31086378440093ac85bb06fc029851506b60d241a981c505b62a446f842db87e206e462741c981a604740908ec11d96188c0dc8cf9171601ec56441bf85760af472d41318246047c54580291691034e07881311c420d241a982db0b9e0b74069823b1d25034e3b682db01e204c471082dd0b9e358c1a483531c0a07249fd81bf0366048c08f8a37023a2ba407880d31b31072616d81c90b67169c1a485af068214e41a1c2cf00a5072607881311c42173c0e483eb29310b7616d80f11ac607241f581311c420d3c1a483411c160b7424485331b9e347c70082cd1c0a090406782250f250b7607882db1c260d7c9e193a905ba1194227851515650b7607881311c42173c0e483eb06f90b6e0788d63039228cc70741c981e2358c0e48e0f06b60b6c3cd8dcf0f8a328c01a42db81e20b6a0e4c0f11ac607240d980f1039204946b1811f1c02373c06780350f924e04ac38986839303c40988e210b9e16d42d385b91c0a2a841a181ad027e16cc2f18c971646171c33a86a109c20dec0e482dc8b6703c40988e21027e))) (q (ReplayFast.packedGroup 6 0xc1c05f8345068e040c08280790172198407385b109d2143c6218c3d186a02046188a690f1e30cc18380bf022a0b5401b842f184a21bc9f380df009621c414982e1180529ae213886f27ce037c0148a6980c6299a034c069158e01ac61d406980de01a45654a6581fe40140dc91de94c7085c13e41dd806e077402c428f89ea0a3a37ec115084a00e42bb86fc81770aa428880ba94ab197c39f827301d129462ac843b024128ee28882a90e2528e63638778946b10a4332440d8ade1032519c11909fa211a4c5c7911bad0abe36a85030b0a0aba2d9c4310b6525f64bb92530372407a4bbc1b50366416a157c2af1611257e1758319023d250e18f804e9277320c1be48b78902048242ec35d19ce5362429c4392aa920e62f0945a8fdf10d409047df8b0a194a3eccdab074e0eb495b47d38b06161432d428f8d1a0a3c37f47af85760af4914479982c60b623c9c1b317a51d6ea9e810e8d8b08a491e46a7a25e06e47f346319bd6490c92f847d2255188e58280dc8b73188c2dc8ecd17c5188e979930108e645622f2c47d1fe1176e2ed8225045a4b622edd179044e45222dcd1591d9a45ba2dac5b5044a4d822dad14b044e45fa19ac335208e0aec80c433585820af4804428d837206cc93840ff836606d480940fd8ad2107ca9140f589d216842d88119093603d4034806b187e30ec61a8c410ace14243c8859d11a2310ca38943511220a542f6830d01fa02b425a83b081eb16c407f800301ea01942dc40f5800613a42d881190ace0a342ce880d00ca1af407a8a68851b1e4462980c31ba903fe27481190b6a159c146859d0f220cd462980c301fd0a3640694710d7a02bc1468c328b6b13a42d08c51187e0a3407f80bf021e32822d9c1eb00b103f608c800300ca16cc2da85b90a86159c2ed878f10de4f9c07e8069186a001c53340fd81fa01e403e80dd021a32822edcc61000e29da2dccc5d000e29ca2dac5b518be10c453545b5800e10b453a45b398b6001c53845af90fe209443c9363036635722d3c3950b8a117a0bfc17b02fe047a2a0c5411ef23e041148f508a8315047c9822d1ea5150611382251eb5136e33c93ee878f10cc1e38378896719d424482dc891713fc26e4355a43a0af48fb42dd85ba117a1a9c147278e0e2a1a7c435088254e21a4c52f02410d0e10c821516860bac08f434182d64efa029c0530fdd0b760298dfc809f014c02742db80a62f2a169c0531b250b46029954a859b014c93a418b80a6062a165c0531c710ade0298eaa8503014c245427b80a655c212ac05319f909260298bbe848f014c62a424380a633aa107c0531c5906fe02987de8363014c1aa419180a60b4a0c7c05305a104c60298248824f014ca2b412380a6091a090c053041d047e0298126823b014c2e083950afa55bc22f8b41128503c62328a8881a7093424d8c92816f0ed41fd94c906f1028e04a829b017901ee2e9813a80a7028c0c880b706920d0403d8f231cae3b9c6c7835d27021ff46fd82cf00a60b04af540cb8556032a03dc07b024602dc2da80f10b4e064427280d3023a047c09081b112ee261403e899882471eac0c880a32a6e01ee069812301460d241a0835d096a1eac56c8397059e014c28a8131031e0d3c2da80b701e2169c0c884e500f616bc051834106920b3c02985390f5e1c4c28a80d30f56247c411811d023e04846ff8f1f019e2a449ae8ab117ba2cfc16d809f19260a0464b87571f7d063e05185af06921dbc3d5818f2a4a37c20c7c5a7068202dc05187870b6a03c40c884e5023e033c5488b6b0e3e2da2098cd912a4a361a051c0a30247366c05b81911c7a15041ae81231ace16d407885a709ca04743d587271086323c09840a3823e02dc2da80f10b4e064427280d3023a0adc077827b014606fc0c78984837f02dc2da80f10b4e064427282b704f606fc051c0d301de0474090835d0f3a12d405188b515b2572c55c82551a0a0b2c067806b089a090a165c11d024629540908ab906920d4c3ec81c5172509ee05b81911dce0d7413d42b781a602dc2da80f10b4e06442728db51b8e0d7425a879f27862b649b393a9072e34146db844d08ca034c25a81230242007c553427b9b1e371c6fd80cf014508c610d8eae837f064471e81b1014636d20c8c19106920d04b0880b701e216d42d382310a6e06fa118c341016e169c2dc83530f0e178420b8653056e50b20c8c07b0322174c118827b0b8d0ade03d80f128661d6c51d427b8d021a0c2d9423180f6048c0c885d3069e048417385e906a6176c0cb813b069207120c8c5a701e216d405b8191037f13843ea419183221a0c03d80f1069e0d241a081bf0496173c25982cf0bc906fe0df81918d0601ec090812305ce02dc078834f069216bc1a983410a6e51940ca848904964e6c1409481032212cc61083710ee2320432887408323176ca0b40b7832202dc29b827a816f064405b867d00f603c42da85a70b7254fc2ef84790efe25041188c8284f701ec1a485af08f22c342e7877084870d3c1a48353068235fa0c8c0b7032207062ef93de837f0d241a0898a83230d241a0834300f6174c2e780b70b4e0d3c1a485af068214e4125898a816f090c0e0851503220d4c2dc807b056e172ca1685b5069e173c38b85d30b8617040918121016e0b9c00f801d06e2117c13d83e71906) (q (ReplayFast.packedGroup 6 0x52743db886d066e0162055c2fd05f60bdc58882f11866005c61a8345010210bc2b28117068e040c5c482e1015620541f087b7188616cc02c8c4103ce562c60141038b4215942c0858d0b0e1d7461f8c47187a30c4394878b061213b46938a38815710bc2d085650b3e045c01c82e1187252740938583188e30f43c584ed10d902062d0804d8006001c05e8ac6802f0bf417d82f716220bc4619834505aa005c40b8a67015604843fc842b01ba037c0148c37009a000c05e886900d1013616a82f705f60bc461982fd1622045c00b881714ce02ac09087f90856037c02685650102311c2c68127171230e41838105084a20543db85b303ba31043238c2481030b5417b82fb05e230cc17e8b11022e005c40b8a67015604843fc842b01be00a461b804d0aca1e2c08185810afa09545c48c39187a52940408425102a5274621886d0f6e13ac27885b318762b1c62086a50c1e16da081c2f705f60bc461982fd1622005c05581210ff2159461f87290a520bec17882f718660c2444a89530ef501360908565139a01340818b890b0216342c38c3f188e30f418487290a52233444a886312a60b0c51c8f08820704842b28307007230e40c781270afa30f46238c3f0f161ca429488cd118a22543dd886d12a6040c2528778885730cc58881210ff215944018949293a2314215849f17120c1c01c81031872063c093857d187a311c61f87290ef212c4293449f8aca16042c68813187d10ae40188c5293a25244068c3316221fe42b281170b1230f42158b890b0216342c58c3f188e30e43c583090e521de42128527093e1672055c2f705f60bf458882f118660b5419d85a109d21434280850f0dfa310c61e8ac7052a2a0406e88070fe602ac3108079021a2e22497c00300c9205e1a388188ff302fc0618b890b0230fa381c8c50a4d16262b28c330b0e15ec5c481d108570c1c082401785fa0bec17b8b1105e230cc1a282d5068e16a42af855b0aaa30dc61f80c30cc2201c40487f30f6e005c2c48b1118762b1c032800300321fe46014017962230dc00b8c33187e030c53380291fc9005e03480bd1a22000c00b8c0314ce00a421581e700b5198606f80dd005201a45338589802e02f21f0c19105f60bdc025808118720bc4619830705fa2c4405f811705aa204440b93e712a6037c06e858907c230d437e81210abe156c61b8c3b0052198453346fd8a0e143c03443e183220bec17b82fd16221eec025878f022e0d1c27c859d085e29a20c8c2fb05ee012c0408c3905fa2c442a68543186e02861f08c3e80970bec17882f718660c1c17e8b11017e168c2d8804b0a9a150c61b8c3f032210fc21e8433186a299c6208c390bda00e4082892f1029012e20e82fb05e20bdc61982fd162202fc3c78117068a1d2c25e804b293a21b427c84ef09fa30d461e8ac70876039c5418c36809710742d58c33060e02fc3c78117020a012c9f3886f09f213bc61a8c3d031e110c61c803914cd012e6198307017e0414081841d097a11943c789cd05aa037c06e82e10f562b1c488805509fa0284519804b125a299c2228443188230d42f686970e0512f661980bf0f1e045c16a8c3b09ea21bc2ce93e70f760374170806881030bec17882f718660c1c17e8b11017e1e3c08b82d5068e12f461e80810dfa200c9f3949d118a041401c8a6700ca000c5388c3b09ea04044378ac70842005c61a4a7185f60bc417b8c3305fa2c4405f82cb05a230fc2c28813988e1ca4294408185ee0bec25e8c3d05fa2c442a4808109fe30ea37ec2f705f612f461e82f118660c1c17e8b11017e1e3c08b834505aa03744098c3b00d213d407382e100f2198437e8a6690270bdc17d84bd187a0bc4619830705fa2c4405f878f068a0b542ad82cb09fe0b4461f8585188e204c27e8ac701ce01e42688a8890270bec17882f718661ca418382fd16220d1c545877a897b0bec17882f718660c1c17e8b11017e1e3c08b8345068e13bc54b949d0f7612f4419886d186a1094211841f14ce310461b806514e2157c43444bd868e0d1417b82fb05fa2c441788c33017e0c1c54b8813117e13bc19d85490a8630ec61f80810b42142c2838ac7186a01f41c084bd0d7e1b0462387330f0d020617d82f705fa2c442a18c3f0a7602040904a9789de1e3c08b8105020600e403c807d14ce2b1c03280150006005c6018c350be610841c083b10d6e234c2a494e318752a2e08b8953108e1094534408185f60bc417b8c33060e0bf458880bf0af615fc61e8c470d824fb44a98817020601e4040807d18622bcc56345898aca16242be8583188e30fc61e87290d821de2544c10310224f9ca4e878f022e037c2488a8910da13e427e8c35158e0db405e8c37002e00a45334a898842107c61a836d186d2a1e3528712950701e417d82f105ee30cc183810310224f9c3dd949d0b6210742d582fd1622045c16a854d01be00a45338445088610e46208c3518721e44419886d187a13e427d8c43158e1a9451d84d709252a0605f80c3171230fc53ac581021d198616a87bb293a0bec17b806f08ca01a41a283470cc202f400b8c3509e629cc2ce879103fe3102539c2fb05ee0d1c20e8427085a30dc6208a718abe53a4a6283fe8cc316c4288850f0a0a01946218c35187a00543c78c0310660a4c61c8cf5278a076c61242e19866) (ReplayFast.packedGroup 6 0x159c2b78573187e30e45c4873306521afc3288c2505c62404a1a81010df5028617d82f700aa311c00b8c3500ce3104216805906760b4428480ab0a1630f46218733158e17b43c386bf197a20d40ef856f184a194461c405585f60bdc0338c4100b2005c61a8103024201542848c430bda028202ac0590206048417d82f7002e30d40338c41085a041417e8b1105e230cc16a8347067602a462185ed00a902a627481170a06144461e8ac700d215c4468859d0fe6203406e80bf1712043403c80a90006001c0328a668207016408282fb05ee005c61a82fd16220bc461982d5068e157c2ad8555186e30ec61f84f30205015617d82f7002e30d427c8059020a0bf458882f118660b541a380550242157c2aa8c37020630fa02ac2fb05ee02841788c330612005c61a84f900ce31042168059020a0bf4588811705aa0d1c19d85a9081a30f42828ac700d201542bc8b89012230c436182b903bb24949f380af9502037202ac295022e234402a87f303d60774057440d8ae21b044238953125a1de437d871902031a1c3b440a185f60bdc00b8c3500ce310421680590ab60b440908c3d0a1615c43608835158d015e2f582fb05ee005c61a8067188210b402c8105067602842aa8121081a2b1c02b8101188e30ec1688509187a310c2b886c11069040617b82fb002e0164082806701421554090840d158e13a461a8c41085a0bf4588811705e230cc16a83470676015c623830902021c342818769187a1c642b893e28203311c18485eb186a3104216811718860a549f281eb14ce019454080030201103627482fb05ee30d4620842d05fa2c4408b82f118660cec2888505188630f402b8c47066f0c242b886c12895028605085eb05f60bdc61f833707c30bec17b8017186a019c620842d00b2041417e8b1105e230cc1a282d5068e04842af855b186e30ec1b184f30206311c3288c2505c6241c40588650d7a0ecc034800301790cde17d82f105ee30cc17e8b11187e030c2eb85eb002e30d40338c41085a0164082811705aa0d1c19d85a909d202ac61d82910a22141430b8c3d0b9211242b3876910da1c643814291987630cc5888c3f018630d4620842d158e01a407a86bd187a20242818c4b18864dac08081dd925e299a055c2fb05ee005c61a8067188210b402c82fd16220bc416a834706760b4405540a18bd60bec17b8017186a019c620842d00b2041417e8b1105e230cc16a8347067630e40508c3f00fa156c1688121015730f428580f5158d02862eb865300af1554399878700ae1da203ecc3b09e610b408b8569108e1674483880d1a024dac35e8c0314ce01a400a955480cf016408282fb05ee005c61a82fd1622045c1788c33068a0d1c19d8067188613e403e8c470c8e19146128c3908420284a1685eb015630f40ee8c3f0ad212f42ce8b89101a1af403481e7811a039a0eec5550e661e1c60b8768815710841c0856f11a221b444888a107621034001803b03b9028617d82f7002e30d403e8c4700b2019c6218105068e156c1688121187a142c5638295285a156c17e82fb05ee2c4408b82f118660b5432086470c8a1a746128c390ed20c14419873119e2171c0ed8607180501f617d82f700ce310c02c82f118660d1c18480ab024250b42f5807d05a2142c61e8ac70ae21b049f59445057101f61a382fb05ee01f461b942d0bd60164055812105e230cc1848017186a019c62184f9020a0bf45888117014230f428985710d82512c9f58421085e253c61c8a67286a1c041498c03002a214a050c2fb05ee30ec1788c3305fa2c4416a8505158e01a405086c3186202445c480bf0202000c00381dd87b6299a050c3090572248c492894927ce4fb435e80a1187101f602c80ab024201f417d82f700ce310c00b8c3505fa2c441a383eb03ba15e42b88b89187a0b442828c3b00d20d8c0488c310d8645741ba85cb2859077617d82f7002e30d4213805905e230cc1848067188613e408282fd1622045c436894927d61b043618c3d18620b4425e80911711040e08b80c30ad629aa055c2fb05e20bdc6198309002e30d40338c4309f2016408282fd1622045c2af8555186e30fc21387290ad64f8a03ec2fb05ee005c61a8067188613e402c82fd1622045c1788c330d7e01f4090855f0ab61554081407d8ee6019c02c82f70156176403e85c92b8e19c416886e680fb17642f585a90d7e0bec17882f718660c243b98c430ed21c64a1d87770a0a253ca698ac680cf0d1ca168347010217f42e382fb05ee016403e8c470c22300c0828017186a0bf4588811705e230cc34c80670d7e1c243698121187a157c2ad855509da040e61b8c3b187e109c41b406785f60bc417b8c3306120bf45888117068a0b54a0e8713147630f42748509158e01a42b8800b0522019c0578a670fe60f6c53988d080fb17f41a380810676040c03e410585ee0bec1a3833b0f221e2c3c78c41188e310c03e8081015617f4081c7090f0e1cc42e340ab868e50b2040c603285901f61a2833b02421d943b387870e2e175c36886030b8d016617b82fb00b2299c1a3806280b30bdc17d82f118660bf458887f90aca005c61a8117068a10bc04080ab158e13ec02c8b890b02163461f8c470e521e2ca8d40598b4215942cf830700b200e461c81270b06311c61e878b00fa55a202cc105102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30e461b85750ad20d8c6238c3f08fe1ccc3438aee80ab2c4402b8b111876152420e811700aa31043c8805b8b3a2034057405598762c44220843d186a0ddc61b836300523fa2026c33b05aa0d146198b1100ae30ec2a485b1083a045c03480b9009a31042208437087a30d41bb8c39186e0d8c02c80291aee01542ce404d80d20d142d880bd000602e403c833b05aa30cc02b8c3b0a92107408b8791009a00a461b843b086630d461c805910da234ca4e88bd0d6e0b845c4808d187a0e041d78471097101662b78577187a02345c4404d83d630ec2a4841d00b61f5c9f3804c80af30ec2a485b10b2213cc27a84f709d630d46218ac7187a10ec2218441055e30dc5338c41188e0c2402b8661017e079c5c44057900620244a48c4b27d64dac35f85eb0e29012e00b85b105f60bdc1a2804b1882110421e8c3500ae13e427d8c43158e1a94543869f0b6d015e17e82fb05ee2c4400b804b188210f461b854d088a299c014841d05e230cc16a833b00aa227c02b836107e9015e19d82d505ee0bec1788c3305fa2c4400b841d009631042228a67087a30dc014854d0b62110461a8055086e30e42d58117163a12443528c430f1e16744198569187a114c61f4055901a013654080de8097005c2d8841d05fa0bec17b8b11022e0d143c88055187e150c025843f087610cc5338c35187215a402b8c3d09da0e044688891009a0ebc1d883610bda2c743528c4280af0bec17b8055187e005c0258433187215a421d8c35087e299c17e8b110a861e4420e811700ae310c27c85ed108e241c9b5405785f60bc417b8c3305fa2c4402a8c3f00ae1af400b804b086630e42b4843f14ce150c3c885b1083a16ac08b834505aa0cec3528a87055e124c35f86d3188e135c18495c3285e512c0538ac680af0bec17b8055187e005c0258433187215a421d8c3505fa2c442a187910b62107408b82f118660d1419d880327ce252443784f918862a1c15786bf0562311a025c2fb05e20bdc61982fd1622015461f80c30a86005c20e82d5067630dc02585670ad215b461e8c39171210e421a8a67186a00a40f580df10121edc088805b000e2b1a025c2fb05ee30dc1788c3305fa2c4402a8c3f0186150c3c88017083a045c16a80591886012c5c4805714ce00a403e80df287230f202bc33b05ee0bec1788c3305fa2c4400b841d0b4616c43c88055187e015c62380c30a8616ac08b8443087230d461c84f910da03f446287190a4a1e1c22385df0d3a124a03ec791022e00a406f93e710de55ac27e8ac680b30bec17b8057188e015400b85b1068a0cec3528a87055e1b442d885ab08c6124a02bc2fb05e20bdc61982fd1622015461f80c30a86005c2d885ab068a0c24394856b00ae310c3528a870d7e1de44a688c70a4e111c24940578ad60bec17882f718661ca418482fd1622150c3c88017083a045c1a2804b17121dec4a98847146613bc56381e71879015600b85b10b560bf417d82f716220bc461980551886015c38c87630e66311c184807d186e153402c8c3d08a6124a03ec41d087e10ec2198a67186a30e40f585ed0aea539202bc0170b561da435682fb05ee0154621801700ae10ec61a85ed087e299c0f584331872168c20e82fd1622045c1788c33068a0b5419d80670d3a311c184857500964f945c4828905260a546188c03158e022c0a7943c80af0bec17b8055002e168c2d582fd162230dc2a680570d5a01f4229853880fb0bec17b8c43002e168c19d8c3d00b2311c033caa10f0d01662778791002e107417e82fb05ee2c4408b82f1066e30ca02bc0170b561da202ac791002e16ac3528769068a005c2d88a870d7e1a9438b841d0b560bf417d82f71622045c1788c330e321ccc39b8b65188e54fc3048309091e30d42238453187a13b42b88779129e254c45f8847096e15341c08c37086630e200bc2f705f60bf458882f118660d141a380170b1e16642a48543187630fc02a8c470612015c62185090d4a2a1c38b86bf0bd6016462093eb12a2312c33381e915de300c3058b6480b3020423c8aee80af0bec17882f718660154623830905fa2c4400b8543187e152461d82cb187a153461b858f0a760d1c0c886c11712160409085070a162b1c02c8c4129d2015c2f587192ada0ae202cc295186a30f43608c3306122bf41864057a9d22bbc2eb869c80ab005c19d82fb05ee0bf45888543187e15fc39987870bbe152461d869d15dd005e17e82fb05ee2c441788c33068a005c61a8059020a019c620805700aa04842ad87670aaa1c5c61f8c430bda0f8403e8c3880ab0bec17b8055188e005c61a8067188210b402c82fd16220bc416a8347067616a405085030a2230f456380f50e661e1c383876881430bec17b80a1187613a402a8c4700ae005c61a8067188210b402c810505fa2c4408b833b188617b405488470b3a21b44968907101a23140558c3d02021e1c35f866706661c02080c2fd05f60bdc58882f118661c643998c3f0186533a055c2fd05f60bdc58882f118660b5419d8505158e01a435e80ab0e6630fa054c2fb05ee005c61a80671882310c2f680a100aa311c02b805905fa2c441788c3305aa0d1c19d80a9187a1414563806901561ccc14840ab8f0e232c8be86bf0dba0ae4109892522924f9c15f80dc81530bec17b8c35188617b427485a9085a) (ReplayFast.packedGroup 6 0x1424a90477589ea08623b2d0c9013516961d3816b11ba16923b1c66b197110a6283818a87ef10a42a68637005a28d4483889d07ed1d767ec81b321711ce61c084ed075d1aa613c809a8d330af43a68698850f05b409641158d52556a048c115012109fe312827e84c70a1c13146b98d0e1ae2191c5e306450ae623982b88e6f01e4a54473186b62eea19ec35d27250ba6174833c8b3b15bc2ce47238c4a568203ec68100f90f1e2f195948533172c1e3404b8532012a2bec2f10af91c5e2838a508e2b155459d470d8bba340a156c5e305591c260fc87228e0f18946724703836a212a380c9d5134a00e401e895b1cf2272a145c271012d08ae1af885e803f547400f41db836a208c421812b025e06a4418828b03b6089c115830510cd1bf62218060833306eca2a41938332064c14c8d188df73e4c86b80492089188631081b3036a3f72369c2bb26c91b462c187de8d8710dc32d46a78efe3502247c6a7091e0b2a35ec5010886048235cc58908e611f495c448f89fe114c24783fb06f11ade1cf8ad88d4f114ca21424186760902311c1b520410c0e35381b3036a3fc2141c30305050cf63ba854f0c450b2618c82af0591090619e82408d5b574c436442f885e10c42128ce88d4b1d1c2bf87428aa7154c2bd81208d3f06e470a469995860822349c2270376199e6b8938c8cc30f3409a850b003d13f655d82730bce13f2329d39b0d06322444486f10bb21bda322c77f2bf508d611a8239023d190629b83e88c433f440dc90bc8c23403482e903d20b64cfc80f460b8cf6118a304c2a129c5181e0d688748b2b168c2ca411990fe209443b9357029204b412681188c0717a40ab44b38b9e12ca2fec4cb08f116ee92f822924710c3e363830e8b3b0e0421084068b3314e41f4454183aa196a199c3330a81165620c8e508b1f0d741ad92408b1b32ec189458b8d4a296a154c51105521c52002c005173e2a52002c009000a2b722c4d147229a11bc8a14581a25645c41139146861f0c3c3be457d8e723a622bcc68304e213f410a44df8b4616c426f4575845a4da40b28beb122515ce3f289128ae30fec090456b873a338a2a4d0cb0e1e12041bd4451873a1142294c5090dee548410a452586be237a289c3e905960e52286d39b09fb13d430a44f989124aca27bc35d0b7d02de20780b689eb0c540ad829f12bd13c626684ef890a048226ad56526d110363a6840c897b5124a0144a58b82171435c43b58b86117c266846116820b5c29583b50241127e2e180f5873a03d4a0144918726573c1c8447f8b9e12241bd4449898a02cc04b443582ba3a9a08cc21b28e502161af8119022a12bc3cf87e7010910b66bd81c483e754e432d81f32a9910ae10a82170556093422c4423992602243f6892082a317142e18159027a055c0a8813a881b03bc5e7432383aa3054191815a87eb1bd425a825d19210f861ce94d887ab19fc1d9c5d70b8d0ec61ae839d16bd05d613281748563060c15843638b020c9219bc0491b7e1e7a16bc37b06ee17041f1839085070b5c101828310c20b0a199d3bb02c618c2197c86d117a12e2194c50d0e250c9e1af879e861b160c16943098b9a502a183c317027e04f414c824285fb174c75f42e38a1257e2170c22515790ae61148ca729d90ac62ee8157079e1f6c010843f1cf10abe19d834703ad0a562ef8ca88523119453042898cf6118422f852b098604820f4c1ef03ae0cf40cb41e78dea54b205cc0b9028d05460a8894283bf17a40ac405f83f6017a0eec25b293d064645f894e829f01242dd411d8a5e1cec0908441296d0446192809a821b008c00e844307a904160dd8b7c8207195c02c94b68203559c2fd40fd84b61e5a07ac49b2a0a0da206fd24f044e4c4206ec74d0d25036e26a80ae817300ec00840af8b86047423140ab865e1242054c35f2785029e0fe8299023d028653a83e881231e34183951681170c842c0810c8103108c47e407d858e1d24191821880d3153c17480de80b72dd41dd94c880b30c9c3c34053890a014c1be4057867e1e1a02ac25b1a49014e24285c308c1013620b80b7090a120409084cd0fa9012e18b8242802f014c2cb401585f60bdc17882fd068a0b5419d8c331622045c00b841d0b62012c61d854900ae01345338445088610e421f8c41186a30e461b879106c6015403480b9017a0164001801511a6300c35b85f10765015617d82f7002e0134533804b18761114620879106760b541a282f118660bf458880570a92107408b805b05f60bdc00b804d14ce10e461c8443186a111462082fd1622012c61d85490b460bc4619834505aa0cec2ba856f0ad2311c61e8c3f0e660abc4658787188630c435f828903ba0c32026c04b002e0bdc17d82fd16220bc4619834505aa0cec02680550b2a01f461a843b086a110461b8c39188200a42ba856f0ad207ac6238c3d187e1ccc15788cb188630c41448a810606036a03ec33b05aa0d1417e82f705f60bc461980170096013402a8b111876152420e8a8101ba201c4049435113601f46208081187210cc61b802906c60fd2040c0170b460bdc17d8345067615d42b785690aee311c61e8c3f17121ccc15780910f0e310c61886bf05120c3203ec2d505fa0bec17b8b11009630ec2a482f1002e013419d8c331502037440388b9068a015402b8437087a)) (q (ReplayFast.packedGroup 6 0x8748328bc71fe1023e7f880e7014e410c047905b0d0e21a475d82250362046481a81651936096c66d900120ee0e5c24b4119836209340539043011e416c75d85c10232056440a815d111241920d8c0a720863aec11280e7011e416c34388690b822bc4aef820720ca213c42a80af122e21f424d84d306d2528483b4119814e410c75d822501ce023c82d85c1049a09740ac907702ba342c66d8823072e551c1c984d320c9039e0539043011e416c75d868710d20d6c2328ff108e208948328815015e326c269903520ee046412e81b1110a189c83c40a79d76029c81a868710d205941ad82111fb9029e4339001011e416c40b90771fe2046418582e101ce029c4118b7920c90c2e047905b0232119423880a720c9039e34388691d76023c82d88672002046440b907710c60994135824d0b92170c2e082e1014e419425895151dfe22b41cb891707261b340738b090be604b410d82170cc60bc4150817f05b60092053c86304ca09ac40b81b1043a08e405342e1a00241dc047905b0b823c14185839706d221ec9d4951520ca0b84057430b9e0a0e4c24882e1899a121c0904119877e103c640408f9d761a1c43485c30b820e7408c9065011e126c22f84651fe20da443b887f26ce209442b849f206a0b84821857909fa400425a9076811f1a1c434839d011e119425e408f8232419475d808f0436087414ed04304b308947f8421d8b8611842e482170afa0a72047c6870232419410e90350b8609644348ebb0b8204b40ae815902ae09340479403110e4e24103904305bf0994ae1801c811f17040ac811920ca170c22f837f0b920d84262808f021909663438869073a2e5210ec68710d23aec47e95bb2086096412d9001152641da08cc68710d211444809035093a12b408c84711fe1046634388691d7605941ce8d8511f60da40b7887702320b7c9ab88dd2086558c0a485fb0bf20874185898b286a1bfa480c68710d23aec4729001073a17044339043120212b483b8bfd02ba3fc4238822519b52406343886908a311447f8449f9d761a1c43488fd2086059424f887f104a342c7f848fd82ca225408c888b093d234e11a8812850f3aec34382871fe120b6a2e9074850f21a4143881d0f7e4d9c0b685c3173a345c232847120ca117c24d93e1102b400406d905a803b008c00e81f110310b862e082e08ed71dac17b95268f73136c58682c50ed516b69eb8b5504bd116625684f711664eca021c04320b2106e1ae8a4e80873f6c3138043198e41321e3c8cb08b1029e2e0811f078e074c0ab80a70835116672e839484db09b48398459208220b412687b920c616b415582190cee2054837482d84da41cc313835d105120563d18fee8f7309b483984592082093430a82ab0b591e8e2568473045516b613690730c4e073c2d644598c4e096c15e845886973364417426d86961e8c15587b9105e20b43f588b32712247480894ad20821a0410b8219049a243c69190631ffe14cc29b826d052e1d1ca7783470ed51ee60e7814b2c1a0934a0f90408f47073c1ae93650c4a41b2173cfdb0086413452482e68697126c2568d0520c50b9e45a80db0faa418c7ed849b06be23a40218625209a064e6978868828b03bc25780888087010c819906d0ba6408c1b094050b8205140e58d190c063304126815d016e0c8c1a5904110ce1e8c1a3819300c6555c07382e68f47205408f434b86964e44a0841458ba6408c83681b506c25014391883b271e51647f74043a0da18942e99023036a0d84a0285c30b82073ca03883d10764d8c3e89357271e515479a87a320b20eec1c884010086011c3dc815d028a0d2c094824d2aa241023d1c35d11c513962e0815b02ae341429985370fa613fc46984170f462d2c27248d38b82190432b81fd29d123361579446918b134c05748b9a0da227e2e6902488eb11d41cd836891371e343c786909113342c41295c090d32224a6588692b2e52bc0d98cd306b6170c0e787ab28d220bc421821b04be068c126889a911321a4a5781b319a60d6c2e185c10f364e04a34938f26c6086cabf815d02ae072c0d182ab042e222244ec1b318e5226e10a820328d922569e588250b8604b4aa98148911351b41128c7e90d341d42e4906c90cf09c443146db81ca155ca59429d8d06117c9cd8663053a1b6cad148658b86170418882750229218e2e185c10eeb1dd410a40d38b820a7c06980ae90c314142a946f9928a1be2197c56f070213b4197485fa49e174c972835b17924c3a150c17f02ad0a6e2e1829b05420852425c5d12915211e1d68dc08423073c1084837a4a6173498b48358a2a5772419d19723b6558485c48178b8209cc14f43438dea54ca14fc3150b860d0c14f8214902b105c1e341158efe1d4c23c81150dd1204ea938c0d04ca047a14bc68104321d1c10b82f7052e047a406c22906be2fca405c74d1731202620c81208d1b20243468c6b0d1e31ea346c68d0d1631b2404cc4518861a2461d480789623522401d55f1ba251fa152c2a528491fe6aab8a7b093632523efc8bd096d1dee12d877a8f6f05943db47d7a6c60ce23ddc62525d11b8e2e0865b0fa61b8c27144a18b820e441ca8501094219b427147b7a6ee342a3cbd4890ba24c023c8cbf12a3d1df62e08c708ef74e64a084779a7861f8cacc47778a56048235ac6b50d76) (q (ReplayFast.packedGroup 6 0x12d4a1441b18b820f1c60a418d8c4a05360da93b68233218c0a6826510ce046400e4161808641ca08ccaf3176216c473c40d390c6099443385c30b823c440bb818d01a608dc16d8bb081a74dc468a8216814f170408c80af1172529c13a9043204a029c81a8867200206c440b829f20ee0934069816120ca11bca2640d3815e529c45c8f37075a09d408c9043014e40d40d8881720ee1bd444f8ebb204a05d4388886720020d847f880b508fa027c6718ae110ee125448b80d2836302bca5381b11171058643385c30b8205dc0c681592aea2bca070c35b2771036e1ad88df11d24e3c9e5812d029202c610d824d273502be05885eb010e049408c85c304ea410c34385d5202602bc1af829b20ca02dc7ee831b01de036c83b86f5136e1c3c294889281b7038426985310a5622dc64440afa02602c42f5812504ea1a1c2ea81192086021c2e08fdd015e189c83c80b7082e0e547288bc309361dcc83b9545123e24843f593cb01b6400443395932069036e077944f0112036c81a40af9fba046482182750162021c2e08183206a205c433829f015e41dc800824d100e4192057c0b10bd6049413a86870baa0d84043837f102a02bc462849b20ee2a340b090348307059452040b1811a400404385c11fba09641ad8119208621a40589035102e0a7c83b824d011e419405790130936572a058c08704b20d844348687024a17540c18f37011a40047ee835b0232410c2e180b102c6419480987ab0fba4de441787fd0436542410b9077055620d40704183882e1b5a047c46f096208aa046c2590232410c03c8867011a40d2043c05d0306021c832905b10d209641af81192086219caf79000810f0174043830b011e09cc83b408f90c60c2a043d05b03060174047882d20ca0c2c37a84ad10ce0d0c8008f3710c60934649891f107e1fac45994d9010e3b541cb809d08ca413c1bb83fb003d023e0c1805d0232023c1ce82e30b3640fc4338ffd0dea0e7425a8313110e247410e86cc85c70e74822906710ce3bdc801418385c6060c83b42df86d2126c1ee421d849a218a0c1c21d06b6017408c904320b6219c80084b503063cdc9b78df883070464821886706c2023c09285d50b865854386818305bd0876171805d105a0c2c433900120b6413c83b835d0b9612d48368863049a08721a1c16d19090c2e08c904285c7046482184fd00bb40d402e905a84c317043138b71068623543b98cdf0bed092e157865680bb0174125834b2741092e02e903520b641b42e5904f0162419412585c308c614dc20d9078849741b482d849b0b96413c046835d2026572c7ee405d849a0e4c81a905b20da172c827808d04c241dc83685cb209e21a42f2906d0b96413c05890650232410c02e849b06ba170c10a821b043221a412582e30b82170c37486f30d2a24349b3838b080223b2171c5c308c2145415587730e7e41e43138c268497017434385c3042a086417581250b82114c12586e90f7257ea125c6870e16092a02ec5cb209e023403c85c3042a086417585c11912118c376865308ca1824171870b063a0c2c0c5811f00ba3cda1c9d035049a416c2e181192086085410d835d02ca4de2170c49b2805096683685cb209d046612c811885370d741af881520c9046608c884d271e213c3f3885504ea170414d94a7209e089c2e5812d20da05740b681651e6e40d40ac824d0f560d741af905b20ca1fe440a429bab52046613a8119041109d6416808f20e9096615d9012831b3c440bb801c81b71704126825d01b505862e0882d209e172c8368d49168e093406dc29f208502c6046808f20ea0d6c2e08001116a21fc78b94cd20b502360479075011a41942379001014e41b445c85c30b82036c0b08f37078a3fc482d822d016212b483b93c110aa244434a86f30dda093413a9411208505860479075011a419423780a71172170c2e081630616416c1c9839719b60da410d822710ee54a482140db811e41d40469065014e22e424d8ff1016311bc1168d8d10063bfc697816102c6109c45587e100ee01d42a684fb015a51e43f8408da002029c45c812520da023c83a83610b8620541708f371fe211f412c9043011a09342248615042a2b44175849b04960a6c0c68955072e008a046c08f20ea0b8479b825920863fc423e80a7117208b406d812520da0d842e18d0902ba11442488ad1093613444aa8397004602c43c4808d042a4e8c12544918b8655d41e9802288a3170c26b8ba32aea2b4212cc08f20ea096404783610b86093412d844920ee135c56842e1814e22e42e181630616119422f8a93093641dc6fc8cb11116096c170430b873e029c45c8163011e41d446c8369044e21fc170c89520850a763ce887e84b30d6c55b8ff0814f029c0d8d05b073a023c83a835b1fe24ee467140a7836241dc2e0825920ca29340534287869a3c1a12cc1b120ee023c1bf907506b6205405782610936087664987ab123d029e04790750dea170c2378d2f115a22ac48b88d70d9a4da4126825b0436029a0d8c08f118a419483a835b14ae126c3d38d2e823308a47f840a7842a410a047cfdd0d0e21a40539035011e3cdc75d816d01cf0d6c10840a7811e3cdc1438ebb014e4004433829c814f1a1c434808f1e6e3aec0b680a708ca1f0c7f840a78d0e023c79b8287043621a475d82592086) (ReplayFast.packedGroup 6 0x75c0f7915d260e51fc0dc80350f9e22d2125cff51b1a414a0f7c1d7019e45720ecd1231b1a48120ebc36710f64ea46c68d2f2309074683492f722e6486c0e89338823b04740eb91fd22aa4bd497880cf0372053c3e3803483af0d9c43b88790f92075ca3e93972431075e0a7916d242a074623e81b92af5053e48b88dd0dea55142fa87730cba52da08ed06720963fb4312847d195902fe2f0804f082e0e443ea850109360e5c1f583e90a2a14d429786bd01ca048422083bf069e52dc76f84e10ee602fc17380a7023a419c825906906b6053a08ec11d20a63bec83d411d86be053c82886251cde212205fc0bf07e222c408e414faa8a1bd448a891d11aa4e4c31585f4823b3e6c97a91fd25ee437c9789155019e1bd40248a46817f16e405f836910ee21ec48b93a908964ccc9959545266902fe11592f281231754027c4170bc20e449fa809107d210ec0278e510f0206fa048c4170bc20e443ea85010a6a0472027c4170bc20e4421d8e7f009e070c750826105f2092a027d3f5082e17841c8843b1ca21cf474e878307fe157c2b0853b1cfe09ec1f5804f2b6a12543ea84791dbe4fec24d8719027e0bfc0eb865705423bc40ec834d03fa09f40a781ef01221a3453281d1060606e40d986c481230ae404880bf2242363490140bf994202fc32742b9837206cc93641ef83de4b4c94f921926721e8487d41ef8d1a29940e88581045a16ea0ebc4170bc20e4421d83ff0abe158402793f51ca21cf417f813f2b6a11e43ea85010b3e138474e878307d64fec24d828503ae053e0a781ef20a2402c81d902d203a4cfc15c41ef9cde252a0ebc04f027e072c20b85e1072210ec1ff855f07d656d424a87d508f23b7c1cb81d703de06e4196868d25e907be999925d03661a320ebc4170bc20e441cb87d509364fecada93f507d6013c09f81cb087639443c18e9d08f214041ff859f09c2157c2b0873d05fe0a1418581d7069a09f40f781d90a76125476f871906520cb47669558865b55743ac4329857206e4346809122b6033c90142b9a5f64564980930305724af2185d3bb0616113445788ab26c64dfc3ac8365250d0c2e9dd9283253a48bc16191eb2b121602142c1d3165a047a027c5e127f64fd420b839101b253fc3378657296e1e0c39d804f03ae0fa409d81772b79024658a8b1315d22c84583828501210b9681f92d107e20462027c04f05c90c163d08f8e85eb43340e7927885c705ac2fc42db88de08aa161d541036a06cc8324081972229bc6348c670aee00e4040408d811a0d7c22688ab26fe0d949438f9d113a491a0bec5e107220db40be429fa5724a0c86f92f70f4247f214dc83104eb06e40da901c82fb17841c8843b02f9060620b85e104b20ef4289817d8ab20ffa094c35f161a1bf40e5818102fa0ab4194811f0252086c17f8813055616d4312936482530d7c714849b02520aac4af82c50eca093413a81b52ae61a3437d8a6684eb45649808dc5257904a60e5874711861d142e186471972057409493012402240c95e41298c4a06d4a0c8128829f419c8329021207e4cfc8074119823206ccaa04119a4ba42e40a78f7c81131b443ea4045a62a011499884170111011602292a303664f4c87f40898dae3edc08c9336808b022402291c8811317a40d9827525aa0ab420b86690faa136490e87870576196c0e581a3107621049c793892b6604aa022c1b3008a0574abf808921fd01160d985e902ae072c0ac824d0536069c41e90ff0bd2056412681570396011490e429b8b7a1f5487f849b2b964872044c81d0fce208c2f487d50936487407787ab011216f46de42758bd206cc1388da50c4a4cda08cc62503660a6c421883b271e23cc703812b2662057414f81190c7a4be432e953b04e90a7e14d883b271e381c998884307e24be412c8274853704940e186250366069c0e5829b06ba4c5487f804912b607fc20b8de685374ddc0d98625034e072c703819902564cc4951815d0bba055a13accd9262909ae112946884c3511c0e281f90cad096620b94628363073c65a418d836620949e78d6082f7474c23791c882c30dac5b0887904364d8c73a85fe8233210c41d87cd10fa4e3c0198367001204aa06ec1170a8621bc46380c10ada149a068c577080d022e1bd8d5106f101a60348a4300562d6a034c027005a2a6a021c18d0b8204640ab817b02ba218c13582a10e1a029c06988670b8618940d885cf02c2086c10682f7008601a481590271fce1d1c28a832d09ca4082034c20110ce218c13585c102320a8416a80a701a6070c386815702ba05ec0c681b102c20bd417b85cf0436083402181b50252207c9b18d290c4a069c182881b13c2261c03480c3017e276c04589a480d30b0c06880688087218c13982650e22029c0e186250b82055c0ae804304b20b0406e88df200a06d44f0874d20290376053938f11ae04a481480dd204d04a60da812884b3029c3128259036a52d40944259a05229f4813416190c609cc13285cf0e22029c2e0815702ba09342e182172a4e0aac178816104b240a481590270dea1d34515826084b3029c31285c102ae05740a641b1814e189480e85d5036a08d49aa82ab276d06362e0811902ae05ec0ae886304d60a8438680a701a609cc43383610baa08d49aa9527055605840c680a70c4a3fe481481b1203e)))) (q (q (ReplayFast.packedGroup 6 0x4acc26684c118ae03a406591b3024246c43a685610abe2f3c5a980c119ad040e298877681fb0e5c20b88390a6214ac1448121236a13041e186ef1912117c7b191a3234a19d407e91b280b7105c08183e9009e1f542bd85990aa216ac28a805b0cd204a497992f9209647f40dc82c11a52210c40093ad22a904a620b83e90faa15ec2f08391009e096449d80590f0e195c19f866e80b7105c08183e9009e1f542bd85990aa202048e491ad23863ff48c7825900b6347c0dc82c123823d948cb8d292762378a081c7d50102105c08191ad023a53da081c3eb009e105c2f083910cd2136421d811d25e6437c97c904b23fa189c0dc82c11a52210c41d87cd11e61a7c0948f9a818f105c2f083910faa1334229871707d1020604080c7009b013420b85e107221f541da811d06f9031e02784170bc2031c1f485310a560e443ea850109a602442208102818f1f5420b94f7099a134c03c8c5707d6013c21d82550e2e0ffca3292b30abe031c065ccd105820af48f940c7819641540639304819703a406590e324024c0c95e80ef29f626a43d440cb8196031c7ea40cb81d2032c063c1b9018d032e805840d20a1031e694884310821f349c480cb018d04a636b8e5100b224ca065c0cb23e64dcc81d40cb841253ec1149306818f4574a7d91428103013c20b85e10102032c1c887d5023a47f486f92f9209603bc16081b91a52210c40080c7019e455208ec5e104b206fc2c2859481b30af469540cb8102013c20b83e90a2a032c8fe90df25f2412c07782c1037203349ff8d288197105c1f4804f0faa15ec2cc85550aa2155c2d585e100f2138c580825900b64d6c49d8d1f00c2173c36a81c301963edc7a38f6f1e663ecc07781b91015032e06590ff10e642a487b862121720b040b693b68197070c06580ef243a403c90c8a6500921d3453c40cb81b2032c5298bdb15ea2f845ef80270d12419a06ccb91172e2e6452586890092419a065c6370c722fa452e8bfb007638fc5d3408d934a26e431c89ac810301e402784170bc24cdc97990f9016e096472890650d9602041f4805b0a2a3ec4030921700920b0407789592ac1020620b92f3016e178412c8e5107221f542c281be80d311c4abc404f882e17841c887d5072e126c027893f0102023403480cb06060364421887d11660d9c1f583f107d2506c7f640cb823a11c449f86730b8e1a1c1cb8129036a0364421883b100221f49c78367198604bc1f583f1043601bc1f4900f207e14540658216825351d48ed83f10372033c0f7411d927e126c1cb836910f221ec9b193a901b206e40da844d204103664a085011a5220c415581cb0cae1104ac7809080d301a402786870bc219cc2e3886912820234040841707222a6449f87d509360e5c846912f060645bc9e9913d1dfe119406c8af707d103662f083910cda0e5c1f5843b1cfe0ffc2af9541094209a410d8d1b0cc5023620b853302fa1902034c5e1009e19cc2e380a7010224fc0e18941082e0e443ea8501011a0fac32083e90a6a14bc5d580e502421af41df80690f6211c47d8921721f201240678a3680d306cc034847124b902362f08081082e03ca040c4170bc20e4402786730b8e24fc4a086870faa140404083bf012214bca598d9d07d20aac1f5808d06be03640538797244645640d9951081b3189413a89f51a510236979904b23fa45540dc80cf2a1a34a2040c4170bc20e440278a990ce6171c336893f038625043ea850109360f7c73f85ab088219041f480e50cae52dc28a865f0e6638a445892f3209647f48aa81b9019e29b458c404f882e17841c887d50a02013c12c83bd030214cc048859f0a5e0fa41f585610abe2c34270808d27f602042dc80d925e64c048ac9201101a4af206cc04f030214cc12c80810b72105c3ea85e1072214041de80910a5e0fa41f5839701c20d92040c4170faa013c12c81810a6617841c88501077a024429783e907d615842af859f161a138404693f527f6126c1cb8081056e1894571829f06be08ac9dd948301b211cc35c915d0f42421206cc62520a2439405fc1b9026502062f08391072e189457180d903862c342f083910dae1bf42f5849b072e09d40e880812976195c32e860f04fe1a3417a920321ca1e8494440819c52072c14d883b271e09d406c85e106fe09fc32e94b701021e0c39e863105fe04bc09582850665023636b85e107221bf42f5839706fe170c30285cd0e821d1c32b81c31d3a0aac0e5808d017e0d9c312833904ea0204421883b0c621f349c788f3025e18fc347905121ca38547cf408184ea020413f81eb14dd02fe3eb8878811b0e5c2dc88450b9a070c2f5849b072e300497981290119024609083ff0af60fa2027c4170bc20e443ea8501009e024405b836f1ca20fa43c083488123105c2f083910faa1404048853327f21902048c4170bc20e4402780910cda04943ea849b072e02fc08e85b9029e0d9c0eb887b266a51449a5414f8b724bcc98092fb2606053caf141d786ce21dc4a59333029e4caa08ec5e107220e5c0e8811d06be0ae40eb824b1b1a0d9c0ec945110f5092e12580cf04f60762125d1ff04962fe215cc625057241445dc8fe8857339bc1b28d8d10ee3fcc0a78fee84f7455c125c14f182107bea37836683b3456c5e0836683af0d7c0dc86251e1907460e881d90496) (q (ReplayFast.packedGroup 6 0x14dc25986730e821d843a48e8b07fe10cc21e835b06ba013c32c92e92092454c8fd8d15019e06e44c341a78ce60d6c1af835d0b7a013c98792e520ae250408285e30bbe4a3c26e857b023a1d243a083eb05561d2c87581b927b64f5a082c35b06ba0d7c97285cf261e16f4280850309fe0dd435984a5026a0fac3a5821b020a493a0c0c3fd0ae101560b2805482ff1bd44db412985822d449ff95dc805304a4013802913a504a64c9802b130d04762bd858307d104664fc89610052263a079c1cb0e1903660298120817f03a4067898e81032124a06885c80b312c4116847319da51fa02bd3cb279e16b2027c5e1082e013c022808100f20e44334839509b213241cb8059093607fc220812103a2015c2f586d703021814335860f0b8e06fc12c80bf01e6070c1af80d9023241e48158fe30c4a06d43d581330e0e40e208cc28d06be1eb443986251f8a3bfc0248c7708e211bc53b87bf119e003a079c0810bc2105c1c8866900b20744027839509b2110402b8605037e01142648121030219ac30785c704b202fc32e839714ca03cc91390190c4a08e2079c5e1082e02041c8866900b20744027839509b2110402b8605037e299436b804503fe132409081810cd6183c2e38259017e070c32e839701e6189c08c91df0472401208cc1191f9e401cb098f2a823308e48568f7323de01240b18a5e81e7299422385e1055a077c301810f049a09c40e582850d0a1d9c331821b01e6189c0d340f3907621049c79389025e081c8ea40bf86be02fc4419206817f17841ca849b06be03cc15680d920aa43a4982928d0c4a02fa079c5e1072a126c26c8447021e04a459681df023e093413880cb0d0a1d9c331821b01e604649d99305249a2d349614119915e22d43fe88570232081429092c280af178477880571ca104669d680d920a903ce8af80d92231020602285e1082e013c04080f30faa126c08e817f07d20e4421d83eb088e0d7c1ff859f0abe156427181eb0232189c06c9203214a402c90081b90e9a362431f8f6b11f21b5c9e78e510352232c36e81d88233178427195912612415490390e9260a03bc0dc8d891f461b5c72888cb0dba1b5408c81d901d22f345e78689178907ae24d835f1cfa305c3388e510ee6232c36a8663043607640f5824120aa51a492642418c4e148448541eba01651a48eb41d985560864065417fa36e03648c6411d882e1f542f08391023a0fa2079c7d501e6011206cc52101b10206022841701021f541f480f38a2a126c45840d98c4e0b049d9890b115e1dcc9b1865b03962d42040c4170bc20202063c46f1e290116026841701e6011420b85e10722031c73e85d100b207440df40c7808a013c02680c70faa15ec29c85ab082e17841c8817f01b207440df85cd1906015c77841d18c2609420dfc13b1af6098206cc17f008a013c02680c70faa15ec29c85ab082e17841c8866901b2171c36e865b1ca2184c15b88cd0275036632e817d0bc20e44280839706c2170c2e68c830e120f7c4658d6d023206fc06c81b9047105fe022804f009a031c3ea857b0a7216ac20b85e1072214041cb83610cae52dc02c81cb11961b7433485c70b9a0f7c08c8ccb037e053c06cd06b1fb240fc7fe80d92061053e1f8832c8233071c0f54045809e013406387d5082e17841c8839706fe04640bf80450cba52dc02c88cb0dba1e1410c81c7059d01160be814f02fa076402281b30472485c99982c1119245ba0a7d25d204207440dc814e84730fc40a741d982fa41ac8339065201e1d340da863b0f6505fe08c84170bc20e4402680c706c2013c0bf866900b21a142e386050ba905fe02780e90386046402680c70faa15ec29c85570b56105c2f0839107ca14541b0835b06fe138c0bf82390dae1bf40ec906b207e419c48490648473175472886dd0b8d07ae2f083910a02138c9ef81ef119607aca5b41ef8cfa086410a864517421ba20f5c267059a1b8a0ecc04503660d5c160835482ff48e493182bd1065046608c804d018e013c3ea857b0a7216ac20b85e11ca2232c0bf867728e6086411c86450cbd05fe2f0804f009a031c08c87d5082e15ec29c85ab1ca2232c0f58e9d038605f42ab83e506b605fc0ec90b9245e48e45eb926283b303a41ad81b503b20fc46278b1906a907667ec90310306418a0bfc5e1009e013406381190faa105c2bd85390b56394446581eb01d2070c0be8361072214041ef85550aae0e5c0ef832302fe0bfc10d81d9108907ae0be835b21f24194995925d030606cc6d2929c8233013c02680c70faa15ec29c85550aa2105c2f08391072e0d6c36b8c171bee05f402c866b0c1e184c331821b03d6180c0e582e502320764369921683d7090409441d983a20fc40ec903e83af4a740eb92d083b30fc40da94b1201d075e90b96052669074692e83f12041046608c82c3204106fe8e1933721f24a7406c92d082fb18943139336829f2f441b340fd8afe1652044ccb51b2e0b8a02cc04f082e178432b94b701120162063c0c701f904a63c38afe818f031c20b85e10b4e0e442608129020503f620b80f38bc20fa4040c3eb01e5016e0dc8ca4809b020402d80c7009a105c07e94f70253168c02784170bc2110432b94b70b4e134c02c40fd882e20e4482812901fa040c1e091ae8253105c41c918d009e46dc22e83e928ca) (ReplayFast.packedGroup 6 0x4f40e2834d03f2186c30f85d90d56507207dc5870b0a15641b981e5015611fc267876900d635ec09d813d038a04140fc861e80d70d740e1897d13b626944f089e303a21c74909400b87c604d41f581e501560ff4161828d28460b3408188610a060dec07285cf04820d744be835d13aa26f44eb89d113be25ec4c38421052617cc005806b01f50b3623085c306f50b0ea1183e3026a0fac0f2835b06be0d7416181810aa615940e182d71da63b3c927930d12fa27544de89db13ae27440b6853d084213cc7a683ae84c30d7c1ae8260858707941af835d0a060764130d30f04c2493a15cc045249d09861af835d0b7a415c98681bb049219747508b7b13a217cc4ef424186ba16f40d68ea104924c7498b9163263249443a6826083d313fc27741e583ca160c13d805f051a02ac1ae84b307ce0f8c2a38053031e1da43008377038625f427f89e113a6256c09080e5005210dc14f905a83cb017c13d81e50b62168428084ff03d207f61f2837683d311842e182d283cb017c13d84b300be09ec0f2818103fa1974268858507f61b4432c85c10b8a178c2eb82dd03d20db4af2801e83fb02ac13d81e507fa1da402f818109a2161426783fb0aa60a340ae835d093607f43688a21144e28a42f185d70e3a4a6498e9329264e29648df41fd83fa50b42e580f90c2611541bd41e584f6017c15c8240811b023401481e512dd02361ae905b1fae40340468ffa83cb256c4b2895703ca0fda120c3e908a6090215cc27b00be0a34055835d0b9e172c2e983e915de0a9c0e1897d08a6040c4e989d713c2277c1bb868908824c7c14fc63313b90a3614684cd09820604207838d09e20dda146c4cd09820604107c0b702060fa20b9c17320ca06cc92e41738372188a02fc35f008a0d741af930f04f605cc02f84df1752083c82b81b9237202ac98a90eb18ae48240778701058226a412cc1f51a6905ce1ae835f261e057492781730299092e3e6825082e70d741af80ab262a0d7c1ae80678582482202fc35f06ba0764875806700be4a3a033c35d06be415c987815d0b7a06e4064405f83b20d741af905721d64c3c13d806705620adc7d2805f249e01240dd825880cf0a340ec835d06be415c875930f01564c5413d824b249e53ac0bb81731f4a017c0dc804912b60714110833b05da25cc2f186d112c21d3438f931100ce25d2125c1d906ba0d7c98780ab262a05741af835d029a0af42f192c504e2092a146c1d906ba0d7c82b90eb261e02ac98a827b0b9e172c2e99311249e06ec146886712124b12146c35d06be493c98693d3251d09ee1af804506b60d7405592e904f641240dc835d06b6057497492ef23f60b040a69241209205dc7cc817321ba017c02489611a6a256a0a6c5bd029909ee1ad835d01564bbc0ae9281051a09ec8fd428d86b60a261ae81cf21b909ee13d8146850b1c74500427b90564d8c5a8417f82fe26c2134c35d11e90816102896884c308b45be42598386256a125c5bd18e109261248a25142217c44e342498492270c2f689c4849317cc2f78a0e811b03bc046420592e21a244b9417f936e1a244dc403b81de26bc4ac803b134d0416151941c8157076400ac17f002a19fc055852d0e82156c29940ab802a19fc0bf8105298214dc00ac35d06be0d6c9728015249e174c055859f0b520e0a055c35d06be0d6c9728015249e174c055857b049211e424540ab86ba0d7c1ad92e5002a493c987817f020a53042e286790d024c4c96280ab0b064d4c10740ab86b60d741af92e50ba616f41f4905724120fac0dc8d5521d61f3470a87a11f4a3afc947401586ba0d7c9878205103e4d8c82b81bb002a05fc2de859f0b5214bc26e8679294500561ae835f261e415c0dd8125020a4c440bf80ab29821a0496280df0d260aac3a280151ccd02ae055835d06be0d6c9728105091e09061be825506f502ae1ae835f241215ec9878205103a415c0dd88230f9a1efc1ad92e50b964c3405582411f4a05b4125850106ee0fac128d37322c1092e1ad835d06be4b940c0837721d60e5c6e042418af60f941bb850104730f2409040ab89fe02aa102c35d06be04149888239261d05fe082835b06be0d742de849b0ee616143bf817f261e4b9424593112626137478e81350a06493c10285cb261a1bd4aa28a1112322454473938f06ee0fac1fc90568473415c7899160840b0d741af835b06f64b920bfc67f0efe16143b98105093614dc29984ff1d3a05fcada81eb09321564325864083d7060424286410fde0de20bfc35b06ba16f42e0817f03d6174c2e692e925d64bb482491fb25ce1c3c0dc86f52a8a288c48c80c50f4907ae1ad835d038625f44ed81d123f64844a0b870f2416277c37a920e83a3031406089cf05de261a0bfc35d02fe070c4be89a482ff0d6c1ae85d30b9a4bac97692e70e1e05fa06fc35f06ba037c96241a7802a1dc20b8c9fd140e1a24502410586b60d7c1ae81050b9e17440b881c30db601148a991fb209225f40e84171820a173c0ef4105834e1614339835f06ba171c370817103b2415c08284dc83bf0d6c1af835d008a4b920b8c1a706b60d7429b84b30db63a740ec92e922a647ec82480cf0372266c4c28987018a070c4c78017063a05c20ecc35f008907460678986834f069c33985370e82074408e86410a66104416841d1834e))) (q (ReplayFast.packedGroup 6 0x4bbc8fd80f70c8e190c082823f19124adc15f8241049a11248d5825d297a4bb2120c1cb0b7a338211fc5a91a0a0d6c1ae92ef0906142422b92eb0dce4ba43b492ed0e9a28b43608a2a820b16a4082845c846f040c090855908b903de06b80f703c7009c2cf83fe81ef002c1f18003004e0d6c1ae838f23f603dc06b8e7881ef0d6c1ae8237085e03dc2b78407114a22a44488c6503c6283c2d98325047d08de1ad896312ce108411b859c847f0d6c1ae842f01ee15bc01c8407135608de45288910e71035e1ad835d004e002c1f1838f03be341497791fb1d6a3ac4001841d0b4610f421f904925d203dc06b8591080e22a4632823709da283c4b185b300720c944d54237943e25ac11b85b281af0d6c1ae80d7141a0ebc44688a1081208de19280c281af0d6c1ae856f04d2101c3a880d7114a22440f18a130ac6264207bc35b06be0d7450c8a0b1436259c27683af111a225c45e8c650b660c944d780f701de12e20f1c4210e710416274835b06ba41248fd835f0a12454c07280cf132a26644c881050ade108412483ae83bf009c0ef41718902040a013c1d9004d046e30c876f05ee3aba061c96b143200e44d94067a2ca45ac3a69166804f002c1f1806707fa03940138d0506be0d741f28195050a1174074876909020db40c08565018603740e18ea703ea07141a280eb13f627fc4c78a0713ee046c08b878d0a9e13b4210871311a21afc45f84b682370d744c78a0713de2814345920f20ba033c8b340eb81d60aec16092cc81d747d415e921281870d744ed8987139e2784061872524250376a7f807b85e60712013c3e30016019c68281ad06ba25f4757821b07f60ff40758103032a0a1422e846504820db42e98ddb048a0b5419d94ff0ed203a40c0856501ca01ec1af860b08c6018c38985c502e208dca7585eb0eae0abc13e8cf3004e259c4b5896312e6255c4b6895909da10843c6872501b9009e08d81e3004e26644cf898928a6263211bc617046e08fa120c35d20b640f4830869920b908de0b88027046d08fe1ae8973048225bc31a9316846f0d744d0899d133618d4392932281d703941ae897d0ba606b46ed807b1d5e120473583cb191204d4a6883cd2aaa03ac3b7952e81d70d744be82f7047e03ac11b80271342265c4cf899d0c6a1a2498f423786ba25cc102896f0c6a4c7a0b8c98f004e2582075c0e906ba0cd40b8905c80cf0d7c1ae930f20ae06e41ae835f20ae019c96283eb24120d7c1ae85bd059a3292033c2cb06ba0d7c98783fb07d616f412880eb0b9e08dc3e487cd103e23dc31f874b04960a0429a80672629092e33b835f06ba1aec3af821b025e493a11bc35f06ba45841f5905726e64822075c35d06be4c441f583e3261e0b2c12882ab20ae0ff400585bd24120b0498a8535030203ac31f824b11ed03ae1af835d2412415c07584650a12458407280cf26e6267c3e5868b0fc601da075c35f06ba4824607835d06be4c3c3aa84e920ae086c1698e6b046e03ac8b080cf132e1a244cf42d386ba0d7c82b8ed31d9e4c3c2de924f038604bc4ea89d91046207c2b787cd11ce00cc31e843104d109461ae835f20ae16f40d488430f9a094490442d1819e4822165c35d06be48241ae835f261e415c0dc83eb05964c5416687b285970fac1f1835d06be4c3c82b81b907f616f416581a9059b092c42142cb86be0d74875930f20ae06e415582bb258a1a0460787490e8e3a746868701002e070a161c35d21ea43bc7eb90a721e2033c3a689a085274454077911a850b122433a845a84c3118c22e86751649043e191810e84ab4184067921284931f7c446424192de258c2f68970820b26644d186c1133d02ae263928080d7092430f92e68017002c0ec835b06ba02ac977806b07d641248fd87b310861f349b9915281f719d4a3b406b86be0d6c026800b06b60d7497481b92091002e0f2835d07f6002c07d83b900d606b403d897c80d70fec00582550a02060403584d1099e0db4a3280fb077202ac1ae85bd020a4ca496691bf24260aec130410587f6002c12a806b06da519407d83b906ba16f408288f9279e06a43d982bd23e904161fd800b0a02060403584d1099e0db412a94650b0e161407d83b901560fac1ae85bd01d20904142863f020a1d3467f92cb241e0aec4e7428586ba16f48de9321241a4b24160826184ba33e2082c35d0b7a18fc3a68105241d0906259806a820b0b0414287b480d70fec00580fb07720f3c0f280ab07d60d7c1ae8fa5262a415c03592090f66210c3e68e1521d503ee005836d06de14041f581e501560d7c1ae81d907fa06040c780fb262a01ac08288f9279e1ecc904410586ba0d7c98780ab262a16142de863f0c7a1d2c3a6865d26221654a3085c52b7103ee00582550a0206042c2836d08c217142ca406b835a01ec0b9400b81f6002c2ac84ff0242161c2c28373061a0b2c0f280ab06ba0764082847f099e13443b4854900d635ec09d94471d421fdc12490ed237600ec905410583b2002c1b982cb0ab203ec27f81210b0e16141f581e50156090437b81051d4e162c035424186ba0d7c986826104923a8409d41058b0a1b642ca40fb80160dcc18694c70016156427f81210b0a0dcc16580ab06be0d7407d9315261e415c0dc81050386276c4f1871d0e5227844e782f10edd04160f28d7b0276) (q (ReplayFast.packedGroup 6 0x19428481fb0011001e029803d06be0d6c026835d1f324b948fd801521ba072c95b80cb00be4a042f1802702ae09dc0ae815b049a082c42788550f7e2004003851514ea033404a8037013a0032003c35f06b601341ae8f9900064b948fd801525de43741f480e92092214c0248006804f0d6c1ae835f009a4adc00192e523f6005486e91ab01de009c1f480e90832042c4d4402786b60d7486e91fb235603bc1af92e50a2a115c58080271b0626cc976824d00fe1bb405d897880bf0d6c1af804d0511014e0e5803d06b60d741af804d25ca32247cc91fb002a4bbc86e845d08be412407483e70092001c1ed80d6807b0d6c1ae835f009a43740e581e5039e02aa00cc1d9003200f40e58053000604241bb837d0b82170c230845f0a6214040c781210882195a029c35d06be4c3c001803d1a3e493c7d290eb036a0ddc82b81c30dfa012e024895a807b000c1af835d007a173c24490eb261e45840e7928f0bc6171c4a086a10cee4c5496282bd199e493c3fa948f027e415c12c80e3023100f61af835d007a012c00a9209261e4c44962835f06ba3e9400190eb039616f40e7933f251e493c42f85e30c0235540ab839720ae1f040ae8dc0809700f41af835d00964c4499392cb090a483c8b382bf20ba039405f404b807a0d7402584850ed2039407580e9140e263c03382550e9a4834067905a809700f4232800303960d7c1ae90eb261e4b1498a81cf12121a6415e928f249e217c10d87f51d4e178c09f905701c60464025815a807b0d7c1ae803d0d02005407c90eb261e4c448b0835f06ba4c347d28681039e4a3c2f195850b8e4c4c42f86f5284214a411681b502da277c4f88123138d00f600181cb06be0d7402f803d262243c42408683039e03e40bf80532529017e1af835d22c2019c8438485039e0c6c3b491371372178c2bc8292807b000c0e5835f06ba00f402f874d261e43bc2408683039e03e40bf80532525017e00181cb06be0d7498a90f509021a0c0e780f902fe4a64029c323182a168c27e8786807b0d7c1ae803d21d63e9402f81cf00a64a3a02fc35f06ba15742ad89a105a2415a029c35f06ba124c3b484ff0a160a2c4c1809f237100f60018481090a1a0c18d876902fe26e420880e5143a00f41614015802a341200cc0f703b2072c0018019020a017c1e4810307d2014c404405f80060414a4d87db06ba18041bb8379090a25f40e185c10b86039406c89d113a605fc4c381e5054e109c20881170a9a27644ef89d509da1e3c2b782688033000c3ed835f06ba43ac00c860106ee017c1f4897d038610640e789db24124a3c0e8810e80bf049c00187db01fa0ddc2a8805f0b62525202fc00306ee0484285801e8033049c001835f06ba43ac3ed83cd079204c42e78371261e4c4406280fd0242155429793150e9a272402f801900360a9c3ad806a818b0d7c1ae81310ba6493c987800321d61f6c1f4897d0832070c0e7814d2412276c94780c5021f043c4d241318792049c001835f06ba43ac0e5837d08ca073c94782fd249e04c41f490570832482414091611e364c42098c4290262196a093c35f06ba049a07bc00303b20d7c1ae80f70b8217141bc837d0a0e0f240bf81278bc6049a0bfc4850206048408e846281ef07640e5815d02ae000c1af835d01ee049e94781cf21d503de08280f7021314ac029410589022fd207bc0d90792040c090841907d1036601081ff0cae195421c812681af171432b40c3818612041db8b4106e9030e05b820f0206105406c40a38146026a035c205006e05fa013c0ef04ba360a005c559116d000e00581df00060f940ca400986b60d74035400380060f8c00581df1a0a009c1ad8009019603a41ad835f06ba26a44f289fb007a013486e400980060f8c00581df1a0a009c1ad800901d2032c03c8e9d018627cc1908a7508c6171432d40c386be0d7450489fb13fe1b1c2b7830f032212fa004c00b03be3a74682802706b60d7c580810b02124fdc2cf830106760c8406589f3141228044ff86c718f21dbc503400785822582001c0270016077c1ad835d03b247ec00190dd01ee001c21d8d0f07ae117428783630012256407780952355002600583e3000603dc013835b03b20d7486e81df000e343c22e8363018647ec68292ef19124adc15f843b07ae143c082824106b60d74126807f013246aa003c00301ee009c1ae835b03b23e641f1800b03be341497791fb1d6a3ac41af80d70b4214c40ca80eb01d227ec50089ff13ee2584212851b0012001c19789c112fe01e4aea40d7800603dc013835b03b20d7486e8f9900160f8c19280c32092035c02484ed12c504164bc8039130103de21f8afa81af002c1f1802706b607641ae90dd0186000c7cc91fb06be4124024896312ce25642b780ef09722304453859c80070d6c1af804d000610ec00581df1a0a009c1ad835d23f64bbc06b80f70b42141c2878c89256e0afc120824d21ba0c9422491ab01de01fc4bc40f78016077c013810304c208da06bc0030876002c0ef8d0506ba03dc081819501d6035a07bc35b06ba009c00581df1a0a4bbc8fd80030a0e322495b82bf01af03a44ff40038006002c1f181df06b60d7406b81e3046e13a407b8a19141a10841d7888d1142034419289b281ef002c1f181df01ae000c1c7835b06ba009c0f182371a0a) (ReplayFast.packedGroup 6 0x38cc14142f1855624c42ff42ef845a0a2a173c10b10a90b96138961485c737e47b942d7845a079216ac5cf15410b4e9ab93670efe05240a3824d03961d4ca09865a85a306d40f640078cfa001c64442cd831e4f3c69442cb82163562161d3a903210afe085882e855f000443f42a7836a0742001c00309a909ae001826a8307000c0c1429f800631ca0ebc00303ad0a4e0018b708523000c3db421180060842145c00326f10a2600188288503000c3bc427d8006227213dc003182109de0018d4884d3000c5484261800624d212ec003066d079e00181e684ab000c3c9425180063c22125c00326c909260019524848b000c47f4241800654aa11fc00307a108e60019604846f000cab0422180064db2107c0032b55081600195b68337000c0cd4133800604ca0fec00316b907ee0018bd683e3000cae541ed8006530a0f2c00326e9078e001946883bf000c48141d9800630120e8c003125106ee001879e8357000c3cd41a780064e020c8c0032785063e00188e88317000c9c9414d8006237a098c00311c504b600185be8253000c470400180060002093c0031b11048e0018c7c8233000c23d4117895a22c2087c1652021042e00187aa8213086c55a410590c64fea049c0931c52025a081c09702ba28fa07ed3a92bed0206256808081ef508446940e58cfa09cc3ba40e3800623a446f8b6d104a23542328cdd0259037e27b883f01b312b46fc40b38166022a06bc00310d5034668994d88197174cb0180ca819b12b41d38d1327c1032e2e9885105225362062c00304b63c243d5821b105e327ca4740bf927a3be4a7840bb80062b92055c6830ba208ec2cb85ff0afa1ad2051d4f12ace04b204fd36727c10256764811e811b000c62440898b2630b465a407fa7360c1c2ff406b800612b46a44067a6c64f2c2d6406589361194ae2405f8a5a52ca029c4010111013629a852f03fa012e1e68238800f177c3bf87350a12001a01ec4f5042900e60a4839d0c5d00de0d993d2805312b4232822a804f000c9ec4019836a06cc8214015802a0af415d9226802b4b8416091f88013000c3d640078dce537c3784003803200240f6801503b20d741af905706b64b940038003261e511c0e1807b0eb218042e98ea7107a0e5c0ae87bf26ae051c9478db91f4a00dc0084009802a07641ae835f20ae009c875930f001206e40258fa4801300541ad835d06be076497280030fb6009c00c9057261e06e44ad80291d16002471f84410b5616c42544027803200541ad835d06be07649728003278a07c473c81ff103216ac2d1860106f24c3c4be85cf00120fa42cc8715034e52fc60780de803300540ec835d06be415c0038019139606e49874019802a0d6c1ae835f03b24b9400180190fb6001c013895d000600541ad835d06be0764972801920ae1f6c7d28037809243aa013c48d088618040e14019802a07641ae835f261e00540ec835d06be415c1ad92e5000e000c00c89e9004e493c0dd81c31395009ea6886008033076400a835f06ba4c34001800713ce0d6c97286370c66272c4f68221038626fc7538d1f0bde1bdc4f5401583b200541ad835d0032009c97791fb000e2d4442188010582000c1ad835d07d2145401b40278032009c00a800700060d6c1ae81091a3e0fa429881c312fa275c4e589d313aa151420f8325134a12cc068837706fa1da445185c31132117c1f9850100121104090401980060064013810907ce11740c783768033100400a800706b60d7497791fb16a220f43e880192356550c86e4019802a0d6c1ae92ef000e47ec5a88841126e0b049748411004e006428a8103170613141d292ea80330d741ad801525de47ec160802728ca03a400c4027807a0f9c01e845308ae009c0b88015090a12243b48481000600e42e986010882110c1e480e5009a0c6c05185c700a607042f1865f011a233432c4053807a115c01380390ba6171c00a848509121da40b880030c02110422180e5009a0c6c24083c908a6028c29886150382178c72c9441063e1962026c00306ba03ac07489f9140e0464501863320b500e601e8453004e05c429885150912121400a841d0ed2001c001835f06ba03940e1897d1396274c4c389d513b22784192854b022e1e3403389a50586095401c895b088a110c00489d1241a04a4197403d804e121424080030075009e00a835b06ba4bbc01382c123f5009e1ae835b000e16f40d588431002009c28a91fb006f454c9d69048804f0d741ad92e9002a4bbc0018019004e00dc3a692eb090e120c01dc3e90822202201bc35b06ba4ba4003800313da0fa43248d150011009e17884e68033280400389e506b60d74977800307d219449e290491412046438e8563140d00260018009003218d431c8a148033000c50b8637144d002600189e1053e274a003c01906b60d7c026835d0396002495b800721ba009c1ad835d0bc63c440ab815b0b1e057412686eb22a50026003835f06b601341ae92e523f6005497790dd03960c6c34181cf05824a042f1870d0af2055c660815b09fa568c8d5827b25da03bc0ca89b3135226dc52a86c11375001e1af835b009a0d7486e81cb007a014c0038009004f073c940400986b60d741af804d25ca065418d91fb21ba178c61191ab00120f9c01d400986be0d6c02683db0cae195420884290316))))) (q (q (q (ReplayFast.packedGroup 6 0x58c0eb8f3d03663c9a0ebc11d16ca1e7445a93dd108620bc0c18d2f09361d4c126825e823b1e7445a824702c62a6408e8f5d1eb611bcafb411d88e257dc7e38f1b1e75008e02e802306b6075c1ab8367023a077c0858823105e210c1a4836c86cf19e40858823105e0d9c1b6d0f7275e3f621b3c1cf04be558c1269063068608521b1c5df05a50d6e011805d03ae305c5b2835b06ae0d8c085835e86c743440ef90fa86bf210c41781cf03061c8c0ef92d083af008c02e835b03ae0d5c1aed0d1047243f20ebc05d06ae0d6c01181cf0282042c421872303ad0d6e011805d02160c44411884306b63f6487c862506410d6e02e810b108620bc188802304be073c126872320ca0d0c60643118a6e5194232819509360c421abcd050a66126c23283118e4e55e40ffc40107d61902011d3dd1046210c42a802303fe0c441ab812182ca04821abd0d31fb60aecabf81b306ab082c0a181a2869f434c11c9104862301743ce88b527ba210c41783110697097c1268753093634bc1a4c18308f10c460ff802305534f74421882f14fe073c0b2872305521e8496b42a9a5b641c415d81b3034507fe01181ff0547175ca3d8cc70c4a43540ef910683ff008c02e879d27ba20bc2eb947b054629fc0ae81fe85471e7445a93dd1086073c39182a303be11bcafb92de85474b743d0934a804701743ce88b527ba210c411824702ca0a8c01182a91fb60c840f1862504360c440e0909d1e2e565a154c02305464f74421882f06c20d240e040238546091c0b293dd108620bc41183610552008c9fd83498baa1a1c0c142a99fb62ecc19040238b820a8c02e824702ca0574340879d116a222c9ee8843105e0d841a584ad29b257dca8c8117072e119420085150042008c1f4843f05520ffc2af8d2f0d660d221a5d3410c4a16b21a4d06f0387070c0f143438436078a151c05d048e05749ee882f0f3a0a8c2ec81ff0c42079410d8c0d2a4e09341378267023e052c3358caa83ff1764a07887f116a4f74421882f0efe060c237893d2af2113c1cb802107d614540ff83e9278a1952151c05d048e05940ae879d10fe4f7442182a30c42079410d8c0d181e0aac2eb93fb15320d2449e8343072e104c19943499a5221a2151c24702ba1a043ce887f27ba210c41785d727f62a641a182a306660e5c49e818286670ccc010434387a616c400f80210a220cce0ff861e8307073c391956310d10176027805c82434f744118621025502ee417950a80bf0934a4f405d80ba017c0c180bb024203040fe931683074f74421882f10461a040c190ef161643b20c1c2110b5a05940c1405d866651ec2f5805f068619e4a9f940f12fa0a7c1a48355069618440a0805d03a10d2687881d9263d0d0e199805f12fa51ec1a4834305e64b240ec90ce86870d0c9654349a8f617ac9fd943f06920d3c1aad0dd03b24ba21a7c29f02820d2c02e8cc6869711bc52488b510fe244c697844f06d624f444d851d0a320fb41f884ed1db63b1a1a4c337263d0d0e99287a121e10cce4be8332867f18947d343378c4a0022199c5d703da4c5c0ec90ec8387086c0e1825e863706cc0f642d182c60842164c625054d091e9ee828b105e086c0a481c3849a30320b0c21b03c904860fe90ee81774b1c06090ce80bf02ec2f0805e823b4b3c81f803721a1017e02f80bb261e175c168930c81830594108405f817605842f081c3096614dc0e185c502823414299805f0db6119427f8333023a091c090843d066e0b2474e864d039e0302164c2c90e91070e29b85c50b82341429984ff06660d640e1831a866714dc2e286410076192cac1431b9a0a14cc2e28359173504762cf85a307fe0472164c2c90cb1058605d85e1017614dca3284650636058425986db0bae0ccc19bcfd721ba421cac490ee866725f42e281cf018219343a086b108564f4c0c1c625262d05860c181610a6e0654a3284ff0b8a17040e1c1eb0f0253020c1c537032a519427f849902c314dca3285c506b2156c320864b0e8103060e1897d161e30ac0608b86817702ec0b0804f03050cb631281b50265060e8758183281e4fec98987a12589060e2e5930f25ca18940da8a8482c302eca3d867f2b6a505c027853308ca25f40c18fd721ba43c487783f1267e18940b090ce830717ac4be85370162060c0ecc6250265060e43481df259102c60e7867f0ed61d1c15581a3107a20ec9ab938f04be02c409740bb809e0cb405d90eb0306036e312930e817756d46828165066602ec06d90f3219e135c0ec909881b705040c1803700b902ee29b95b50a66341427f8335028202ec02e80db006e43ca06dc5370a662c3434e876a817719fc0b280bb01b60934976811527350cce0a0833300ba00dc522405d8c4a017219ac373090a00ea199c165025205349ab938f191602eca85824d2736060c867432d809e4c34ada90ed0a66119482c81cf065a0cbe17c8758865b21a478d91628653178490543258bbe178c8f84321836606a409782ab0436303a18fc5e30bc247a218ec5a503750be608588428513096c14440b38366074200dc01b01650a8e389841305460852124c10b049105560ae8154811b0af417c808c861f25042fe430d8dea05b42fd430b8dea4ff2180c22705ff042c55f42f996e6092a179c22703c900f63408271007a35a2141c2031c6e) (q (ReplayFast.packedGroup 6 0x7a493440c185764f7442a820b049a210c3ce88b5047206ec17790c10bae0b4c31080c085df17ac9eb862505de492c6008b6485df17ac9378b65295e249c69742d1818e008c9ee884304ea008c15d81cf0672013c92942a982d6211a148c33724a509d602790b683b3013c91b40678262019c0c740c78046076401180c72166406c0e7802327ba0a42063c0c70046078600486252179031e0f080c704ea09b2151c625037204ca13ac02327ba09d48128625025909d69ee882f04ea097c1268843039e1d6415180230d02303402e926e85474f74417825f034e1f243ce888b123e210c10886810e3212b408b93d529b2147428c83a307424ff42d687fb2af909d69ee882f04be0934421879d039e1a040119023248a1d646068c0100ba066493441e1818e09b401181e12042008c85c81cf24b60e740a7925c83c3031c136802303c248ec80d839d0dca48f20f0c02303c242ec6cf8da31fa233dc1ce83ef07da0e1c56c856f08161274a1b41e183c2408c1ce8ef715b23fe4256902904a7219423c41e1839e1a0452493c10422222c417884304be16b43ac824d0432303415581a30ff607840db805d03d239cc934811729b2128c28e85190732094a0f4c3e124dd031e01180c703b342e481081cf021607a2063c0c704da008c0ec92350b962d9414d923e83b3008c34081d9216a172ca9f829b2181076601186810bd605e407c8c0104ea076214dc79d0331031e01180c7217240840e793c103d3008c0f440c7818e42cc80d81cf27820a4642187592479031e1488fd1153242fc06390bc85231a049ee8191105e210c3f185ad04be18941268c0d04360a44053817885230d8454c8631273e44ba136c04f0046216c85b897d0265091e14d924683ff42e481081cf021607a6421875924b9075e41788430b59070e8e28c17238d060e49585fa813303b404c411584b60942073c62522dd030615d8354810f18940e8405d8bbe0452012c09d005e011c01240298002222a011c0230052039c02e808701823f6c7e982911f9903060858823275e434c1a781df05aa440a043d0e106363f5202ec0e70052008c02e818301820dfc0e1904108f2021c99f94048307073c01b81b302160954421862503460aec96b4121aa060282073c0290046039c0c18fdb1faa05940908fd909663f341778fde824300a40738023030604847ed41838d02060c0eb831b21ee14cc259908b08ca3c6c88141d7863643820c1c1b327ba208c9d78bb303a1039e014805d06fe039c0c184790182070e1369070833322d444595f7281a5362014c0230052070c0eb85cb16ca06647e98fe104b635947ee4199804600a40e181d70b962d940d9819906ba12cc57381e4833301740118029038606cc0eb85cb16ca4f7400081a710462a6445a87c903d2066411c81df221906667a0819921a907a63ed94c507d611949b995f72121075e866823903be439c60b90e4838700a402e81d7038607a42e58b65039e1e6412381ff0cfe1f6c08e94c4848f41a43d0903e83d309f40d985cb039e042c12a81a7108618943e481a3057607a43ed83d51f1d07a61f593732295070e0eb85cb16ca00a40e181e883ff3cb43d08f3a83d307a43d0832d20ed07a619b9042838701740e7879903ae00a40d9810b04aa08440d388430c4a05743e481a32afa0aec7c885cb16ca070c96f41d78052008c02e837f03ae40ec3d09053182e2d94828933f010d075e0e781b302160954421862503460aec95e41638cfe04761fd855903ad00a602e80230052047434080f921be14cc682849b0e4e1004320855902c5039e34081cf021620bc421825f049a039a08ec11d00b9075e29b84f91a0a05bc0f4411d839e1a041bf810b105e210c08e416f8b0a53020b1ca99173500a63408023005205bc0b193dd10460b44abf80f91fa905be0b780f91e8505be9ee882f1086073c12f8723049a039c79b4029804601740b7868127ba208c42180292a7e3f54190862521c500a60b7868103ae3f840148fd483af069c3e493dd104606ccabe957f02ba070c07c90e683871e7444593dd123e1c64256811704565364393851d0a320e5c279842127fa1bcc1994029805253120c1c32d010d05be340837f27ba20bc42181cf023b097c391824d01ce021c0bc40e78366078ca0481a28047008c02e811d02de060c0ff816301cd060e1828357038505be0b7811d004601749ee879d037620bc44587bf03060a7c0eb862083074f7441181831e924ebc79341838f3a22d49ee8843105e0d2c154416f823a008c02e8183048e07fc7a38f491e4e14cc0b2839d036611940b7424780ba008c08e82d103060c440e1cfaf006e3cca0c1c24727ba05940b1882f1e6a070c7a4411d8046017408e818305460c1402e8023023a060c15181ff873e2d641c381ff06b50c161ab8f4685470a8c5b2810b06ae0d7a151c2d106ae0c147da4183823a008c151805d03761efc3ce88b511164f744888855108620bc0eb83490cf217645b2818308de236cabc8f2d07e23e421a4c79d11164f7441781bb0f7e075c9ee8843039e1c8c7c887a11f850476011805d023a0d221b3cd050a66126c23289b486931a04188879d021606ec445882f0f7e0d241adc75d053e3d1a1a4c1d71e66078caa9825e83af058c5f2839f01710476011805d023a305c9ee8823048e) (ReplayFast.packedGroup 6 0x24c15280bd0b421414088408d84d6013c91b814f011a4962135c04f04d6053c1e5c32d25990d2e2b9807684d7053c027826b011b189c2f1808c84d74184135916a83b357a42b9959a829f0d2c0a781d88697013c0a783cb256e0d2c2ee83d3258a4b24312853308ca40f41f883ce87a740f4aeb92cb08de0f4678a92c88697053c02783cb06964b221e7c5af06d50d2e96392b7069640f21e5c04f029e4b2417992cb036a02bc412945922890d562378730857f1194398426d8bc60d520a7c04f029e178c92991d90c4a066a0a7c04f029e09b42f186730b8e25dc15f85370a661a743a382ab079d0afe82b930f0c4a0afa136c04f04d90a5e1e08537048b0a5c299414f809e1c64122868705e6178c1e5920d0c4a053a1e7d4d7044a45943128b4f0ef90f2e4bb82bb03fa535c1129164829f47ec806814f24190c0602480b085e7178c4a04245809e178c1228301241d09160fe824484db25dc13682f3241d09b615d81fd04da4c7a122c2bb048a4c7a140c22908e63adca3f8bf70502093424d809d012e467a1e4c2291a3903ee2ee80fa878f460c1359078878b4e2459c43c380324b74a2c914a8783178cada418d831a02ba1dec2bb07790efeae880ae877b2a9410543b98b8a05b631380b281a30e9c0b680d0876f189c8d443b597aa48521d7c1b3069d0e965de844e872b4b3c95c92d11c8e40fa1c9cfe50eb2447a1c8c3ef2a350e3e386919887130e7c094c12926ce0e24a838b6c871b51946e4819487070e7c16f4279849a143211ac23528e5040e13c810305a10dfe26b860a86f30b0c7244377809230740dd43758c4a0782173c2e71a890dce29081c886e3042c0dc88430f6503360b580cc86df00241b6862524650db61ad800886bf11c4581435d947a44ca032d46500ca06521adc02319f5014e1d3805285ff49dc16091e281730e9c0b580b91919014e0298c8c85d30e9c56c42df83562b649bf82de824f06cc093427f844a0bfa064c3f10191053e0d9818d0e0e0fc443f88f90f9a18fc01a836b08e20ba2064c1cf0372053c13f85f101910afe2e082be86ab042c38341a5839e06920d4c1b303510946120954f04a10d4e0e78b50869f31d40c7434b8c4a2ffa19ac335293d0d2623285328673061409d417588fa3c5204ac17501290cd69e0882e8667189c15f432d8c4e0022190c2c100890c46160824a861f096c45d4305a12608a488742f9827a57fc09f42ef822a542c10d843485c304cc150d3d104210256725809483a7047c0e982a08463215442182bd035208240d6823083d712040f541f38efe07ca14fc361053d0a5e240833480fb01f414b405d8cf20172169c5e7061d046e2af811a81cb179c07242d18bce2ff2166c1250045076e31281da83e7177c0f942bf831a063a01dc68100750a7e2c486b908e24b4a14cc33725790a3608581e5033e3562141c28300110a1e17c8ca485070a7c0ce879884db089c3334247895a12bc8da422188f23d3a101c4791f5502ee08580ba83ff0afcb06417f88f23e520afc15d042104be238822a823b11e47da410d8efe177c361829481871dfc33c84db0e8615543b840898a3a146421084f32971021e09793b11a5101160e7824a807753d410b403782ca536a011c03702be19fc29b802308c6118427f80450076475a022c15f0046401429b867f08c2119478a91de806f09b40af867f0a6e022401b826d0472057c33f85370046118c02290b52496073c26b8221232500de0af8087006e19fc29b808988c6118424d811d03d1021e0118037008a42d40e7810b1086091a022c35702bd00de0af867f0a6e00dc061815f006e008c29b867f246e5194240803b890a047401d4037804600dc92080450046057c29b901f216e48dc92881cf032a519423284ff01123dec89480cf032208443f1815d00e60274086404582be14dc01180870bd60114920901f246e519423283d51e2a20da0b1c16b2791057e011808703fd043e02483a702d602c676c81aa806f021c0224023810e008c01b80b10a6e19fc08790a508c61184242816309fe00ea087c67f0a6e073c0af900b08c611840b1849b051a13fc806864102fe100414c810f06a5030e061828d02c6116a0f4c60d0c8100de0118087006e0d5c058d00f02be42a201bc03703d2080c0584037850600dc0f4c045214d00de01b80b1808a403201bc1e9006e06cc0588045241502c629b8a9901610a0e0229208818318948ef4087810e030485080870182073c802828319b2210c3ac91de8507021c060804f23b102be312818e810f03040438fcf039e08440858165105e210c808825f0e4602bc5b2901704b605e48044087810e03040d982030216208c9d790ab15320bcc8574087818206cc0af90a30d02021c856415f8216210c41781b30e32073c108825f0346057c12682ab03c6507c14142038366042c0e7882f1086052c0d1820303c907a602791f483c306e416640c1888e0302063c04f23290306063802327ba20bc42188550472078406382bb0416093401180c106c229fc0e7815d067249bc33c953f08f20b5460081e903623dfa0f4c5df0efe19e45608d410b6e0a1a060c0c70576008c168879d27ba08e444588550416093406081e9216a430416990ba83d34f74421879d11164f5c31281e9248e1e74445926505a70b843a941e9a496))) (q (ReplayFast.packedGroup 6 0x166027804d00320164047c32d26290166027868100b10136047804d006600640aa95ed024e0584072922882c311bc9d58cc70c4a03949a74127824e57b40b091d30cee0b248e8416184e20394156832b046a4d420aac4ad05b612b4093879d065a08ac56c8337111622d41ce839f02aa09ac33b817b1f920b949a34127895e000445a8f1702c2049c33e86772c1e1132093c12704d5058600088b51e2e05cca8a832d04d611c433b9186811f0134019808f003104861969212811f023c0b0846f009e0cb4abc822b237e0fac24d82ad0242308a0b0c04f065a0582047d5ed009e058404780e526510586991818d264d0136019801902c201320b9c00911ca1894047886882c31a042f193fb024e0004164888b116a05542f1803d2b0a473a0aac4ad07c2064a093c0010592222c45a8089976a3c5c4344087895e08ac3968ad90e4e11ac2338399080a546a026c5e3007a013c0268681059246f2026c04f0d02000416488b5009a013cac2868100df0b24990404dab1a5452023c5212769010616081fc8067013400c803300820cb497c40418d020b249794033809a010400c8033008e039487340478032011c19690e8808f36b46d890a50bc600f484b872d183e3bdc0448be680670064019804d2b0a19f413982190556580410d8087199a0552019c04d00820064019803582ae0022019c5e327f600f412388b10a2a06449d4844d03564e3c3e2872715b210041cb83e907d60cdc0538127036655fc0f1803500660574037804700423d5207dc3a3061650c2068c04304d50136068804d02c101f6196933d005300a4189404d8562178c00c817306460134025817d1b4a09c47fe80fb2385012e2f1803d00950136158832300f20f74025c2810bc61a04082826503a60d1c162952705ee01f4352852f009a012c24994e30b62007a13fc21b0556021a0b0c04101a200640b083dc836b4cd499c81b505ae45ca0b0c5e327f65614a1f868105923ec49959335282a042c15740d1808203441588019064609fc31082d10bc6041413281d302c2549a13fc2b100320c8c2f183430012053c13f8cd90566208c138872f02b10d0e2f1819b020a09940e983432a4d034602080d105e7039400c4087836a021a159c6270c4a4742068c5e30566034400c943f05a321cc40240d180320a04004862522023d2c88480d1220d0ace40280190bc60acc2e5943f0c4e189415ac29b269d0ace00c828105661894313934f26860e4c0688fc48567189414085e327f600f415991cb1ece473c06891cc856718942578c1f0392100428a83e9020a029c1f5824d024e07c47b942818cee0f5a13fc4af00023bdc45a83971daa11941f1837b043a07c2136c2710e05098e256825583e2093408241fd8962509a0cdc04327f5063633b82c882ab092c14581cb02a90106027804101eb0cb4af98008817b189caf9408d84e202f2020c0190d02013c04680f90081023634082c925d101062f1804f007a561434082f300820166164930e80831a0402082c9262d010634082c926424c7c8de805922c9006604680192926006402081ea81b321fc44580f48083023402083570032178c0c691d7033618949234041811a00640c681fd04aa010466c8a3124b9010602080c1198d0106aeb804119b2000442a826d01b21a8cb0a40d981b2098a136d5d70bfa318c66342639f060c3493940d9916a222c06c84ad1a5e3e0212accd91462491a0fec009011a0064191818d01821894923926524ba0e740208c63108a0e1c56c83eb0802126c25680a10d521894937418d83fa0a5c0c681fd803207ae67d8008831b006404682f319b221540c6925f225635148ed418d811a00640c68fe7222e0aec1ba912e831b336442a82f3028206340c893a90fc647846f784731d6e3924114947f17ee0934104849b093a0acc3a9828104c5063615d8d45204e0dd4936406b895a217454f806b2a3255141d183a108da10149f441578c4e1894982414f8c4e189483c4019829e006413f8cc70c4a43520a7c3c30032433484283bf21c505163139150822f57dcb05836881f718940c6401981f6045c0468d3b0002336449088231086178c82180192afe05740ab81590396093412a81a307a60aac33f85370e92524426d877309361b3c96f40fb811a0f0c08b8145066e3364000882310aa21fc2f18adb157a08948bf80fb22ee0e740a7836906920f1a0a2c33719b2208c42a85e315b64c0433a85c7198a08940f5411784fe0f0c046811707ca002208bc29919b200040dd88231086247c44588b50fce09b4751904300320024abf862702ba178c0ab8159039609340d191f9028a0ad48d382d125be12b408b95192bee1b3c28e85190806119cae641eba23207f48ac416f890a14dc682816f03d50f0e13f83c3052e0f9a1e1c27f079e0f0a1f3c3d300110f0e13f800907860f9631292d087874f744118001015e0f0a0ccc3d308f2066431292de87c71894313922687271894313934c860718949a5427f811a3364411884310aa178c13f8303025605740ab8159039609349bd839287bf189c82343dd800205f40c743db8cea0f5e2e7826a87a7189c31292e0879f0024313862505e64b82157c8ef055d0c361cf82a4855f0e9c18642a5855e24f2135c5e30b8d076e0ed9216829f189c09641119f7e0e7c97f40bd82b6) (q (ReplayFast.packedGroup 6 0xa5c02080292142013c85b90c10066006434190bd0c4a178c2bc909506c2430c160826b0c3a39542c681e1074e034479f404180660104179801a808300642f18579006600a4020919b18c6462c14b91a1058207847fc4041803213f40278029052200cc00c8029052e178c2bc8cfb050204c49b1804124ee478c17f926f24e62d4402c826080831a0c30e826b050204b441f818b0fd212d402591e123ba087413b40338052006401982f3008242e4021804d2185010e014804100320bcc01990b9009e42dc85090c10bc615e484a84b50d0642d431382c1285242ec1c4824b01e63cfa020c0330052010415c80190052010402180c70bc615e2021c043006600a402082b88087010417980290032013c03c85e323b2013492c8627058201aa020c2f3006600a400c80412486178c2bc91930d06492c8eb804d249a189c0c784f70fda20fc02540418052178c17980330032010c0239197055a00f41389263065608d492f829326fe44ac2b58bef0081011e2f1857923161a0c02691a10c4e0b041c4812904963d841ce81cb071d010e01482f30032010c026868300f2178c02380010376222c3f3804b24ee0bfc313806b862208dc02cc1cb0a2a021a025c5e30f2a348c200824d0432071cafd8541059d011e8f191e5096a189ca14818f071247749e78f690e1a477c0e587592009010e01482f30066498425a91db15b207c41cf839d049a01067be961524b500ce00c80e50052006401990c1216a42840219095008e1a04020817304d5011e0148033218242d48508043212a12c4af890c28087178c0148019007a09c486187750c4e011c33b90be808300a413a40338bc600a400c8033249601048f18043233e012c9fd879d198e222c45a86250111012e1b992768087178c156803d04e249dc18a8627046a010a020c04f24ad00ce223801b0052012c020803300d600a400c84ad00b201bc2918627231650a4138961523b901be8d0827107625854935406b895a016403585230c4e037c7b4406b8d6e3e1202cd1d70a464932019c0410096006c014872d0066475c290924c808300a402780410097013c00d85e30052006401e8df30096464c097911280970064014801b0096178c9fd817304c6475a025c04f0bc600f46f991d904aa465200dc029003642e48608275095a012c01490c30c4e006414090bf04ea12b45dc9080809700a400c827506c2178c9fd9421009650fc72a90bd1e7e4f849b3827a803700a400d9261009e00a400c924f00b2498c124925c80b3178c01e9421009650fc92e91971efa496c13d84b5013d006e027801b0052006492b85e3050249cc937806b233e09c40ad8059205101ae1bc913280b3072c1974041865a496200dc0410bc6006400d85cb27f60ac4027802900f901062f180190036172c9fd804f00520a6c020401b809e00a400c805900d6021400c85e300520a04046806f04e2219c0ac815b0036024a046c02919f5021600c8029009e016403585e30052006403eccfb011a01be8ca918b08b24682035c3610bc61c649fd803d233a318c8ca8e03233213dc19e883f123a01aa020d1d90082496202cc059005207aa02cc04f0bc6006401486810e6e00a400c8775049a00240f880c08087492c93b91e3008e49ca014c019005213f403780190052010c439805880df0064026802880b31884098814d26c64e3c02c8fcf0f663f8a021c019005213f400c80290086178c2bc804d010901660d982f10351010e00c802900b201f40268043093612d40ca85150d0603dc11b82c905824d3a021c04d012201bc341826b01de02cc02140ef8d0603ba07bc2c9244903be09682a7107e0b8c900409180de0f8a03ec01900521a0c2f18059052e09ac1ed85cb00fa024424d84b5191206540b885310822143472c865b039603bc12582ab0bfe086c16080ff024503be9a7832f20fd024600c802900b2178c341829707b609ac2e5807d0052006414b868300de03fc0e8407d8c4e18941f18393269e4d0c07784b500f9021e02781950fa60e32042c2b3001101f613c842280df1a0c0f8824d273618540e3821b059e0a2c18c815d02a50166014801900b2021c38c806f04e60214027807d241901be341804f00dd021e027808704e656140429322810f013c0269328810b4e6c13f861480b3006401480590d06013c03e92130c4e0a9c906407d8d0609ac02782c926460b0431383af014d016635f804d8bc615e402785370a66341414b838d2b7e13fc2cf85a3012100ce19684ad010a000401989210f161e3c3644033895a072460f83271dee021c115851d0a32100c3f3839b073e03bc2388c86805300cc00c804d00b200a407290fc8053013c87585e300fa43dc1ce8029213609c4156832b007a08d4080407d8bc637dc87d90f90c5a422202cc04d003203dc02c85e301ca471c136933480b30064019804d00b203dc2f180e500fa37dc0da407d820a4cbc1ce807c824f0cb499e41058d025614164933482030404313833320c6419c7fe839d03ce09c49be4101a3924cc499d906b04e20e7437a81b302b20574080812a81ef0064019804d00b20f742f1803d01ee1a0416491c281ef178c08284b52842178c126826503e2049c0cd81d3036644741a382d701ee4862093ce451c82178c9fd87191ede37e4440883f271e0ed42f581db2801) (ReplayFast.packedGroup 6 0x450c81d92bf05ea433402480f716ca4b043d183d52571009e086812d001a0394013807d8cfe05bc299402788f204c403e802704b60c3c06581ad2112039c6044027a122009c8c0407d80fa4582098c479021620bc42a82ef026235149128027216104c6098830305c104c623c910c81cb042c41781ab0f7a000444580e5026208a48a99085017207fc8ab8b6522b904c61658115057611e490240e5a40608e4072412d87ce043408588550012189c31281118726460c6a283e2821b013c088812d026212cc339804b0266043481f4133809600040cc8008826304b41f3412fa19e434414d90d8825b04440968141018a0cdc339812f05760b2c10d8eaf1d4e53f40fa834501f2065a097caa1244904b6088812d0c4a042c06282311aaa2a84914412d825a031431382d5269d04b6170810b0462442a088c00d0532044466c882f10aa002404f8aa1018d04463dd92e9209206e414391fa821f175c425410d81f24b3c08790d081ef4aec3ec816280a3126c02840ef95424ca204cd2f92bee4c2a006c00d0ba2173404c804f0162029c7988f291e723cd4312847d16dd02c605888050f3a189443f8f591f7215ac7e040b19eae3ea40ba8fa68133013c009800c812f3fac82e959d20b1004e2e885c306c2049466380010c4a222c43f8013073e37e41b4849b08ca117c2dc4013906e4594ace931e801b00340098099012e004c006804f0153080c0ff8f448133013c7c64097801a004c027832d1f59004e0068013009e012e00080af2591004e0278013001a012c04c809720ad026629b900d041e08e47fd837f20bd012e009800d0096025e23c807c8097042c4178479012e56d41ea804b02d6077404c404b83561f8402583291d86458a04bc47910aa20bc8b0931304b6077475b804b88f2012c1ea920b04724c6a025d30d15324c42009c00d0026012c027903c8097013c015d06103f63f5a009c00d0026013c1e54013809e004c0dd810b26ae215419880090c4e027c9944013811e00ac04b80130c4e4ca411c81ff214d004e009804b21e9025e0048aa101dd004e00088b52a9211c4226856703561f8442c887f021624e442a82bd2aee004c28b8209069e1cac12b824f07520eac11181af10e100ae196916a801b025c00680a9005502b61ea8f70815302a452480af1f2102a633f879d015208e41ea8479001e3ef2054c67f07aa03647b84097801a0d9c015400d801a00ac40286271f2e0cc40858fcb105e215404f400d80560034663862707be406411c833120fd00361cf802b100a189c04b833127824b8c56c882f096a0edc86d800d04bd025e06b8627073e111c3ce810b0eda2b645ac887f105e215424d856f07da0fbc1b4948508ca13ac22f84bb0cf622f47908f2510d900ae01580a9012e3e3c000810b10aa20bc0c784791f6a027e12d93950342052a04bc0a90056201431280b106be0e741cd83991e6e11c43ce810b032201a445a88550fc60fbc76a95f7089a05fc24d84a7012e027c7ba409790b20aec067939f041601cc10f824d013a02b404b87f31a722342058cf5308f2042c0588f5c815300ac054880501ee043481f847920d208e4807410d873e06ec3ce876d15b221149ab887f083e0fbc5f7836908ee0f942b7810b10aa035ca4284bb118222fc453840b021e0944779800d038503de8a38479021645cc058c82f10aa5212054c02b100a0e7c1af806d08f23fd42568ad880db0e7c1af862503762b643df84ad00da0aa423c909080db45dc5b29180805702a4015841b25a900ae05488050c4e035c7db839f01ee43fa009c2bd0596042c42a81bb0f7e0af4abb824b069e050c00980b100da00ac1b240a981522014313810c8153201431380a9025a08a4313836106be0e741cf81111eee3f2411c8c171f9504b68928f5f04720e7c8c482a51542461a054c627015204360a2810d1f2d02a631380a9021a04ae7bb812385760b2a054d125078a02a2086c39f06bd04163f1939e820321cc313862507c60cc43d0934e81ff0c1c10b409381264d0a07bc1cf19b207ec56c882f20d64724006814a81e706440d382bd1a9903be1c98cef0c4a189c0278fc50c4e03bc18690f481df11bc313800103fe55e445a887f122634bc227893d113613b42b3853f07520e7c77686ac81db4b7482282a321ad0326963903d219e032496440e588f24c1a070c3952589037e10d80d199920842063c625260503069d290cd05464ef2059c6252749027e7b885cd08f1026610890f281270a7470640918cf2177c353408d82920144413849b11aa060a044c295021a3a82043c77f0b8219e408581bb105e21541b1815d010e052c126805d1a8204dc1a683450389021e0ae81cb02860a5408682071d42389203dc13d027601ec46681f9052902160dd935705dd01f603e825b04a101f67748ee521e63eac82f82a102cd01e688480cb21f101be91280cb242d01ae0ae830080b3081417090a6809b0b848674027839e189409993d1004d012e99482892599011e3fa801880871894a464041901e0062014c125005100fe2ef81ee802303842b5400f94920362006c49b049a06ac3de81a727e2012400683810022003c0a1809d013200fa006c24d03561ef4024837704ba050c0769607001900ce00c836e80371a0c07c40198066006402080e50035010600c84fd0066)))) (q (q (ReplayFast.packedGroup 6 0xfc0d387e3072e1f240128070807f064456c87e30936021a003c043009e001c01f8f6d00a2005c9074051809e446c8fd847d00f2482c0418341049a484402e8c0c807f010c003803f00a20d9c0528f7080a317ac2e68367015900fe7b5803f002e480a01fc68700f247fc1d3816b007e4814a7888ef11e220fc3e093cb0172429201fc07928be02341268090800f010c0288007007e013c085882f00f2017c2cb823b049a17fca4f82ab20b20dd498b405f809e4c640d890f0807f013c00b8fa8800f010c028805f1d92013c3438085012e01e48b1800706920d02003c04f22c645a400384c3007e093419a40978d0e013c092800108fa064443f87310fc601e404b8f152b3620dc04f408580be1a1c0278f3100f202c202fc04f1f32042c417807925ce06c486e405180860214028838300bd02ae0529178815301e4837405f8d06000403c80d9002e3eea028c085008602a402f915b0b2e1744126807908f2455c05583a702d601440ca405f8216064441787e300f2017c043849b05d2005c97e405fa0a2413402f85968153005c7cf40a58a6e019204fc21b00fd02160428042810f033c644819508ca145403b810904d10216343807d8d0614dc682949709360d640f440798b9a05e2021c04f00f2048403c807d009e021483093270476042c2ff88430556010c99140858d06013c0a08087013e02148b3409f8582189c100812502160644125834f105e1f8c0e681cf035a027c0678269036e046428a851f032a519424d8465047e01cc03b8107014a08bc408409f809e41742cb94dd0271021e341804f1f5202162cb85d1047617fc18b82cf068e0d1417684ab0766065a03ec07d009e0cb4830916b08fa3c54991407d809e02a203dc04f01e901e601a8001100a02bc31382df073e3f12037c74d037a0a4a02cc189085a21d2015c37d06f60f340c04027809e009c0ff80090c4a08e48564027804e17342e885d3024a0cb4004862500561e740c8887f27120164037811080b30164846406f834e4d8c31281cf0422057403782bb024638640d1406f8b9a1744043922480b34404871856b2b5d00ae8b2920d05ce4c7a013c04f00b2009c03d8625009601f4037802b08f201e203ec07b0c4a483401590ee80f7009c02c880500f501be23c806e80f7042c0428d5508f2484202cc0590c4a189c0138085244e189c015812322222a841824059900a0cb41029212805701641084027809e032c01580270322042c9c4882f013e11e406340278056009c03d80cb00fa034433f83310f3a06440859389105e027c06c907081a306440859389105e027c23c90711fea031483440cb900a009a03dc027005601f403d867f03224e24085882f290a1e7419880cb001e0aec16580df2209032e06c922080f706449c4810b105e52140dd807b05760b2c10d813d02ba08441b1909121fa4414062c39d06bd01ee40281912712042c41794850282031410481a105b2057403d921b24420e741af9122818b086c06881912712042c4179485034e1f243ce88f110fe086c09e813f02ba06b4abe80c5073a33dc1d8838706d217ec1f683ef09d615bc3c78ad7051d03160dd8363220901f6006802b1532014a02cc15d0576538416540278056009c085882f03224e2402c82bb0012027c0d0814b028e09340ae813d00ba484202cc19127120b2c9ca821b027a0574108847921e5009e00695350436000408a80af004e4c82015c02b01ba00040579078805700ac02c80dd0322042c9c4882f290a0cc4985405981ae111c02c879d01ba06440d3810b10fe23c405793890f9220bca42807d26860e7467b83b1070e0da41f683ef09d615bc25d88c1114e312c205821102ba05a409d8665035a17d4abe878f0e9d01f6006810f00a501660808058805701f401590550c4e0af40d28fd4805701f4006802b01ba1e748358ff7116a21fc23895f720fe009c683907280fb01f4054879d0356042c06e88b512261f84417885525f2457ca42930b15424c24004822908e6547ca3f86971a8a18941658077094e1be406a4027804e014a054c32d25dd01f603e80a9018a032c3ce810b01ba22d443f885501ca0e7470686df06d1039665f93471e163c3c8be8b03089e11341b584751a8a0e64253839081970cb4993916b045203ac16540c580a60032054c0cb01521e74062887f01ba03941ce836908e22a848c440e595424d2206ec62701e502a619680a881970034a9a8027043603143d782ca815303bc0ff90f480fb003403e8053065a4c548ba933100224cea03ec0c51542049a029c87501ba54d2013c18910ea1c146bd8763038900360278027001a014c7c585d31f1a01f4054804b1f1d02a62e9829b02fd01f601380531f1a106c7cb4053804e003402985d3066e3e72029c053004e0034054804b00f902a60298027001a01f402780e50152032c08682bb0596086c753815f0441043623c8f7481cb06ec9ab82ef023901f60dd810b26ae2154a4284791f41014e013800d00a6042c41782ef00fa3d7c7e580e515423f22072c229025501f6313823080a73cbc7d18627057a0d3c0dc8f9c809712cc03e4027809e009c00685d3024a1704000810b0012222c478882f0f7618940298c00804f013c086812d004e039403e804b0263000400480f783320f92072c027025a04340068141256e) (q (ReplayFast.packedGroup 6 0x9a012c1870479002e1fd800b005500862e9804a800f000c0138003000e006e19b914a800f001c2e68003003600241e9804f0c4a03b496492d708fa0e74ae2835f09363414968401b8ba6000c09280c0800f000c01380070006452c001862505c2420a003c003004e001a009c04f0179001e001800700260a7c00d804f07a240f200dc01300060034003805300120f94312960906bd004e0038003009e004c81e92c9259606e423e957b23e9004e001800d000e014c00483d30c4a19fc008c00f25ad001e00380030532000c006804300224b24312804c8023000c0984007809e000c00392bd1a764ada003c04b00060f9a002c4792605000e00b8025000a008403c801b009e000c09280070022002431285b9002645949d3918122fe251c8bb4013809e18940928013003f1c640009579035622d443f83eb0fc25524226836910b214542b3853f072e13b421380a707d2104400f809d00e6033c727951a8027189406387bb0f461e5a008c01b004201e402780030012189406d80e726564ccc00892f2800f0094002801b004201e40278003001218942dc80450376001c053801301610096002801b004201e40278003028200ec01f80350436002431285b9004a46048ac9165147a45da012c01b0c4a000c2dc8005004201e40278625004a015c3dd905b241a4c5c0ec931e80af12b41154025a0ee0094912403f8076001401080790036013c001891b0c4a16e40348045007e06ea022d5fd0f763e9c98b8341263d00fe312800700da02c201dc021000a006c0018141007600d410d8067066e16e201dc003004201e4027805d000b006c0108079009e1a040a0877f04a600ec7648057007e08540f982670822011405a806100420f643408215049a000c24a80090c4a16e40dd824126ae001412f8f4a8037013c2e981c100360194037862522ca0a6c8c0406f803601942e981c1004201e402781410c4a01f401a821b00fe01bcafe920d262e4c7c067847306964da203fd0770536416a03ec6250ba60504034807d04363abc75382f9068a53f203ec06f241a4c7c03dc473004901be14d81ab060648943f08e3080d33cdc83a907720da033482d40659236006e01085d3038201e434080030282006c0328035043653d43c0802b08ca019e00480e700be0094312906480cb013c02e401b8006013c01080790ba6070415582c7058a006c119811f00ba0ce40d68009034e4d8c31281a3039e43e202ec00900ba036a02fc625242d0176312932b266a0c747d84057858e09bca0f4045823e061409b8d15011100fe119803e806b1a0401a813f027a53f412c833b14c6084a01fc0c3041a0242010c017009e0084022803f065a0172010c045065a00fc02b80210b9a00240ab86250726024c05e4021800607040d5819126fe4ea402f954908e21454032821102ba01a41b4813b07d60e5c1f480210822223a032d11121ea1e8c8874057809e015a031c4711e29017e98492ef08e6026202bc03f065a011402b805da30e3fdc8af846f1e2a460a02bc32d008a000443f818f02ae0e4c31280bd17de3f12022c5d3065a00fc0e085d3008a189415a80bc808b174c17090f505364442021c5d3016e0eeca35808b0cc2142c0fb8062807f000c1ee40358466373200dceaf04b23a9a003d2fb260616947ce4003800e174c025801b000e174c03f821b0d060b742328017009e000c9079167004a4172001c01b000e174c03f821b0d060b74232804f0006484c037920c8037001c2e9804b00360f8c402401b800e174c02580070ba601fc10d868305ba119400b8003006a000c00b801b1fe60dc48bf401b8d06011400340038d06001c2e982dd00fe086c232803f0006460c31280f90382010a001c6830ba60b7403f821b08ca00940a7801b20e6000c0e0907e807f1a0c00385d305ba119403f821b00de015c31380f9038200fa02bc683008b174c16e846500fe086c012814f0011010e8be8003231100fe8bb8003230100d68c3907d004b04140c84007809e001c012900d214e0a8c9064025800e005c3418025006a14dc6828065292e126c1ac83e908020e2c03c888b2156487c3128056806b001c012803f07c61a0c0338129073a42aa012d00b214a0a8c9004007802e013c003802525d6417401a93270a66119478a931e806b189c160804521e100960278007004a00d40218feb0a66119478a916480870094021847d002e013c09281911e2a1f8c3ff891d2b36021c10d849b0bfe4e6c03f82ab049a20dc9d68c930ed6145458693208087013c3418fd70216075c312905a806b001c03d4025809e412486e81cf065e4ba2003c007002e00d4012805d008601e40554043802e1a0c16f800103220e7444587e3008602a202ec007006a009400b868320a2456c000819111161f8c021c08709360e2c20085370c820d64a4b4025802e1a0c0218025230e189c190908e804b1a0c00b805d0002042c06c8843004a4d1c1a99102804b54d40c488750436009202ed07d0002189c16080d9069e181c8374043a612189c08581d721c900d601a801700f900d63418035007e010c02e805f00e3189cafa405f8d0604a4033839d2115017600094870322222c1f587e30ffe566c043821b093617fc1c582ab00a310041a893ac8087000406c832d20e500fe2e68683076500960d680cf0322) (ReplayFast.packedGroup 6 0x4ab4a0785d303be48ca00bc6250c4e4abc223800b12824aac00b85d32466089c00dc1e3014d005e027829b25250046256879d15b21c9c458822b12420e84202851901f500363128627001a009c94392af0a6e0914025400d8c4a003494e86250022189c5db40118a66341424d8011014e14cc682849b08ca571443492a50b9a00cc78d913c802311941ea95c525490036027801a8017005c00185e306de005c008800b001a177c2eb85c1059a0cb4012829b26910096166831b053641fa005c0170016005c2f080030046175c012832d2639009600b85e1000625f40f640178bc2178c2e28017004a4a4c89b8625077e00d2012c337001a178c00885df0b820a6c956401780660094008800d002e177c2f190370b8240d43128080802f003401280110bbe178c2e08037005a0a6c8a0802b002e086c03d92b0806f178c2ef800d002200942e0802d053649fc15d8375255900b62e0829b064900962f085e3066e4a4a008c5e3004a000c01183dc801b00dc008802d0bbe00e4196803b059a059405d92c30b8a003201cc00324960b34196930a806f004401680030bae4914166832d25fd004601685d7006e00ec16680390bc20044016803700760b3404781650b8a17041ce80e3059a05f201bc02d0016010c01b802d0022177c2eb82cd008a0cb49a44045873a2c0c232810b104623bc0224043806e00b400185e10bbe495c166832d265100de01685e10bae010c02682cd0b8a0024313803702ca02ec00692cc809b0024001862700464962021c02d0022178c2568043073a0f849af888108ca4e3c46a804500060dba022ccd502ca086c2fd86f30949010e004802d0bae00fc2568627045611c48be403f8006008a01dc00b005900de0019251059a4c72016c5e3005a00243129286805b00b401b85df0bc600ec19b92ac8077175c2f1803b000202bc952403b895a178c1f09429110e18949d4844d08e244f201bc31f0bc2178c00885c52526189405793cf006e49ec02d902e806f189400b82a7245900d6153927a805b178c01240278c4a4a72012c001015e4a7200dc625252500462f085df0bae178c2e285c10022000c9dd8025003644fc89c91372276450470680fd10f5006e2e085c50bc6175c2ef85e10022009400193bb00364a9c958929f147a4a5200dc5c10b8a178c2eb85df0bc2004401280032776006c94792a125361bd41ce856b16da21dc43d88dd11d617d434886292539006e2e085c50bc6175c2ef85e10022009400193bb004e40bc00d800325224a5c015821b03b20c7a015c5c50b8203fc10a40278006177c2eb85e3004e1e8c95440278006177c2f185c50b82383443d937f275257dc01382932569009e0018e0d10f64ea4afb903711d621fc3f280270006086c114927f01fe3032012c00327764a24945913525024a0c94286f51bde12b445688ab10924d9c48b88d727c2324caa2936907921a447c3824d043649e438d8dcd04264a3409f813d058e090a008c025002200ac01a8037006600ec316822d08fa178482d81910fc655e40f2802d00ed00ee019862d045a177c3d181e320ed00de01a85e306de17842ef85d7059a00dc01cc32d266100de116847d0aea23ec98940358bbe175c2e2803524be4ce49969067059a015499d816d25a500d62f085df0bae11c401a925524e628f4933403588e217842ef85d7006a4d1402b9318806b0b342f085df0b8a031482e9327264a01540b692ca805717842ef85d7005645e48b3918522e244c41ce82cd10ba189c8c3402b8bc2177c2eb85c5005645b4895917322c2059437a839d0bf6028c478821b0b024f2c01b8214805717842ef85d708de00ac894835d225900ae23785df0bc2175c166802b1fde45ec8b1917d095a0ee48a485db16cd00ae23785e10bbe17140b2802b22d223ec01c821b044e093410a914e8057059416685e10b8a1dec05f839d1fd645ac0b69144804b00442eb85df0b8a00948938fe922ae45748ad82cd02ca457c3bd816d2285009600885d7004a492497e831b20a1009600885d70bbe1714012904b24864bc497b82cd00aa4be40b692b8804b178c1b785df0bae08b401281e32099009611682cd08e605942ba955f0f224c2c410938f11d614943908696802317842ef85d70bc6004491691e925024a4494b9295226e40bc11681d88023178c9dd85d70bbe0094816922b00224a22012c025227e44e489d894722810096012839d06d221fc43d87e5275223ac01592b12bee4a7a015c02b2bd2009c81b402b845a0dba013d5e92b3647c2012d1ed25364a9c8199231255237bc1168cb72b35006e93d91e925024a4494b9295226e40bc11481d88023479c78d9134801b0904aa9828a8017000c1b640078c4a189c9a140038006009c00380030035001e015804f0016001c2e880030766003443a81892a6a01640fc8d7b0d35002e00580030022009481e92c52592018c95b4025800e174455080110006002c3ce88b510fe03849c28471022d00460018011207a4b2415190ce8023001c2e88aa1000e1744001800b0f3a04bc07b82e08017002c08780068017000c003800d0016009400892c90c4a0322008c0070ba219d4001803505c218940084035801e434a012c00302824af481d82f5065d002e01286750ba2526c24480210016046c29886b3050a133cae4402b8006))) (q (ReplayFast.packedGroup 5 0x4caa005c0190bc6005c49f801100261894003800d23864ccc00785d31dc64fec15b933525a2002c995400f802200642f18017127e18940069333000e004c979800110fe2fbc073400d8032189415b801b213e006400b800f012a189415b85e3127e004c3138cd9035621549bf801b239a386c8e58e1f234e46447068d45001a46c408991ce8037001c0098191275218942578ef71daa0ba41cb839f08ca04d497d4017803200440be801702ae053c0098007073e21cc2f182a5070e0c041c9840102ba17440df401790e6006400986250c4e001c2e982b7029e09ac9a1801582a20e9c03540118032178c3128627000e212c00880210ba64d34439814f04d60cc402380490d060adc9a7854926861bd400a80e9151d004600380130c4a189c0088157073e005c1598001111621fc56c831306d2126c078934e802f00440ab86250c4e00642f1884b269a15e41e980152b6201c2008c0130c4a001c0088d050936005c17492fa802f001c1b38013802600fc3128007009e4a4c2f18019127e4c7c00b80db00364b2403c93fb262e174c1aa92e88037013c00b80db0c4a004c01f92930bc6006449f931f00364ba42e98ee3056e57f4000931712260f248b2401b809e005c06d8625002600fc94985e3003224fc98f8007054a0eb415b9316802f18940278013007e4a4c00c80070022008429b867f262e1eec15f8460802319fc1848018801f0754a6a832280170e9c1fa40078016000c011800b000633ec31286270022001c007918280230c6c0a7400f800633ec00783d30bae37dc1c9822d03c6053a007c00319f601c4112828c8017002c00785e3003200440bb8ebf02b2093406983e307a60ef40094011801e189c1c2400f801600640278011067e005c3128fb1078219fc2e985cd1f3a003c7dc4017809e004419f800b002e00642e98ee30bc624fc3128fc11f861e8c7ac4017888e013c008833f001600642f1893f00360b0c76a95f70c4a3d9c7e184cb281d004600580190bc624fc027802902ee1abc75f82fd1e22392c0a881590646093404a8041003a047c04e87891a0a005c9b882fb05da1d1c28a8011003628bc1f2937b00bd006e31285b8802f086c17582f70e8e1454008820707ca02cc14f844f11561f849bf807506d245141ce9148802321544598aa501b60e943dd400d895a00441158ad911621c9c234846d074215a4a8d400b801618948f7400b801a005c31286271f124abc89e8a49116a013c9498447001611c4afb92ad003e503a00bc00d088e002c3128627250e4abc4a092ab002e49f49fd85d32466006c116913c802f189431392af088e002c4a092ab002e) (q (ReplayFast.packedGroup 3 0x6740cf83eb00a20dda005c625000244f4001c005000e09f400140058026001c00282830002189481a40058002189481a800380060d6a000c0070026189400c80170016003400085d305a60adc135815102ba0a6c884934120ee0e9c18040018032001c009862500020e9c1cf82b725f500060098001111606ac9bf87bd001a002c00c85e3002e24fc3128ad929b2126c00780c709960012007c00d001600642f18017127e001c49e8103060500362f18017001600f41568011000e004c31292d1001a4bcc1cf805f19b20aec5ac838715b2215410583eb0802126c12680a10135003687c80190ba60adc832826b002a) (ReplayFast.packedGroup 1 0x12002c00280070c4a000400181910ffe06ac3e291ef218e033c024802f0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40868 : (runProg 6 (evenMask 217) (s40868,get4 s40868 0) p40868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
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
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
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
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h85 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s40868 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3447,(R (R Z6927 u70 70) u118 118),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1254,Z4535,(R (R Z7448 u77 77) u118 118),Z1254⟩,⟨Z1977,Z5312,Z1977,Z1977⟩,⟨Z2664,(R Z6234 u77 77),Z2664,Z2664⟩⟩,⟨⟨Z531,Z3642,(R (R Z7039 u71 71) u74 74),Z531⟩,⟨Z1411,Z4817,Z7588,Z1411⟩,⟨Z2164,Z5538,Z2164,Z2164⟩,⟨(R u113 Z2937 113),Z6398,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z746,Z3828,(R (R Z7158 u71 71) u118 118),Z746⟩,⟨Z1572,Z5070,(R Z7760 u118 118),Z1572⟩,⟨(R u112 Z2273 112),Z5834,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3077,Z6646,Z3077,Z3077⟩⟩,⟨⟨Z1024,Z4091,(R (R Z7285 u74 74) u118 118),Z1024⟩,⟨Z1770,Z5200,Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z6078 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u119 Z3251 119),Z6803,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3493,(R Z6952 u70 70),(R (R Z190 u66 66) u67 67)⟩,⟨Z1312,Z4695,(R Z7477 u77 77),Z1312⟩,⟨(R u48 Z2035 48),Z5415,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2680,Z6282,Z2680,Z2680⟩⟩,⟨⟨Z568,Z3680,(R (R Z7068 u71 71) u77 77),Z568⟩,⟨(R u96 Z1451 96),Z4900,Z7616,(R u96 Z1451 96)⟩,⟨Z2193,Z5634,Z2193,Z2193⟩,⟨Z2982,Z6512,Z2982,Z2982⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3857,(R (R Z7199 u74 74) u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5100,(R Z7789 u118 118),(R u96 Z1604 96)⟩,⟨Z2314,(R Z5883 u71 71),Z2314,Z2314⟩,⟨Z3113,Z6709,Z3113,Z3113⟩⟩,⟨⟨(R u21 Z1057 21),Z4183,Z7319,(R u21 Z1057 21)⟩,⟨Z1824,Z5230,Z1824,Z1824⟩,⟨(R u112 Z2473 112),(R Z6114 u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3320,Z6846,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3522,(R Z6986 u70 70),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1354 u74 74),Z4760,Z7522,(R Z1354 u74 74)⟩,⟨(R u112 Z2073 112),Z5439,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2818 119),(R Z6321 u77 77),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z622,Z3721,(R Z7093 u71 71),Z622⟩,⟨(R u21 Z1486 21),Z4935,Z7695,(R u21 Z1486 21)⟩,⟨Z2217,Z5713,Z2217,Z2217⟩,⟨Z3005,(R Z6550 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z936,Z3876,(R Z7225 u74 74),Z936⟩,⟨(R u96 Z1646 96),Z5133,(R Z7835 u118 118),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),Z5988,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3152 u117 117),(R Z6737 u71 71),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4271,Z7377,(R (R Z1143 u85 85) u118 118)⟩,⟨Z1852,Z5259,Z1852,Z1852⟩,⟨(R u113 Z2506 113),(R (R Z6152 u71 71) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,(R Z6875 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3591,(R Z7008 u70 70),(R (R Z401 u70 70) u71 71)⟩,⟨Z1380,Z4789,Z7550,Z1380⟩,⟨(R (R Z2134 u73 73) u97 97),Z5470,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2853,Z6358,Z2853,Z2853⟩⟩,⟨⟨Z697,Z3767,(R Z7131 u71 71),Z697⟩,⟨(R u32 Z1531 32),Z5039,(R Z7726 u118 118),(R u32 Z1531 32)⟩,⟨Z2238,Z5752,Z2238,Z2238⟩,⟨Z3042,Z6590,Z3042,Z3042⟩⟩,⟨⟨Z991,Z4007,(R Z7258 u74 74),Z991⟩,⟨Z1712,Z5167,Z1712,Z1712⟩,⟨(R u112 Z2389 112),(R (R Z6036 u70 70) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3190,Z6765,Z3190,Z3190⟩⟩,⟨⟨(R u32 Z1212 32),Z4363,(R Z7408 u77 77),(R u32 Z1212 32)⟩,⟨(R u101 Z1899 101),Z5283,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6194 u74 74),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3412,(R (R Z6899 u70 70) u71 71),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3455,(R (R Z6935 u70 70) u77 77),Z160⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4551,(R Z7454 u77 77),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2000 u37 37) u55 55),Z5332,(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,⟨Z2668,Z6242,Z2668,Z2668⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3649,(R (R Z7046 u71 71) u74 74),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z4848,Z7594,(R u32 Z1420 32)⟩,⟨Z2170,Z5548,Z2170,Z2170⟩,⟨Z2958,(R Z6430 u118 118),Z2958,Z2958⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z3832,(R (R Z7165 u71 71) u118 118),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1576 32),Z5075,Z7767,(R u32 Z1576 32)⟩,⟨(R u112 Z2280 112),Z5849,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3086,Z6668,Z3086,Z3086⟩⟩,⟨⟨Z1031,Z4135,(R Z7292 u74 74),Z1031⟩,⟨(R (R Z1789 u3 3) u51 51),Z5209,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2435 112),(R (R Z6084 u70 70) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3264,(R Z6813 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z262,Z3500,(R Z6957 u70 70),Z262⟩,⟨Z1317,Z4719,(R Z7488 u77 77),Z1317⟩,⟨(R u48 Z2044 48),Z5422,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2736,Z6292,Z2736,Z2736⟩⟩,⟨⟨Z587,Z3688,(R (R Z7075 u71 71) u77 77),Z587⟩,⟨(R u96 Z1458 96),Z4908,Z7621,(R u96 Z1458 96)⟩,⟨Z2201,Z5652,Z2201,Z2201⟩,⟨Z2987,Z6522,Z2987,Z2987⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z3861,(R Z7206 u74 74),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1608 96),Z5107,Z7796,(R u96 Z1608 96)⟩,⟨(R Z2319 u37 37),(R Z5934 u118 118),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3121,(R (R Z6714 u70 70) u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4211,Z7352,(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1831,Z5236,Z1831,Z1831⟩,⟨(R u112 Z2477 112),(R Z6126 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3324,Z6853,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z354,Z3536,(R Z6992 u70 70),Z354⟩,⟨(R Z1358 u74 74),Z4767,Z7528,(R Z1358 u74 74)⟩,⟨Z2084,Z5448,Z2084,Z2084⟩,⟨(R u119 Z2823 119),(R Z6326 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3738,(R Z7104 u71 71),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1513 u77 77) u85 85),Z4955,(R Z7700 u118 118),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2224,Z5720,Z2224,Z2224⟩,⟨(R (R Z3020 u51 51) u57 57),Z6564,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3880,(R Z7242 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5141,Z7842,(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z5996,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3157 u117 117),(R Z6742 u71 71),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z4307,Z7382,(R (R Z1147 u70 70) u118 118)⟩,⟨Z1857,Z5263,Z1857,Z1857⟩,⟨(R u113 Z2550 113),(R Z6164 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3375,Z6882,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z471,Z3615,(R Z7020 u70 70),Z471⟩,⟨Z1394,Z4802,Z7555,Z1394⟩,⟨Z2139,Z5490,Z2139,Z2139⟩,⟨Z2866,Z6366,Z2866,Z2866⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z3774,(R Z7136 u71 71),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1535 32),Z5058,(R Z7736 u118 118),(R u32 Z1535 32)⟩,⟨Z2242,Z5764,Z2242,Z2242⟩,⟨Z3047,Z6595,Z3047,Z3047⟩⟩,⟨⟨Z996,Z4023,(R Z7263 u74 74),Z996⟩,⟨(R (R Z1736 u2 2) u50 50),Z5181,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2403 48),(R (R Z6044 u70 70) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3205 u118 118),(R Z6779 u77 77),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u32 Z1219 32),Z4407,(R Z7414 u77 77),(R u32 Z1219 32)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5290,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R u113 Z2617 113),(R Z6206 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3427,(R (R Z6907 u70 70) u74 74),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3462,(R (R Z6940 u70 70) u77 77),(R (R Z164 u2 2) u3 3)⟩,⟨Z1293,Z4579,(R Z7459 u77 77),Z1293⟩,⟨(R u119 (R u101 Z2006 101) 119),Z5368,(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨Z2672,Z6258,Z2672,Z2672⟩⟩,⟨⟨Z557,Z3654,(R (R Z7051 u71 71) u74 74),Z557⟩,⟨(R u32 Z1430 32),Z4859,Z7599,(R u32 Z1430 32)⟩,⟨(R Z2184 u74 74),Z5582,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6446,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z775 u71 71),Z3848,(R Z7172 u71 71),(R Z775 u71 71)⟩,⟨(R u32 Z1580 32),Z5089,Z7779,(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),Z5860,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3100,Z6672,Z3100,Z3100⟩⟩,⟨⟨Z1037,Z4151,(R (R Z7302 u77 77) u118 118),Z1037⟩,⟨(R (R Z1814 u67 67) u97 97),Z5215,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2457 48),(R Z6098 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6834 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3506,(R Z6964 u70 70),(R (R Z269 u2 2) u5 5)⟩,⟨Z1333,Z4736,Z7495,Z1333⟩,⟨(R u48 Z2050 48),Z5431,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2744,(R Z6300 u77 77),Z2744,Z2744⟩⟩,⟨⟨Z599,Z3703,(R (R Z7080 u71 71) u77 77),Z599⟩,⟨Z1476,Z4915,Z7630,Z1476⟩,⟨Z2205,Z5692,Z2205,Z2205⟩,⟨Z2991,Z6533,Z2991,Z2991⟩⟩,⟨⟨Z920,Z3866,(R Z7212 u74 74),Z920⟩,⟨(R u32 Z1631 32),Z5117,Z7822,(R u32 Z1631 32)⟩,⟨(R u101 Z2332 101),(R Z5958 u71 71),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3132,(R Z6722 u70 70),Z3132,Z3132⟩⟩,⟨⟨(R u21 Z1099 21),Z4227,(R Z7357 u118 118),(R u21 Z1099 21)⟩,⟨Z1843,Z5242,Z1843,Z1843⟩,⟨(R u112 Z2481 112),(R Z6131 u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3328,(R Z6864 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z366,Z3557,(R Z6998 u70 70),Z366⟩,⟨Z1363,Z4774,Z7533,Z1363⟩,⟨(R (R Z2109 u9 9) u57 57),Z5459,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u119 Z2833 119),(R (R Z6332 u77 77) u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z677,Z3758,(R Z7121 u71 71),Z677⟩,⟨(R (R Z1517 u77 77) u85 85),Z4984,(R Z7713 u118 118),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2228,Z5738,Z2228,Z2228⟩,⟨Z3026,Z6574,Z3026,Z3026⟩⟩,⟨⟨Z980,Z3884,(R Z7247 u74 74),Z980⟩,⟨(R u96 Z1654 96),Z5145,Z7852,(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),(R Z6012 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3166,(R Z6750 u74 74),Z3166,Z3166⟩⟩,⟨⟨(R Z1173 u55 55),Z4331,(R Z7391 u118 118),(R Z1173 u55 55)⟩,⟨Z1863,Z5267,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z6172 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3384,(R (R Z6887 u70 70) u71 71),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3619,(R Z7025 u70 70),(R (R Z480 u2 2) u9 9)⟩,⟨Z1400,Z4807,(R Z7560 u118 118),Z1400⟩,⟨Z2145,Z5496,Z2145,Z2145⟩,⟨(R u113 Z2921 113),Z6378,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z736,Z3800,(R Z7142 u71 71),Z736⟩,⟨(R u96 Z1549 96),Z5062,Z7748,(R u96 Z1549 96)⟩,⟨(R u48 Z2249 48),Z5785,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3051,Z6600,Z3051,Z3051⟩⟩,⟨⟨Z1015,Z4039,(R Z7275 u74 74),Z1015⟩,⟨Z1752,Z5185,Z1752,Z1752⟩,⟨(R u48 Z2407 48),(R Z6052 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3210 u118 118),(R Z6787 u77 77),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u96 Z1235 96),Z4459,(R Z7421 u77 77),(R u96 Z1235 96)⟩,⟨Z1943,Z5303,Z1943,Z1943⟩,⟨Z2647,(R (R Z6214 u74 74) u118 118),Z2647,Z2647⟩,⟨Z3433,(R (R (R Z6912 u70 70) u74 74) u118 118),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3467,(R (R Z6945 u70 70) u77 77),Z186⟩,⟨(R (R Z1306 u73 73) u81 81),Z4627,(R Z7471 u77 77),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u119 (R u101 Z2017 101) 119),Z5395,(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨Z2676,Z6272,Z2676,Z2676⟩⟩,⟨⟨(R Z563 u67 67),Z3672,(R Z7059 u71 71),(R Z563 u67 67)⟩,⟨(R u96 Z1444 96),Z4868,Z7604,(R u96 Z1444 96)⟩,⟨(R Z2188 u74 74),Z5601,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2973,Z6500,Z2973,Z2973⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3853,(R (R Z7192 u74 74) u77 77),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5093,Z7784,(R u96 Z1600 96)⟩,⟨Z2302,Z5869,Z2302,Z2302⟩,⟨Z3105,(R Z6686 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z1041,Z4167,Z7314,Z1041⟩,⟨Z1819,Z5220,Z1819,Z1819⟩,⟨(R u48 Z2462 48),(R Z6106 u71 71),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6839,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z309,Z3515,(R Z6970 u70 70),Z309⟩,⟨Z1340,Z4754,Z7515,Z1340⟩,⟨(R u112 Z2065 112),Z5435,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2754,(R Z6308 u77 77),Z2754,Z2754⟩⟩,⟨⟨(R Z614 u74 74),Z3710,(R Z7088 u71 71),(R Z614 u74 74)⟩,⟨Z1482,Z4931,Z7690,Z1482⟩,⟨Z2211,Z5706,Z2211,Z2211⟩,⟨Z2996,Z6542,Z2996,Z2996⟩⟩,⟨⟨(R Z931 u81 81),Z3871,(R Z7220 u74 74),(R Z931 u81 81)⟩,⟨(R u32 Z1642 32),Z5125,Z7830,(R u32 Z1642 32)⟩,⟨(R Z2344 u77 77),Z5967,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3141,(R Z6728 u70 70),Z3141,Z3141⟩⟩,⟨⟨(R u21 Z1105 21),Z4247,Z7363,(R u21 Z1105 21)⟩,⟨Z1847,Z5247,Z1847,Z1847⟩,⟨(R u112 Z2485 112),(R Z6144 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3337,(R Z6869 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z378,Z3564,(R Z7003 u70 70),Z378⟩,⟨Z1374,Z4780,Z7538,Z1374⟩,⟨Z2121,Z5464,Z2121,Z2121⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6344 u77 77),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z690,Z3762,(R Z7126 u71 71),Z690⟩,⟨(R u32 Z1521 32),Z5005,Z7720,(R u32 Z1521 32)⟩,⟨Z2233,Z5746,Z2233,Z2233⟩,⟨Z3033,Z6580,Z3033,Z3033⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z3983,(R (R Z7252 u74 74) u118 118),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1658 96),Z5152,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),Z6026,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3180,(R (R Z6759 u74 74) u118 118),Z3180,Z3180⟩⟩,⟨⟨Z1201,Z4347,(R Z7402 u77 77),Z1201⟩,⟨Z1867,Z5277,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R Z6178 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3394,(R (R Z6894 u70 70) u71 71),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z512,Z3635,(R (R Z7030 u70 70) u118 118),Z512⟩,⟨Z1406,Z4811,Z7578,Z1406⟩,⟨Z2153,Z5505,Z2153,Z2153⟩,⟨(R u113 Z2930 113),(R Z6384 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z740,Z3817,(R (R Z7153 u71 71) u118 118),Z740⟩,⟨(R u96 Z1559 96),Z5066,Z7753,(R u96 Z1559 96)⟩,⟨(R u48 Z2259 48),Z5813,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3056,Z6632,Z3056,Z3056⟩⟩,⟨⟨Z1019,Z4055,(R Z7280 u74 74),Z1019⟩,⟨(R (R Z1761 u66 66) u97 97),Z5192,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2411 48),(R Z6066 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3234,Z6795,Z3234,Z3234⟩⟩,⟨⟨(R u96 Z1242 96),Z4519,(R (R Z7439 u77 77) u118 118),(R u96 Z1242 96)⟩,⟨Z1950,Z5307,Z1950,Z1950⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6224 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3439,(R Z6918 u70 70),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3451,(R Z6929 u70 70),Z141⟩,⟨Z1255,Z4539,(R Z7450 u77 77),Z1255⟩,⟨Z1984,Z5314,Z1984,Z1984⟩,⟨Z2665,Z6237,Z2665,Z2665⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3644,(R (R Z7042 u71 71) u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z4818,Z7590,(R u32 Z1414 32)⟩,⟨Z2165,Z5540,Z2165,Z2165⟩,⟨(R u113 Z2939 113),Z6400,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z747,Z3829,(R Z7160 u71 71),Z747⟩,⟨(R u32 Z1573 32),Z5071,(R Z7761 u118 118),(R u32 Z1573 32)⟩,⟨(R u112 Z2274 112),Z5841,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3078,Z6648,Z3078,Z3078⟩⟩,⟨⟨Z1025,Z4115,(R (R Z7286 u74 74) u118 118),Z1025⟩,⟨(R Z1786 u51 51),Z5203,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2432 112),(R Z6080 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u119 Z3252 119),Z6804,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3495,(R Z6953 u70 70),(R (R Z191 u66 66) u67 67)⟩,⟨Z1313,Z4699,(R (R Z7480 u77 77) u118 118),Z1313⟩,⟨(R u48 Z2038 48),Z5417,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2686 49),Z6286,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z569,Z3682,(R (R Z7071 u71 71) u77 77),Z569⟩,⟨(R u96 Z1452 96),Z4903,Z7617,(R u96 Z1452 96)⟩,⟨Z2197,Z5636,Z2197,Z2197⟩,⟨Z2983,(R Z6513 u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3858,(R (R Z7200 u74 74) u77 77),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5101,(R Z7790 u118 118),(R u96 Z1605 96)⟩,⟨(R Z2316 u37 37),(R Z5887 u74 74),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3114,Z6710,Z3114,Z3114⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4187,Z7322,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1826,Z5231,Z1826,Z1826⟩,⟨(R u112 Z2474 112),(R Z6115 u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3321,Z6847,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3524,(R (R Z6987 u70 70) u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨Z1355,Z4761,Z7524,Z1355⟩,⟨(R u112 Z2074 112),Z5440,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2820 119),(R Z6322 u77 77),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z628,Z3724,(R Z7094 u71 71),Z628⟩,⟨Z1489,Z4939,Z7696,Z1489⟩,⟨Z2218,Z5714,Z2218,Z2218⟩,⟨Z3006,(R Z6552 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z941,Z3877,(R Z7238 u74 74),Z941⟩,⟨(R u96 Z1647 96),Z5137,(R Z7836 u118 118),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),Z5990,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3153 u117 117),(R Z6738 u71 71),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z4275,(R Z7378 u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z1853,Z5260,Z1853,Z1853⟩,⟨(R u113 Z2508 113),(R Z6158 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,(R Z6876 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3596,(R Z7016 u70 70),(R (R Z403 u70 70) u71 71)⟩,⟨Z1385,Z4791,Z7551,Z1385⟩,⟨(R (R Z2135 u73 73) u97 97),Z5478,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2862 u55 55),Z6360,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z3769,(R (R Z7132 u71 71) u118 118),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1532 32),Z5053,Z7732,(R u32 Z1532 32)⟩,⟨Z2239,Z5757,Z2239,Z2239⟩,⟨Z3044,Z6592,Z3044,Z3044⟩⟩,⟨⟨Z992,Z4011,(R Z7259 u74 74),Z992⟩,⟨Z1723,Z5172,Z1723,Z1723⟩,⟨(R u112 Z2390 112),(R Z6038 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3191,Z6769,Z3191,Z3191⟩⟩,⟨⟨(R u32 Z1215 32),Z4367,(R Z7409 u77 77),(R u32 Z1215 32)⟩,⟨(R u101 (R u69 Z1901 69) 101),Z5287,(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6196 u74 74),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3417,(R (R Z6900 u70 70) u71 71),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3456,(R (R Z6936 u70 70) u77 77),Z161⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4559,(R Z7455 u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2001 u37 37) u55 55),Z5338,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2669,Z6250,Z2669,Z2669⟩⟩,⟨⟨Z544,Z3651,(R (R Z7047 u71 71) u74 74),Z544⟩,⟨(R u32 Z1424 32),Z4852,Z7595,(R u32 Z1424 32)⟩,⟨Z2176,Z5561,Z2176,Z2176⟩,⟨Z2959,(R Z6432 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z3842,(R (R Z7166 u71 71) u118 118),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1577 32),Z5077,Z7768,(R u32 Z1577 32)⟩,⟨(R u112 Z2281 112),Z5850,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3087,Z6669,Z3087,Z3087⟩⟩,⟨⟨Z1034,Z4139,(R Z7293 u77 77),Z1034⟩,⟨(R (R Z1791 u3 3) u51 51),Z5211,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2436 112),(R Z6090 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6829,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z263,Z3501,(R Z6958 u70 70),Z263⟩,⟨Z1325,Z4723,Z7491,Z1325⟩,⟨(R u48 Z2045 48),Z5426,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2737,(R Z6294 u77 77),Z2737,Z2737⟩⟩,⟨⟨Z588,Z3697,(R (R Z7076 u71 71) u77 77),Z588⟩,⟨Z1466,Z4910,(R Z7624 u118 118),Z1466⟩,⟨Z2202,Z5658,Z2202,Z2202⟩,⟨Z2988,Z6528,Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3862,(R Z7208 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1627 32),Z5108,(R Z7818 u118 118),(R u32 Z1627 32)⟩,⟨(R u101 Z2326 101),Z5951,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3127 u57 57),(R (R Z6716 u70 70) u77 77),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4215,Z7353,(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1833,Z5238,Z1833,Z1833⟩,⟨(R u112 Z2478 112),(R Z6128 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3325,Z6854,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z356,Z3542,(R Z6994 u70 70),Z356⟩,⟨(R Z1359 u74 74),Z4769,Z7529,(R Z1359 u74 74)⟩,⟨(R Z2105 u9 9),Z5453,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u119 Z2830 119),(R Z6328 u77 77),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3739,(R Z7106 u71 71),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1514 u85 85),Z4959,Z7702,(R Z1514 u85 85)⟩,⟨Z2225,Z5723,Z2225,Z2225⟩,⟨(R (R Z3021 u51 51) u57 57),Z6566,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3881,(R (R Z7243 u74 74) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5142,(R Z7846 u118 118),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6006,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3158,(R (R Z6743 u71 71) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z1148,Z4315,(R Z7383 u118 118),Z1148⟩,⟨Z1858,Z5264,Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R Z6166 u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3376,Z6883,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z472,Z3616,(R Z7021 u70 70),Z472⟩,⟨Z1397,Z4803,Z7556,Z1397⟩,⟨Z2141,Z5491,Z2141,Z2141⟩,⟨(R u119 Z2873 119),Z6368,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3793,(R Z7138 u71 71),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1546 96),Z5059,Z7738,(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),Z5770,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3048,Z6596,Z3048,Z3048⟩⟩,⟨⟨Z999,Z4027,(R Z7264 u74 74),Z999⟩,⟨(R (R Z1737 u2 2) u50 50),Z5182,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2404 48),(R Z6046 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3206 u118 118),(R Z6783 u77 77),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u32 Z1221 32),Z4411,(R Z7416 u77 77),(R u32 Z1221 32)⟩,⟨Z1924,Z5293,Z1924,Z1924⟩,⟨Z2628,(R Z6208 u74 74),Z2628,Z2628⟩,⟨Z3428,(R (R Z6908 u70 70) u74 74),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3463,(R (R (R Z6941 u70 70) u77 77) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1302 u81 81),Z4583,(R Z7460 u77 77),(R Z1302 u81 81)⟩,⟨(R u119 Z2009 119),Z5380,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2673,Z6266,Z2673,Z2673⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3656,(R (R Z7052 u71 71) u74 74),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z4860,(R Z7600 u118 118),(R u32 Z1431 32)⟩,⟨(R Z2185 u74 74),Z5583,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6448,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z777,Z3849,(R Z7174 u74 74),Z777⟩,⟨(R u32 Z1581 32),Z5090,Z7780,(R u32 Z1581 32)⟩,⟨Z2292,Z5862,Z2292,Z2292⟩,⟨Z3101,(R Z6680 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z1038,Z4155,Z7310,Z1038⟩,⟨(R (R Z1815 u67 67) u97 97),Z5216,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u48 Z2458 48),(R Z6100 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6836,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3510,(R Z6965 u70 70),(R (R Z270 u2 2) u5 5)⟩,⟨Z1335,Z4744,(R Z7496 u118 118),Z1335⟩,⟨(R u112 Z2058 112),Z5432,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2748,(R Z6305 u77 77),Z2748,Z2748⟩⟩,⟨⟨Z600,Z3704,(R Z7084 u71 71),Z600⟩,⟨(R u21 Z1477 21),Z4916,Z7631,(R u21 Z1477 21)⟩,⟨Z2208,Z5697,Z2208,Z2208⟩,⟨Z2993,Z6534,Z2993,Z2993⟩⟩,⟨⟨Z922,Z3868,(R Z7213 u74 74),Z922⟩,⟨(R u32 Z1636 32),Z5120,(R Z7824 u118 118),(R u32 Z1636 32)⟩,⟨Z2333,(R Z5962 u74 74),Z2333,Z2333⟩,⟨Z3134,(R Z6724 u70 70),Z3134,Z3134⟩⟩,⟨⟨(R u21 Z1101 21),Z4231,Z7359,(R u21 Z1101 21)⟩,⟨Z1844,Z5243,Z1844,Z1844⟩,⟨(R u112 Z2482 112),(R Z6132 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3331,Z6866,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z372,Z3559,(R Z6999 u70 70),Z372⟩,⟨Z1369,Z4775,(R Z7534 u118 118),Z1369⟩,⟨Z2110,Z5460,Z2110,Z2110⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6338 u77 77),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z678,Z3759,(R Z7122 u71 71),Z678⟩,⟨(R (R Z1518 u77 77) u85 85),Z4988,Z7715,(R (R Z1518 u77 77) u85 85)⟩,⟨Z2229,Z5743,Z2229,Z2229⟩,⟨Z3028,Z6575,Z3028,Z3028⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z3885,(R Z7248 u74 74),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1655 96),Z5146,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6018,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3167,(R Z6753 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u119 Z1181 119),Z4335,Z7396,(R u119 Z1181 119)⟩,⟨Z1864,Z5269,Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R (R Z6174 u74 74) u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3385,(R (R Z6890 u70 70) u71 71),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3620,(R Z7026 u70 70),(R (R Z481 u2 2) u9 9)⟩,⟨Z1401,Z4808,Z7564,Z1401⟩,⟨Z2146,Z5497,Z2146,Z2146⟩,⟨(R u113 Z2924 113),Z6379,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z737,Z3810,(R Z7143 u71 71),Z737⟩,⟨(R u96 Z1556 96),Z5063,(R Z7749 u118 118),(R u96 Z1556 96)⟩,⟨(R u48 Z2253 48),Z5786,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,Z6629,Z3052,Z3052⟩⟩,⟨⟨Z1016,Z4043,(R Z7276 u74 74),Z1016⟩,⟨Z1755,Z5186,Z1755,Z1755⟩,⟨(R u48 Z2408 48),(R Z6058 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3211,(R (R Z6788 u77 77) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u96 Z1236 96),Z4471,(R Z7434 u77 77),(R u96 Z1236 96)⟩,⟨(R Z1945 u37 37),Z5304,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2648,(R (R Z6216 u74 74) u118 118),Z2648,Z2648⟩,⟨Z3434,(R (R Z6914 u70 70) u74 74),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3488,(R Z6948 u70 70),Z187⟩,⟨Z1307,Z4635,(R Z7472 u77 77),Z1307⟩,⟨(R u119 Z2020 119),Z5401,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2677,(R Z6273 u118 118),Z2677,Z2677⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3675,(R Z7061 u71 71),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z4869,Z7612,(R u96 Z1445 96)⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨Z2976,Z6506,Z2976,Z2976⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3854,(R (R Z7193 u74 74) u77 77),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5095,Z7785,(R u96 Z1601 96)⟩,⟨Z2305,Z5870,Z2305,Z2305⟩,⟨Z3107,(R Z6688 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u21 Z1044 21),Z4171,(R Z7315 u118 118),(R u21 Z1044 21)⟩,⟨Z1820,Z5222,Z1820,Z1820⟩,⟨(R u48 Z2466 48),(R (R Z6110 u71 71) u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3317,Z6841,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z310,Z3517,(R Z6982 u70 70),Z310⟩,⟨Z1342,Z4755,Z7516,Z1342⟩,⟨(R u112 Z2067 112),Z5436,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2756 u50 50),(R Z6310 u77 77),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z616,Z3715,(R Z7089 u71 71),Z616⟩,⟨(R u21 Z1483 21),Z4932,Z7691,(R u21 Z1483 21)⟩,⟨Z2212,Z5707,Z2212,Z2212⟩,⟨Z2997,Z6544,Z2997,Z2997⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z3872,(R Z7221 u74 74),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5127,Z7831,(R u96 Z1643 96)⟩,⟨Z2348,(R Z5970 u77 77),Z2348,Z2348⟩,⟨Z3143,(R Z6729 u70 70),Z3143,Z3143⟩⟩,⟨⟨Z1114,Z4251,Z7364,Z1114⟩,⟨Z1848,Z5253,Z1848,Z1848⟩,⟨(R u112 Z2487 112),(R Z6146 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3339,Z6871,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z379,Z3566,(R (R Z7004 u70 70) u118 118),Z379⟩,⟨Z1375,Z4781,Z7546,Z1375⟩,⟨(R Z2130 u97 97),Z5467,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6346 u77 77),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z692,Z3763,(R Z7127 u71 71),Z692⟩,⟨(R u32 Z1522 32),Z5007,Z7721,(R u32 Z1522 32)⟩,⟨Z2235,Z5748,Z2235,Z2235⟩,⟨Z3035,(R Z6581 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z3991,(R Z7254 u74 74),(R (R Z988 u67 67) u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5158,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2386 112),(R (R Z6030 u70 70) u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3181,(R Z6761 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u32 Z1206 32),Z4351,(R Z7404 u77 77),(R u32 Z1206 32)⟩,⟨Z1868,Z5278,Z1868,Z1868⟩,⟨(R u113 Z2604 113),(R Z6180 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3395,(R (R Z6895 u70 70) u71 71),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z518,Z3637,(R Z7034 u70 70),Z518⟩,⟨Z1407,Z4812,Z7579,Z1407⟩,⟨Z2155,Z5506,Z2155,Z2155⟩,⟨(R u113 Z2933 113),Z6390,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z741,Z3823,(R Z7155 u71 71),Z741⟩,⟨(R u96 Z1560 96),Z5067,(R Z7754 u118 118),(R u96 Z1560 96)⟩,⟨(R u48 Z2260 48),Z5814,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3073,(R Z6636 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z1021,Z4063,(R Z7281 u74 74),Z1021⟩,⟨(R (R Z1762 u66 66) u97 97),Z5193,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),(R Z6068 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3235 u55 55),Z6797,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u96 Z1244 96),Z4523,(R Z7444 u77 77),(R u96 Z1244 96)⟩,⟨(R u101 Z1951 101),Z5308,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6226 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3443,(R Z6923 u70 70),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3452,(R (R Z6932 u70 70) u77 77),Z158⟩,⟨(R (R Z1275 u9 9) u17 17),Z4543,(R Z7451 u77 77),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1995,Z5321,Z1995,Z1995⟩,⟨Z2666,Z6238,Z2666,Z2666⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3645,(R (R Z7043 u71 71) u74 74),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z4821,Z7591,(R u32 Z1418 32)⟩,⟨Z2167,Z5541,Z2167,Z2167⟩,⟨Z2942,Z6414,Z2942,Z2942⟩⟩,⟨⟨Z748,Z3830,(R Z7161 u71 71),Z748⟩,⟨(R u32 Z1574 32),Z5072,(R Z7762 u118 118),(R u32 Z1574 32)⟩,⟨(R u112 Z2275 112),Z5845,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3080,(R Z6656 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z1027,Z4123,(R Z7290 u74 74),Z1027⟩,⟨(R Z1787 u3 3),Z5206,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2433 112),(R (R Z6081 u70 70) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u119 Z3255 119),Z6805,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3496,(R (R Z6954 u70 70) u118 118),(R Z192 u67 67)⟩,⟨Z1315,Z4711,(R (R Z7481 u77 77) u118 118),Z1315⟩,⟨(R u48 Z2039 48),Z5418,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6288,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨Z579,Z3683,(R (R Z7072 u71 71) u77 77),Z579⟩,⟨(R u96 Z1456 96),Z4904,(R Z7618 u118 118),(R u96 Z1456 96)⟩,⟨Z2199,Z5648,Z2199,Z2199⟩,⟨Z2984,(R Z6514 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z883,Z3859,(R (R Z7201 u74 74) u77 77),Z883⟩,⟨(R u96 Z1606 96),Z5104,Z7794,(R u96 Z1606 96)⟩,⟨(R Z2317 u37 37),(R Z5895 u77 77),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3115,Z6711,Z3115,Z3115⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4195,Z7343,(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1827,Z5232,Z1827,Z1827⟩,⟨(R u112 Z2475 112),(R Z6116 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3322,Z6849,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3525,(R Z6989 u70 70),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1356 u74 74),Z4763,Z7525,(R Z1356 u74 74)⟩,⟨(R u112 Z2076 112),Z5441,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2821 119),(R Z6323 u77 77),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z634,Z3733,(R Z7098 u71 71),Z634⟩,⟨Z1499,Z4942,Z7698,Z1499⟩,⟨Z2219,Z5715,Z2219,Z2219⟩,⟨Z3009,Z6558,Z3009,Z3009⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z3878,(R Z7239 u74 74),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z5138,Z7840,(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z5992,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3155 u117 117),(R Z6739 u71 71),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z4299,Z7380,(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z1854,Z5261,Z1854,Z1854⟩,⟨(R u113 Z2512 113),(R Z6160 u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,(R Z6877 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3613,(R (R Z7017 u70 70) u118 118),(R Z404 u71 71)⟩,⟨Z1388,Z4799,(R Z7552 u118 118),Z1388⟩,⟨Z2136,Z5480,Z2136,Z2136⟩,⟨(R Z2864 u55 55),Z6362,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z3771,(R Z7134 u71 71),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1533 32),Z5056,Z7734,(R u32 Z1533 32)⟩,⟨Z2240,Z5759,Z2240,Z2240⟩,⟨Z3045,Z6593,Z3045,Z3045⟩⟩,⟨⟨Z993,Z4015,(R (R Z7260 u74 74) u118 118),Z993⟩,⟨(R Z1734 u2 2),Z5173,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2401,(R Z6040 u70 70),Z2401,Z2401⟩,⟨Z3194,Z6772,Z3194,Z3194⟩⟩,⟨⟨(R u32 Z1216 32),Z4379,(R Z7410 u77 77),(R u32 Z1216 32)⟩,⟨(R u101 (R u69 Z1906 69) 101),Z5288,(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,⟨(R u113 Z2615 113),(R Z6198 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3420,(R (R (R Z6902 u70 70) u74 74) u77 77),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3458,(R (R Z6937 u70 70) u77 77),(R (R Z162 u2 2) u3 3)⟩,⟨Z1281,Z4567,(R (R Z7456 u77 77) u118 118),Z1281⟩,⟨(R Z2002 u55 55),Z5345,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2670,Z6252,Z2670,Z2670⟩⟩,⟨⟨Z545,Z3652,(R (R (R Z7048 u71 71) u74 74) u118 118),Z545⟩,⟨(R u32 Z1425 32),Z4854,Z7596,(R u32 Z1425 32)⟩,⟨Z2179,Z5577,Z2179,Z2179⟩,⟨Z2962,Z6438,Z2962,Z2962⟩⟩,⟨⟨(R Z773 u77 77),Z3843,(R Z7170 u71 71),(R Z773 u77 77)⟩,⟨(R u32 Z1578 32),Z5083,Z7776,(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),Z5852,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3092,Z6670,Z3092,Z3092⟩⟩,⟨⟨Z1035,Z4143,(R Z7297 u77 77),Z1035⟩,⟨Z1796,Z5212,Z1796,Z1796⟩,⟨(R u112 Z2437 112),(R Z6092 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6830,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z267,Z3503,(R Z6961 u70 70),Z267⟩,⟨Z1327,Z4731,Z7492,Z1327⟩,⟨(R u48 Z2047 48),Z5427,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2742,(R Z6296 u77 77),Z2742,Z2742⟩⟩,⟨⟨Z590,Z3699,(R (R (R Z7077 u71 71) u77 77) u118 118),Z590⟩,⟨(R u21 Z1471 21),Z4913,(R Z7625 u118 118),(R u21 Z1471 21)⟩,⟨Z2203,Z5671,Z2203,Z2203⟩,⟨Z2989,Z6530,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3863,(R Z7209 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5110,Z7820,(R u32 Z1628 32)⟩,⟨Z2327,(R Z5954 u70 70),Z2327,Z2327⟩,⟨(R Z3130 u57 57),(R Z6720 u70 70),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1095,Z4219,Z7355,Z1095⟩,⟨Z1834,Z5239,Z1834,Z1834⟩,⟨(R u112 Z2479 112),(R Z6129 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3326,Z6855,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z357,Z3553,(R Z6995 u70 70),Z357⟩,⟨Z1360,Z4771,Z7530,Z1360⟩,⟨(R (R Z2107 u9 9) u57 57),Z5454,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u119 Z2831 119),(R (R Z6330 u77 77) u118 118),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3741,(R Z7118 u71 71),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1515 u77 77),Z4971,Z7704,(R Z1515 u77 77)⟩,⟨Z2226,Z5727,Z2226,Z2226⟩,⟨(R (R Z3023 u51 51) u57 57),Z6568,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z967,Z3882,(R Z7245 u74 74),Z967⟩,⟨(R u96 Z1652 96),Z5143,(R Z7847 u118 118),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6008,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3163,(R Z6745 u71 71),Z3163,Z3163⟩⟩,⟨⟨(R u21 Z1159 21),Z4319,(R Z7389 u118 118),(R u21 Z1159 21)⟩,⟨Z1859,Z5265,Z1859,Z1859⟩,⟨(R u113 Z2552 113),(R Z6168 u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3378,(R (R (R Z6884 u70 70) u71 71) u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z475,Z3617,(R (R Z7022 u70 70) u118 118),Z475⟩,⟨Z1398,Z4805,(R Z7558 u118 118),Z1398⟩,⟨Z2142,Z5492,Z2142,Z2142⟩,⟨(R u119 Z2876 119),Z6374,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z724,Z3794,(R Z7139 u71 71),Z724⟩,⟨(R u96 Z1547 96),Z5060,Z7739,(R u96 Z1547 96)⟩,⟨(R u48 Z2247 48),Z5772,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3049,Z6597,Z3049,Z3049⟩⟩,⟨⟨Z1005,Z4031,(R Z7272 u74 74),Z1005⟩,⟨Z1749,Z5183,Z1749,Z1749⟩,⟨(R u48 Z2405 48),(R Z6048 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3207,(R Z6784 u77 77),Z3207,Z3207⟩⟩,⟨⟨(R u96 Z1229 96),Z4415,(R Z7417 u77 77),(R u96 Z1229 96)⟩,⟨Z1937,Z5296,Z1937,Z1937⟩,⟨Z2645,(R Z6210 u74 74),Z2645,Z2645⟩,⟨Z3430,(R (R Z6910 u70 70) u74 74),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3464,(R (R Z6943 u70 70) u77 77),Z184⟩,⟨(R (R Z1304 u73 73) u81 81),Z4607,(R Z7468 u77 77),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u101 Z2014 101),Z5381,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2674,Z6268,Z2674,Z2674⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3658,(R Z7054 u71 71),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z4861,Z7602,(R u32 Z1432 32)⟩,⟨(R Z2186 u74 74),Z5586,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6494,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3850,(R Z7179 u74 74),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5091,Z7781,(R u32 Z1582 32)⟩,⟨Z2295,Z5865,Z2295,Z2295⟩,⟨Z3103,(R Z6682 u118 118),Z3103,Z3103⟩⟩,⟨⟨Z1039,Z4159,Z7311,Z1039⟩,⟨(R (R Z1817 u67 67) u97 97),Z5217,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u48 Z2459 48),(R (R Z6102 u71 71) u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6837,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3512,(R (R Z6966 u70 70) u118 118),(R (R Z272 u2 2) u5 5)⟩,⟨Z1337,Z4751,Z7512,Z1337⟩,⟨(R u112 Z2061 112),Z5433,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2749,(R Z6306 u77 77),Z2749,Z2749⟩⟩,⟨⟨(R Z612 u74 74),Z3706,(R Z7085 u71 71),(R Z612 u74 74)⟩,⟨(R u21 Z1480 21),Z4926,Z7632,(R u21 Z1480 21)⟩,⟨Z2209,Z5703,Z2209,Z2209⟩,⟨Z2994,Z6535,Z2994,Z2994⟩⟩,⟨⟨Z927,Z3869,(R Z7217 u74 74),Z927⟩,⟨(R u32 Z1638 32),Z5122,(R Z7825 u118 118),(R u32 Z1638 32)⟩,⟨(R u101 Z2335 101),(R Z5964 u74 74),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3135,(R Z6725 u70 70),Z3135,Z3135⟩⟩,⟨⟨(R u21 Z1102 21),Z4235,Z7360,(R u21 Z1102 21)⟩,⟨Z1845,Z5244,Z1845,Z1845⟩,⟨(R u112 Z2483 112),(R Z6134 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3333,Z6867,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z375,Z3560,(R Z7000 u70 70),Z375⟩,⟨Z1370,Z4778,Z7536,Z1370⟩,⟨Z2112,Z5462,Z2112,Z2112⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6340 u77 77),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z679,Z3760,(R (R Z7123 u71 71) u118 118),Z679⟩,⟨Z1519,Z4989,Z7717,Z1519⟩,⟨Z2230,Z5744,Z2230,Z2230⟩,⟨Z3031,Z6576,Z3031,Z3031⟩⟩,⟨⟨(R Z984 u81 81),Z3886,(R Z7250 u74 74),(R Z984 u81 81)⟩,⟨(R u96 Z1656 96),Z5147,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z6020,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3175,(R Z6754 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u119 Z1192 119),Z4339,(R Z7400 u77 77),(R u119 Z1192 119)⟩,⟨Z1865,Z5272,Z1865,Z1865⟩,⟨(R Z2574 u118 118),(R (R Z6175 u74 74) u77 77),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3388,(R (R Z6891 u70 70) u71 71),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3632,(R (R Z7028 u70 70) u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨Z1402,Z4809,Z7565,Z1402⟩,⟨Z2150,Z5498,Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z6380,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z738,Z3813,(R Z7144 u71 71),Z738⟩,⟨(R u96 Z1557 96),Z5064,Z7751,(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),Z5788,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,Z6630,Z3054,Z3054⟩⟩,⟨⟨Z1017,Z4047,(R Z7277 u74 74),Z1017⟩,⟨(R Z1759 u97 97),Z5189,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2409 48),(R Z6062 u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3232 u55 55),(R Z6791 u77 77),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u96 Z1238 96),Z4511,(R Z7435 u77 77),(R u96 Z1238 96)⟩,⟨(R Z1946 u37 37),Z5305,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6222 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3436,(R (R Z6915 u70 70) u74 74),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3489,(R Z6949 u70 70),(R (R Z188 u66 66) u67 67)⟩,⟨Z1309,Z4643,(R Z7473 u77 77),Z1309⟩,⟨Z2030,Z5413,Z2030,Z2030⟩,⟨Z2678,(R Z6274 u118 118),Z2678,Z2678⟩⟩,⟨⟨Z565,Z3677,(R Z7062 u71 71),Z565⟩,⟨(R u96 Z1446 96),Z4875,(R Z7613 u118 118),(R u96 Z1446 96)⟩,⟨Z2191,Z5618,Z2191,Z2191⟩,⟨Z2978,Z6508,Z2978,Z2978⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3855,(R (R Z7195 u74 74) u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5097,Z7786,(R u96 Z1602 96)⟩,⟨Z2308,Z5871,Z2308,Z2308⟩,⟨Z3108,Z6704,Z3108,Z3108⟩⟩,⟨⟨(R u21 Z1046 21),Z4175,Z7317,(R u21 Z1046 21)⟩,⟨Z1821,Z5224,Z1821,Z1821⟩,⟨(R u48 Z2471 48),(R (R Z6112 u71 71) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3318,(R Z6843 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z320,Z3519,(R Z6983 u70 70),Z320⟩,⟨Z1348,Z4757,(R Z7517 u118 118),Z1348⟩,⟨(R u112 Z2070 112),Z5437,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2757 u50 50),(R Z6314 u77 77),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z617 u74 74),Z3716,(R (R Z7090 u71 71) u118 118),(R Z617 u74 74)⟩,⟨(R u21 Z1484 21),Z4933,(R Z7692 u118 118),(R u21 Z1484 21)⟩,⟨Z2214,Z5708,Z2214,Z2214⟩,⟨Z2998,Z6546,Z2998,Z2998⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z3874,(R (R Z7222 u74 74) u118 118),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z5131,Z7832,(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z5978,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3144,(R (R Z6731 u71 71) u74 74),Z3144,Z3144⟩⟩,⟨⟨Z1121,Z4255,(R Z7365 u118 118),Z1121⟩,⟨Z1850,Z5256,Z1850,Z1850⟩,⟨(R u49 Z2500 49),(R Z6148 u71 71),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3351,Z6872,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z398,Z3572,(R Z7006 u70 70),Z398⟩,⟨Z1376,Z4782,(R Z7547 u118 118),Z1376⟩,⟨(R (R Z2131 u73 73) u97 97),Z5468,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2840,(R Z6348 u77 77),Z2840,Z2840⟩⟩,⟨⟨Z694,Z3764,(R Z7128 u71 71),Z694⟩,⟨(R u32 Z1523 32),Z5014,(R Z7724 u118 118),(R u32 Z1523 32)⟩,⟨Z2236,Z5749,Z2236,Z2236⟩,⟨Z3037,(R Z6582 u118 118),Z3037,Z3037⟩⟩,⟨⟨Z989,Z3995,(R Z7255 u74 74),Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2387 112),(R (R Z6032 u70 70) u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3182,(R Z6762 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u32 Z1209 32),Z4355,(R Z7405 u77 77),(R u32 Z1209 32)⟩,⟨Z1869,Z5280,Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R Z6190 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3397,(R (R (R Z6896 u70 70) u71 71) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z519,Z3639,(R Z7035 u70 70),Z519⟩,⟨Z1408,Z4815,(R Z7583 u118 118),Z1408⟩,⟨Z2156,Z5508,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z6392,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z742,Z3826,(R Z7156 u71 71),Z742⟩,⟨(R u96 Z1561 96),Z5068,Z7756,(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),Z5815,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3074,Z6642,Z3074,Z3074⟩⟩,⟨⟨Z1022,Z4071,(R Z7282 u74 74),Z1022⟩,⟨(R (R Z1763 u66 66) u97 97),Z5197,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),(R Z6074 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3236 u55 55),Z6799,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u96 Z1245 96),Z4527,(R Z7446 u77 77),(R u96 Z1245 96)⟩,⟨(R u101 Z1955 101),Z5309,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2659,(R Z6228 u74 74),Z2659,Z2659⟩,⟨Z3445,(R Z6925 u70 70),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3454,(R (R Z6933 u70 70) u77 77),Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4547,(R Z7452 u77 77),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z1998 u37 37) u55 55),Z5330,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z2667,Z6240,Z2667,Z2667⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3647,(R (R Z7044 u71 71) u74 74),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z4831,(R Z7592 u118 118),(R u32 Z1419 32)⟩,⟨Z2168,Z5543,Z2168,Z2168⟩,⟨Z2946,Z6426,Z2946,Z2946⟩⟩,⟨⟨Z749,Z3831,(R (R Z7164 u71 71) u118 118),Z749⟩,⟨(R u32 Z1575 32),Z5073,Z7766,(R u32 Z1575 32)⟩,⟨(R u112 Z2279 112),Z5848,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3081,Z6664,Z3081,Z3081⟩⟩,⟨⟨Z1029,Z4131,(R Z7291 u74 74),Z1029⟩,⟨(R (R Z1788 u3 3) u51 51),Z5208,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2434 112),(R (R Z6082 u70 70) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3260,Z6808,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z261,Z3498,(R Z6956 u70 70),Z261⟩,⟨Z1316,Z4715,(R (R Z7482 u77 77) u118 118),Z1316⟩,⟨(R u48 Z2041 48),Z5420,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6290,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z581,Z3684,(R (R Z7073 u71 71) u77 77),Z581⟩,⟨(R u96 Z1457 96),Z4906,Z7620,(R u96 Z1457 96)⟩,⟨Z2200,Z5649,Z2200,Z2200⟩,⟨Z2985,(R Z6516 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z894,Z3860,(R Z7205 u74 74),Z894⟩,⟨(R u96 Z1607 96),Z5106,Z7795,(R u96 Z1607 96)⟩,⟨Z2318,Z5930,Z2318,Z2318⟩,⟨Z3120,(R (R Z6713 u70 70) u71 71),Z3120,Z3120⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4199,(R Z7348 u118 118),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1828,Z5233,Z1828,Z1828⟩,⟨(R u112 Z2476 112),(R Z6118 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3323,(R Z6851 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z353,Z3533,(R Z6991 u70 70),Z353⟩,⟨(R Z1357 u74 74),Z4765,(R Z7526 u118 118),(R Z1357 u74 74)⟩,⟨Z2083,Z5442,Z2083,Z2083⟩,⟨(R u119 Z2822 119),(R Z6324 u77 77),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3735,(R (R Z7102 u71 71) u118 118),(R (R Z639 u5 5) u9 9)⟩,⟨Z1505,Z4953,Z7699,Z1505⟩,⟨Z2223,Z5716,Z2223,Z2223⟩,⟨Z3018,Z6560,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3879,(R Z7241 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5140,Z7841,(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z5994,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3156 u117 117),(R Z6741 u71 71),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z4303,Z7381,(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨Z1856,Z5262,Z1856,Z1856⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6162 u71 71),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3373,Z6881,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3614,(R Z7019 u70 70),(R Z405 u70 70)⟩,⟨Z1390,Z4800,Z7554,Z1390⟩,⟨Z2138,Z5481,Z2138,Z2138⟩,⟨(R Z2865 u55 55),Z6364,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z3773,(R Z7135 u71 71),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1534 32),Z5057,Z7735,(R u32 Z1534 32)⟩,⟨Z2241,Z5760,Z2241,Z2241⟩,⟨Z3046,Z6594,Z3046,Z3046⟩⟩,⟨⟨Z995,Z4019,(R Z7262 u74 74),Z995⟩,⟨(R (R Z1735 u2 2) u50 50),Z5178,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2402 48),(R (R Z6042 u70 70) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3203,(R Z6774 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u32 Z1218 32),Z4387,(R Z7413 u77 77),(R u32 Z1218 32)⟩,⟨(R u101 (R u69 Z1912 69) 101),Z5289,(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,⟨(R u113 Z2616 113),(R Z6200 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3424,(R (R Z6903 u70 70) u74 74),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3460,(R (R Z6939 u70 70) u77 77),(R (R Z163 u2 2) u3 3)⟩,⟨Z1287,Z4575,(R Z7458 u77 77),Z1287⟩,⟨(R u101 Z2004 101),Z5362,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2671,Z6254,Z2671,Z2671⟩⟩,⟨⟨Z548,Z3653,(R (R Z7050 u71 71) u74 74),Z548⟩,⟨(R u32 Z1426 32),Z4856,Z7598,(R u32 Z1426 32)⟩,⟨Z2183,Z5579,Z2183,Z2183⟩,⟨Z2965,Z6442,Z2965,Z2965⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z3847,(R Z7171 u71 71),(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1579 32),Z5088,(R Z7777 u118 118),(R u32 Z1579 32)⟩,⟨(R u112 Z2286 112),Z5859,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3099,Z6671,Z3099,Z3099⟩⟩,⟨⟨Z1036,Z4147,(R Z7300 u77 77),Z1036⟩,⟨(R (R Z1813 u67 67) u97 97),Z5213,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2456 48),(R Z6094 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6832,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3505,(R Z6962 u70 70),(R (R Z268 u2 2) u5 5)⟩,⟨Z1329,Z4733,Z7494,Z1329⟩,⟨(R u48 Z2048 48),Z5429,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2743,(R Z6298 u77 77),Z2743,Z2743⟩⟩,⟨⟨Z591,Z3701,(R (R Z7079 u71 71) u77 77),Z591⟩,⟨Z1472,Z4914,(R Z7626 u118 118),Z1472⟩,⟨Z2204,Z5679,Z2204,Z2204⟩,⟨Z2990,Z6532,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3864,(R (R Z7210 u74 74) u118 118),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5116,Z7821,(R u32 Z1629 32)⟩,⟨(R u101 Z2329 101),(R Z5956 u70 70),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3131 u57 57),(R Z6721 u70 70),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u21 Z1098 21),Z4223,Z7356,(R u21 Z1098 21)⟩,⟨Z1840,Z5240,Z1840,Z1840⟩,⟨(R u112 Z2480 112),(R Z6130 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3327,Z6863,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z359,Z3555,(R (R Z6996 u70 70) u118 118),Z359⟩,⟨Z1362,Z4773,Z7532,Z1362⟩,⟨(R (R Z2108 u9 9) u57 57),Z5455,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u119 Z2832 119),(R (R Z6331 u77 77) u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z676,Z3756,(R Z7119 u71 71),Z676⟩,⟨(R (R Z1516 u77 77) u85 85),Z4980,Z7712,(R (R Z1516 u77 77) u85 85)⟩,⟨Z2227,Z5733,Z2227,Z2227⟩,⟨(R (R Z3025 u51 51) u57 57),Z6573,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z971,Z3883,(R Z7246 u74 74),Z971⟩,⟨(R u96 Z1653 96),Z5144,(R Z7848 u118 118),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),(R Z6010 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3165,(R Z6746 u71 71),Z3165,Z3165⟩⟩,⟨⟨(R u21 Z1160 21),Z4327,(R Z7390 u118 118),(R u21 Z1160 21)⟩,⟨Z1860,Z5266,Z1860,Z1860⟩,⟨(R u113 Z2556 113),(R Z6170 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3380,(R (R (R Z6886 u70 70) u71 71) u77 77),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z478,Z3618,(R Z7024 u70 70),Z478⟩,⟨Z1399,Z4806,(R Z7559 u118 118),Z1399⟩,⟨Z2144,Z5495,Z2144,Z2144⟩,⟨(R Z2892 u118 118),Z6376,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z735,Z3799,(R (R Z7140 u71 71) u118 118),Z735⟩,⟨(R u96 Z1548 96),Z5061,Z7740,(R u96 Z1548 96)⟩,⟨(R u48 Z2248 48),Z5784,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3050,Z6598,Z3050,Z3050⟩⟩,⟨⟨Z1014,Z4035,(R (R Z7273 u74 74) u118 118),Z1014⟩,⟨Z1750,Z5184,Z1750,Z1750⟩,⟨(R u48 Z2406 48),(R Z6050 u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3208 u118 118),(R Z6786 u77 77),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u96 Z1232 96),Z4427,(R (R Z7418 u77 77) u118 118),(R u96 Z1232 96)⟩,⟨Z1942,Z5298,Z1942,Z1942⟩,⟨Z2646,(R Z6212 u74 74),Z2646,Z2646⟩,⟨Z3432,(R (R Z6911 u70 70) u74 74),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3465,(R (R Z6944 u70 70) u77 77),Z185⟩,⟨(R (R Z1305 u73 73) u81 81),Z4615,(R (R Z7469 u77 77) u118 118),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u119 (R u101 Z2015 101) 119),Z5389,(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨Z2675,Z6270,Z2675,Z2675⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3660,(R Z7058 u71 71),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z4865,Z7603,(R u96 Z1440 96)⟩,⟨(R Z2187 u74 74),Z5597,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6498,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3852,(R (R Z7188 u74 74) u77 77),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5092,(R Z7782 u118 118),(R u96 Z1599 96)⟩,⟨Z2301,Z5866,Z2301,Z2301⟩,⟨Z3104,(R Z6684 u118 118),Z3104,Z3104⟩⟩,⟨⟨Z1040,Z4163,Z7313,Z1040⟩,⟨Z1818,Z5219,Z1818,Z1818⟩,⟨(R u48 Z2461 48),(R (R Z6104 u71 71) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6838,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z308,Z3514,(R Z6969 u70 70),Z308⟩,⟨Z1338,Z4753,Z7513,Z1338⟩,⟨(R u112 Z2064 112),Z5434,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2750,(R Z6307 u77 77),Z2750,Z2750⟩⟩,⟨⟨(R Z613 u74 74),Z3708,(R Z7086 u71 71),(R Z613 u74 74)⟩,⟨(R u21 Z1481 21),Z4930,Z7688,(R u21 Z1481 21)⟩,⟨Z2210,Z5704,Z2210,Z2210⟩,⟨Z2995,Z6536,Z2995,Z2995⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z3870,(R Z7218 u74 74),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1640 32),Z5124,(R Z7826 u118 118),(R u32 Z1640 32)⟩,⟨(R u101 Z2338 101),Z5966,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3137,(R (R Z6726 u70 70) u118 118),Z3137,Z3137⟩⟩,⟨⟨(R u21 Z1103 21),Z4243,Z7361,(R u21 Z1103 21)⟩,⟨Z1846,Z5245,Z1846,Z1846⟩,⟨(R u112 Z2484 112),(R Z6142 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3335,Z6868,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z377,Z3561,(R Z7002 u70 70),Z377⟩,⟨Z1371,Z4779,Z7537,Z1371⟩,⟨Z2115,Z5463,Z2115,Z2115⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z6342 u77 77),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z680,Z3761,(R Z7125 u71 71),Z680⟩,⟨(R u32 Z1520 32),Z5001,(R Z7718 u118 118),(R u32 Z1520 32)⟩,⟨Z2231,Z5745,Z2231,Z2231⟩,⟨Z3032,Z6578,Z3032,Z3032⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z3979,(R Z7251 u74 74),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1657 96),Z5148,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),Z6022,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3176,(R Z6755 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z4343,(R Z7401 u77 77),(R (R Z1195 u71 71) u85 85)⟩,⟨Z1866,Z5274,Z1866,Z1866⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z6176 u74 74) u77 77),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3393,(R (R Z6892 u70 70) u71 71),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3633,(R (R Z7029 u70 70) u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨Z1403,Z4810,Z7566,Z1403⟩,⟨Z2151,Z5501,Z2151,Z2151⟩,⟨(R u113 Z2928 113),(R Z6382 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z739,Z3816,(R Z7152 u71 71),Z739⟩,⟨(R u96 Z1558 96),Z5065,Z7752,(R u96 Z1558 96)⟩,⟨(R u48 Z2255 48),Z5800,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3055,Z6631,Z3055,Z3055⟩⟩,⟨⟨Z1018,Z4051,(R (R Z7278 u74 74) u118 118),Z1018⟩,⟨(R (R Z1760 u66 66) u97 97),Z5190,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2410 48),(R Z6063 u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R Z3233 u55 55),(R Z6792 u77 77),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u96 Z1241 96),Z4515,(R Z7437 u77 77),(R u96 Z1241 96)⟩,⟨(R Z1948 u37 37),Z5306,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6223 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3437,(R (R Z6916 u70 70) u74 74),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3491,(R Z6950 u70 70),(R (R Z189 u66 66) u67 67)⟩,⟨Z1310,Z4679,(R (R Z7474 u77 77) u118 118),Z1310⟩,⟨(R u48 Z2032 48),Z5414,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2679,(R Z6275 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z567,Z3679,(R (R Z7063 u71 71) u118 118),Z567⟩,⟨(R u96 Z1450 96),Z4878,Z7615,(R u96 Z1450 96)⟩,⟨Z2192,Z5624,Z2192,Z2192⟩,⟨Z2979,Z6510,Z2979,Z2979⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3856,(R (R (R Z7197 u74 74) u77 77) u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5098,(R Z7788 u118 118),(R u96 Z1603 96)⟩,⟨Z2311,Z5872,Z2311,Z2311⟩,⟨Z3109,Z6706,Z3109,Z3109⟩⟩,⟨⟨(R u21 Z1051 21),Z4179,Z7318,(R u21 Z1051 21)⟩,⟨Z1822,Z5225,Z1822,Z1822⟩,⟨(R u112 Z2472 112),(R Z6113 u71 71),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3319,Z6845,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3521,(R Z6985 u70 70),(R (R Z321 u3 3) u5 5)⟩,⟨Z1351,Z4758,Z7520,Z1351⟩,⟨(R u112 Z2071 112),Z5438,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2759 u50 50),(R Z6316 u77 77),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z621,Z3719,(R Z7092 u71 71),Z621⟩,⟨Z1485,Z4934,Z7694,Z1485⟩,⟨Z2215,Z5712,Z2215,Z2215⟩,⟨Z2999,Z6548,Z2999,Z2999⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z3875,(R Z7224 u74 74),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5132,(R Z7834 u118 118),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),Z5986,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3147,(R Z6734 u71 71),Z3147,Z3147⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4259,Z7369,(R (R Z1142 u70 70) u85 85)⟩,⟨Z1851,Z5258,Z1851,Z1851⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6150 u71 71) u118 118),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3352,Z6873,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3589,(R Z7007 u70 70),(R (R Z400 u70 70) u71 71)⟩,⟨Z1378,Z4784,Z7549,Z1378⟩,⟨(R (R Z2133 u73 73) u97 97),Z5469,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2852,Z6350,Z2852,Z2852⟩⟩,⟨⟨Z695,Z3765,(R Z7130 u71 71),Z695⟩,⟨(R u32 Z1530 32),Z5022,(R Z7725 u118 118),(R u32 Z1530 32)⟩,⟨Z2237,Z5750,Z2237,Z2237⟩,⟨Z3041,(R Z6584 u118 118),Z3041,Z3041⟩⟩,⟨⟨Z990,Z4003,(R Z7256 u74 74),Z990⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2388 112),(R (R Z6034 u70 70) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3184,(R Z6763 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u32 Z1210 32),Z4359,(R (R Z7406 u77 77) u118 118),(R u32 Z1210 32)⟩,⟨Z1870,Z5282,Z1870,Z1870⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6192 u74 74),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3399,(R (R Z6898 u70 70) u71 71),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z522,Z3641,(R Z7036 u70 70),Z522⟩,⟨Z1409,Z4816,Z7586,Z1409⟩,⟨Z2162,Z5537,Z2162,Z2162⟩,⟨(R u113 Z2936 113),Z6396,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z745,Z3827,(R Z7157 u71 71),Z745⟩,⟨Z1570,Z5069,Z7758,Z1570⟩,⟨(R u112 Z2269 112),Z5816,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3075,Z6644,Z3075,Z3075⟩⟩,⟨⟨Z1023,Z4079,(R (R Z7284 u74 74) u118 118),Z1023⟩,⟨Z1765,Z5198,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z6076 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u119 Z3248 119),(R Z6801 u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u96 Z1247 96),Z4531,(R Z7447 u77 77),(R u96 Z1247 96)⟩,⟨(R (R Z1976 u70 70) u118 118),Z5310,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨Z2660,(R Z6230 u74 74),Z2660,Z2660⟩,⟨Z3446,(R Z6926 u70 70),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40868 ok40868)
