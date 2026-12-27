import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s30907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277179) (lf 1108000964973854802) (lf 57349)) (node (lf 855771900802154638) (lf 7822239238048180518958) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 57730333745223) (lf 141303216980010) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773485263) (lf 747675611254013966) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1812045835) (lf 9371657641756916432920) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349391) (lf 9150539925943575281722) (lf 26941189349391) (lf 26941189349391)) (node (lf 185823505596499) (lf 7748263089678137262088) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727731871803) (lf 1107966880112853012) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9346855575561) (lf 9150548914451132366872) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 1157533965012746248) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 1071931485487251464) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 1071939182471790614) (lf 3260681) (lf 3260681))) (node (node (lf 118208171548823) (lf 9150422816960100646942) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 141297177231380) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 747674506776330252) (lf 778329) (lf 778329)) (node (lf 3350935) (lf 1125991174495961126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 7600761199080276983824) (lf 1543626759) (lf 1543626759)) (node (lf 1409192) (lf 7600977388355065577518) (lf 1409192) (lf 1409192)) (node (lf 1679437) (lf 17247928370) (lf 1679437) (lf 1679437)) (node (lf 16846348531) (lf 945833994053369870) (lf 16846348531) (lf 16846348531))) (node (node (lf 24740957888517) (lf 6420241640352802766872) (lf 24740957888517) (lf 24740957888517)) (node (lf 131404458745999) (lf 9371909869724328706120) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564368595) (lf 9076437670186895654920) (lf 14564368595) (lf 14564368595)) (node (lf 16980598973) (lf 9076870022348193775636) (lf 16980598973) (lf 16980598973))) (node (node (lf 7674638256168252833928) (lf 9371729701549977747484) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 88520081489932) (lf 8120639541) (lf 8120639541)) (node (lf 8255135771) (lf 1107960283043528712) (lf 8255135771) (lf 8255135771)) (node (lf 3211543) (lf 6979665946) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 8855401012569777553438) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325167) (lf 1107974029086474262) (lf 17114325167) (lf 17114325167)) (node (lf 1777825) (lf 945832893065084940) (lf 1777825) (lf 1777825)) (node (lf 3244363) (lf 1108000964973576234) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 8043618164838932889616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 9372080992216517935150) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858267791) (lf 115459526295634) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511223) (lf 8781325800401094754324) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 918820095555379338) (lf 7600869289869380583448) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879702673) (lf 9372081009808703979598) (lf 11879702673) (lf 11879702673)) (node (lf 65427317907479) (lf 7305586267904576503816) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445881521099734106302) (lf 747680008495218710) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10182981059645284720644) (lf 9371873816738053865500) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 67623924949035) (lf 1107974028415385612) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241755165) (lf 666609712409772044) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 1126008766681628698) (lf 3473693) (lf 3473693))) (node (node (lf 50031738724379) (lf 7822239234749645635624) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 10805477402) (lf 1515697) (lf 1515697)) (node (lf 1108016365720617126) (lf 1071933684510949388) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375457) (lf 1126008766681628722) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92918464454791) (lf 7895909108658213191704) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747504683) (lf 7896134305132256542774) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965201) (lf 130852689182830) (lf 7583965201) (lf 7583965201)) (node (lf 9372058511608756486326) (lf 7748380189865518874644) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 87420906365067) (lf 7600959361861928157208) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 17247830049) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 747672308289945608) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 1071939182068645910) (lf 3227907) (lf 3227907))) (node (node (lf 954862087519273109) (lf 7379472335485979164702) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8389107765) (lf 88520216444942) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 7748308127873434304524) (lf 8523604055) (lf 8523604055)) (node (lf 3440941) (lf 1125991174495354918) (lf 3440941) (lf 3440941))) (node (node (lf 990879889489035404) (lf 7896161319033439420456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1468216364308684806) (lf 91267250044961) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16980517037) (lf 7305586271203111387150) (lf 16980517037) (lf 16980517037)) (node (lf 3506545) (lf 945864780378947654) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1126030756914511976) (lf 1138823)) (node (lf 8191210140627843072142) (lf 9297978763947629002798) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027399367) (lf 141303753916458) (lf 14027399367) (lf 14027399367)) (node (lf 9372026984762366017742) (lf 78072305238030) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2885804043) (lf 6715371531134182948888) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 9371927876426256826426) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970954121427) (lf 9076428662987640897544) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139105067229371) (lf 8781541973183208931348) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 44531361898505) (lf 6198817663272125448220) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322647) (lf 1071945231127920648) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 7748524298456525225992) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 91262283989018) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 7600959365160463040542) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341879) (lf 1157516373765963798) (lf 8523341879) (lf 8523341879)) (node (lf 106390194915959185433296928) (lf 747674511742386188) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506497) (lf 130849266090026) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764917767) (lf 7379409277394614468624) (lf 4764917767) (lf 4764917767)) (node (lf 30239724216359) (lf 9298086850338686091310) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027432077) (lf 141304022384690) (lf 14027432077) (lf 14027432077)) (node (lf 8389599349) (lf 1071934784022577166) (lf 8389599349) (lf 8389599349))) (node (node (lf 81000833945388945089052676) (lf 6862972505321892069400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176731410574) (lf 9372026965513663807564) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14564368533) (lf 666607514460258312) (lf 14564368533) (lf 14564368533)) (node (lf 115457138711704186634616894) (lf 747680004065935382) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 115458788458643) (lf 7600878299267658596380) (lf 115458788458643) (lf 115458788458643)) (node (lf 12416639145) (lf 88520081621004) (lf 12416639145) (lf 12416639145)) (node (lf 122060556427474) (lf 9224443968341068857352) (lf 122060556427474) (lf 122060556427474)) (node (lf 3326231) (lf 137447141097498) (lf 3326231) (lf 3326231))) (node (node (lf 84628054252200188107194376) (lf 9371927861033094037534) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516145) (lf 10804871194) (lf 516145) (lf 516145)) (node (lf 1925351) (lf 1107962482066341900) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 135247849914410) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133315338245) (lf 9150512881256066826256) (lf 40133315338245) (lf 40133315338245)) (node (lf 1035927981128999046) (lf 7896107282434980642868) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1071978771065200838) (lf 141301337981010) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1684415537855774774) (lf 747678904554307604) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1171471) (lf 7600878297068635340824) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 9372026971011221946454) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 9224047651573859532808) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105473) (lf 9224119716864478986262) (lf 2105473) (lf 2105473))) (node (node (lf 117108257235091) (lf 9371927859933582409756) (lf 117108257235091) (lf 117108257235091)) (node (lf 12752224443) (lf 88520215707662) (lf 12752224443) (lf 12752224443)) (node (lf 16980353243) (lf 7305577262904345001996) (lf 16980353243) (lf 16980353243)) (node (lf 3211559) (lf 130849266532378) (lf 3211559) (lf 3211559))) (node (node (lf 10404369013426366930954) (lf 7379535391378320605224) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105521) (lf 141304022384666) (lf 2105521) (lf 2105521)) (node (lf 8121032777) (lf 9076870017950147264524) (lf 8121032777) (lf 8121032777)) (node (lf 3490145) (lf 1108000964973576242) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110512261111943) (lf 6641539518842936737816) (lf 110512261111943) (lf 110512261111943)) (node (lf 1342104577880973322) (lf 9371909859828724056118) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027448465) (lf 135250735710324) (lf 14027448465) (lf 14027448465)) (node (lf 66528305946681) (lf 891794094777778196) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 96217938911371) (lf 9298059816646293913624) (lf 96217938911371) (lf 96217938911371)) (node (lf 103366442524820) (lf 725157614459142152) (lf 103366442524820) (lf 103366442524820)) (node (lf 9076770979996205891734) (lf 9224119709167897591816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 7748524306153106620438) (lf 3293443) (lf 3293443))) (node (node (lf 47830836387863) (lf 7895990176750040891422) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107381) (lf 81372517711892) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 9076473701182937939980) (lf 8523603999) (lf 8523603999)) (node (lf 3195187) (lf 7748524314949199642662) (lf 3195187) (lf 3195187))) (node (node (lf 1302559) (lf 8855401018067335692328) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 1107976778603741222) (lf 127007486189767) (lf 127007486189767)) (node (lf 138554573144236) (lf 675618017215954958) (lf 138554573144236) (lf 138554573144236)) (node (lf 3277175) (lf 1071965570348154950) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 872488965) (lf 3359103) (lf 1126035154961088628) (lf 872488965)) (node (lf 270361) (lf 7600959373956556062766) (lf 270361) (lf 270361)) (node (lf 14564270217) (lf 141301337702450) (lf 14564270217) (lf 14564270217)) (node (lf 9372026984762097385646) (lf 891790796242960398) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 352267) (lf 7600815246673852039192) (lf 352267) (lf 352267)) (node (lf 34637770711055) (lf 9372062984415078187066) (lf 34637770711055) (lf 34637770711055)) (node (lf 1089990970954113170) (lf 639585915622244360) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9372081034555501134010) (lf 8781596016378737475604) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 82209907429036952849072140) (lf 7526983236581629083676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287310998) (lf 1157560353292206088) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711884953) (lf 9076689871766028861448) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 91266444738586) (lf 3440913) (lf 3440913))) (node (node (lf 6715326495144419672198) (lf 9298059819944828796958) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325111) (lf 141297310908438) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 891789696731267084) (lf 2105567) (lf 2105567)) (node (lf 3211591) (lf 108858631045162) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 6715371526736136437776) (lf 11208302727) (lf 11208302727)) (node (lf 1324087979945549830) (lf 9150566940944269787182) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1695823) (lf 141300532576326) (lf 1695823) (lf 1695823)) (node (lf 8121131061) (lf 1071934784425279502) (lf 8121131061) (lf 8121131061))) (node (node (lf 112709673787531) (lf 7895990173451506008088) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719377) (lf 9371909873022863589454) (lf 3288719377) (lf 3288719377)) (node (lf 48934106587207) (lf 666607518621007880) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204578824415) (lf 82470351618070) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 46731190542357) (lf 8043618171436002656284) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 891801246301208588) (lf 12416622745) (lf 12416622745)) (node (lf 137453853434066) (lf 5460875833932270125068) (lf 137453853434066) (lf 137453853434066)) (node (lf 3195163) (lf 130849266090010) (lf 3195163) (lf 3195163))) (node (node (lf 6789122479188201341064) (lf 9297942731852075089960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564857) (lf 108862456250394) (lf 1564857) (lf 1564857)) (node (lf 958569) (lf 8781541968785162420236) (lf 958569) (lf 958569)) (node (lf 3227987) (lf 1126030756914511914) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 9371909838938003128336) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653543) (lf 9371873829932193398836) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125265038) (lf 130852689133672) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140204310323383) (lf 81370839990292) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 43433863553039) (lf 8855256894083166552088) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 9372026973210245202010) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804653068499) (lf 891787497707880456) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056881) (lf 82470351749142) (lf 1056881) (lf 1056881))) (node (node (lf 99516339658901) (lf 6346436652957855711262) (lf 99516339658901) (lf 99516339658901)) (node (lf 16778756283) (lf 88520215904270) (lf 16778756283) (lf 16778756283)) (node (lf 14832803997) (lf 666609718449569804) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 130849669234714) (lf 3326247) (lf 3326247))) (node (node (lf 85835946946058649289785356) (lf 8043681228427855724584) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14228750536) (lf 141298384650278) (lf 14228750536) (lf 14228750536)) (node (lf 62129453998121) (lf 666610812995141646) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211631) (lf 135247849914418) (lf 3211631) (lf 3211631)))) (node (node (node (lf 110512261243017) (lf 7526983234382605828120) (lf 110512261243017) (lf 110512261243017)) (node (lf 1351112876781576204) (lf 7896107285733515526202) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 16174948553) (lf 1157562559697469558) (lf 16174948553) (lf 16174948553)) (node (lf 140754200477912) (lf 81371645427732) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 113811198828687) (lf 7896134288639582126104) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424767508503) (lf 725162012505718792) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 74773770354696) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 945838392099880982) (lf 3416479) (lf 3416479))) (node (node (lf 10256777031044749778950) (lf 7896017198347805163550) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12685058205) (lf 141297176625172) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 76969169600524) (lf 14967070879) (lf 14967070879)) (node (lf 3326259) (lf 945847188998209574) (lf 3326259) (lf 3326259))) (node (node (lf 52231030431759) (lf 9372062974519473537064) (lf 52231030431759) (lf 52231030431759)) (node (lf 118211393151111) (lf 17247387690) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 891790796242763790) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 1071965570750857286) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1006706695) (lf 7600743184681767469072) (lf 1006706695) (lf 1006706695)) (node (lf 1319065) (lf 8855337970971087274030) (lf 1319065) (lf 1319065)) (node (lf 181425459019852) (lf 17247830066) (lf 181425459019852) (lf 181425459019852)) (node (lf 13577380161131920359472) (lf 78073110609934) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 15944059559941) (lf 8855193843688383250456) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403519221927) (lf 8855392028460266979400) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544200349672429731860) (lf 7305550239107557474312) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 114852675792889672658288700) (lf 1071938082557460500) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114908697059465) (lf 9371657643955939688476) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 666609719321985036) (lf 1515577) (lf 1515577)) (node (lf 67626341195803) (lf 945830696323792904) (lf 67626341195803) (lf 67626341195803)) (node (lf 3178773) (lf 1125991174495322138) (lf 3178773) (lf 3178773))) (node (node (lf 7896026205551489900678) (lf 8855364983772758523934) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819292335) (lf 141297311350806) (lf 12819292335) (lf 12819292335)) (node (lf 2105565) (lf 76973598916620) (lf 2105565) (lf 2105565)) (node (lf 3342663) (lf 1126008766681628714) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 7379517363785671557136) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 9298239972726016966702) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302181903) (lf 141300532674630) (lf 5302181903) (lf 5302181903)) (node (lf 68727329169461) (lf 675621310784782356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112710479126669) (lf 9371729699350954491928) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670225) (lf 9150666037728258162766) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 9224038644374604775432) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310388927) (lf 1125982378402201622) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46732801187861) (lf 9371846795140289593372) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 141296640262156) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 7748272099076415275020) (lf 6241820749) (lf 6241820749)) (node (lf 3326235) (lf 945864778902454298) (lf 3326235) (lf 3326235))) (node (node (lf 7969822190145161560200) (lf 7600869298665473605672) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548473) (lf 10805379098) (lf 1548473) (lf 1548473)) (node (lf 16040911015) (lf 8781596011980690964492) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 945864778902454322) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79790579942186610048679940) (lf 6198808653873847435288) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 8043618185729653817398) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 135250735710312) (lf 5436465169) (lf 5436465169)) (node (lf 9372063017957968363702) (lf 1125981278890573844) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 81604190059559036492267526) (lf 7379535382582227583000) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 168229171806259) (lf 9372081028500401651824) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804116164759) (lf 74774575529992) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105585) (lf 1125982378402332694) (lf 2105585) (lf 2105585))) (node (node (lf 810733705035423890) (lf 7379454321087469649950) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094124077) (lf 88520216346638) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 6124994649384040972300) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 1126035154961088538) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736230924) (lf 9371846801737359360040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 1157540564095877158) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 675618011176157198) (lf 16846282987) (lf 16846282987)) (node (lf 3408241) (lf 1126030756914511922) (lf 3408241) (lf 3408241)))) (node (node (node (lf 900812294652502150) (lf 8043492068447412797464) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1548461) (lf 8043708259921224646714) (lf 1548461) (lf 1548461)) (node (lf 50033618231379) (lf 6124949611188743929864) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754200232120) (lf 945837291111596052) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 7600842271574581174410) (lf 9371873814539030609944) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 34638307581975) (lf 88519813185544) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901705) (lf 1125974681820938248) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 9224317875248083648534) (lf 3547567) (lf 3547567))) (node (node (lf 100615582834835) (lf 8855256897381701435422) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091037) (lf 945844442366623764) (lf 16980091037) (lf 16980091037)) (node (lf 17114587343) (lf 1071933684510310412) (lf 17114587343) (lf 17114587343)) (node (lf 3506485) (lf 1107976775717945382) (lf 3506485) (lf 3506485))) (node (node (lf 86441664369572614550765582) (lf 9150395804158429397038) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1035945575462789254) (lf 141301337702442) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826438094895) (lf 78073110413326) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539321) (lf 115456506396754) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90117) (lf 3309947) (lf 1126015363751772242) (lf 90117)) (node (lf 999887088878010510) (lf 7896026214343152943150) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 48933166964745) (lf 10805477418) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411798191) (lf 78068681359374) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 2885787659) (lf 6346436649659320827928) (lf 2885787659) (lf 2885787659)) (node (lf 61026184060971) (lf 8855419042361449857082) (lf 61026184060971) (lf 61026184060971)) (node (lf 120410953392339) (lf 630578721601978376) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827243499579) (lf 1125981278890770452) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 26939175854093) (lf 9371909843336049639448) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 945844441561317384) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 74774575726600) (lf 16711885015) (lf 16711885015)) (node (lf 3178765) (lf 9224443976037650251798) (lf 3178765) (lf 3178765))) (node (node (lf 100615582834823) (lf 9297996769550045495326) (lf 100615582834823) (lf 100615582834823)) (node (lf 8523341883) (lf 1107974028952256532) (lf 8523341883) (lf 8523341883)) (node (lf 761945) (lf 747674507313201164) (lf 761945) (lf 761945)) (node (lf 3375425) (lf 108856349179946) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 8043483056850111528976) (lf 2617368583) (lf 2617368583)) (node (lf 1474728) (lf 7896134300734210031662) (lf 1474728) (lf 1474728)) (node (lf 6241755149) (lf 135250735710258) (lf 6241755149) (lf 6241755149)) (node (lf 16577880275) (lf 8781596013080202592270) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143932933) (lf 7379472332187444281368) (lf 42333143932933) (lf 42333143932933)) (node (lf 855780697969049742) (lf 9372026963314640552008) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804051) (lf 5534689829625983565832) (lf 14832804051) (lf 14832804051)) (node (lf 1153060609606779068) (lf 9224443974938138624020) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10134659219) (lf 7600869292068403839004) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 76974471200780) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 1125974681821446152) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227927) (lf 130849266024474) (lf 3227927) (lf 3227927))) (node (node (lf 48929945329673) (lf 9371909846634584522782) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325151) (lf 1157560354231730198) (lf 17114325151) (lf 17114325151)) (node (lf 2105553) (lf 76972793675788) (lf 2105553) (lf 2105553)) (node (lf 3260747) (lf 1126015363751493674) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 7600959357463881646096) (lf 1122313) (lf 1122313)) (node (lf 819750800968704134) (lf 7379517383576880857140) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131406606491847) (lf 141301337882706) (lf 131406606491847) (lf 131406606491847)) (node (lf 66528440148023) (lf 675621315750838292) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 918828891648401546) (lf 7896017195049270280216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174686383) (lf 9150666041026793046100) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 7748308125674411048968) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099733975230) (lf 8781397859094644441110) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10182981059645553156100) (lf 8043744272225569259548) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 67623924949019) (lf 725160913396727822) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369885) (lf 6124985642184786214924) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 115455700910106) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 7896026211044618059816) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515681) (lf 17247928346) (lf 1515681) (lf 1515681)) (node (lf 8121098345) (lf 1107962482066784268) (lf 8121098345) (lf 8121098345)) (node (lf 3408225) (lf 115455700910130) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110510650499207) (lf 6198817661073102192664) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342104577880981547) (lf 8855392018564662329398) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027448525) (lf 141303217029230) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 747678908983590932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96216999387275) (lf 8043681219631762702360) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363716799950966136852) (lf 17247928353) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9076798002144061571270) (lf 747672311913824264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3252619) (lf 82471157121046) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 6715398556030482104350) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 141296774578190) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 675616916899020812) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 891803990382493734) (lf 3457325) (lf 3457325))) (node (node (lf 990895282853224596) (lf 8855392010868080934952) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1468220762355195910) (lf 91270270582822) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16174915757) (lf 7748308128972945932302) (lf 16174915757) (lf 16174915757)) (node (lf 3539313) (lf 8781596043866528170054) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1126035154961088616) (lf 1204359)) (node (lf 1318945) (lf 8043618181331607306286) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 141304022384682) (lf 14564270279) (lf 14564270279)) (node (lf 9372026984762366017710) (lf 1071934784022069262) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122891) (lf 6862945483724127797272) (lf 122891) (lf 122891)) (node (lf 34637770743823) (lf 9298239979323086733370) (lf 34637770743823) (lf 34637770743823)) (node (lf 981902380739747986) (lf 9224002615577585745928) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139105067032763) (lf 891794097865015316) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 44533509398537) (lf 6420178592157042720796) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968320663) (lf 1157555955245629448) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 891787499989942280) (lf 14564368537) (lf 14564368537)) (node (lf 3244303) (lf 91262820859930) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532435) (lf 7822320294045380313118) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 88520752709654) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 9076545758776975998988) (lf 1827037) (lf 1827037)) (node (lf 3522881) (lf 7785037866) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 7526983229984559317008) (lf 4765048839) (lf 4765048839)) (node (lf 10846928735012546469894) (lf 9150548926545760272430) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1810637) (lf 945864784204152902) (lf 1810637) (lf 1810637)) (node (lf 68727597867093) (lf 78073111052302) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81000834017446539126980612) (lf 7379481339386699038744) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715618958) (lf 9372062994310682837068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832803989) (lf 666607514997129224) (lf 14832803989) (lf 14832803989)) (node (lf 115457138711704186097745982) (lf 82466190868502) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1220629) (lf 7896026204447548293148) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 141296639754252) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967399051474) (lf 1107960283043627016) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3408153) (lf 108856349179930) (lf 3408153) (lf 3408153))) (node (node (lf 84122774184073) (lf 9372026940224896368670) (lf 84122774184073) (lf 84122774184073)) (node (lf 1056829) (lf 17247322138) (lf 1056829) (lf 1056829)) (node (lf 1990887) (lf 1125976880844259340) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 137447141605418) (lf 3457357) (lf 3457357)))) (node (node (node (lf 22541666164741) (lf 9298086833846011674640) (lf 22541666164741) (lf 22541666164741)) (node (lf 1035927981531652230) (lf 9371846808334429126708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 999913480378695822) (lf 1108000967859552338) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204310421687) (lf 81366679240724) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 25839664226311) (lf 7822239225953552613400) (lf 25839664226311) (lf 25839664226311)) (node (lf 11879653521) (lf 9298276023513268551766) (lf 11879653521) (lf 11879653521)) (node (lf 119311441649815) (lf 747672307484540936) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056895) (lf 82466727870486) (lf 1056895) (lf 1056895))) (node (node (lf 99516339626131) (lf 9150666010240467468316) (lf 99516339626131) (lf 99516339626131)) (node (lf 137451705696443) (lf 747686058359308302) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853149) (lf 7748299120674179547148) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 7785480218) (lf 3227943) (lf 3227943))) (node (node (lf 10404369013426501148682) (lf 7600896320263237877800) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105505) (lf 91270269976614) (lf 2105505) (lf 2105505)) (node (lf 7047028777) (lf 9224443970540092112908) (lf 7047028777) (lf 7047028777)) (node (lf 3514795) (lf 1126015363751493682) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001391241) (lf 6715326495137909162008) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 9372026953419035902006) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 141303753916532) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950812216) (lf 945837291111530516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113810124955787) (lf 9371846792941266337816) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 1157503178686709768) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 74770146476040) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 891795196571336726) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 6715425577628246376478) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 141297176494100) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 9224047653772882788364) (lf 14967070935) (lf 14967070935)) (node (lf 3227955) (lf 891803992664358950) (lf 3227955) (lf 3227955))) (node (node (lf 17044242358287) (lf 9150548923247225389096) (lf 17044242358287) (lf 17044242358287)) (node (lf 113812943986823) (lf 1157560355305472038) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957100478636) (lf 9076473702282449567758) (lf 131957100478636) (lf 131957100478636)) (node (lf 3309943) (lf 108859436630086) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 270353) (lf 7822320302841473335342) (lf 270353) (lf 270353)) (node (lf 972891882211819656) (lf 6979731489) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9372022478413690945710) (lf 945833992576712718) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9597722763) (lf 7822176175558769311768) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 9372080998813587701818) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 6124958618387998687240) (lf 1744981) (lf 1744981)) (node (lf 9372081034554964132026) (lf 945837293393559572) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 82209907429036952849072136) (lf 7600770212876601507868) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107986675685179542) (lf 1157562552315494408) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794139) (lf 9224263824355973709832) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 1071947978161569818) (lf 3457297) (lf 3457297))) (node (node (lf 7895918115861830975622) (lf 7600977379558972555294) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325103) (lf 891801246972297238) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 945832893065019404) (lf 1826977) (lf 1826977)) (node (lf 3227975) (lf 1071965570347876394) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 7379481334988652527632) (lf 13355786375) (lf 13355786375)) (node (lf 1324087980348203014) (lf 9298140893534214635566) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5436465223) (lf 1071965573770756166) (lf 5436465223) (lf 5436465223)) (node (lf 66528305913909) (lf 1107963581578510350) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95118293049483) (lf 8043564126041450856472) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703087) (lf 9150566958536455831630) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587159) (lf 8781316786604770230280) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204578824383) (lf 1071939182068449302) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29138736029701) (lf 9150422815860589019164) (lf 29138736029701) (lf 29138736029701)) (node (lf 16711622837) (lf 945844441829752844) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 5534662810227242549260) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 7785037850) (lf 3244315) (lf 3244315))) (node (node (lf 7969714099905612644488) (lf 9371729708147047514152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564849) (lf 141300532297754) (lf 1564849) (lf 1564849)) (node (lf 23891705960) (lf 891789699818504204) (lf 23891705960) (lf 23891705960)) (node (lf 3277139) (lf 135247850012714) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852274697) (lf 9372026932528314974224) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524455) (lf 9372026952319524274228) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770998018190) (lf 141303216980072) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140204310192311) (lf 1071938082556821524) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 25840603750407) (lf 9150404799263056248856) (lf 25840603750407) (lf 25840603750407)) (node (lf 1378133375436881971) (lf 9298276025712291807322) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609976631447) (lf 945830694041632776) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105599) (lf 1071939182068580374) (lf 2105599) (lf 2105599))) (node (node (lf 117108525703317) (lf 6641584558137745408030) (lf 117108525703317) (lf 117108525703317)) (node (lf 16778772667) (lf 891801246435426318) (lf 16778772667) (lf 16778772667)) (node (lf 16980353229) (lf 9076464693983683182604) (lf 16980353229) (lf 16980353229)) (node (lf 3195179) (lf 1126030756914511898) (lf 3195179) (lf 3195179))) (node (node (lf 85837127537679366701088780) (lf 8855337967672552390696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1671368) (lf 891803996489564198) (lf 1671368) (lf 1671368)) (node (lf 66527500509225) (lf 666610817155891214) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 137447141605426) (lf 3285391) (lf 3285391)))) (node (node (node (lf 756688309946753158) (lf 7600770210677578252312) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879686285) (lf 8043699252721969889338) (lf 11879686285) (lf 11879686285)) (node (lf 14027399313) (lf 5239505895649074839560) (lf 14027399313) (lf 14027399313)) (node (lf 140754200477880) (lf 1107966880112787476) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6420178585566483398790) (lf 8043708241229526974488) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 30239992635415) (lf 1157507576733286408) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 1071931485487185928) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 8781596017478249103382) (lf 3449251) (lf 3449251))) (node (node (lf 10256777044238889312262) (lf 6863008537417445982238) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091061) (lf 88520618557460) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 891789696731136012) (lf 14967038159) (lf 14967038159)) (node (lf 3391797) (lf 9224317884044176670758) (lf 3391797) (lf 3391797))) (node (node (lf 86440483642843358226989070) (lf 8043618180232095678508) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1035945575865450695) (lf 108862456250410) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 69826572574799) (lf 945833992576516110) (lf 69826572574799) (lf 69826572574799)) (node (lf 3449251) (lf 1107994367904088134) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1543577607) (lf 7895891089861657165840) (lf 1543577607) (lf 1543577607)) (node (lf 1319057) (lf 9150485876150976970798) (lf 1319057) (lf 1319057)) (node (lf 181424653697034) (lf 130852689133618) (lf 181424653697034) (lf 181424653697034)) (node (lf 16175194321) (lf 7748524301755060109326) (lf 16175194321) (lf 16175194321))) (node (node (lf 42332338626565) (lf 9150341748868272947224) (lf 42332338626565) (lf 42332338626565)) (node (lf 105015105872015) (lf 9150539933640156676168) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 7748272096877392019464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14020102025499227422780) (lf 1107966880113295380) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7674566190327676371080) (lf 7379454319987958022172) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655861) (lf 1157506477490077708) (lf 3825655861) (lf 3825655861)) (node (lf 8255135827) (lf 9224317867551502254088) (lf 8255135827) (lf 8255135827)) (node (lf 3277077) (lf 3355787290) (lf 3277077) (lf 3277077))) (node (node (lf 7896026205551422750854) (lf 9150512888952648220702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 1157555956185153558) (lf 12819292319) (lf 12819292319)) (node (lf 1810593) (lf 1107962482066276364) (lf 1810593) (lf 1810593)) (node (lf 3490121) (lf 115455700910122) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208417415) (lf 7896026197850478526480) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 9372026949020989390894) (lf 100616656707719) (lf 100616656707719)) (node (lf 7449731087) (lf 1107994370789785670) (lf 7449731087) (lf 7449731087)) (node (lf 7852433461) (lf 675621311321653268) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552868493) (lf 6715425574329711493144) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 9298239990318203011150) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 6124994647185017716744) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310257855) (lf 747680004334469142) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 46732801122309) (lf 8043699236229295472668) (lf 46732801122309) (lf 46732801122309)) (node (lf 1531963) (lf 1071945231396356108) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 639588119879991308) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 108858631045146) (lf 3375389) (lf 3375389))) (node (node (lf 32437673631771) (lf 7896017203845363302440) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 17247830042) (lf 1548465) (lf 1548465)) (node (lf 16577781959) (lf 945832895347048460) (lf 16577781959) (lf 16577781959)) (node (lf 3424597) (lf 108858631045170) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 6420169582758764707864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879653513) (lf 7822320307239519846454) (lf 11879653513) (lf 11879653513)) (node (lf 5436448785) (lf 141303753916520) (lf 5436448785) (lf 5436448785)) (node (lf 9372063017957968232630) (lf 747678904822841364) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 81605370651179753903570950) (lf 7600896311467144855576) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1482805) (lf 10805583898) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1107960283042889736) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 891795194289471510) (lf 3162371) (lf 3162371))) (node (node (lf 954848893111279762) (lf 7527028273677414498334) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094124061) (lf 141296774479886) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 675616912738271244) (lf 6376087639) (lf 6376087639)) (node (lf 3326251) (lf 891803990382428198) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 9371864816135868874792) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 91270270484518) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980467885) (lf 6124994650483552600078) (lf 16980467885) (lf 16980467885)) (node (lf 3441009) (lf 135247850012722) (lf 3441009) (lf 3441009)))) (node (node (node (lf 900812294652559497) (lf 8855148807692109463576) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1417357) (lf 8855364999165921312826) (lf 1417357) (lf 1417357)) (node (lf 1522266157846528083) (lf 630578717441228808) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2056315) (lf 81370840186900) (lf 2056315) (lf 2056315))) (node (node (lf 7600842271574581174406) (lf 7896161310237346398232) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65425170161687) (lf 141296371318792) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973286937) (lf 891787497708077064) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 1071939182069088278) (lf 3383707) (lf 3383707))) (node (node (lf 118207768879251) (lf 9150404802561591132190) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 88520618999828) (lf 1564735) (lf 1564735)) (node (lf 14966972575) (lf 76973598785548) (lf 14966972575) (lf 14966972575)) (node (lf 3522871) (lf 1125991174495862822) (lf 3522871) (lf 3522871))) (node (node (lf 105014031999119) (lf 9297969756748374245422) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575865442438) (lf 10805379114) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1648379043718479918) (lf 1107963581577773070) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3187075) (lf 1108000964973756498) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3342715) (lf 9224480037820018114642) (lf 90119)) (node (lf 999903581619609750) (lf 8855256906177794457646) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 57729259986953) (lf 17247928362) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143362735) (lf 891790796242894862) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 106507) (lf 6420223625954293252120) (lf 106507) (lf 106507)) (node (lf 26941189316623) (lf 9150566947541339553850) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605092925651) (lf 8781280757807751200776) (lf 133605092925651) (lf 133605092925651)) (node (lf 1702428837122097210) (lf 7748524305053594992660) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 44531361898509) (lf 9372026936926361485336) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 88519813693448) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 1107960283043086344) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 1107967979625021462) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879239) (lf 9371783745845017919518) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309039) (lf 88520752578582) (lf 4228309039) (lf 4228309039)) (node (lf 761937) (lf 7305658327697637818380) (lf 761937) (lf 761937)) (node (lf 3408193) (lf 115454224252970) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 6420178585559972954128) (lf 4764852231) (lf 4764852231)) (node (lf 1474732) (lf 8855364992568851546158) (lf 1474732) (lf 1474732)) (node (lf 1495245659191222284) (lf 135248588226610) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16846315731) (lf 945833994858676238) (lf 16846315731) (lf 16846315731))) (node (node (lf 42334217674757) (lf 6641611576436974796824) (lf 42334217674757) (lf 42334217674757)) (node (lf 1071961176731410598) (lf 9372062992111659581512) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330785941) (lf 666607513386516488) (lf 121510330785941) (lf 121510330785941)) (node (lf 2089087) (lf 1107966880113393684) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 9371756723147742019612) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 141296639623180) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356819) (lf 1071931485890396168) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277079) (lf 7784972314) (lf 3277079) (lf 3277079))) (node (node (lf 84628054252200188107210772) (lf 9150566932148176764958) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9371806279240076607646) (lf 1157562553255018518) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1712289) (lf 1071933684510507020) (lf 1712289) (lf 1712289)) (node (lf 3293515) (lf 130849266532394) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13745036271621) (lf 9371846788543219826704) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035927981531660455) (lf 7896026217641687826484) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 122609439662223) (lf 1157555960211685458) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826975031351) (lf 9076473705580984451092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828892453707914) (lf 6863008534118911098904) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879686313) (lf 9372026969911710318676) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 675614717875765256) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445881521099197104318) (lf 747680009300525078) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86321931657363) (lf 9150566931048665137180) (lf 86321931657363) (lf 86321931657363)) (node (lf 67623924883483) (lf 725162012908371982) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832853205) (lf 666609713483513868) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 115456506216474) (lf 3359007) (lf 3359007))) (node (node (lf 10404224882845128286218) (lf 8043600163634562908200) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105529) (lf 135250735710234) (lf 2105529) (lf 2105529)) (node (lf 7584161865) (lf 1125976880844701708) (lf 7584161865) (lf 7584161865)) (node (lf 3440993) (lf 1071972167417741362) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92919001325703) (lf 6346391613663047041048) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342097980676988938) (lf 8855401025763917086774) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027448521) (lf 1108016361022341230) (lf 14027448521) (lf 14027448521)) (node (lf 66528440295481) (lf 8781397857995132813332) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 96217938927759) (lf 8855337958876459368472) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622741) (lf 725156514947497992) (lf 12416622741) (lf 12416622741)) (node (lf 8191327264458147414166) (lf 747672312719130632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 1107967979624480790) (lf 3260675) (lf 3260675))) (node (node (lf 17044108140551) (lf 7379481342685233922078) (lf 17044108140551) (lf 17044108140551)) (node (lf 8389107757) (lf 1157562552718147598) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 8781325796003048243212) (lf 8523604047) (lf 8523604047)) (node (lf 3506477) (lf 91266444836902) (lf 3506477) (lf 3506477))) (node (node (lf 990895282853224588) (lf 9150539916047970631720) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468220762757849094) (lf 91268123099174) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16980222125) (lf 675618016410648590) (lf 16980222125) (lf 16980222125)) (node (lf 3211639) (lf 945864781184254022) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1108016358136643694) (lf 1204363)) (node (lf 270367) (lf 8855274920576303972398) (lf 270367) (lf 270367)) (node (lf 13490512009) (lf 108862456250418) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 78073110544398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885902347) (lf 7379454317788934766616) (lf 2885902347) (lf 2885902347)) (node (lf 61027123585067) (lf 9372026955618059157562) (lf 61027123585067) (lf 61027123585067)) (node (lf 1089988771796639890) (lf 5460875831733246869512) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204578791643) (lf 9076689878363098628116) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 82208726765350394861289480) (lf 6715326497336932417564) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 855785096552431766) (lf 141296371925000) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16711885001) (lf 8781541966586139164680) (lf 16711885001) (lf 16711885001)) (node (lf 3293455) (lf 891803990382395418) (lf 3293455) (lf 3293455))) (node (node (lf 118209782145171) (lf 7896107270340352737310) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 141297310842902) (lf 8523341871) (lf 8523341871)) (node (lf 1827033) (lf 9224119711366920847372) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 135247849472042) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 7600770206279531741200) (lf 9597689991) (lf 9597689991)) (node (lf 1324087980348211239) (lf 9371909855430677545006) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14832738445) (lf 1157540566243360838) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867061) (lf 1107963581578412046) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000834017453136196747268) (lf 7600842268271616311320) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176664227982) (lf 9372081008709192351820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990910679573217428) (lf 7305577260705321746440) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 115457138711701987074490430) (lf 82466727739414) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15944596496389) (lf 8043600157037493141532) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622839) (lf 88520081686540) (lf 16711622839) (lf 16711622839)) (node (lf 137453853442267) (lf 1125974681821544456) (lf 137453853442267) (lf 137453853442267)) (node (lf 3424537) (lf 115454224252954) (lf 3424537) (lf 3424537))) (node (node (lf 101715094462601) (lf 7600842277067709333544) (lf 101715094462601) (lf 101715094462601)) (node (lf 96718788214909369626001440) (lf 10804936730) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990891) (lf 7748524300655548481548) (lf 1990891) (lf 1990891)) (node (lf 3490125) (lf 130849669234730) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852209157) (lf 9371873810140984098832) (lf 40133852209157) (lf 40133852209157)) (node (lf 1384489) (lf 9371864822732938641460) (lf 1384489) (lf 1384489)) (node (lf 1071971074416623758) (lf 1157560358258262098) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 135805995245751) (lf 81367216111636) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 25840603766799) (lf 7896026202248525037592) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686377) (lf 9150666044325327929434) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415255) (lf 74769609474056) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056893) (lf 891795194289405974) (lf 1056893) (lf 1056893))) (node (node (lf 117108525670547) (lf 9372026939125384740892) (lf 117108525670547) (lf 117108525670547)) (node (lf 137451705696443) (lf 1157516373229092878) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832804045) (lf 666609717644263436) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 135247849914394) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 7822320299542938452008) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 141298384584742) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 1125976880844800012) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539297) (lf 130849266532402) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110511187435657) (lf 6862900447727854010392) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 9372062982216054931510) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948557) (lf 137449758998644) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445145505848) (lf 81370840121364) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113811198697611) (lf 7600977376260437671960) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339772796951) (lf 725160912994074632) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 891787497708011528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 891795197376643094) (lf 3326211) (lf 3326211))) (node (node (lf 47832447049751) (lf 7379508364282998194206) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107357) (lf 747686058761961492) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 747674506507796492) (lf 14967070927) (lf 14967070927)) (node (lf 3277107) (lf 891803993469665318) (lf 3277107) (lf 3277107))) (node (node (lf 34636696838159) (lf 9371909852132142661672) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023060679) (lf 1157562554328760358) (lf 127008023060679) (lf 127008023060679)) (node (lf 138554170245292) (lf 78068144357390) (lf 138554170245292) (lf 138554170245292)) (node (lf 3342711) (lf 1107994367903989830) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1409392645) (lf 5829855753602429288464) (lf 1409392645) (lf 1409392645)) (node (lf 1319071) (lf 7896107279136445759534) (lf 1319071) (lf 1319071)) (node (lf 6107553869) (lf 10805379122) (lf 6107553869) (lf 6107553869)) (node (lf 13577380161132323209296) (lf 78072305303566) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9530605707) (lf 7895963151853741735960) (lf 9530605707) (lf 9530605707)) (node (lf 91277957943850287122169894) (lf 8855365006862502707272) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327672045651) (lf 639585916695986184) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298289549712696230074) (lf 9076743921558627172372) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907429036952849055752) (lf 7895918118056491204636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 725157614727577612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869851) (lf 945830695518486536) (lf 6241869851) (lf 6241869851)) (node (lf 3490065) (lf 91267250044954) (lf 3490065) (lf 3490065))) (node (node (lf 7896026205551489900690) (lf 8043699237328807100446) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819325087) (lf 1157533965952270358) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 76972793610252) (lf 1810649) (lf 1810649)) (node (lf 3260743) (lf 108859436351530) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 7527055287578597376016) (lf 10134610055) (lf 10134610055)) (node (lf 100617059377319) (lf 9371927869829187059758) (lf 100617059377319) (lf 100617059377319)) (node (lf 6375989319) (lf 1157555959406379078) (lf 6375989319) (lf 6375989319)) (node (lf 8389566549) (lf 1125977980356427790) (lf 8389566549) (lf 8389566549))) (node (node (lf 112710479093899) (lf 9150368770466037219352) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288703017) (lf 9298140911126400680014) (lf 3288703017) (lf 3288703017)) (node (lf 48934106488855) (lf 666607519426314248) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204578693311) (lf 82471156924438) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 46732801155093) (lf 9297996768450533867548) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 1157540562351046668) (lf 12416524441) (lf 12416524441)) (node (lf 6241869909) (lf 639588115719241740) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 135247849472026) (lf 3277083) (lf 3277083))) (node (node (lf 7969822190145161576596) (lf 6715425583125804515368) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564833) (lf 115459526115354) (lf 1564833) (lf 1564833)) (node (lf 16577847527) (lf 9076689873965052117004) (lf 16577847527) (lf 16577847527)) (node (lf 3293523) (lf 137447141703722) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926016521) (lf 9372062961325334003728) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766217) (lf 9372062981116543303732) (lf 11342766217) (lf 11342766217)) (node (lf 5436465229) (lf 10805477480) (lf 5436465229) (lf 5436465229)) (node (lf 135805189939383) (lf 81371645296660) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 43433863536647) (lf 9297978751853001097240) (lf 43433863536647) (lf 43433863536647)) (node (lf 168228903354419) (lf 9372063002007264231514) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804116164807) (lf 74773770223624) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105597) (lf 82471157055510) (lf 2105597) (lf 2105597))) (node (node (lf 117110136316053) (lf 6715371534432717832222) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 1157533965415399438) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 9224038646573628030988) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 135247850012698) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736280084) (lf 9150485872852442087464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1736904) (lf 1157533967026012198) (lf 1736904) (lf 1736904)) (node (lf 1958123) (lf 666610817961197582) (lf 1958123) (lf 1958123)) (node (lf 3309935) (lf 130849669234738) (lf 3309935) (lf 3309935)))) (node (node (node (lf 900803498022609030) (lf 7822131139562495524888) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1450157) (lf 9298077849736501100602) (lf 1450157) (lf 1450157)) (node (lf 16174948497) (lf 5534653800828964536328) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315055288) (lf 1125981278890704916) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7600770206283894702214) (lf 9150512885654113337368) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65424633258023) (lf 88519813054472) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 74774575661064) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 945838392905187350) (lf 3482023) (lf 3482023))) (node (node (lf 10256777044239291965446) (lf 7600878300367170224158) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12684992669) (lf 141297176690708) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 945832893064888332) (lf 17114587351) (lf 17114587351)) (node (lf 3424565) (lf 1071947978162110502) (lf 3424565) (lf 3424565))) (node (node (lf 86441664234464075638292494) (lf 9371873825534146887724) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 963883583378350214) (lf 141300532297770) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 69826572574767) (lf 78072305106958) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473785) (lf 1126008766682005574) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 2617319431) (lf 5829873768000938803216) (lf 2617319431) (lf 2617319431)) (node (lf 12148121769) (lf 9298059828740921819182) (lf 12148121769) (lf 12148121769)) (node (lf 181425459003402) (lf 141303216980018) (lf 181425459003402) (lf 181425459003402)) (node (lf 16175194289) (lf 891790798524825614) (lf 16175194289) (lf 16175194289))) (node (node (lf 24740957921293) (lf 9297915701458217795608) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458746023) (lf 8855401035659521736776) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308438262509879316) (lf 639585920856735752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020102025498824769596) (lf 1125981278891212820) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 7674638256168252850316) (lf 7600842270470639566876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 725162012774154252) (lf 8120639543) (lf 8120639543)) (node (lf 6107586587) (lf 1071931485487693832) (lf 6107586587) (lf 6107586587)) (node (lf 3293461) (lf 108856349114394) (lf 3293461) (lf 3293461))) (node (node (lf 1253401) (lf 9298086841542593069086) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 88520753315862) (lf 17114325175) (lf 17114325175)) (node (lf 1777873) (lf 1125976880844193804) (lf 1777873) (lf 1777873)) (node (lf 3162443) (lf 1071972167417741354) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 9150404794865009737744) (lf 13355901063) (lf 13355901063)) (node (lf 127005875314855) (lf 9298276001523035996206) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197523471) (lf 1157560357452955718) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 6862999526919656341528) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 9372026966613175435342) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003799) (lf 675614713715015688) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203773386943) (lf 747680004871340054) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10182836931263069331460) (lf 9150503880653881835548) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064422427) (lf 88520082227212) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820701) (lf 639588120685297676) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 1071965570347876378) (lf 3391773) (lf 3391773))) (node (node (lf 50029859676187) (lf 7379517376979811090472) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548449) (lf 130852689133594) (lf 1548449) (lf 1548449)) (node (lf 16577781927) (lf 9076743917160580661260) (lf 16577781927) (lf 16577781927)) (node (lf 3490133) (lf 1071965570347876402) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605864921497911300) (lf 7379400274593406222360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416524425) (lf 7896107283534492270646) (lf 12416524425) (lf 12416524425)) (node (lf 7583965257) (lf 137449758998632) (lf 7583965257) (lf 7583965257)) (node (lf 9150697582724241866934) (lf 747678905359712276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81605370723237347941498886) (lf 7896044216647034552344) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64324987412501) (lf 91270270689318) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609976533143) (lf 1125974681820807176) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 945838390623223830) (lf 3195139) (lf 3195139))) (node (node (lf 954862087250813074) (lf 7822176178857304195102) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094074925) (lf 1071945231530573838) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 675616913275142156) (lf 8523604059) (lf 8523604059)) (node (lf 3375405) (lf 91266444771366) (lf 3375405) (lf 3375405))) (node (node (lf 121508719730837) (lf 9150512894450206359592) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 141298385092646) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772262573) (lf 675618012249899022) (lf 15772262573) (lf 15772262573)) (node (lf 3457393) (lf 137447141703730) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138699) (lf 9150296712871999160344) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9298086856935755857978) (lf 1433647) (lf 1433647)) (node (lf 185823237144659) (lf 630578717978099720) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979483) (lf 1071938082557018132) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7600842271574514024582) (lf 8043744270026546003992) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 65424633159703) (lf 88519813251080) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 945830694041829384) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 1107967979624923158) (lf 3178761) (lf 3178761))) (node (node (lf 87421443301511) (lf 9371765731446508404766) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228341815) (lf 141297177133076) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 1107962482066145292) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 1071947978564812838) (lf 3359035) (lf 3359035))) (node (node (lf 122606218043535) (lf 7379517380278345973806) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646665) (lf 17247830058) (lf 1646665) (lf 1646665)) (node (lf 1648386740299874350) (lf 1125977980355690510) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3219847) (lf 1126015363751673938) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 141837671120900) (lf 3391869) (lf 1108016358136594536) (lf 141837671120900)) (node (lf 999903581619609742) (lf 9150404811357684154414) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12101532535098593320968) (lf 135250735710250) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 140203773255855) (lf 945833992576647182) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1812062219) (lf 6641584554839210524696) (lf 1812062219) (lf 1812062219)) (node (lf 25841409253391) (lf 9298140900131284402234) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211795902611) (lf 630578722407284744) (lf 118211795902611) (lf 118211795902611)) (node (lf 1702429936633724986) (lf 891794097059708948) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 26939175854089) (lf 9372062965723380514840) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322663) (lf 141296371826696) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 1125974681821003784) (lf 14564368585) (lf 14564368585)) (node (lf 3293453) (lf 1125982378402938902) (lf 3293453) (lf 3293453))) (node (node (lf 118209782161559) (lf 7527172388865490616350) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309023) (lf 747686058896179222) (lf 4228309023) (lf 4228309023)) (node (lf 1056861) (lf 747674510937079820) (lf 1056861) (lf 1056861)) (node (lf 3440961) (lf 6979731498) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 6715326490739862650896) (lf 2617434119) (lf 2617434119)) (node (lf 1368103) (lf 9150512897748741242926) (lf 1368103) (lf 1368103)) (node (lf 1712333) (lf 141303753916466) (lf 1712333) (lf 1712333)) (node (lf 137455464243410) (lf 9224317870850037137422) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 42334217805837) (lf 6715398552731947221016) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071953480082833550) (lf 9371927886321861476428) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295916693) (lf 6124985639985762959368) (lf 14295916693) (lf 14295916693)) (node (lf 69827243729007) (lf 9224480003735157653524) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14161207443) (lf 6863008536317934354460) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 747686058225090572) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051474) (lf 9076870015751124008968) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293463) (lf 135247849406490) (lf 3293463) (lf 3293463))) (node (node (lf 84628054252200188107210760) (lf 9298140884738121613342) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516153) (lf 91270269943834) (lf 516153) (lf 516153)) (node (lf 9445732885817342951584) (lf 76973598982156) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342667) (lf 7785480234) (lf 3342667) (lf 3342667)))) (node (node (node (lf 22541129293829) (lf 7600977371862391160848) (lf 22541129293829) (lf 22541129293829)) (node (lf 1035923583082487942) (lf 7822320306140008218676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131405532684431) (lf 115459526393938) (lf 131405532684431) (lf 131405532684431)) (node (lf 1684412239320891446) (lf 9224047658170929299476) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 918828892453732493) (lf 7379517368183718068248) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686289) (lf 9150666042126304673878) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 675614718681071624) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445881518900173848766) (lf 9076545764274534137878) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99516071190675) (lf 9298140883638609985564) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 1157507577135939598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853197) (lf 666609714020384780) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 1126015363751493658) (lf 3408159) (lf 3408159))) (node (node (lf 10404368998033204142090) (lf 9150404808059149271080) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1450145) (lf 141303753916442) (lf 1450145) (lf 1450145)) (node (lf 7584161833) (lf 1071933684913651724) (lf 7584161833) (lf 7584161833)) (node (lf 3473761) (lf 115456506216498) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110511187370119) (lf 6420178589958019465240) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342104577746755594) (lf 9150548930943806783542) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 16174948559) (lf 1157562559160598638) (lf 16174948559) (lf 16174948559)) (node (lf 66528306077785) (lf 747678909788897300) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 113811198713999) (lf 9150485864056349065240) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058197) (lf 1157502079175065608) (lf 12685058197) (lf 12685058197)) (node (lf 9076798002144061571222) (lf 9076545756577952743432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 1125982378402398230) (lf 3285391) (lf 3285391))) (node (node (lf 30238650343447) (lf 7600842271570151194654) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107741) (lf 88520618360852) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 675616917704327180) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 91267250143270) (lf 3359023) (lf 3359023))) (node (node (lf 8117414157133615890572) (lf 8043744278822639026216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 141298385190950) (lf 118211393167559) (lf 118211393167559)) (node (lf 138554573144268) (lf 8781325797102559870990) (lf 138554573144268) (lf 138554573144268)) (node (lf 3252619) (lf 9224317901636362715206) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 9799024774) (lf 3506557) (lf 1126030756914561134) (lf 9799024774)) (node (lf 270365) (lf 9371783754641110941742) (lf 270365) (lf 270365)) (node (lf 14027399305) (lf 115459526115378) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762365821102) (lf 1107963581577904142) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 221195) (lf 7527028270378879615000) (lf 221195) (lf 221195)) (node (lf 61026049810447) (lf 9298276008120105762874) (lf 61026049810447) (lf 61026049810447)) (node (lf 1089990970819895442) (lf 5534662808028219293704) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 138004481663163) (lf 945837292588253204) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 82209907356971112272592904) (lf 7379409283991684235292) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974287311014) (lf 1107974028146950152) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 891787500795248648) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 945847186716147738) (lf 3408145) (lf 3408145))) (node (node (lf 118209782210711) (lf 9150485867354883948574) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 88520752775190) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 76969169731596) (lf 1827025) (lf 1827025)) (node (lf 3162439) (lf 945864778902454314) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 7895918111459421437968) (lf 10134560903) (lf 10134560903)) (node (lf 1324083581899038726) (lf 8855419035764380090414) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1679501) (lf 108862456528966) (lf 1679501) (lf 1679501)) (node (lf 8121131093) (lf 1125977980356329486) (lf 8121131093) (lf 8121131093))) (node (node (lf 95117487743115) (lf 7822203197156533583896) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719405) (lf 8855401038958056620110) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 7748299118475156291592) (lf 1761367) (lf 1761367)) (node (lf 140204578889967) (lf 891795194289274902) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 29139004497941) (lf 7600896313666168111132) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 141296639819788) (lf 12416622761) (lf 12416622761)) (node (lf 137453719216338) (lf 9224479997138087886856) (lf 137453719216338) (lf 137453719216338)) (node (lf 3490073) (lf 6979731482) (lf 3490073) (lf 3490073))) (node (node (lf 119307280490633) (lf 8043564134837543878696) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 17247387674) (lf 1564861) (lf 1564861)) (node (lf 16242262246) (lf 891789699013197836) (lf 16242262246) (lf 16242262246)) (node (lf 3195219) (lf 1108016358136594474) (lf 3195219) (lf 3195219)))) (node (node (node (lf 40134925950981) (lf 8043744265628499492880) (lf 40134925950981) (lf 40134925950981)) (node (lf 57727112241161) (lf 8855364995867386429492) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978771065200782) (lf 1157562557281550418) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 140204310323415) (lf 891794094777647124) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 43432789811215) (lf 8043600154838469885976) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 9298239996915272777818) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 74770146344968) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056889) (lf 945838390623158294) (lf 1056889) (lf 1056889))) (node (node (lf 117110136283283) (lf 9372062967922403770396) (lf 117110136283283) (lf 117110136283283)) (node (lf 137451705696443) (lf 88520215838734) (lf 137451705696443) (lf 137451705696443)) (node (lf 16980353237) (lf 8781316788803793485836) (lf 16980353237) (lf 16980353237)) (node (lf 3309863) (lf 137447141605402) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 7896107275837910876200) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867593) (lf 91270270042150) (lf 14295867593) (lf 14295867593)) (node (lf 66528037642281) (lf 9224479999337111142412) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457381) (lf 7785480242) (lf 3457381) (lf 3457381)))) (node (node (node (lf 110512261177481) (lf 7379409281792660979736) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068316686594672508940) (lf 9372080996614564446262) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027432081) (lf 141304022384756) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 1071938082556952596) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113811198697607) (lf 7822347312344609701912) (lf 113811198697607) (lf 113811198697607)) (node (lf 31339772698647) (lf 1157506477221642248) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 945830694041763848) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 9224263832052555104278) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856673923078) (lf 7600869293167915466782) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685058221) (lf 88520618491924) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 76968632729612) (lf 17114587355) (lf 17114587355)) (node (lf 3309875) (lf 945847188192903206) (lf 3309875) (lf 3309875))) (node (node (lf 52228882882575) (lf 9372026945722454507560) (lf 52228882882575) (lf 52228882882575)) (node (lf 118210990497927) (lf 10804936746) (lf 118210990497927) (lf 118210990497927)) (node (lf 138554572898476) (lf 78068681228302) (lf 138554572898476) (lf 138554572898476)) (node (lf 3408249) (lf 1126008766681907270) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1105927) (lf 6715299469142098378768) (lf 1105927) (lf 1105927)) (node (lf 1319069) (lf 8043681231726390607918) (lf 1319069) (lf 1319069)) (node (lf 6107553803) (lf 8657895474) (lf 6107553803) (lf 6107553803)) (node (lf 13577380161132323012656) (lf 1071934784022134798) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1155085) (lf 8043537104443686584344) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 9371873840927309676616) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135158293) (lf 639585917232857096) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372076526007534436538) (lf 9224317874148572020756) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 79724190736521) (lf 9297870667660967264284) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220062870) (lf 725160913262510092) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909905947) (lf 8781596009781667708936) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522833) (lf 1107976775717404698) (lf 3522833) (lf 3522833))) (node (node (lf 7896026202252887867526) (lf 7896134291938117009438) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325179) (lf 88520753217558) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 1071933684510441484) (lf 1810641) (lf 1810641)) (node (lf 3293511) (lf 1107994367903711274) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 7600842263873569800208) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 9150666020136072118318) (lf 96218610196615) (lf 96218610196615)) (node (lf 7449731143) (lf 108862456627270) (lf 7449731143) (lf 7449731143)) (node (lf 8389566517) (lf 6124994653782087483412) (lf 8389566517) (lf 8389566517))) (node (node (lf 112711552835723) (lf 9297942723055982067736) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288702993) (lf 9371927887421373104206) (lf 3288702993) (lf 3288702993)) (node (lf 52232641470487) (lf 9076464691784659927048) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310388959) (lf 1107967979624284182) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 46731190509573) (lf 9371783744745506291740) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622825) (lf 88520082128908) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 639588116256112652) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 137447141163034) (lf 3293467) (lf 3293467))) (node (node (lf 7969822190145161576584) (lf 7379508369780556333096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105535) (lf 141301337702426) (lf 2105535) (lf 2105535)) (node (lf 16040911047) (lf 945832894541742092) (lf 16040911047) (lf 16040911047)) (node (lf 3342675) (lf 1126035154961088554) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926082057) (lf 5829873772398985314328) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 7379535399074901999670) (lf 97318121824393) (lf 97318121824393)) (node (lf 7583965263) (lf 17247928424) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957968363734) (lf 1107966880112656404) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 43433863667727) (lf 9371765728147973521432) (lf 43433863667727) (lf 43433863667727)) (node (lf 168229171789875) (lf 9372063014101892137072) (lf 168229171789875) (lf 168229171789875)) (node (lf 118211661586583) (lf 1071931485487054856) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105593) (lf 1107967979624415254) (lf 2105593) (lf 2105593))) (node (node (lf 117110136348821) (lf 6862945487022662680606) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124085) (lf 945844441963970574) (lf 4094124085) (lf 4094124085)) (node (lf 16980353181) (lf 675616911664529420) (lf 16980353181) (lf 16980353181)) (node (lf 3260715) (lf 137447141703706) (lf 3260715) (lf 3260715))) (node (node (lf 85837127663781805736280076) (lf 9298059825442386935848) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1736908) (lf 945847192018108454) (lf 1736908) (lf 1736908)) (node (lf 2056427) (lf 9076464695083194810382) (lf 2056427) (lf 2056427)) (node (lf 3342703) (lf 1108016358136594482) (lf 3342703) (lf 3342703)))) (node (node (node (lf 900812294115631238) (lf 7895918115857467949080) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12684992653) (lf 9371864826031473524794) (lf 12684992653) (lf 12684992653)) (node (lf 1728595) (lf 630578716367486984) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 891794094777843732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7600842263877932630150) (lf 9298086838244058185752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258007) (lf 747686057956655112) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385241) (lf 1107960283043020808) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 9076743922658138800150) (lf 3514795) (lf 3514795))) (node (node (lf 87421443301523) (lf 7896026205547059920926) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091053) (lf 891801246838079508) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 76972793479180) (lf 14967038111) (lf 14967038111)) (node (lf 3473717) (lf 91267250585638) (lf 3473717) (lf 3473717))) (node (node (lf 86441664369572614550798358) (lf 9372026947921477763116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035941177416278150) (lf 115459526115370) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856700463) (lf 1071934784021938190) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506553) (lf 1071972167417921618) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 4764803079) (lf 6420169578360718196752) (lf 4764803079) (lf 4764803079)) (node (lf 12081004712) (lf 9371846805035894243374) (lf 12081004712) (lf 12081004712)) (node (lf 181425459019786) (lf 10805477426) (lf 181425459019786) (lf 181425459019786)) (node (lf 1153054011731607728) (lf 891790799330131982) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 42333143965709) (lf 9371702677753190219800) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 9150548940839411433544) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262711230484) (lf 639585921662042120) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16980599005) (lf 1071938082960162836) (lf 16980599005) (lf 16980599005))) (node (node (lf 7674638256168252850312) (lf 8855220867485170778140) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 1157507577001721868) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 74774576168968) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326229) (lf 115454224187418) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 8043744273325080887326) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226783) (lf 141297311449110) (lf 12819226783) (lf 12819226783)) (node (lf 2105561) (lf 891789696731332620) (lf 2105561) (lf 2105561)) (node (lf 3195211) (lf 115456506216490) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 9297978747454954586128) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 9372062977818008420398) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 1157562556476244038) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827109511255) (lf 675621314945531924) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 774704907479523466) (lf 7379508360984463310872) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702697) (lf 9372062995410194464846) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 675614714251886600) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099734106334) (lf 7748380190965030502422) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10182981046451145187332) (lf 8043708243428550230044) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 32439015923739) (lf 141296640360460) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369933) (lf 5534689831825006821388) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 108859436351514) (lf 3440925) (lf 3440925))) (node (node (lf 32437539397643) (lf 7600878305864728363048) (lf 32437539397643) (lf 32437539397643)) (node (lf 2105533) (lf 141303216979994) (lf 2105533) (lf 2105533)) (node (lf 15503777959) (lf 9224317869750525509644) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 108859436351538) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869319544422404) (lf 7600761203478323494936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 828759099802173576) (lf 9150485880549023481910) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416017) (lf 141304022384744) (lf 5436416017) (lf 5436416017)) (node (lf 9372063017957162926262) (lf 7305658332095684329492) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 81605370723245044522893318) (lf 8043618169236979400728) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11363464596172608782356) (lf 10805583914) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804653068439) (lf 747672307753074696) (lf 135804653068439) (lf 135804653068439)) (node (lf 3219847) (lf 82470351814678) (lf 3219847) (lf 3219847))) (node (node (lf 954862087519248530) (lf 9150341752166807830558) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074909) (lf 1157555955648282638) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 7305586270103599759372) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 91267250077734) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413179532) (lf 9371873823335123632168) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1468220762757857351) (lf 1071947981584711718) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980517069) (lf 675618012786769934) (lf 16980517069) (lf 16980517069)) (node (lf 3482023) (lf 1126035154961088562) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006739467) (lf 9297870665461944008728) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 9371873833230728282170) (lf 26941189349415) (lf 26941189349415)) (node (lf 185823505580115) (lf 7305541231908302716936) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979451) (lf 81371645493268) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1187857) (lf 8855401009271242670104) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 891801246032773128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 74773770420232) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 1125982378402840598) (lf 3211529) (lf 3211529))) (node (node (lf 100615985504407) (lf 7379535385880762466334) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341807) (lf 88520619098132) (lf 4228341807) (lf 4228341807)) (node (lf 9371950412022486253726) (lf 1125976880844062732) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3506491) (lf 1107976775718043686) (lf 3506491) (lf 3506491))) (node (node (lf 122608365592719) (lf 7600878309163263246382) (lf 122608365592719) (lf 122608365592719)) (node (lf 57729796874311) (lf 130852689133610) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507191861423) (lf 747675610448707598) (lf 132507191861423) (lf 132507191861423)) (node (lf 3244411) (lf 1071972167820623954) (lf 3244411) (lf 3244411)))))))
set_option maxRecDepth 524288 in
private def p30907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbdc14785bd0b723a8286ac16322412cbe0f5816301924464896886321aa44b443780c9043a21a41af9131165e0ddc43f86cd0a8607643a186f7101e1a6431c862d10ea21f42838678a26321a436a86d710fe21f43168b3ea25b08648965119839a058c88c8863226243564328363044a360c58d8d47162e350c12883cd06d20dcc436887f067e150c13781d921aa1d8a6c1c2e7165f43fc5978d83226a09441e65135965a0cfc5944d839b020cfc6c14b2f965e0cfc59551338bae17aa898c21d02b235146a3833f12fd44660e6816321ce4464277850b0a1e14442828961131a262c4c783630a7a1b3c0ec873d0e7e1bc437987c30f7612cc24c511d86be4472896c1b121ce44b40a3850f06be25b2897c21921ce167c1e6512d843206c487381470292143c288896d1316263c190853d0c6644ae0ec82e30e7e1fcc3ba51298c4216ba893c3cf02bd446610c9119036143460648215224e0802344c35f075e0dec1a883910d1221ac43f831b21a1449e88581c12229449610e9123879e031a890d0e7221b142c886511f86b60c6419883350656254c4aa911d85a20df485fd0bf05bd446e2df85aea2330864873859f0a16143c0af895922030dbc16283cc92ff444c87f836b12fd39761d98163222e07ac064910b10c621bc436846b07220e4c87980d110e6097c12585bf0b7211325bad117222644041ad8e5d10ca218c1288b75044a0dcc43f85430b0d445e10c81b0a203444c88083bd036221b41b48224a22b0ed40648203073e16342b8857b21ce22cc06888f2a227085410051118bae16ba887d0e7221b143c1ea510b876a03241018395073e16342bd90e72213236c06888a8a1ff0d2487f820112ff21b40db897ea1d7255c19a886c9cbb397419f8e5a96eb43ac19f8b7316ea0f32883c743075a1bdc3c451058bb2440e2dc829d0d66184a880c34921fe08040d8886ca1ff085410c886c93af22740db89d6a1fb2fc45f783cca1f71acc3054bcd97962f341e650f987220d2287bc03f001d43d61728253044543b60ac90ed02bd43ce4b281b710cd423e240908f0e4143c63e98756a1df108420e50ed8a16439a875cb6f16e20f32874c41b2092099a0dbc2190a1e06da873c219036d1c2638487fd0f3d1c962de85bb0082003a115d0c90022011c02281eb0e4a08ac6c750e5a1161ec2401c7bf10051c960008724a1c716dc2d750e186ce434225bc7e70e1512ce25b84b30b11437e2da85aea1bb1e4436f879f0835436e35785b50cc1436626a8490a19b049486650d78e161b8c3a5822ea1ab1f7c3a046ad8d96159435650d38d961ab2868c6cd0a860eb40ec878510121cf2392c2f30e49433e13d8224a193073407f90c8a19b129c24746e78006072c39a86e70f46107a865c7b10fff1f9c3ff50c984f6431621780c68e4b05bc39286e70e9a08c2115c22b008e0a1c86250c78ea60992862c00300020bbc132422b820e084c009801106c608ac2c3c1d90e821bd43b1827085df41643a9422b83d60114023828704560bbc17c83630022084c083858721870eb43c286f10ebe09c2860c5bb0cb942fe3b987750de21bcc3c2873f075a161c0ec422b800208ac0b7874d217b1f4c3924ac18db21b543698ac10bea2aea850d0a107c142ee3df8796a173190c2e983e2a16f104c1ea50b5802a42ce83f800720ae1cca858c00f005a097a563c6d90dae2b1a377c6ef0eb542be2d88c48a15b1d64855c0070dd31bac37450a9883e41248155039a0720f82853c6ef0ea142963a883e521471bbc3cc50978ffa1c22833d0670465423626b803d033541061db90410bb21b5436983bf212e4232850c7970f7e1d3a84fc49307ad42761f083fd07a5425e1db90410bb21b5436985990b220efc84b8528a1371e4436f879f083d426684883e4958f17442e98ac6a12f18941a48690a12b0f94849c48121231e44847c7fd0f5d42361a48692a1171f9c3d050418daa1b4c2eb90410d2642261df83b70691421e17a82d8a10b14745e15083978616c45dd50818102073c00a80ac8e331fec38c507f839e0722535c5c314d541f6017800ea0f718b4315907985ae41b423f50778f7e1ed283ac7d30f65410682085990b2214a2839c02b046141c61448264a0df120416c906d8f6a1efc3b7506b80460a4c11950698ffa1da2820c5d70daa1b4c31290410d21050e0e780150285419e3a486df0ed20b62832c2f31745418e09290628e071fec3815063894e057a830c7d30ed9417e20e905d800e1e8482bc7e70dc1410619d85130db21b548208c01177e415c2f3505b822e00b404980f6a0b3406c1175057811a1b6436a842120a21e94375875904ce09ac2f450418db21b542f3833b209e144c210904120ab1d6437587a520a1414e3228a3ea0a3024420e504f97fa41362d88c04a087024c821504ba08e107a824c759208f1efc3d25045811e107a821c039001d4106144809104d140fe21b903d883e40ee1f29039a04e1e7a81bc6d70da6135432b503584d60992819c4d707f540c636c86d3145e28d42f9841ea05f00d4007502d8126003a815c08d04d140a63ac8268a04f1ff43c847558fce1d52812c4d70921408e013802b172940861449017203f08cc80ec75320371ff43a45019886e0f925cdcb9b05122e3280bc08d051209a280ac3e307fa0f52809c02b0465) (ReplayFast.packedGroup 6 0xa2c0b1800300020eac1ab886d038a0e441cb83930e6221ac44090f30dbe0344390817109e2158432285890f821bec40886a90a421b9a89ac383076e0ebc0f580450086004400982130212041c023804904560a2c1008857042e21bc431816301921544283814d03ca02cc0079135067644ec87980d110e6119402085a7047615e41d2513b86f60e641d0886b110244e636582dea26b010c0088013042604240838047008a01240f5822b0516080443785070706058c436839321e61d86068887308ca0fac209438383d6011402180110026084c0848107008e0124115828b0402215c10b886307060dc43b081e30aaa155c10e887110fe219487fc3650f591d860f580450086004400982130212041c023804904560a2c100885707060dc410b886f10c6058c064814b02ae21d410e886504e20f3415f90f301a221cc3b0876510e2155487f81e48ecb14e43b250ff88ca02d400783eb08261d8e2c6844a80830fac0204761808601140248163008e218c42b8371043a21941ac90fe84e31b5436b887f10fa14ec1b2862b09ea127c13887bb0fe61d821c1c0430022004c1098109020e011c022804903d608ac145820110c6215c43483830ec6448410b81e3079a15542ab82c510e221fc43283610f591d8e0f580450086004400982130212041c023804904560a2c10088570ec644861ba8224901b13bc280850d0a0e21dc43e8875064218cc29d84c08f5b14fc3b2c271084a1d943e587ac8ec7084c083804503d608ac021801100260424023804905160804434838310ae085c437886302c60f3416282cd057e219443d90f306ba1b440688873224243240f285330aa2155c43a887f0c7209c434e87630fbe2032864c21703b64322890c6d106ba004400180010ab215b42bc857310f2220443b838d0bea447c0b787210dbe1cc40e282610d0609bc35590d10eb9447e18d8645223b0eb4869910b8f0643464098810a193119443485a709de1404286850710ee21f40ae88750642049431984c10a6a14a443c43838026000c00086c90da61b5436b888110fe21f41b0862d06420b8c3b986f10f0a0eb41c18389038a05bc3988e5d8ffa1c826c1c6c90da61b5436b888110fe21f41c6899186c20c844c5c62d0d11080602180110026084c0848107008e011402481eb04560a2c0b180c9042a0804101839b073e0e8c885837b075e162c2c6858f0af61d040f181e512c225b436582df0f56263c4c5888501a222424c7c8ab01a223824c5c3b31315263632086451201262e0ab814b0086261e4ab8587816a0f5a16fc35706360b441d6858705bd25fe404877292db22e406888f892c3229c06888c892af003c42fc25f007e104a3d5c8a501a223023a0c85b01a2217a145c163019208640d890e709de16342ca859f0a16143c2888505040625644c6898b131e243c367815112da18cc190828b098214e429d898713220de41e681e506f602f44b0835d0d130b8c1d685878ee620243c244c18d9e127c3dc86f10f861fbc2c484c10cd50a2e16282bf12c243cc1ae82e30ee61dd437886f30f0a1d841d6828b04dd08ae0f58163008a011c08382130192004c00886890cf608ac18c83b10772444c2c38863065e0ca4434886b223a0d34875458787720ec419a911f069a255a115c689045607ac0b18049008a011c08381090426032400980110086434486a886310de1d043d58b1b16322c5c6a1825112fe0f346c18869043a21941b191210b0d360e1bd835f1b0621d429e81d90e7a1bc43c283ad06360c84435887d060e19de28686769b070d7c1bd8507079e21c42a081d90e7a1bc43c283ad06360c84435887d060e19da4bfcd83044a0da44bf4d8386d625fe43683451a891eae4378013002225fc6c1867b039a087443291350f56056a6c1c67b039a1eac0b0497f8022010c6c18011008625fa5bac7b10e671f9c399497f844a25fc1a283431b1d1d06021804502c607ac024801100260424023868921aa08ac0838b75219e03fc10981eb02c6434486a886310de43240e6821d018e02fc43283cf00120d8c43a853d03b21d0437a876304de0d1472e50c9a27243223d5c3b7075e12ac3d586a306ce21fa89cc1cd043a02fc432800d06c61eac0ad50c9839a44c25bac043008a43440248047020e084c07f80c900260044864886f10c6073410e80c7017e00345ba83cf02b5432602280472192218a898c159225b05840069119879e0302864c67b044a0b1413b834f10da0d141a190fc8d1308ac0f5816300920114023810904260324009801121921a241d89113165e218c437832f04a621a41af81cd2262350a597c331066a088a344d0c9045607ac0b18049008a011c08381090426004c008804321a22cbc88c912d10c61a244328225226a44de1d782e8a26b0d8c0a7858790ea14f42c34689843a07ac0b1912d10de21a4344886906be0734898c1610f570f3c438854103b21d0437a87ab0849446602180110026084c0848107008e0114024822b2192058c8688b2f075e07ac86a886f2232089417481cd02b62194890c363079e21c42a08586a2330114021816321a207ac02390d510c60874021804502c643440f580110026084c084804700924324083822b165e43540e6815910d21a266aa8d431a8e07ac0b18d45067e175c436839107261a2443590f30b5e)) (q (ReplayFast.packedGroup 6 0x35023b3c78507590bc602080110efe152417680ff22590bb62a482030082012402281070426004c00882f106f60ebc1db876710de033445583a107260e641764767808203fc00980110ece1df46a0821d21891df62a48767008200443be877f9af616c46bb477d82b603fc89247678a920104009801102b2433c6a0472584be0a74227436382da2322178c549040601040248045020e084c064801300221c94437885d019a07b40f780cf1156238415f876705e2087445142f1857e0d8c0e8873b0e7a1bec37888110f0a0a8c15482350be2181c46388eb0d96434c17883ac8ecf05645b38b6b1a820f343a0c27704491c962a482030082011407f80c90026004400187250e8210c43b38b6716d6350488080c7084210b420d87a10dc61dac3ae858d0af215cc5b582db1c9a19e416a82eb05ee196c72b475d88ca1d742d3476782c603fc0ad912516422c9417383cd1ae20afc1288d6d061a0bcc3b2c86b019a229a3a0c0ff0e4a1d045b38b6b1a824404862474181fe056c3a0912516491d060b180ff043a0f3c0638b2105ce0f346b882bf04a20c346b682f312c11c960ac8b6716d6350411282c504ee0f3232fc48b091a189429645498086435224ec21d017d0e561ca80d1019e25921cac989019a2842101c1630192127410143838d520d1e88583ac84070e0c10a8163008a011c064865f073e080c44280d10a922242101c21502c603242a483470cbe0e8c1cf839b072a0ecc1d78383042a012402281070426004c0218961131e25b488486cb05f61eac101858b0b1a163c0f181e50296055c4c34203842a058c06482028dbf196c39286590c46003c1f784e4868f197c1c182150082058c02281070192004c0088043068e15262bd8202868f0e8c1cf839b072a0dec0b1821312da44243a086cb06b644540e886df0d061d0c1a386f70efd0bb642e88eb11b2231c365835b03a21cec39e86fb0de21df43c283ad05da0d1c33d86830cfe238c47485490d4515862b088ea8ec30854101475d8816112a398c3eb001d1c86232841307d2092c12f465f82c60324889465b8cb616ac32f46df842625b43a0896103a20e2417691068d171b2c36789068c730d0416c45618d96156a2aec2350619156e46388bf05f623621c1c1630192010c1c1849d8762444a23cd0690e41114637987f08757074c1cbc5890e7a20243e14383842a058c873858d04050df654d8a4714b61b3c16f41c58a6a07121acd10703a108ae299854b0aa221e443a81c58ab611e2020c2130212041c0238045009207ac11580410192058c1d89113038a218c19b887d00260cbc434832910d61b3c17d90eb07720d2217dc37d05bd0a561e083b10192141c0a6800f046e1d844334237846e0a8a0e2c3c307720c640b180130086000c0008331066a0cac19c890912b225544a9895f0a1e06cc0a9895d0c6613d4100835d06ae25440e284990e62256c36f85390e4213040b842018d9e0b8c3b986f10f0a1fbc1d682fb0cd5010611581eb0092011402381070212084c009801100860a2c1008857042e0e0c1d7804103c6076e2a881c78aaa0f5a020c1c707060ebc0f580450086004400982130212041c023804904560a2c1008857042e218c0ab8875043a219402088710eca0d940ed887f0aae07920edc0410086004402280490026084c0848107008e07ac115828b0402215c4318383038e08740ed815710ea21c429c886502c6000c00083ab06b20d9443681c510fe0e5c1c98731110243cc36f80d10e4221cc0b8856108f221e42b6868b0a5901060f580450086004400982130212041c023804904560a2c100885710c60e0c1d781c7043a21940ab887502960dec10b886f02c603242aa846b03ca02d4007855d0c7221cc1f58041044e08ec11b90f3093a0cec13083a504de15e43ae84510df617c43b38294893b004c001800110da07141cb873111021b7c3658721093a05c231cc3b301a243cc11b825e8abb010c0088013042604240838047008a01240f5822b0516080442b81c702960e0c1d782170aaa079405a800f10c60874432815710ea21bc0b180c9000600041d5835910da07141cb83930e62220487986df01a21c84439817107d612762b0849d0ada21e429a8478893b11ac2254499842e155405e81e4838f0e0c1d781eb008a010c0088013042604240838047009208ac145820110ae085c43481c703c614cc2a585510aaa155c43c849910e9071e02180110026084c0848107008e011402481eb04560a2c1008869044a0e0c1d781eb008a010c0088013042604240838047009208ac145820110ae085c89a8875038e0794299854b0aaa155c43c849990e221fc89e86cd0c721f24340869910161bcc3dd851d0939071e0f580450402010c0088013042604240838047009208ac145913510ea21bc0b18383227643cc068887308ca0edc42b8217000600040ed80bd10e214e489e87c9067644fc44083a50d960bac0b787210dbe1cc40e3855d08f221dc28085730b4d11e627884790b1212648a0c7c310121ee289fc465076e0dec1ce857910d6169c16f850d0d9e21f23e4c37b0006000443681c507220e5c398886b11021b7c18d86cb0e420eb40b8878909e2158437b87c90b1144ee1c9913b10d944f629c838306f6080402180110026084c0848107008e011402481eb0456) (ReplayFast.packedGroup 6 0xa2e1eb85550b4d08ae0218011002604240838047008a012410181d102a2010410980c9045607b40f780cf06be0a2c277859f0a021434283853306c60e3415f82170a82233448088fb06361b3c31982fb040223741aa84b28a830afc10b816d11a6232c3678541038a0f342a488ce86c723c41c6836285170afc2ac828b08ca0d641f5838d042e1a2446689010d9e0bec46e836d07260f34369865b120619045e3468982da234c2a086890da6235c32d863f178d1a2610b83cd07420e4c46b88c50c7e0df4467855d8a96228a2a0c3210d9e0d541bc83ad11aa1e1431686f10ee60b8a145c2bf042e0e34464831b0aba0a2c47a86cf05f6236c1b683cd0daa150447b455d87420e4c47c913911b5156646083eb0a67230c0b6838d11750d7e066821702c6032424e88a506be16342ca859f0eb90d7e23280cd03de07b41098359116a1b3c19083eb116205b43b2853306be1b5445b854186c2262a1afc21706be169a299c54b0aa222cc0e288ae86bf0c84367856d0af222cc45c863f06fa22a41af82c511420d74861437d86421b3c1be43eb88ca0f9c20943598dae19e2115c0430022004c0848107008e0114024820303a205441098869045609f415f913b071a21ac1ac828b10f90d660e882170406011408382130026000c00086cf06420bec1ac886d01be0db438583cd0dc61b54391887f02e20d8431684f304010e3615f823504bd0d6619086cf042e0bec436836d079a1b4c36a86d9110221fc43d83890c820d842f983470d590a2e10b86d722420f32115c869042e058c109849d21e60a2c1158595101a21fc1bc81e2845721a46c18465042e076c43b83590cf221f4367822a870b0db41c1c21703c50d66232841307d61c841628224851721a46c18217051616342ca880d10fe0de486481e485bf14e424c88708517085c4348d83051621f4367846503b621dc16f822b86b208ac2d3435986421b3c2ac856d0af221e4440863f071a0d641af886d06fb0d5c341838286bf085c1b6839107990d661c683210d9e0b14166886510f60d742fa911c83b7119410b857303b6169a16fc869042e360c145887d0d9e21ac17d886d0642119443b84f305be21d431984c1038a14cc451887885bf21f44358877070a1b3c2328869042e15442d385590af2220416f82c5059a219443d835d0bea447a16fc14d06da154410b81e512ae02cc112428b8a1a19e20a8c21702c6084c0d890e7036e05440a981450b1a16542888505051603340f68359057e0df429b835f05be0c6c1908a5e8a6f0e642ae42df86be14dc16f86cf153e05b452f437d86da0e4c89742df85be0df41ab8a5f0c661a2229bca5702da29c21afca4302da29221acc2131426285450d86cf038a285c176c65f0a510a2e0e6828a83a3080c0208049008a011c0838213002600440e8831905da0d64446895912360cc419c81ed136e14dc4ea435986320cbc19a8337117e21bc42e854111cd0bb60e883c107620c64101804102c60114023810704260324009801100860bb4334886310b203340f680cf110a2244392835906be221c193833311120a8c154816d0b72181c44a82490a0215cc1f384eb0012002c36f472588ca0f141e086cb0da2227c44c86070c3d19a6198822285f30ee41d8834885db07441018041008a041c009801105da0be22a0c1ed0a6f0d7c367835887570344067886685f30cd4194832f07820ec418c82130192094c7248e4b05460a1c3b2885b114a0bcc17c835f217d0bb60e8833506520cbc1e083b10406010402280ff019200440ac8161001600341e780c11ae21e840e9c25305450746101804102c6012402280470212084c009801100860bb40e8888d12b2246c87381ef09de142c28889cd13aa14f436783aa83a30bb4101804102c6011402381070212084c07f80c90026004402181b710c6216406681ed03de033c442889103a2074a259c3930799074e0b18b6716d62da411182210f920af41b78897079a14dc1d083930732074c44f888b11121cec341816d0df6225440885010ae60f9c275863d0d5107460b181b710b2218c0e88b21164a2c8c11182210f920b9c15e8897079a35c429b83a107260e640e9889f1116222439d868305ee1bec40886a883a3058c0db81d108ca0e64444816d112a15cc1f3844a83a311940b181b710b244c446c888b06b6074439d873d0df61bc440887850f8612cc0068125017e030415e836f085a1c94294844f112e17c42ff86071132227c36886830d5512ce0b181b710b244c446c888b06b6056c88c9123016e12cc44786c90dae2f0c2a083ad113619a42c444b388ca0af41b780b70e4a0f34253888f08962ed456d854107ce12cc44a48d986d20d22453c79107c5228e2b685a690af141c256449d893a1df23e4c56d05e21d723d5c56b0b4d1c962c88593079915262b684650e49127606880cf21e50bc62a2854707ad0bb62a482030082058c0248045020e084c07f801300220bb400682f110de03340f688ab0f560f540a7849c8f5708942b088bf0f5621722b0c3a107260e642b047ab86be074439e86f10f0a1574463831b21c20eb447486d10bc2239224ec49d1a811e863d5876485e30bb4178800d008200443d0877e8f570bcc17b8d6d1afa16f412547a181fe12723bec873019a22b2178c0410026004411282f104f6))) (q (q (ReplayFast.packedGroup 6 0x2c1a2b0c5a307960f2406380c50126047a2aec20f2255156e171897f0e5501a62d1859f07920f14034885e8ab300fc12f454b8b460f2c1e4806f024114ce17a904118e10e5e36b86d315561b6455486d5077e0edc2f785330bce175c10e89db0696173c1cb8a768a671b5436c86d30dae2aac5568a4d0c5a179c2eb853318dd152613d85ee8a831cf4404872a8a731bd43ee45338cf61b4c36a8aad0b3216441df83b7069e14b453b8681154d04d609a8131124913c61e483c5216113be1b0869c89832024403449d8da61b5c53686d5093a29bc259c62918ad127636986d714da1b6453543eb98be146c621439798322ff41a08c5e871307043408bc8870b31bc602834118410df630885a90c1d0dee5c081cf17850db62cf83cb078a06d401781b886c716641e583bf03c90d7e1df83b720820d321aec08b08350c6e61f843718cd0c661a0906e85f71b6436a85d50bcd0be624082df800e1ecc3e986e4852b16dc1fd428b8eaa1ec2115c00700be1b6c101c7fb0df908063a890a307c507be1e483b7007e00e415141ed807a0fea0edc51b08fd074e36985790b4d07462a581e4838b0e5c0ec41518b22112a0a5c3b70b22081a020c049008a011c08381090426032400980430406074410b8041078a052c0a88863111a03340f681ef019e22144488725038a0a2c2c685950eb9071623283c5042e154428385a7063615e42b98897113e22540b68889065a0c9c44d88870c7e0df444583b921f10546064815107820ec40e941518652052c1d587650efa0544066816d115622c40d8c50107d505460a583ab0efa0ca43b28337065e0f141dc8319042621bc434887d0d9e0bec875815110ea13d4319820106ba21940d8850110ee0b7c26041b188ca076c18d8877038a21e20a8c551070a154419783b9042e079411280b30529052e1098331066a0cac19c814b03de033c0a889b7137a275436782fb05f227220a8c33906560cd419883c50632085c0b1850f0366054c0a88465063606c411589bb13d627844f386cf09ea18cc29a84b2836305b44e289b51382271c29a84f50c6613020a8c9dd137226fc36782fb05f2272a0a5c33906560cd4198895312aa257c36782fb05f243aa020c1d10406058c0248045008e041c08482130192004c00880430082052c431888d019a07b40f780cf110a22440a881b10d921b5436b89d711360d7c299889286bf055c58d835584f608820d8c1b106be224c145858d0b2a140444a81c50712225a0a8c163110e054436486d50dae275c4c8889a82a3221c4468465042e058c0d8815111260a2c277858d0a02143444a889b02da0c84319888909820e6429d889d06f20f34227829906190a2e4498465063608ac44b81c511290546446850702a108ae23282170ae60a2a0d8c4650d961b4444f88990c0e0b0c30f4151910e2234232821702c615442d385790ae6227c44a86cb02da22241cc8151079a0af4441835d0cf2226c19090c282a322341aa837506f2220c4eb87ad079e223a0a5c21702c6084c0d890e7036e054c0a2858d0b2a144428289cd13aa273c36781c505da2742020c1d10406058c0248045008e041c0848213002600440218151008221bc06681ed115608ac0a5427189fe0f52115c35f07a9052e15f8217117e15840a583cd0d921b5436b88e91322239a0a5c36d06f223a436685370ab501060218011002604240838047008a012410181d102a2085c0208163042608ac1b8827103da07bc0a584ef0b1a16542cf85010a1a141c1b182bf079a0e841c983990a720dec466890311ba26342a0838911f90dee1d083990d160e2424e4363819a084c45888b5115e1b3c0e283891165052e06781ef03da084c1bd836309e2052a299c4f50a65052e15f85a30b32052c2ac4539919605b447d44f182ae2daa1b1c2bf06e2085c1e683a107260e6433c868b06c60fac47c88db119223d4320835f11de13d42a088f30a9615ac2d3846b11da14e42c487c30de21ea4212436386e2085c15f83cd07420e4c1cc86790d160d8c232831b06be127446689011206237447d88fd09ea26342a0449d82da232c0e288ce86f707bc0668163042612741f588b106be22bc278837b0d921b5436b88b7116a14ce315853b096716248a0849e86f7119418d88b3038a1b3c33c88b484e3084c138837b0b1a1654280850d0a0e21dc43e88750d9e071443c838982960bb21bdc38d10d60dec43983eb096621da1bdc38d10d60dec36486d30daa1b5c36c888110fe21f443d856507120c7432085f321a6204437d8783075a0d94299437b871a21ac15f8371042e0f341bd83a10726220443685650aba19e443e864106be21d427a85490a8221e42a587aa8a831b2c29a86830b121504354455d86e2085c15f83cd07422204365837b071a21ac43b86450cf221f4279835f10ea071443c854b029615242acc371042e261c0f245498aca1b2c235847110e221ec29c85f30b12434c2a0d0d10f8109c610980c9093a09c42cf85010a1a141c43b887d10ea1b3c0e2854110f1052e1b882170296078a2a0c2170f9109c623283eb10ee0d6443e86cf06be21d40e28879063609c4299c21d10c90d7e1b8821706bd12ce1ac887d0c8612cc369865b178d12ce1f5887706b221f4367846506e2085c18d8879038a21d41afc55102ae078a18dc2170ab9) (ReplayFast.packedGroup 6 0x16142a1853f129a0e5c05e80b913ee214c15b81f700a60144551806913dd07de10881a9022a1cb43f987108217019408581d7807200b401b81c58b46167c1e483c504be104c31941838db21b4c2cf8591078a0edc2758315159205ac24e410b82161b4c36c8065120a167c2c883cb076e08244d5817d02d22b240c184e5094e1b5436986d915b21b5c56b8ac50c562f0c0f58b62830b1bdc3de41838db21b4c2d183cb07920fc401983ef157a047c551885300a6033c575417d82561b4c36b86d915ae0194482832509fa084404b86d515b22e7c0d2862b0c5a1cac5628a530de2055c39e875d1299042e09586d30dae1b6456b8065120a0c9427e82110d92168c2c883cb02c600bc01a803d034a1cb437987c5029626ac0a985890ace042a0a9c6d30db2168c1e483cb023e214c0a2c59108b2042e2258abc80cb025c36a86d30db22b6436b8ad70d92168c1e583c900ca05141b6817d005e060c0c2803502a604ac4d5849d0cb62b2408f894d041a0c741c384f30ac6190c429854306ce43840e2810b1621051603281450db21b4c00781d7012607c44a6861902ef1b5436986d915b21b5c56b862b0c5a2b140aa8a52828b058c36c86d30daa2b6436b8ad70d9205dc0a2817b02f2049c4d5894d1592127432d84f30c860c741c38bc7189a309c0de81bb20f62a34335835f0ff20bfc37c877a83af01940b180970db21b4c1e583bf076e003c04981f1029625344d582b50abe12740c38ac90ac6159436a86d30db22b641b38543041e1b241df83b703ae1cec3a186fb0dee1d1440781f70d320e0433d8645869e2a322afc6d50da61b6456c83670a86083c36485990b220e1c32281d70e761d0c37d86f70e8a203c0fb86990abe19ec344c52d15a1191636986d9077e0edc2b246198da61b641e5814b13560efc1db8bc30acb06ec22bc34915190ad636986d90daa2b6436b8ad7078a0efc31682e914a5054e36a86d30db22b6436b8ad706da054c562862b056901961e483c5077e0edc032912e856b1b4c36b86d915ae060c0c2849d0cb62b243218c6a828b16641e583bf028a078a0f8c6d50db20ad2032c0970db21b4c36b8ad703e2115c007806500ce05f401685178cf226ac5cc8b5b03d62eea22bc3cb078a167c0da812b0daa1b4c36c8ad90dae2b5c36485990b220edc0928149028e05141028ac514a625344d5853b0c560d84571875d17861d0c0de86f715a2203c295867b0d3107c61e583c50b3e06d409586d50da61b642c883b7012608244d581f1129a0ad605a80b30bdd07c610680970daa1b4c36c8ad90dae2b5c36483bf0a860d9c3ae873d0de21e140f889f708ae27bc19182b5075a0e1c1c0849d21f22a3222bc6d30dae1b6456b807100d62a8c42982b7022107c636a86d30db22b642a1820d012e1d7439e86f10e1e024c02183c9076e02bc05b8853072e116c08a82b114760bec15441118db21b4c36a8ad90a86117c36484f9041e1f0c2c4856315921e1438783670b3e0f1408a81110086014c0f88905075a439c18e81870939100e3e5872e85670acc30c40558db21b5c36985a30b3e16441e583c9078a104c1e983d5085e129c090805515ae2a9442a845713e2097c20185171602159458585d50b72199c22586088acb1b5c36985a30b2217c421b8449157d145e36b86d30b3216442028c2d0a522ecc28e8ad488070f2436b86d30db22b5c2d1859f08262a941e5812110aa0aec109845d02561b242cc859118622c1c62186190806014c3ec87dd120e1bc437a815502a61cf43e38a55129e0d842a181d50a52162428b8ad488af174432240558b46167c20983d5094e0f4c217859107920f1422b844b08921754333825f0cf20f141e4866704be168c1e581210b3e104c36c86d3160e315c3168055154621144ec8a4b0aca055447546678db21b4c2dc829f0c15015636c86d300aa16d430580ed01de088c2c1c14f001d01566218c310da6167c2c884e318b612e402a44578b460f241e5859f08260f4c217812107aa129c36c86d30b220f1422b85d50c1216d42dc84e304be19e46188b071886316c25c8aa100ab214402a89ec88af168c2cf841307aa0f241e583d3085e04843b286d90dae1b5436983c50b06097c3c187a11546211410982bb08ae17dc50f8239046a10dc61c862d0cc6292c61e821d0d12196222bc6d30db22a8c22b86c918c630d430b862d0cce10d43ee8a4b0dea055c3e389390a8616223d0c6d90da6173442987a1080a10dc58547a18db21b4c61c8b010c5a014c529815512091e0e618843718a51d9636c86d3152e2af442685cd160e315c029862d11f2055452845838b46167c20986d30cf230c45838c53086e2a5c4ef8055109913be316832109de160c337475d86ce07623a8c125091913be31684ee8d1316b42f446798db21b4c33c85cd0d1119e636c86d30cf22a8a2b2c5cf0ac91c4e2c481110e261f1a391c7230f811c96049814a8e271bd4389417d8b220f2c1db817d04091c8e40987448e4319243b487178ffa1f9237ec25504451b7e36b86d30dbd1b8e36b86d30b76196236fc4e10cad1ab6118874d20c20b52354c1ab0246065a345c51b06311a262e989ee8cf3173c4ec464580aa2c1a319c6d90dae1b4c56b890513de2a8c2e98057160d1846613906517d5183e185865a8c0f1be438b456580a2)) (q (ReplayFast.packedGroup 6 0x1b4c36c806314a61e1436a8ad906ce083c03086d715ae1b242d183cb079206040c389ab093a0c741c383ad020606ac090806510a5040e36986d900c6294c3a3820f00c21b5c56b85a30b3e0f2c1e483c5037201a4429811d00da03245be8b39039e07ca034c6d90da6019615c82b713de08744fb40638f0a1d1c39586d50da61b6456c8367041e018436b8ad70d92168c1e583c90c5a0c84031890500ca160427984f915922a8c5cf8181030e26ac24e8387075a07e4064811d10a601a436c86d30b3e0f141d482b9020627bc0fc80711356060487340698da61b6436b8ad700ca13e455184f3159216043958063120a0c843c287470daa2b641b3820f00c21b2458f8181030e26ac24e8387075a07e415c810713de01c457340658da61b6436b8ad70e56018c48283210daa2b6431682db0fde1c3c10786c90b3e0f2c1e2866f00ca04ac09c81b9158a010c034806d10a6043c0868114821f1b64369845b08be0e5c1e78aa2821b010c36c86d307920edc15c82b113de28ec0388aa308be1bf408780c9054501b6035806d0cf101a61e583c50da61b6436b8ad70e56018c482859f00ca04ac0da83210daa2b6431686c90fde19ac3c2874706ce083c03085a30792073c0858ac90302061c4d5849d070e07cc1d680c9020601a2085c7c30e8e1b5436986d915b2150c10780610dae2b5c36485a307960f24321849d02fe26ac2b1858903ea03240828069823a214a032c6d30dae1b6456b86d515b218b43958063120a1f0c5c080650daa1b4c36c8ad90dae2b5c3168b9f0da61b5c36c8ad706421b5456c862d05b60d9c2a1820f039a018436485a30b3216441e583c90356048c0908853013e0e5c8938aa308be16240af82e30eea129c379873f1016075434c85190215019636986d70db22b5c19086d515b218b41b385430ab9018e190820f09fa04bc0d240618daa1b4c36c8ad90dae2b5c04b8065120a084427e832500c6294c034810d0b320f2c1df81e300d21b5436986d915b21b5c56b806314a618b403081f1001e048c5cf40698daa1b4c36c8ad90dae2b5c0318a530c5a01a44d58065120a0c9427e80970d920f141db816302ce1274188863d0cd61fbc378873d026a04444a641358422150c097875c82231b4c36b86d915ae0194482832509fa1b2436a8ad900c6294c316816300d226ac0b3849d078a0edc188863d0cd61fbc37888070ee60d84030859907960efc0f1812b05c207c4007814d17862b1429d86990cf60d0c32240bd83762a32031c3550da61b6403489ab00c6018436b8ad700ca241419284fd04221b5456c86c9028a04ac10e89f706ca02f40b18123034a064439682350de628ec3c3838b055e0eb205ec6d30db208744fb806304aa051403489ab00ca241436a8ad902222b1429d817d026a02f2088c6d50da61b6456c89f706ca04ac03489ab00c201944828211012e1b5c56b814f02ae003c4a685610162150c0ec83cf10a61cf455182b7101204420a2c3c5077e0ba209ac6d50da61b6456c836500d226ac03186d715ae019448283250422025c36483bf076e08d451d838b055e0eb43c286f10ebe09bc130845681731fcc396406981720184034800e821b25342a1812f0eba15040d240b987961c92034c59107960edc10286d30db201a2031c6d30db2018c03080b9001e01a603280691209042e33d852b15a102e636c86d50da60f2c1e483b7012602e4151814b147626ac0668853016202bc2f740698daa1b4c36c8ad90dae2b5c2cf859907960f141df8123024e0ba425681e314a62b1409a862d1701018e03280630da61b6448286d90da616441e583c5076e081403440bd82ce127205cc6d50da61b6456c85990b220efc1db8093169a41041a7852d16ca2a343408ad080d326ac0b3830d0939018e030806317121b643698b8d00d22d1c05c8a3b1736111c1be40b997122e340348b470da61b641e483c5076e0a9422385b707ee10345cc825f15e6093c4f740698db21b4c1e483b701920a1c1518a3a80c72e2436c86d307920edc0318b47054602e45c6406397122e54811806500c609f40e280c900c21b4c36b86d915ae0194482832509fa084404b8043022e069c429807300ea1cb412683fd0de608bc388874f021e1bac22c879707c1018e36986d900ca28ec0e280c90da61b5c36c8ad700ca241419284fd0422025c0218117034e214c39682b10de61c44086406180d201940eb86d30dae1b6456b85a30b220f2c1e483b7023e00bc03180610412145a05cc287147501a6034802d0066168c05e406980d2168c05c810b017b054405e410b8016002401b84f0817b01a436986d910a62af405e8a3b06fa03445af843716a902f61e483b7046d02e61e483c50ab101a636986d910a6002c0048065120a084404b89ef00a20ae4034863301721bcc3888115021a11640648abd0e62054a05cc0510da61b5c36c8ad7064a13f410885a30b3e1cb40d381630826002c00486d90da616441e583b70e6200e455e8aeb0412033c4d540698da61b6442989ef05720194482805100d2002436b8ad7064a13f410880970daa2b64364859907960efc016802f006600c403d80b9022a1c44379872d0fe2069c0c1863d0cd618ac56283cf03c6030205cc6d30db2168c0a2406982561b4c36b86d915ae0194482832509fa025c36a8ad90216) (ReplayFast.packedGroup 6 0x40e13e86d90da60df421885a90daa179c2f4842104d6040c18ec09121d10bfe3698107146a1a0450742e18b32164429642b78b62318a15ac2eb04650ac633e868314e909be290908284c302dc2f34237a0aa099a104c0690f4a1efc3ac820880d316642c8852d20a2106c107806900d717e42fb806080d31b6403585f3141a247c3418068841f2efc2908c668413040c133420198be07de2d88c6e83eb20d442380d7105507ce5088a970bea2a520f8c5bf0549079e1ca884283c707ac01080df000e415c38541d9858e04720ebc5fb0836411c3ea41d5940e414c51541c5a03a098a0d2c4630895060e23585470b4d0606239811c82ff153c351417d842e079a0bbc5010ae611942d341538baa184a0a8c03501e5052e106845501ae162439181f8828b14140da413998a60a245ee4135840208c2083c6d50da60efc1db83491526040c082c105020d04c62dd8623206d04be1b1816082231f2c38a410f89ae064a086c40d07a5042e2068078817b02f44a489370386246205ec0bd130a06f4544410996722eec0e78b7c8207040c0848343068a2fc2084cc0b067e30a2083c6d50da60192082c6d50da616642c8852d0a52175c312869082072eac5e48341175d03862068076817b07040dd89a880d71b4c035892080db0d14133406b8daa1b4c5208a350712283a034c1c11791018e5ee8c5b05ea3062030c6d90da616641e583bf00c2018c0f2894c80cb175c349406380c21b5436986d915b21b5c56b85a307960f241e283bf076e018c0b18065024244bc429890500d20e5c04f8ae700a227bc59f862d14a608742f740698da61b5c36c8ad707920edc1df83c500c6058c032912f120a168c1e580610242214c36a8ad900d218ac3168ac514a60f3c551863300a601b457340698b46018436986d907920edc1df83c500c6058c032912f120a0f2c0908853039a2c3459f819f00a6014404e8b81154627bc4fb83cf043a0582032c6d50da61b6456c854306ce010c0348ac500ca01ac48286d715ae13f419280bd025604bc0a28a52817b083c05e406b80ca018c0b186d50da61b6456c83670a86083c364859f07960f140da8177025607543a186f7101e1a72032c06302c61b64369859f0b3216441e583c5076e08144d581bb037a2a34568852d0a521a3c0328905094e06d2034c06302c61b5436986d915b20d9c2a186d715ae1b242cf85990b220f2c1e283b70c5613d40348205135606f4568852d0a5219ec23b869910161bcc3dd849b025604c403540698da61b5c36c8ad709ea1b5456c862b00c6058c1b38543041e167c1e583c501c224140da812b03aa01a439f40e189ea083c1928131017b06a42a081d480d706d448240658da61b641db859100c6058c1e582051356167c0b481671592127424184e70caa0192034c6f30f76127a032c64d0b5d018e03186f1100e1b5436986d915b20d9c2a186c90b4616642c8806500d21a6c33d806b072e0bec2068449157a1054344406b8db21b4c36a8ad90dae2b5c1b380630de2201c2a186c90d3a18ac56283cf00d30f5403186f1100e1b5436986d915b20d9c2a186d715ae1b240348a530c5a1a6433d86d50da61b6456c85990b220efc1db834d151a1a04344406980d204ac0a2406980ca018c37887730e7a1b5436986d915b20d9c2a1820f00c21b5c56b85a307960f241df83b70eba07540358a5300d2214c08e802d020609540a2814f09e203841a480bd1355040e03c867902aa2df2034c6d90da603fc04e806913ed01ae316832105c501a610e807700f605541b6406580c61bc439e86d50da61b6456c8543041e018436b8ad70b460f2c1e4812110a6019456281030c5a294c034875d013a27dc10e8105154618cc0aa806a820b018436986d90b460f241e5812110a61b5456c8543041e018c378873d00d21d7404f839700ca0f3c56240698db21b4c0328ac50b460f241e580610242214c3d4873d0daa2b642a18069079e0e5c04f845b0849040e36c86d300c61bc440386d515b20d9c2a186c90d3901a636986d907960f142cf812b037224140978a530b460f24030812110a62a8c319806900db087404e89f680d71b4c36c85a307920f2c030812110a6167c1e281b915de014c48240658da61b643dc86d515b2150c36b8ad70c5613d424f86d90da6167c1e583c5025604c403240698da61b642d183c90796018409088530daa2b641b38543041e167c1e281d915ce04ac029806583722412031c6d50da61b6456c8367041e018436b8ad70b460f2c1e4872b00c6294c032890509fa0c940d381a5008604c40908ac510a6014402989ef154608744fb809d056e0f3c1cb845b0f5901962cf83cb078a01940da8177173d01963f780610da61b5c36c8ad70d92168c1e583c900ca2b24279806910a6048403681ab00d627bc1918b3916fa19b40e7810a80d31b4c36b86d915ae019456484f300c6294c3e187470daa2b642a1820f00c21b240348107074e0c8c18e89ef093a040c0bf81ab1356158c2c481f90212041457341078fde1b4c36c806314a61b5c56b8065159213cc03487850daa2b641b3820f0d920efc1db83ad028a05dc3358643093a05fc4d5838108ad040e1e583c50b3e06e402186d30dae1b6456b84f30f861c3c36a8ad90a86083c36480711546117c2c481130ac603240a589aa80cb)))) (q (q (q (ReplayFast.packedGroup 6 0x201e31284908efb1df424048038036004c3724801886e437480c47fd883e1fee872847e8fbf1f7c20d47858a3a1e123fcc6830eb11fce16f847c8fe30bf401382328fdf1bbc13247e9881a0f523f3c40907ed1f7e3ef87a28fcb0a3c13247dfa0ea11f23eec46307a51f4e21b83de8fa30bd439547cf850e008c11947cda03e09923e5c02b07c51f1e1ea83d309fe15342d345038a0619d23e2c47d0f870ff424983d48f83005485547bf850e09923dec40507c51c3e83b90470a3a1c3a3ddc24d04411ee60098d508f6b009421c903b08351ece1e983d707fa124c1f1909108f91eb60cf801300361eae0b990bd0dc91ea6855876f05a91e9619483108f430b9c11246b18d6218223cdc5b905321e5e12882468f2310b41eb478d802642aa3c5c02907c51e26175824a8f0f12bc21883fa8f0b107c87286cc8f031474366877da1ca41423bdc29f048d1dd6048851d0d9a0cfc3d8906f0eaa0bac134827d04951b6e04886da8ee70cfc397438b867e1d920a5c38b02951dc60d5815a8edb41dc23e476584ce0b5c3afc26b0ebb0b6c112475b8d260f8a3a4c41b0e8b0ff43a1c42107a50d861b0820c8d570094355447985aa11e40b9473f881a00cc03a46db8a3a0cfc20f86d185b21b3e39c87a68d9b147424046ab88720f9229cc5390db514de19485368cf300a433c44ef8d9e13ba1d5c3ab0ef90ace36882b280ab0154083466f8d9e19ba335c6cb0d551856367866a822b084c08a42118da218520d4c2110351069e10881a68d3b1b3434e469b8d9a1a6a30bc6d10c2d1cf63e5879a8dbb1e0436e47398f021dc239bc7810e711ca63c087288e3f1e0438f47358f7e1cda393c7bf0e4d1c763df871c8e0f1efc38345b38fbe16ca38dc7d30e691c163e9871a8dff1f9c38246ed8ffa1bfa2d9c7cf0b6516263e685888db71f1c2c443ad8f120eb2003c6db000d1b763768006841b1b7400341138426044a0fcc20d03f106962b681a482ff1b540bf46778dae19da0ecc21b03b1060610d8180828b08640a2473b807a40ca36fc0690dbd074610b81d08e6301ac56041218436048208dc21b0235047e10d811e823b086c08e41e1842e07820efc21703bd079610b81e4840b0854102461f8db2187a0dcc219037106ce10c81b2836b08640da46c78da61b1a33ac6d70ce919ce36b86728ce31b5c3384207842a081a362c6d30d891b0e36986c28d831b4c36046bf8da61afa351c6d50d4512661ba84988d5300bc354472f85b21c94133472d875a1e343c5472b85b209a4392d0f10ed91c8e2db844700720fea38ac093022e030a387d0510e1b11fc385c421213d114e25c851b08a6001437dc41f0df34394240445389721be2226c293051e3d6a156c4530b1e1132153c2a707660ab20f1c08703c504d601581348df3146c84a46f78c4a16ba37ac6d70da6018455f85cd152d1bce012903c8de31a1c40187a48dcb1b9400346eb8076066a374c5f315111b8603086d90daa29ec33f8aba8d33040406e4693a04e1da2347c24d045d1a2628f847e8d071efc386467989860f92336c51f0901126e24d8bec8c8b266c06688488c8700ec00746418dc2001a319c031001d186624183d48c23093c11845fb856e314a2e3c7d30fd116163e988008ac3158460445638ac62faa299c533185116066188c5b0972310a2b2c287011240d22b1cbd509722f622b0cbf909722fd22afc3b7077e0d3a2aed0270ea5156628d8521176d0fbe36c86d500c22b3c33f8a8286371b5c18d83ee8a8316c461c453b8db21b4c0f94519a0ba107a28bc08120fd0c6e2e185c7063513d65dd84f3811e148420f44f18466127600386e90e9d126e61482f3174907c601581f0841f1b64369820f14450fbe36c83ee88b702448544425897600a41b640698da616ac2d486d5084a01a222bc5b117cd1096844869086bf0d7c5c4861105ee2f421f8c5c90c8d0fbe4f48ac715390f2e2e785d114350ea636a86d3136626c433e89ae874f067c44643978f7e1ed424043898052130c1b643878eb61a1c3c0880486db0f941b1c0070f221ff436e43618ffa229a1afc61105ea0bf45c8431b8b8a275217fc6a70bf9075636b86d303a909be36c86d7144e28942e68a10841f2ac42fa8aae83ab075410786410c7e280a107c6d30dae075424e8643145908263fe87d080c70f141db830f00c612720f8d0a50465040e3418681020d01a62cc859107920efc1db834f0a5a040c0348c0b1756148404781f1180208242df85bb054a09bc604420998021b5436985a30b222fd4224843706be2adc33f8ab483e316a436c86d70daa0f241e283bf076e16e42da85b717fa2f346048bf50056179c210841d0f3e1ff43c88749046608bc85c85c7159901a610483bf076e0d3c2d486d90daa0f2404881f10bce17a4210849904d609943ac87bf0f4a106c8288069041e148415284370b7e2eca137c6a705fd07c60488209077e0edc1a785a90db21b541e485e70bd2108424c826b04ca1d643df87a5083601a40f8831a841316a436c86d5012208242f385e9084209ac13287590f7e1e941379050841302442db85b50b7216a436c86d517da30fc638802b0bd209ac13287530ffa1d2411982f51851040e827827d077e0edc1a785a90db21b5408180910bce17a4210849904d608221afc6d50da629e453f867d14f9) (ReplayFast.packedGroup 6 0x108409740ad8122146c18c8c1d09021ec4845841f00d640c2055c05500c601a42d785d7077e0edc1a586d70da630645fe8c5f0156316c09886e30cae310c17584af0d1502ae60c8c5f068222dc62986d70da618f43538a9118ae16c43148c5b18be1a9c083406385061b5436c85ad0bce10bc055806300d610842d880ad16723064097808310a62eea097c091083502b62d88bfc81570a0c031806b0daa1b642d685e7084217a402a8069085e2cfc042841b0f3a1e8c381907503aa2f9c055803f07aa0fe424984af090a11f462440ab80d2229c59f826b084210341e78b0d002202b405581cd02022d8c01c8247043a0dec1e483c5077e0edc097815f02f244ba0eac2891809018e0ea86d50db216b42f3842f00aa01a4031803f048e229c2f4859f0b320efc10e820107f20f54326828d030e063424284ad03ca0562100c6d50db216b42f3842f167e021402a806900c600fc12388a70bd209ac210840d0a962c340088c0504ca1d6438390470156106c080843116c609bc1fd41d58daa1b642d6805500d2018c01f82470bd2087436b86d503aa28f431889fa83ab18a436b863713f1018e02a81d50402018c09880550da616642c88527146a0fac36b86d3147e01841e483c5041d018e36b86d303aa28fc030805507920f14031820f8b9e17344d9886b143d07560ea82018db20f141db8621061e1b5c1008c2118d62f9c62b82f5140e170c5024201a08216c45ee41d580aa0f141db81d5061e04c410086d50b3216441df83b70a4e0d342ac8a0b0cfe28ca0eac28300aa1b6436b86d5041e075427084d706be281c5028a090be60acc4ff83e708ae27f20eac055007a01a436b86d30b3216441e483c503aa196c1fc8c7117d61034588825f18b6093c29683a886bf0a0c36a80550b32164427084d706ca0d7c15985270a3628ca1afc53317d90ace14186d90dae16642c886a70cfa149c62d8a310b8628ba107c2830daa1b6402a86d70da616642c8820f0262196c159835f0936101c51c867d0a4e28ba203c49b0dae1b542f98407147a28a41f38a1d0b9a2f745cc82f31831101e36b85990b2219f4314852714610d7e6108b9f05e62f9a159c6d90dae1b545038a05141217cc4ff83e713fa173462f8c4318ae306433e82b2841f1b6436b86d50b3e16441af8a07141213bc35381d509ce1214107840689df0d7c6388c2717d62e8c33f84b3804e419a22ec8d102d225e222bc5cd18bd101e53185f514010d9662686a7189d0ade041872e856719fc83d428d878a0edc1884283916e17ea137c591076e03ec0c78204841f18ac637417d8aba099205cc4210bdd015645b805518a622dc15b4055916e01543c184370a8101562d1859f116e164422480550a76104c034826f0172175c2d786250c42138c10785610512158c09cc255118902e613785a3116e164422480b918162ff436b86d302fa01842e18abe8173168c45b8591089209bc398859f00aa14ec20980430dae1b4c1468283051e04e40378071056605f40308abf0172170c82d8b5a82fb0efc1db85f50dc104e61448069118a115c09c40b98dae1b4c3648599077e018455f884d11f2084c2308113064a13f4388811101720eb40d48367025605f44a042b380862352137c5a3116e164422486d90dae289451385c30dae168c45b85910892289c36a84b3145101562d188b70b22112436b86d507fa233c21b805504de28a42598a2680ab233c21b85a3116e164422480690e62232c5fe8139051e2d6c01b824700aa018431688d880ab2ff4141828d15c21cc436b86d30d92167c1e2845d0bea0acc55f87e10fc61f643ed84f90e7a1304228840709de010c5288055043a06e44fa88f906ca0c9439648d998be0efc1db86e186961b8246acc0b16260a2412a8bec8c5b1b5c36c8ab900d21b542cf85910bae17a42d786250c4208742718a4f155e18b431f8c6a919f30c4465c5a3116e164422486d90dae17142e48a3700d62ae2462c031048d14ee36c86d30a7601ac50c85f3143d23060418264917f0d0439748b9803e227a45bc0690db21b4c2ea860a916b175430448b383c207941b8815c915f16542c6850b0a0a0bb2455c5450a5922a607888a4914f00fc12548a5873e081a451c071066a06e2450c40b07a9227e1b183e0913b03f407a889b858204823c4c27d0f11226621b841a912f0e6418848958442088c13582db10251f4619f87d0912715e4224489197322e5c1e6488f8a0a06e23b3c4c10ecd222e71f80131989221e85682668f1b006c3c6488585ee0b623ddc26b0f75220e00a849c90ff0dbc15e83cc90fb2cd459983cc90f3176414e90fa90eb42b4132422d85ea08b2438c2f505a921b63af82d490d7103412f48658446088416d826b05aa1c94132486385b6088a42fc26b0f7608c23a4c0250e910c5e3c086cd08421ebc1e99027062d217625c87ca8cd7119c1fb4347868e19aa42dc32f04bd216623781d890a312f4428485581221c3c3ac876f0715214e3d386ef0f4641841c547ef8fde1e9a428c2f70f59212619f872a908f09f41344845a0c21b92421c625091e12342628808906b10fc3f3474988721d22409c26710231c9416b480f88420f5a18bc3fd0f950c4e18b83b106251d263a483e0894b0494252848e901b189409284a70ea2123c1e884c50812202629185250b4d)) (q (ReplayFast.packedGroup 6 0xdcc2a986a288cf119c2ff82c30c3d12ce2df83f6893716a42f685e908da187a243c17507ca1216394879888af06741758196882b0bcc203c49d04610fbe27f848309cd0fae09384d90c46123219bc33706b10f7e2ba83de831f03ec2bb818f073608121efc39d0ca61b0a1e6c511067206e21e4c2cf02410f16280850f032d0efe28881b4833300f427083fa832b06540058198876f188486f43a9885e0f4a1c3c5470a9a123a1c2c0c501820b1c08f437b82be056c19890e680ab015443f436580aa20321afc0550f8d0d4e02a884286a30154404418380aa060a0bbc05502ed0d2e02a87c8863701542d3431980aa0f320bdc351075e0d4a0a2c17b02890bee01283e0821304244d342e1837a24d2131c7bb04c50ace126822282df200c85e816e851b24540b38860850724ec4ca81bb14e5083e24185288403033c066810283ef045c03a41ef85e612ca0ebc3e10e8a04ba0c5c34504d1061e290909a829f130c17e81348263129c1eb4109950e06ec4a341058a420d1422d40ef807e0922076c08901b903861fe80b98872009481c835c80d700fc1fc40698062095403c405580aa413a030c03301c1015603085d500d603bc218805504fa1b6436a82fb026217a2030c06107fa0f4c02a806b00d204142d785dd01720fe407785a30b22113c076859f0b320f54112800f090e053c256410580c20ff41e9842f08420154035806901720fe425780ef0b46164422780ed086209f436c86d50b5a17a4135810307aa2cac0078493090e02143ef8bf881df01841fe805500d20a0c05c83f680d701ac2a08c3080d701ac077828300c20ff4082878307b610dc2028b0b07a604242ee817984aa0882084c05507920edc0778283055200dc03083fd00d2167c2c885af04aa05e403c831b0c9a061c275410580aa09f436c86d5020a04242f485e7026309ac2108102821301841fe81090bba0f4a084c5d70b5a0414048806b01de0a0c030805504fa01a436c86d70daa1b4c2f7842108361e7c104822104aa08d432c810918a60acc62f410987fa101437a8b1316161a9c588410580d603bc141806107fa015413e8bfd07a610bc2108b2b010a30042e281d681df168c2c8844908961754333406b80c20ff402a827d0db21b541e483c5077e0edc15282a30baa0a0c17d80ef0bd210c407680e7084209ac0818bfd17ea2f34217840500562cac57d83d5010a01dc03a800f049a0524117888316e10186030818b17fa01ac10081050baa0a0c22382fb041e10c45ad842116720b841ae4105840201845fe818b00fa002402a827d00d216641e483bf076e314c154809301da03a45dd81e516720fec1fb84af081a2c1c008810903de1e04621873b1732006c36e86410f4e1d5413481310676041462f41ef80c22eec36c86d50da60efc1db8421082a0f5c2f385d718be0d3c0fb80bd0be60fba084c0610316024c59c81ef17f901ae0308bfd18ae062c006800900aa16641e483c5077e0edc618828d00d61e4c18c82830552024c07483df07c20794257801f00522c1c448819303562df4174810918320b74491431980aa168c2c880ed0895062e030805504fa1b6436a818b051a2ff403587930632175417d85e9084210bc135812f16724124460431998621b5c36983c9078a0efc1db82a9054a00dc1ef83e1001e12bc0148891024e183c2c0418b8db21b540c58431063210bc2a4431980c22ff41008b3903df07bc170c06100aa09f403486d90dae1b54369879f0f4e082437788c104d617a411085ad0baa175c11a8c5318be1964159c2ff18b507be0308bfd0db21b5409784210bce175c27a8c5e831701540f7806117fa01a41e483b705060fec1fb82a9081a168c2c883c9076e003c159842f024203d40c58204856712bc030809100aa09f436c86d50bde0f5c1358493090e0994621876d0eb101ae048805504fa1b6436a875521160994035812e851b10c4141878284df173c54c41f78b321644241852680c309bc030904d0122175c02a827d0db21b542d885e90bce09ac21082650eb2411c842905082070244081406180c207da137c06104de07da141c0690db21b4c45a426fa15e175c03486f684c3093443141d58baa16ba081c7ef0835018633d82e10abe018408183ef0b860752081c6d90dae1b54081867d1516170c54740618cf60182107c6d90daa09842f4420180aa01a436c86d307920edc15282a30baa111c30441d58dae1b54569867f1509018603082e10abe170c36b86d315aa040c548417980d20f241db82a9054a00dc124413180aa09f436c86d501220994134826b020643bc2f74107870e09a205cc3c9076e00e401f82aa815b0a4c011822e815700cc1fc406b84d602e2031d04b0eb101560318069077e0edc2d785d7069602ac02a80ad050601ac6028c210d4e018436b86d30b860d0454840ad8156018c03485af0bae07da035c5b10155015602a806300d216bc2eb86d70da60f141db806b1852302c63881310dc61b7c32b8c4f061a12bc01f8775179101ae03580ab0b6231aa035c0ab00aa018c03485af0bae1b5c36985990b220f241e283bf076e04c437186570a4e0bac257806b21fa2fe428d906f0b620e12035c06300aa1b8c03486d30dae195c25782eb026222dc36c86d5012202b46228c1106821cac39782d900d609ac3b785ef208e) (ReplayFast.packedGroup 6 0x11f246dc4310791235614e824a918f0e8432c48c3818a11bc05f48bb87220c623d2c24b0f4a091a451c39107261562449c33f05ad21e6522896b02d222ea434c86912e2059c461486982da05ac43448738432085c0ac484187421b12405c51d08fd201e28e841c8fa3023c36e47b5891e15ac27547498a3a023c82f470389c200f41fc46a58d4a1982295c52b01391bd61a1851f20f11b860e6826b01890b7e16f847e8dbf022c3a4438b811a0e2a345c08b0e0510560138414890f00a42434669811a1f42327c2550cd1185601c86e08a93023c2a446078b6e1b7a2e1c5110d1513b604587b48563118c1584329865213b211bc091046d1186091907c876f17641db42bb88c20aea0a4c50b0291162627e86f48b03049c81243ef8ad60fba2bec62121b514c6015822e8a5f16e443c410b8066042a0e0c03b0381043e01e810e879316fc2c043a3874615f2035c5bf00d50cde2868336877f11d41e4433986720efa228c50f11450b8619a81b4856311941e941f1887a0a4c0f842a38a62162c297428389860f8a0e0c5bd0616092a089c2bd05450426198815505d102f62c48607022502762d083c3077a166c32786a3013a02f4084862906b223541708a848213235410a8217021102f604e85b1077a166c32786a311aa02f40e08c5c817b02741de859b0c9e1a8c46a85a107860ac43148359118d027632788d518da02f4290809c817b31b446a83451805027662a83c30b420d643278c6d077a166c35188d50b26086c10a82170b4a0f1c1da82191262237c4208a87150a0d9c2a185c309fa0c9434e8a831016187c22885d50c2a13d431e8b3d0d86027404f80bd13e6178c141464f8c9e21cc63485d711aa164c1e183b5183e224c31286970d8e16bc2dc8806912721cc62388d5183e21546014807861e2f8c17a8807067e300a439c64f0b62235460a88730c4a310442a8bfa90e7316460a85d711aa164c1e183b50d2e16bc36385b9061e2f6c17a8807067e2fea170c215042e0b82403c8d5042a085c52c8973037a249a327c8730d5e238c63085d70c421a5446a8215042e169410c85af0b7a16ec327865117c630dc0ca8b9d112610dc46e8c47100e307c09288db05e62dfc4708b3c91c721cc31085d70b6216bc2de85bb0c9e19445ed83c7077a0ed41e18215043206544488c2f10e61abc62885d70c421a5446a82170b4a10dc44988dd1882201c60a812511b60bcc5bd8b3711c3073c49448dd89761e1246dc21b042e003405f85e50181236625c87b291ab2f042d88bb891a316d40ea46178c46436215dc2bb0c2d1be637c841c919f09f407948cb88760a3c0814681807203ca0e1c4c10d35070610a8217038607043408916918f085410b8981037a24ca158c215042e0ac2170c94503762692158c2e113050a0e10a821705620a0a0a4c14903691f4614487d0918b2234015879907c11f4e21b83d507ae0ff421090dd0fa51efe04487be91830cc40aa88b78a1606e2199c33306b10b1e1638120916b021c36e48a7811a1b72446c02b0db9220e18585988f0b023c3c240df88760a4c06f487f87f211941fd48738c42175c34b44f584f6433c21785eb09ea17b2055c40d015521ae00c843b0a31218e3d3841e90c31dac3d882d708fe0b6c249815e8afb15f43614187811e10dc0c3901890a712841ea484d88fe432c342484385d641ba41cc3fd0e79206e10d821701822cc2406c21b042a0f1c1da80f901ea00dc1524809842a086453289a102ce23fa3fec215043229a44d1816712051fbe25e906e8fc7085410c887302d6265a3f0c03501e91f7e10d821900e51f6e1fe80748f93086c10b80be8f8f02440458b4e8f3b086c10b80c08f07023c0428b20821f085410c8127021d1dee047809117511db642282d88e7b086c10c824d00a201ec5724737842a08644ac816711191cc610d8219137a231c02888388e5b0cac1244711865e0c9c124420f8b5a0dbc1b985ec81f715142b5820e81f303e400480fa8e1301cc03c847303b11c1e417816710351c0e012843906d913b6193822289d313b42c684e88df71404271438d86520e3237ac3250c291b8e28384ff07f109de13c8275063109ce1398277063105de220844502ee0c6c20583f88dc3063c1fd43e786e605fa0bbc3e702ee0f4c2a683d48dbf0fec306837d0bb20f7a335c5a70cd6187a233c2c308ce169c25946d9806e16e43bd46d78b7a44a236ac03b060a092a369c4bb08f91b2616382208d1716e4018825502f204e43cd8223053a0154334c0310cd201cc0c080688cfb19f433fc43b08723ef233ece17086e3842284c50d0a120f52333c5790ca70e7436142718ad60c6c280827082ef05dc2b983d509fe0c6a0c1c56b0305193623781208c5b048c007462b8aee2292307c51b0ff91826112832f044117fe12e82228bf71cdc3d344b3807e12ca2e2c10100b9169e238861e8b470dcc24d459f84aa16422ccc0370b720a7c125459184420dbc1114581807e0fea2b1c51b090115862bc86c48abf00c412c82428ab316fc4534553833e017a2a5c51b0df5152625c87848a8312140b941838a02060a29dc43b083d037e20f870901bd14ce2bd857d0c25149e29086868a23086c10c803104aa01ca0ccc5bb033113e610d8215043223c440d80cf10ed13d61b985df02fe0f5a277c5e90bd6))) (q (q (ReplayFast.packedGroup 6 0x24da52ac42707a5294e25e847c94a316fc09c4a4f8da61f0c3c54a4d810600541064a4b849e10140a748bb864e22ea524c33f1022245a347c289045d187600b868e89df175430e84ee8f2f0a5c3cb4a47853a1b5243cc02f03561c22356c0110db51546112822105b60934356415d82b205742a881e490d321a443c4a458a8a15bc18d4a4382aa06d2520c5bd0b7e13a251fc03b032128f61668220947728ec7b985211e1d28ee28d851d1e3108263cf820905fd28e68478174946f0cc40c84a3589d2139c28083f6840b03cc10280f6946700dc1214a3188ea187a517c2d50ed2409c1414a2d8a1a19c2358c5b708861ac2265c19f002605021bbc03d099606e40c8417f8bd6179c1bb817e9173101445c418383060f52515c4710bcd289e36690e5100d060e1eb8183091d288e1a18f608d3315b418d4567850e0a4c7c44415896e1a62159c2db056610520bbc03902ed052e2b3814a92ff004c4bf46f381161bca06fc08b01bd04e601881388aa7004c2a9464f8782193a3a3c5bd0e8d268601c89a0943705cc50d82d4943f02340438e0883df0a1c0f7436b86d60d2250ec24f08291dce179877294370b6c0ce815c9093023c4244a19a1ce16540f249af804e26ba50bc37305d1285617a87ce9427023c28e84b90de5284601589ba941f06740ca4a0d886e1522505c7950f324184853887190e20b448434a09a1220f8a503cecd024639a22adc2fd0f9d098e25c826308fa1ebc3db901b0e720b4443841a98ab606a2502c2f305aa280616882d891bf00ac14481c485a30b6c1688223049a41ca131c4b911be421a0e2c1c505b60b5c3b4876b20361d54131822e838b088c112824d04d6071411742738446089412982728e8f0c1c14d824a8d3b02146c844c18e8e130434e49fda19e366a3f7c2f70fdd01b6046806c93f71474822411f8596047a4fcc5750d7d27de353810691f323e434349f582c604a24f5c08d067e27aa4f9c49d20d527c65ba8516938b00744e249ef8036067c0b94611803a18424f6c52901391fee28e87fb100d27ae01382f30ed9030e006827b06aa01bc061498f8b76263a4f4c28f04d1261601382f3130915862dd856093cf02441a0876c930b0d044c2452b8122107a1a6c3b50b360ef41a6852a81e316ec00580f093c3146c435c08b10d5277e277822481e3048c07849dd8e9e08c20c5c08d0315276e2ec86f693af024478d49cf939e1b924eac2eb03291b6e04486da931b021c01081eb131a1b924c1c9830cad274675b81231cad273e85e8174870b15342a8838493831d644e049bb8dca42ac4dd49cb869a027209cc5110271272677381231d052716046828921561d3c3ac89c493731ec44dc87b6938f0a244e2c2650f7608ba4e0c76f071526fe290841c8273167c09c825502f2092411182bd07321c4418c49bd8e2201524ddd0610eb20e2a2b0c65d0cae15841fd48a584aa32ca381c1eb0dcd154e00d855281e31c0c0e080f1033215ec45249b98eaa26de39c838a936b009c19f82f320411a3e347822089e3009c17984f09247248c09181271d09248e77481251c791dd675781271e7103c60cc870301e2070236dc0231245116e19f851d0eea12bc1fd84310db61e2422d49b39f36049c76849b19da6049c7ce470386161384381824908a2065245ac023116926be17987a893570da417449a985ba0b524d3c2eb0ab117ee04885fa934b13541fd49a3888a110418d49a189b611141fd499b88763f8a4cac57701e917ee82885fb039524d649a82d8932314743db87a70d9a12bc1fd84312089263e26d844307f5248e855892290eb00841478874931b1c6c0e5498b867e405a4c4c01b1939261e1a18f98930b0a2483349838cba15861ce8560930313241fc497f805210140cf824f00bd25e673f81251f8d25ce127822e900f023c4034971892e11fa4b6cee3024e3f1a48fcedf024e3f0a431c08f0872247c431432d865a0d624b5cfc3024a39ea4b2cf2d024e3ab24a3c947024e049471d46f388721bca4b0c4210e2904de09b81c892bf257c09381231cc1257e75f81251c6d25664ac8127024a38fa4aecf45024e3ad24adced5024e3e7a4accef102463a3a4abc34104d125567a181271d61245e0468916924b02344924905920a3ac21eec3dd0d99254e73681251f35254681c841a929f1e9c44c494d9ca204947a14949810602346b849479dba048c73c4945833a2512102c57b040925161fe807892831e2c84886d2924b238419f8924927701cc0c0807892730b740a1492987fa24a249bc07f2155036e84b80da926b072c39a876e83ef141c28581f692670b7444948fb803e23ea494c0ff00ed24963ac826692471d643df4921822e01ca48fc0251169246e12a86d89233426423e4917867e099a484c4bb21261e2a483c19d028124160918e509207048c729490189720f8a47fc24d00e523ee0148cbe8d4b12bc352472185ee1c8247cc739100923be01488ee91ef045c00588f685bf147404782de91ef07dc170c2e100ed23d6475807291e33d2c0468fa691df12ec84c86d291db0e7c102447b8a3a1f443db847a8f1712ec3c548eba22e06d4287807691d302fc06185550705239e1fe84310965239626b83f891c70cc428290e685330a6412248c386e20dbc46183bb06e20dbc08f80be91c300a485548dfa0da) (ReplayFast.packedGroup 6 0x6440c982eb095e03345ff81f117e503363df901d0f9d02e610d82150b26169422483c7076a0a9407c8b5316ba2d3c5a58a77051202e406690c681732d745a7868f1685015e39e821b042a02e402b8151072a1814301834f0dee27b202bc73d04d6015c5e58b87179e0d3c2ec8ba713da0cfc48b86250eae16bc83085b5110a2fa202bc6810ef6015c5c98bb117e609ac3b98c0c80af033c53a80b9005a1a043bd873d0b42164c1e185a50b360f1c1da834f0a52176431285af0b6a097c2098675062a13ac06981030222015c5c2833f171d015e10c84c305fa23344e18a5d14ce015c2e98b048223308c19f8bc48207144c135821b042a099c3a987592036411c20f843101f209f480988910fe20bcc61140d397162be45fd8a4b180d033e05c873d043608541de83b501e603d4302860314de164c2cd834f0dee14a2066c02b042a0864813901b07ca404c25789d4819705ac0b68866817302e434085930b4a112c1da81130f8e032c5ac85b116c1032e135821b042a085c065843917a61efc1438759208e0334412881f019e41440de8bb0819f09ac210879d1662028c36d40cd8f7e1d6482382870872085410b80cf1216033420e8421013e206a066c51314e9032e13580d3019a070c18e8103025e08041ad837f050e0a04065879f21162f4c813811101321902088c21504320eac17d8add04360854105821907fa014c22f8af7022a01ec088821d075a0c7c4b741c3819a086410a83ab04d610843ce809f164e2cc401587bf050e1d4c813901b07c220e429840cd842a085c48e80cd1225034e135821b042a085c41b882d10420a1c0698bd3038610843ce8b2701460f4c1fe81f586c60bea0e1c31d03762e9a05cc6810b26169422583b502261f1c39e83c30436085410b83bd078e08645e68bf3169e10e415d81c3105a20640fa80c1084202e4276835d07fa12bc0b4879f1716406c0ca82eb20e6093402b807b15f107d65f98439042e086c4108215050a0a44594854303ea028c322c3d307fa23122a1cbfb0baa085c10d882115be16842c983c3042a082c1da85e50bc6212c1be860d06ce150c2da86c30cea301c33d86450d3619943b341c3857610e42f88593042a085c1da82190756033448987d91652175404f89930bca178c4ce837d0c1a070c4cc47d9887200ac10d82170432030421080b909da0d741fe80530f3e2be480d807500f600bc1268b8b02d608c215dc4390436085410b8219115a20dc4b382bb0182108405c84ed07fa014c0b48af9171600bc03a42bb843620dc10b891d0be2164c1da8b290baa027c51085e50bc628a41be860d144a070e1b385430b6a0aec36187d90cf6070a39ec68104d6164c1e1821b042e0ef42d283c7076a086422482a5101a09ec39e8bff179a2fcc5a78b2914ee0a4c48e88370202027c57c8a6d0fb602e239ec27b0b2616943408449101a1f1c1e383b5054a09ac10d821711961cf46198bdf16ba2cec21c828714e11cf646583c7076a0a9410d821714ee1cf45a58b15051229c648e809f106d1cf61e383b5054a086c10b821912ea099448e88ad106e1d4c04f902720362c9c59885310e7a0ff417d48cb94e22d4c4658c3294db0f1c1da82a50b26169422483c304360ef410c8bff179a2fcc5a78a7714e60a4c05c802f115a20dc0298af88d030d3c340826b04f627b431291110b7616dc5ff8bdf18362cec6328bbd05ea0ade19f82b68d0327b453f83c7076a17c4152821b042a043c536868111fd29b608783b50b2617c454785bb0d8e16ac2d48a7f078e0a94135821b042a0ef42cd807d14da03e41a483e9013a14b4548c6910bca0f4a536cb4f16962d445a2828905e629b4278468f8d1e2d12547c3b50b260ef42cd8349013a14b42948a8b8c4a444247fcb4f16962d445a489b5168922461e183bd078e0ed444885b117391a3e14482650ea6406c3ac821b0432009c3c6868f11fe2ba253fc34f0b2616942f880c9089e29fc0cc83c3076a0c3454584d513d92a2e3108a898b7616841e183590cb929fe53f810f13db164c1de859b076a27b253fc3b50b2617c44ba85a50192113c1e382a50786085410c8315087622b44b389ff02ce2e845c382f5171d25d61e183bd078e0ed44ba4a7d8b4216942094975851e0a4c5e6405184360864456883700a226b23f1c2150fc625d253dc5a10b4a446c2094a77886e10ec5a9406380c609921a7c5930b3614b41a749ed869227b2419c4210e911f860118021170d0e5610d82150fc1079e10d821503cd0d3e04e83bd076a0d3a0f3c39503ce20cc06b882883cf086c10a81e694eb0ef41da8a6e94e729cc6198b5311962fca539c3c3042a0ef41e383b5043229c45ff8bcd169e2e2c21d829309da22b40b4896694e329c45ae8b4b051210dc0814a718872232c081828717bd29be1a4809c94db000c00087cc94d70cdc3c888a106350cde25484ab06350b16162825e8667142419b8333044529a62a684ac8d930afc125839f0631096e12d86c900f5299624283e2857f092415f824a9487142c52145058a0a066a531c2cb02411d861cd81970ec10dce1b986a294bf00d40cb4a5b805e064252cca591fce148479c4a598a3a146c7a040e581ca01ca52bc15d03bd179e2d485e68ef311bc2f5449f88de0f4a0c2c779030a127a4eec25b044124de01189dd0046)) (q (ReplayFast.packedGroup 6 0x1cfc5768113160612f415d8359161e188486045f380a20f0c1da830d0a22150a04dc21b042a085c2f9881d013624422f9c21b042a028c04c882a82eb13e40088015043608640ba873f0a872bb4242c11313d905d61fe8001046e01442d085930b4a139420981130a222dcc5bb8b6d05e60f8c24281748a6308dc02883c3043608541da8219105e21dc0228ae50a222cb41868b2705e625da27cc21b042a085c41780991229120e40187050279117e17e9072889b12bc1b0441584360864005807487970bcc4868099104d0eb6179855082cf25a40b388b08757086c10b8047018d0e9e290898c872b42ac81443638baa438a1adc237004e00a45e9430f882a1902155c0a121550a463e2890084730094855423780a222420f9c52d139502e62c9821b042a169405c834f222216fc11c844901f102e62c983c3043608542d283c7076a086412f873f0171044e092811283cf234c0b48a66821f086c10a82191052013440a40d381021f02025c04b00b901460288a74819f2f4c1b18af680a327b41da8051175a1dec28983c3042a0864093810f181a033c596811316e600544318b51006a064c0c884af09b20c3c06983fd06c2007c2888afc819f01440878c0d024e144c08981e716e6004c57e8511019e2f3a0f3cbad008e1f24431809316a10146028802f0a2207ca028c05113da043c09382150432079c01d8a3f03260bac1488bb115fe08dc57f801917e6021c19f876c85230ef41da8b5317e62ec41a4833f013a0b6428984830ede1cd410b8219205a2cc428b815b16ed08de009811316ed079e4f6810f00a22f4c0f381f3006a2d4c11b876920361f3c5f9423793da043c0288bd303ce049c16a82db10e62ddc4d4829083e727b409383c3042a0ed410c83a70325079e02889ed042a086417582f5046e0652028c9ed024e01440178219042a296c0c983c3076a1364288830e80a327b4028810f14f901464f68127042a086402880090326034e1de83b50692034a089c2170432129c0ad4051842a0ef41da821900a2065453780fb07a901461ca89ed021e049c2c983c3042a166c1da8219061e13641f586230922064c25385130a5a00d401783b7078e0ed415585930b4a112c2d083c30bae0ea42d7825f06b2187c32881e70226014408181f306b621ac5ef41f3878e0ed415581f306b6004c0088b1683e707cc21e801116750e9e0c884d9061d0e564f681270c850d8e2028bda80a30f1c1da82ab0b261694225810306b60144202836286ff435c06e40cf8436085410c802f14b6064c03982eb095e033a1a6c43712a107ce1a68ae883cf16941e3861f0786097c1da82ab03ce2d2c5ae8ae916b207cc12789d30be62762089c11315d10d8e1498c5086b70f0c1e3825f160a2bdc5848293135a0f2c512434d887a2c2218ec84505ad0aee2c9834c856f093403d4291821e30da11bc10f09b230ea023c047046e0a162de834f050318848884237869e27b431280470a22164c1de83b5069206f42eb86c714f62a42105cb7b0b622dfa100c43b051e0bfa0f8c4bb0986312a0e1c5930b4a112c10a810309f229840b38996837b16e40ea417d968a2ba43d68b42829f0bdc14789fe825b144481386ab15d2007c1f18113880a2d6202bc8d3119a18fc46b40538026012e376820c808f09ac02b807d0096011c5e58bcf170e014c5f482f70e5e0cfc5d340538096011c5c38bcf17961a045e9812d169610e453a8ba70a26218c19f87028097015c0068009078608541da82190322064c18784d913d9011e02b868104d6164c2d283b5008e2e2c5c98b8f0056012c5d0812d0226112c5a282870872014a096c6810b26086c10a85a5078e0ed454785b50173112415280f880970bd40668b4501262e1415b8b1c808f0f0c1da830d0d0216842c980b9025a13ac34080570096009c004826b0786086c10a83c70432011c111824d04be01d41fe886902fa0bcc118874b0eaa06f40a78c6905ba2e0a0decbf3122e2ec20becc0d029e308a096c3b7069d011e025807d001209ac10d821905b60874039812d008e2ddc57f8c2f026b004c50e404785e60864004821b00e601f40238af915da0334574809315ea2b9400a8924808f0bcc023412d8b4216942098219181a2bf460a8b73080a093c1d3404b801a002413585a10436169410c887305b60874039804b0826303457e8c15080a093c39b873081730f0c1da830d004e015c006868104d604b405c887305b60874025412d981a2fbc2c9821b042a16941e383b508920a9460d80f9051229dc0298b50808f011c4d7404b85e60864004821b00e601f44d7804715f2292457a4047843608640238831008a2222023c21b0432012c0238816822b10e45a54111884208da069c6190139033e1e1821b078e0864126825f0fb604d205cc0570d0209ac004807d0172003410a821901a6064c06784af17962f7c5e986ab12ea05f2069c21b042a164c2d28449078e0ed415280f9001201f405c81030fc2034c0888053050e0a3c5ef405380fa002410d821504320994456883712ce1d4c81382fb07ca0ff4029816900ea2bc2088c3c7076a0a9410b8219186611345bb8b93123a22b40968874820710e453b8c3281a70f1c1da82a50b2616942248215042e08645ff8bf317162dbc21c8975123a22b44b3812d02d20db2067c2150432) (q (ReplayFast.packedGroup 6 0x81a067c46f019d0ed631184d10921063e223818f0e450eb601f85bf048e03bc1118221042b0e6410a43ab894204521c3c0910f990e0e17e84c302e50de62348a6286cb1c84442435f88e60f4a1adc343067e33e21a9c43f02290d4621783d6869f1d84103434b8eb21cd40e44349866e36ac19f8d7e866f0d141a08d70863710ac1eb43199e8a146c7ab431587760f04174430d8662445a163c125094e011a15dc5bf079221fc2b68114856f00240d58879015e01ca0acc00d03560564059837514ad0a462b685450942070c08a81650fb90a36006800907f616ac246409d8326066c285809c850b00f447242098876082420f41078d4e0d14144810684ef048c0d5819284e712e43b4876f204e41dc148425984ae096408942718aae0de41c142378ae60f4c231816a84370ee4197815c843313fc27142179e8e0d047964047808e1232070c3d707aa10840704183801a002c07b4047808e060a10ac0471379082e023833683eb011c53541f3808e29120f8c0471175079e02386c883a7011c13941c3808e268a0bbc04702ed0696023827682fb011c1384055808e01520bac04706c905ae023835e82d3011c1a94167808e0d420b2c047069504b602381d2822b011c18d4113808e0c62087c5ed0592169a081c51b0df1033e05d82c6819709d451e40b9811610e401281f4813f064c04ec32b0371026e7c085b11ef5015e0238127081a135c1fa83f90b56015c1ea8581070e118c250869880f7175c36b405787d20f4a028c76f110901261a08394808f164c1de859b076a07cc03d80570136012411b821b042a1e0c0238bc51762130c014836d215608342188439086e1d3c8138b49177a033c14f80f8808f027408980490f0608dc06580290dca1c1410690270136027c3128493043608540238051020619e4087843101f20a7c05c82208207040c5a0410f846e130c096405180921e0c11b80cb0052083481390ab0e9e014402b809b046e2ca45938b410ab6033c58a40518136032c023805700a2027408980490f0608dc01486e50e0a083481390ab0e9e027c249821b0432040c26182830cf2033c1fe811505fa117c35582b702f9040e5c1875d0285033e11b80290436085410c82830cf20ff421880f904fa1fc4067802d00e9032e02b8c3700ae16c4617409d8f06027c249805701361684028859309d6012411b82150b360864294809d187630ac5d884bd08f6147447e8165133d027604d823703e200a42c9859b0a52027419d8049215608343728759204e41d423e82370052012410d821506da10c43558b5701f2211c5fb409f81361684028859300ae13ac0658103046e086c10b810f187630ac5d88bf3166212f428e8781109e027c4a1410f8ef608dc04d8049005207c41069027046e00a480a41038c4a1222065c5930b36011c294822502260f0c1de82e880af0ef41da8a6f0b26166c065852d0a52189487185930b3614b429486250196026c028805707de16bc1f683d480af16bc1e3809b0786086410d873f0b7e097c02b40cb8b26166c2eb852c80af0f0c1da8051062a164c1e386c7054a059c081805702d6043c2fa80ca80af16841e18675076a164c363823700ae1ff45018a67138617d42e78c5080af16841e18675076a164c363821500ae258c4be897b0bea18fc63240578b420f0c33a8237043205a40f380571112173c62c4103846e085410c810308ba20220b3c5a5078e187a065c237042a08640658166821f08dc0878bde82d708dc10a82190ffa05b40b58880821f0bf46324103846e085410c880902da05ac43d40cb846e085410c80ca81f710dc279409b93da01441e183b5050a0c3431180fb07ae0f5421083fd01361354544409b877a0ed41a4809d0a261dec024835b0dba1e643d3809b095e0f8c8288bf281370d3c02883c3076a0c342c9821b042a16941e3857d054a112407c809b11fe2d7207dc3bd076a0d2404e834f0c4601441e18285061a164c10d82150b4a0f1c07d857d054a2a2422480f900a2044c024835b0ef642ac3b783c3076a0c3411b80fb01362d2c5a18b5116c20bcc4d4409b8206164c2d2844f046e08643f181c302da05a44644049809201ee21783aa8093043c00a807b0092026c0ba407b834a043c242807a834b043c00a81130415043e59b85b1167902661ea842107fa0d3203dc01500222bb4288821904361cfc5bb823700a216842c983c3076a2de427284bb00f60c3410d82171256026441d407b846e086c10a8217043205b414680990e0d0126024810f0a860eb41e9821b04321cfc288841500ea00b403d811316ee2db45a181a508722ddc11b848705e62dca0d2c11316ee08dc25784c307b62e0c15d8623034a12421d6c21b042a085c4148099121d0aee10d8215042e244c04c882c80f7086410d873f046e01442d0859309ca13e4302821904361cfc03d84150a220eb4439410f8436086458b8ae502261cfc15d4049842a08640878045009221ba15dc3b507860ef41e3887d046e01442d0859309ca2cc425d8530813708dc2d0821b042a085c2d280150022026c1e785f30576104c288860302262dcc1e58b6c8c0708dc301860596ee12ec5bc46038a22085c10c815b02c2002c3ef83ad843a000411b860309762f5c1d68c0e8c07000411b8bd3075a303215dc4af046e16841e1821b0432) (ReplayFast.packedGroup 6 0x94c08941a7864a069a404c3d514d20f4a3f0c7e11e6e146c79645a18f261ec452744e38442088c13582db0b410b0604590aa840f0ec410341818b2a1172071c00900f201cc07182c10301095e12b84e28ccf0f7c33383fa8ffb12e424b87f28ff700d407e40bb81762162280c33100a9046e237811a89cb1404272411181120a1c82c820c818302fc060826b022117a635085e88ff3102c26283f882e307ac043819f100642f40b847f78e5a445a3efc08d010635ca076c7f901d91f763ef80270fb91f7e3ef8ddb003a323a3efc02300421f7a3f2c40b13011f8e4c48de48e5b0cd439647e18a3a14847e547df803232ea3eec0210036324a216c42d07a11f6e7a281251ca91346499833f09a21daa392c98b0e4a24ca3ecc51d12e118e64d386388fa3200c38284ca89a31d5426847cb8122255a07bc00b001a0fec4ca80f682c312640b0430d91820c34172910e887f10fc0af4377807a0ddc0cd47bd801200340cb41f38a0e07ca19bc349066e363c1a18d9c8dd70c2c375452d815610343cb852d07ed1e5e15887e682a300d40a8437f80460dfa2e1c029145d116e2df845a869702341a5459b864e166a0c7c039031d155600a855481b7004406d4209811608221c1c0270705041e0468106846308c41124393811e26fa1b5c39306d509060448240857700fc15d40df8046037a1c7c91b0b8507e61c781f889c700dc271473181121f92358c01f0f7909de017827680af00cc02b46758122099232cc5b7106917be2ec86b08aeb00dc3cb454b8b72291a26fc5bb1341127e32e85750cb1119e1d4842f04f60d5486783bd226608c208fc47300de047a1f3c4670e6108c611083d707a60f9c2f785ed0baa0ef207ac00b001a03f407a8231093e226a1f2c08f13ad013e00f84bb0f5e1edc02786dd204e1ef43db80910fa23c82157c3fd075108c6005800d0cea2272027c7af003e12ec813804f20321f62027c01f009e12ec3d8908b0f5e409c1f183fd09bd035e0b184770251013e3d79027003e12ec3de80131ca21ebc25d804f0b720044813801f0f7a002c3cd8f2f1aee16943ed83af053a3d34181824a809f1ebc25d82af20363974813801f001600343e583e5009e01342188231045e05c4179827d03d2035c07e8dee855f004400184bb0f621ffc3aa87af08ee3c2c3ed8f171e120edc78c8a3b0682152c342810304d2099c21982af21fd1f663d79027003e12ec3de8f490f5e409c00f84bb0f7a004c74c87af204e007c25d87bd002237043d8908b00861f623edce5d204e007c1f182f7009a05ca3ecc7d90842201a3ecc3d9001a0f4c1eb8507029a03043e7c47308251f3600e89728ef315cc2ba86128ad30cfc1ca41f98ad207e223ac4750ef11f2617a82f71d851f1e2d88c9e80c7024403144c9899204522c4ce570a3a3a52201c4030fee1622167c2cf14611f167bc87c18b623dfa3cecee305ea3c123c1cedf0ef716c4771477385fa3f6a3b6c40f14a91a461d083930d211d9e34a856f0d211d8e1c9805485930b2430f47618a8e15b429443f38b7613541f9475d807a21fa181c3070606044a21fc43f09191d1e47c88848e7f00e42dd89a48e7b002c29683f88e6f188c24845418a3e27c4344434b80da0d141a5435f8662290a061c3a9085e030a177c2870f7e008c17740cf819e0d7c53144838026067c24142838986006c0cf84050a820a0a398c03f0b7e091a390c01f002242aa383c2f504611c0e00988b88def124c30740f781ea23b407b46cb8c4623421a3c6cb068d1b5e2c7859d09c91b26220803908120fd2363c42121391b0e00a8c7a8d3728b442986708d3310f4477469380520a0a247c491091e1a3e26786818946045233cc081216919d6232847301e9137e3a18806899b133426f81148cdf132403543858b2e0e12332c4a707a9194631282c68c8706ac52d43cd832e0f3432e435388860d4a11bc06b046e12ca31fc46f0219186625c847c8c0f16c464146058b7e03bc12382eb04fa2122301c5ab0beb09241118247042a088215fc5bd006e1d1c15f81128be700dc3a345cf85361b522d2d0f503a6168e17381128b43000c1a0881284e3031c13885ec8b3744dc18845939fea16c47f7457d8b3a1d8a2aed0bb208e1b7a29dc08b0a75155e17b84bd1471036e03f80190202036c1064555810200ac859454583d212bc0cd4543891a0fec43f856d0a8a1b8c08a4369822606942d1822483e30da40f845318d7e15bc2ba848a8a5b15cc0b54511a17a418450d44ff880a154a27cc49308421fea275c421144d138e14b824289a302244f44487844a088416d824d09961f0c2a940518f1a014217dc6790d262212120c7e5087a157417d418f888e063c1df8606847f088c03c8a4307a9085611f8241042903be2df80ee890b0bd4308445f8b6e117c0f6840b09ba04521bcc5b90271096e2d88ef482331a0c07640b1879e06ac39f825b08de02c408e820b09ba046205ac4990aaa003c11280b506f111ee2aa815a823300d40d5827700ea07f408c820a841f083c112437986e207920a8c15106f203f2234c6d5060a0e7c51f445f807a0fda22ec8b302b510fe471815a882b0fec43f812c87df020400886e487db048c81743379ade0cdc6bf43cb89460f5a1e3c2f50f510f0e097809120b90ef616685a686430c8433743bb8ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c20a832c83e71b743d384d50a321074218842107e60f5c1e88333081207ca0a7c9630eca258c357820112c6022c36e87a705822a2c3e085b70ede18944a8843b0a760d742d88513084216041e983131d8a0fa4153814f1ebd25463128951013a0b1c3e489a91cc9258e1008f651ef2258c010809d1d81258e31282c10ede02741638ec11cc60bdc4d48f76840308044abcf650d5f16c47b342018402008400c86af0ecb00643b28021129f16c476247658b62253a15bc2b704410806100808b058216c47c08f5f074f1dbc3ac876484033de47bd82c10faa0e9c2db8f7504023d721d3c08b0dba1e9c7888f7b09e60d0c218873b074d0276312812700ae0b1c04e495186c63df2055c0ab0fb9253e02b8ce48ecb0d043b2491580362452471c02711c522c603f88b088c7135c231421b866a086a22dc03f08b50eee09383ba8d1f12843474171803205c2352c08f0d49069e27e81a68fcb16ec3f246438246190a302c03f0c0910fe092843e83530c7c0d44569811a15a2368c3430da213ca4a1c08f0a421462495c3430fcf148441846af9d82015c6714209851e082231cc4f3020a1e8c13e90610c710e9e7608dff074e3dea2ecc0390bb216dc39186130ef21abc51a47438e861d22220c4410fcd24763e9849311dd07de00581f6920f13641f581970926241a449c09121561dbc4494915833e0162489c5b11c8524462d88fc6921f41dc527490d9f4a0edc7d4490b812202146ca48f7a176411c36341f783ee23da363c4370d8e226247fcfb9024e3b6a47ec4bb109d23e625d8316908f34441db8d0c882f38843288dd2872f41cc423874f082e0e5a476cf9b0ca239b2472c5b11f15238e24e87f091af38a41db8e2c91a716dc29648d1886e27ea1aec43b06b923362d88c9c8a4b3854246c5b11c310eee312876d0bd6011c2508398813b189401e858109ae1494246834f013a22dc1d883ba919716c470f41759bca16c46f44169894e05d42148168919316dc4ed43cb8b760f2a2adcf871dbe156c7e844a58c4a129227cc40d07a613e43f448c79d220edc74a48339fc216c47f242df85be124c41983d6918b16c46d148c39b6616c46d748c18c4216ec88848bb87fa0172459c011117122c6011801102021014127804a915b35f41db8d788caf022432b48a983d2065244ec3b71f99226e040808d010e34d2088c023022122467fb8ffb0cd23e6a444cf3b0b763d32440cf110b723d2243ec5130b0121ee2d88f148733049c1cc46a5810a02446b745fd885e1c522f3c4371232124c3e941998d4a17f2078c1c1061600ec07881990bce15ec4544879806e40b2081c1030e8a242243bce510b62395243aceb10b623ad22b0c4c90ac11f461a0809113ce1e241ca476389b21d8a291c4930fa1129629184a490e70bdc3d4486f9e9216c47a848699e42219e2d88f2490c70bdc01087a88de31bc42954617886e0f821e7c4d50c46185c24684a10ade22aa1e5c4d50c461fe41fc887f07f60cb40b383cf079604b22b7c56f06590126144809100911aa6446894e899b133435442ed8262135c176873a88a710dc229452d806614b22a1c03d09ae160409385428c57064431581968daf06944ef44f588ce175427a44e58dae13940b5485d885e1eca42cc5bd0606044c463855889b716ec206803307f21e5c26d816a816304343f480b108c1214e50582630f862172427c7f30f860d82426c2f50f5242ac16d874f04460934383481d8b7a04e23b1c5bd0c46049c1f5830b0e6e1d8c330468d8ade1a34455478789860bdc09284a70cca14441fe87950d251d8e2b788ab0d1a16ba2e1c2f70b851a0612a803102f21d8c1214383833e0e0a2ffc02313e5104617285fe85f3104440e4259886e0a243404257806e40b412b82590c66044c519833101c50b863c382f880eb0b8403a484b8c4a1d42245c4d7024e122a40cc8191b0d211e01590a520e5211632c811490770d14797434f869e064a340c02b080a42843e6464b8af2192a32bc28f072915c604883948a8f18dc31d884c8887028c0e4432d8cae0cb433041ed807a049c26b873b07ea07b42d584090ae21a04246432b89ae049c01e809e836706e40d9832b0e7907ce25185bb0c46195c0f98546852b110c14a4839a26608c22f3c4e10335043e08785e688cb0d0c16b412d88ca04b241bc3d307ae04e42838412905f049c269803503fa027239ec1272119162e2c5858d0959151e2dd86230e6e195c005841488c7049c01e809d0af615c40f643d18942102c1e8409f813e066a1e7c6230b76118c30b8489079e1cf2176c82f094e04942a3856d05d91536093803501390eae2a683aa906b00cc1fa48318d4e1d1a415c82b1f06261c78e482b906220ac1a28fc090633cac1a08f40905f129c092848a905b089430489aa90570d0c19f8f98905300bc03c4827894e1fa2412c42907a510b6251842c90430ec4154481f89461e42264c4db09912076207811490371024205803d022a070c26e81fd01ea064a40cc5b11b1117ae21583ca8733189408a816709a612421bec5d50bd606941cc839d06f907b62c084d70b5607b2379c623058d05860b082248ca712ec379464b8c96194a40bcfcb1e8e3be44f58f7283df0d040f7481599d6325c1438ce088f711ec22e422b803208aa406c00d0226230c0e9432584a2) (ReplayFast.packedGroup 6 0x44653410b8c4a049425284a7219a212c21f845d098a07441dc90e680eb02740198827081a1fa425080750c7e128404e862502ce047424783c10596052408543f3808223242334169824a05a21e7c5b11ec90dfe2d88d9884030a1c0e2417585ea000405680cc8083010431184d50b760f3c00587e510fe0fec2d782010659046e39780ad84d6154202bc341038901060208057008200f409384d70d5e02b2020c73b0082018427a8175024a04c408d84a7044a0c3423d417582ea31cc0098d3082eb00540088c8c80830184020837f07e610b452881751d7910b66ae801508590fce65f801109ea35721bfc4f508de13d4020806100020fcc1bf842907ea046c2a882f50c021e72214c013002a31d21facca3002234fa1f9c0610522222c1f985b100221ee21bfccbb00223562020c4f5008105d60198003081a05d43f4810d0ace129c250842900ea1a3c07f80bb07ea0884218824d06fd0106020846f806610343f48827021a128403a846f023a02ec4ee43e987d23f4a020c04109ea018429dc0dd0b62340c0088da681bb33fc0088da2808314ec020803305e60184000840d0fd2209c08684a100ea02ec2a840418a76089c189806101ba13d417980010082322c00a8cb90aa2046e09284a702621264831830d02b5010600880130082373c6aa84a702620f5408d8dc5066620f43318dcc81bb13d406e473d8b6239c206ec53b044e0c4c03081ef00060bcc06e873d19991d7666c85b119a91cf6030800105e6000c06e85510022004c020869b07ee04c408d85e5107a20fc3148d7a8a7714ec39dc033081a14b43f4810d0b5216dc25384a100ea0b3c05d89de8a7714ec27a80610e7633a40088d8c8a7713d4030853b0e770a4434147078e0e322400a8cb68e0f00440098d528523049414846838af6171400a85ff990616c464345c5996216c465a457b8022004c1fb453b80c214ec67380111b1514ee030800305ee037466580111ad913c62d88ce2885b209c71d43f79aa216c46a641b3824a003a0bac5b7006610343fc83f7085a0d4a06ec1eb0686148449a40ab85ea1542030c061036602ac06e8174852716c46f241b381560184357817482cb1d3c3ac89c6815702ac013806102ca18941b184670366385c69b808521561d3c3ac89c71c0506ce24682b282cb018405584f5091a0acc29240df8b623852030c16500c206cc312808b015614ec04e84f11fae037c21d829303c63cd2278c34f05e613c42ff82871f5d14ee05581b300c202742bd878305fa14ea2bdc08b05ea0acc2ff82b48a77008c160874f0af5037e7eb8ee510fa037a162c223058a08921a7c6011e090bfe4898e3e856b3c04103c5b11df507ce2d88e9880c301840b2c08b03e602aa030c1b301ba018206fc293004614ec06f879f03d2406c15a873c81bb00f409384d700ae02b610385ab09220594023406183660d3c04580ab004617147728ee71dc210ec14982ff0faa1f5c34190a701ba02b407f824d06aa35740808061197d17161a785c501551b6e2d88eb08b8b022c01182c10e9e1712300c5b11df9156e2d582c6836716dc2ad86010b6e0d3c0d987828d5f16dc0d9460181560d3c045802305821d3c2db81b30b8b17142d88efd00460f1e1e382610e0d17167828a151da90d3e055834f011607ce01181f28b0316c4797444f9faa16c47e6434f8156113c1a7808b00460b043a787590af60bf47eb89c71f1915ee011856704650d3e1a780aa8af31b6c088c7bb0221113e2db844f0ab7188c0ea444f81560d3c22785439fb616c47e8444f81560d3c2db80230a5a113c160874e889f0bf40b182270fe2156c3088814869f022c159c2b3135d0a561678270840f135c3ae873b089e16342bd82ed00ae0caa0d9c4d7007a0a5401e812709ae015c3fc834f05da06cc10381b8891b021404580911a6910564a78ec0852300fc2df852d0ff243d4253813121ce02d40ad4165858e0a4425081ed013d02ae0558165050b16fc54542018af21804227416581560804142848d02ca1052231c5b11c6505960b285bf08c616c409c8c9e88c700fc2df85b11bd2383400d87d0882b16c471a435d8b623832142c201015638541428a5119390a160b280431c5e00fc2df87e30fa23822100c0ab0b7e080400c828506ba04e42d88d0286bb294467f42858402006401080ab06ba10540b2c5bf02721cec142812709ae00fc3fc83ad02ca094c176848b0372118c1a74415803200841f9ca5107a316c4663435d8b7e0d741e8873b027210c466a863919e10f4609c8cc486bb29446914201811602ac36e80070f4e080c10083d106b90fa62d88fdc87a3022c00382030b7e04e42d88d03075a08dc27a824d07fa17146d3435d807e16fc7e983ad0a5a1fe411b824d19fe0ff4204805d0202368c40f8f2f022a13cc26788da840302ac100808b000e080c2df835d027216c469683ad046e13d412683fd0b8a37321aec5bf007e1f440458007040604e42d88cf5075a08dc12683fd00ba040427a8d98854f1754233420181560b043b787590b7e04e41008fab07163d3a100c08b000e080c160876f007e16fc3e8820119e20eb411b8101049a22ea100cd95219e0b6c2328f20815702ac0a7cdff0b623802055c14f0c4616ec2a184d50156053c04581f38c4613542dd81f30a261cdc244800b0dc6)) (q (ReplayFast.packedGroup 6 0x4142333c2d720f21dbc24990470ccd209e3b4876f204e243a407c083101d1b8604881028d1300341a2808d00da1b840e4428b8d120a2c0364825805221ca40fc08d215a245a40acf950b623e42407c02911f90dc6407839282df006c0cf816e817f02fc1b888e88de310dc37847fd822e23d239bca6513dd1b262cb859d0959163e182829b0749139e2c7859d09ce1b22335c1270e6d0f3609383cc87cf215c1eb42cd807e16fc1f382cd0cd51bae18586ea861f006418744c7898e0452375c5bd00761bac0cb872d03cd1fa604787e88ff302140088518861f01fc18745f9892603821b2c2f709860d9417d85f90e551fa628e903e8de31a9c29086f088530d0421447e780260b7a329c51d0ca5040e25d851b0205071e4988493038e07823ebc01105bd1cde26c8736879b16f4311803b061613641e647d18f321e9c36f47c9802a0e22378c3450de11f1636e87990f4e1b1a04cc4a701320f5a2a2c2eb0a890c3e008830e8f8312ec2f34571802215c21cac01307291d1604883c30e8a227a3dcc4bb12391eb600886c48f13020c00f80110ecb12e44274679868619e23a6c3430a3e145a3a5d0910c311cfe00a87fc8e77005442746798a3e19e2362c01f080a0d82357c1db0a361a3e2498667a1de0f5a170c2e10a310b0600c82c0851b00f4316422d845a0a34300463f8116021469b454186820802116c28d0a8214b42db863f10de14b404884db07b208b444486638b623d52116c289045918fe14688688c0b37d42d88df88bb33d0c2d88f44845b0bd4116454d8b623b522a0c28d081a08dc1e5449d86820fea056c2f3015905d60118a1502ea1272286c30311a9135e04580851a7113563ac818a899f008c49b82610f51122e1a1854087f70bcc013811a87f3111c2ec428d89f2234c020828d05db24447e1428d881a010426d828d112216c41fc82ed1ffd0fe6206804109b60a34448832b8b623e7a176c0410cd24002146c041046e04320f6ce210b623892086cf6f0b623dc2028c6ef136d0106020803900a2049c08682ed0656003c02884d7008203ac0f684a105190cae028812709ae010401c819306561534457848a879721ec78842ed80a2156c1764051808200e402885bb09aa0fe4391873f09be188c1e589830a1a0cb21e5c04100720f2a196c32d07f60d62262c5b119610fde2ff87ad07ed11be04880851b010c6e0e78482856b14841a28678852314841a2851683ef358c2d88d6682d305fc1eb410b8b6235ea069c341067e3ae2028c05100821c8c26784c500721964347831b022901d62d88f5c80a305a4028810b01a6255c227854303ee3ab403a8ee683ef0a243f8874b0eaa07dc2d88f2f03163f4a0fbcf3303163f72069c10b089e042c3c18051021605a40488957008200e401382911e6a05943288e810f1a034c6828da9081a1fa40fb902c85230a2404887f10e961d54838826b044a08843048651062a216c174852d075e0da20b4c4a5021705a408585f700a20a143e482b510de009c19f808d0235042e0b4810b08de1814148834e8c0b0a2417a866910ea02b601380ac88df194423786051d6e39143928f0488df0a2417a8091045b2194126822d0e961d343aa906110da41c2085c10b091e159c2378fab12563c82237c5b11e4a24ac7da410b821605a209ac5b11f65042e247847702163c8404788ed056600542338d948217043408585b108ce39c467a86a5026905a602881691eea16c47be416980a21054028843f02d21f1431f8f1108de3dea31fc5b11e2a3e04237c33f0fcd05a63e280910c4a0c4c17b81691e220cfc397846704d60b1c2f581e1103220b473181cf124d05a6048810d021616c478a8e6708de3392085c16902150436020840d0fd2043425184a1084e070c34788348c7309ac2434049803a0122302c9b50a4f3d542d88f4c815b02b41c34291936a26147ac41f38d4e149a028c0510b7e010401c84470b32276c14f866702a50146028844f00a20ad402885f703e60a1680385b1201907ce04885bf14a2010401c82f7050a0a44302801b0c7207cc3e887a905ba3a8a0f9c01303e518e68078e9f0026279a302cd1d0b6234922fbcfa50b623eb2028c5f700a2180679785b11e6517de0288875050a010401c80510be20a44528846710d216fc341847b0fa2006c3ae447b9e9e16c47ab444180721102028c051050a05ec2478783069e11ec259ceff0b623c1a247ced50b623b4223dc605067e02342f886a70c72148421889f7079212cc2fb89f9077a2a32028c28500a20a44528847b0a8602342f889c108ce123c38385b12156006c695447b8be211ec233863f0b623f4c67f8e7b0c02368a31fcfdd1a0639fc6d38601868a148400d867880a301442b3cfb30b623ea2028c051094b23947c34051850a2944148808f094a16c47d58e6d00a233c2252cfb519ea39c4028c34300a1123e690878d1d3511ee046833f05ee1cbc395826b04fa15642cd822488df0cfc028443f9eba10b62d88f5e88531a9c1b24201804608021fdc3b10d890fd603f80891add0fce39690e68597004415941e386860c720e8c095001d059e3c481e28293052400980151909041e21483f4813b102441240758a42041a030c0610026005463e4061995600446a3404180c201041f98075013a042c34141499a9e0044659411d9a86) (ReplayFast.packedGroup 6 0x3e22033c049094e0f54098846b024a0104033818188260fb40c044cd8b6238a2236c3930d9e1192033c049094e0f5406d84a7024a025422e806703650fb6020850f0cc90e5e2da87790cb5040e305861308da112a050c7e5131e2112024c3ed10b60fb402480a109ea129440a848f09760bcc48a81030a3602141cb89090b9636521f6c04901420fb4176825b099a1b8a1f6c04901420fb42a080910cda012405083ed113615061f486e10f050d366ce8fb11f320214015834c89bf137c01c85bb0fca110408a44ef9c5e0d0470a44cd812212721f6c0a106e6164c048849d099d0dce77585b11dd90d767fb85b11ffd0c662d88f3a83af0244051c02b02ca10dc85d904703ad028627a80a101b6028c42d42ab81b61332051c8150056048c11380a5006a0fb40ac807d02f60a8c16d82e703ca129415589130a3616c46cc8f2505be0d0c2a289310f46028c40342ab9f563c8449586f509261c4a052c0a512261bdc1ae40a59f561bdc70440a181b613d42a0802b0a8e028427a822702b20b9c17282db07da01f417680a505560d041d38861102642ac13584e30aa213bc175825f022607ec32142ab8b62400a052cf431ffa36dc4e08a49208e42ac0528392814313d406d85410a8e089c0ac82e703ca0dcc16d82a302f60fb403e802b014221543bd85b111360c646bd8341074e204c15589308ef73d3c7a5851b068241e431a8a86814313d406d822702b20b9c0f2817b00561dec2d88da71e6602847ee477b9b463cbc7e980a18a3e0d1438782df12621d64050806c8a8f151c11781ec8a8f13d4048802b045e15c42a385b11c6a19b628d83a7208e41dc33644cd8eda13322a3ce2b1a7638bc28d8341074e151c40990472156029420e4571845e14922a0c2270a8205640bd882b0546296416d8373150e20cc267885520f218d479f4541899e15041f7454d8b6238722a0c2010682164a267cfbb0b623efa0acc22502460fb40ac821a87df232c70e437180221fe416f84371e450d8e6c78ceb0fae3c6a152cd011b4a1f5c79841ef80fe0044267805d109d02c62d685ab05421af43054049816213d440b822d0d4a01240f78ecf1f0a33bc1658d9283df08b449584a510ce0d0c2a6802705e60b642d8906119ea0fbc6cc404981b608b427a881703de0d8c04882a505da12746618d6100923bca152c0390122089c11684f506e215c400682db044a088c1628275019e0ec4152820486c700e41b141ef83de216c043822d044e1f742a088e50b623b5467a82cb1b311506043822d126a16dc48e41ef845a02442a081ef0ef6127448841ef9f863bc40f78e208a83024411682270fba15043bd849d0b6208b468188a91b4d1dee11387dd0ef60d041d38201215634cc0088c8e8a83024411682270fba150424e80dd0451150676f85411bc924d62968d9519e222a60088228902f13d440b43638e460d8c32c84c90c4d205e40b88a91f45205e1168227115236fc68d8011102d246600884ce851b146c82840b182460a34058807d01b600f448c822709ea086c16d837110b62186176834105ae204c1d3876b04d6411c3aa823104d21084144839310dd0dc606d822704360b9c0f282db0ae2129449588670a3e0d0c37a88610926422c1b8492b99e23c846ca8927803a1f5a2b8c57106820b5c3b5875504d20a2442a886e8ae324842d88fd51e66340c6d38289068a00742b8492199fe3cbc06e89c51f9924767048cf11b2a3e9400889e08093004402449198dc622a61f489151137226c2d888a890fb025414646e3a00616c47fe403d807a16dc32c887d0dc6228248acfab122716c47da445f806a111c32c845e8437086c111480f8022203a10dc21b0589135e26b87211a71243e0428720920f12e418b48a990aa3d5a44dc8551e9d21ce284835890d31d3c3b78a048f7f00446dd422f850e008c3e890a70dde08bc3dd87be85df0894111826b049a0bba3fec02d0ff9021e043889a8eb700a43ad481b802221ca2c7c1fb0b1d139e02084e687f301041fc4787802624523b8c02910d10fd60168920810f021c1fa471382461dc2385c127120d12de0148786881b103440d421384261c4a0edc70b03b508a636e87a70f6e1aba06dc42b09560f5a06cc0150e61017625782eb004a001c1018641096e040402c83db00ba016c114819d1152036202cc2eb00fe0044003820302020c3c06d822903d2283c02c48e98c46437a46dc55d0edd226e44d8dec91ab3fc42d88fe88dd31ba4541474b8e962402469c5491be9232600c82de8eb7130c3ad88848def022c07084390ded17e621c8025097217e448c48bb8a421a121eec08f208e41dc85583dd13f522be3cc87b70c312246012808b0e630834320902721161b7a076c025087a0a3c07687308c3324043e18618911716b41634889803e323a43fc7350d1f148428b467f89260d42031c67f051e018a2a2c71b20c21512138c11f04e119b634781da8a1f143c2094545a0ea0d0c28f866d0a8a0b62439c01910e515162a281ca90e701fc439487d86a6117a439c101009521b64cd8e1a90d3008400d8c988f9f343c2d88d0a8c9701041eb83d309421f3a306c01f0f8907562ea81d50c16192c30648658b72276a12dc25b1de1216e1958f9a9097201c28e870c907f00a43e046898a420e4c2108688907b00a43a2483592c2))) (q (q (ReplayFast.packedGroup 6 0xdc6855874f078e0e9c4e08f590d96226c7a342a5803a008c03090ab02ca0a947e24039807201042db85d5088e1c8c01e8a350ef209f43f887cd1dbd0d8e21d830e80af0074011801302923554144805685df010400e802305de004c6a588551a810d366cf8da10eca36a218cc92b1f350c5e79182df1f390c4e00980111a890c2600e800704061c843a78e791f86093c45987ad080a25fc45887cd0c22012c02f8431095e3b7470982c384fa0bac07f819d05850bbe855876f0eb20e2c1d38d7e85430a8418e42e5a1560e9c0b289c11ea50b0e0c18a5e855742ac3b7834105ae0a863af8886851b1b2c6444287811a26ea0f1cd451c9639d404081e284ef32f44878d5a843707bc45541ff867e33720aec62309b2198208dc11b02b907be2c6856b0add056617387408297146c048834105ae204c3b7876b208e1d543ff828d0a561f2c342845504fe43fa08dca1921d904663ce82f30ee50406289866a819b0bd408d40879e6a0edc79840598116021469d402d812200ac28e89b913820cfc366880b0e6a411c0e281cb096212544fd814b0839008e0168651010e008c113802d00b2046408084cf004e00e439184470cb2036c065803d022a0fe42f7857705420b0c07a80cc823308b426741018046089c01684a503fa032c048801d03de056448840878046089c0168087045a230406d80cb045a18fc080803d094a150c0ba81fd0a4a1e0c008828711c5040631f84a502ea113c0fe8525003a040408c41fd9a0616c467f4119850e059421d811882eb23146d34159894a07bc15285b102ca1c3c799408780460164267402789522282011c023010e05640fe802d045a036c17a8175004e00743ae866910aa096c01e8d1682eb02442a8826b0e5e0e1c19f827d051221bc22f83f882b30564088c52710aa0962043c1fd005a08b411380cb010d033610d82e50b45021e0fe822d10b624ac43385b11b32249c67a4023805a07f41168023044e032a011c023010e07f4048822d02ea03343e3801d090a1d3c2d890ab002234f2066cc9d1a760074008884c804707f40438091045a056408880cd00460bcc2d8879c822321f40fe40cd9a4238b40888dc28047008c06681fe8047008c00e8ca0819b15442d8826b019a38ca0ffcd211c5a24646e1408782b207f411680870ace0bd40ff85b11c1a366448c8cf483ff382467889191b2907f602c881503cb028c42a8832819710bc13d83550c1244cc065825e80ff38146c88ced00fe2462088c01102221ab20acc02d00b20564460883282b300b402c88c10163205442a80a386323cfa02cc05905de02c417680a3016212940ac85b11e5e241c7e841599e66241c7ed40a3805a02c41db80a31f8a075c7c240a3805a0edc05880a30f0612ec01586a50f8207fc18b8f30814700b41db80b100b20a0406d822702b20b9c0f280a30eda0aac3898655041607f413b40a38d4a00ac1b180a3054902c6058805905df024c062c351085e09ec867815701890b2e68c85b11a29098e6cd8ed7059633da0ffc48f0f8217da0adc08d023502c635280b1005a04ac0ad81ff0bb2046c17a8259a00216c47fd411b867e00ac08d41ff90a62154293415b83fe056c7cf41ff90a63ecc0adc5b102b502c601683b70162075c0ff885506b907fe01680c7876e21ba058c02d076e17dc42d8437005a1a941db87b9018e02c424740c7805624ac433851d0b6236641b88cf48163104401582ab05d60c240d2855080b302c429280b100b2129417780e1085e09ec1d48355016b055c08f80c6816300b402c802b025607fc0588259011202d212cc15b01c216c42498fb304c63e7a0ffc3b708cd07be4908f868303214c78f415b9f52214c47640b1816207fc0ad89c1137216c485d8e330c3238920adc41710a638b205ac0b502ea056c33140b582ea056c7a640718b6233d202cc07100b2025425284610302377c70988f91bdd01c602c802b012a0c4c0384059805a1a9404a8059030202d423081ef076e07fc19f885507f6378a0f7c02b03de388c6f189b51be507be42a8df70f82376205ac02d012a01640c080b5076e07bc0ff40b583de37dc64882591be9019e2318e2c80b3025403380b100b2118405a4067812a00b401583b700ce118405a8e071bda382c6ee84bb0fd102d62ae8869091d019e01683b70056016464a8e071a6a37b428e837080b300ac11380e1087215743e884930e9e1dbc502848f0246019c10d80b505b61e7c3d182d5204e41d4355880b095e33bc02c8d92862706047098d37192e1f5c6f741ff9bf6214c6f941ef9382215426b8c9a83030bbc14380e10fa2160c85386ef0aca18720adc33f040102d645a89fb19de00446c940b19c0e214c707407186c63e12033c02b1bda33346b781ef1e3d00b627a802c809304c4112849920c500b602484a707aa04c42358125008206040248067058e129c1ea81310de604940208227082200b40bd80b501b6057c0ad871305f20b6c0388313044209ac2f181a5016207fc29883a504fa0d342678541149202b47574541808220521a6c411009204c437984a707aa0494033802d016a056c0388221034a089c389831302f6036c17c81ff058e178c0588531074a09f4135815f05b6010435283fd084200ac04c886f069a0e4c48a8a4907d10d363d187a720c21bbc132834d08ca) (ReplayFast.packedGroup 6 0x8c108803900be005472c81d710aa0cfc066815b1d463a5c1fd8ea705d6391c33585b511d20fac346815c80bf0cdc6bf88df07f621540668dcb1ad636fc6e7866b0b6a188c10d83ea8073008c0018001000e0d041d380390402071439a904704fa04ec02f8d4100de34c202fc0070276000c1d390470e6a0d0402f8110827700041a081c504fa000c01c83a720ee411c39a8201093a005409d813f0efe01bc04a8d33024e41f2037c0030a4241141c981cb086210840f483d300de03e209fcdb70b6236ea09dc0150296146c09d847e8223008c43b405d8d4a008c117811105ca00ac461822903461cd441582b3027e071c7a0805d1ddd08be352821100560aac855884d13823d62108c6a50046230c10882299d0e16c4745421183461cd441581c70b2507862d88ff4838f1a3c051413f94b204fa0d1c3a713823d0209fc735208e41dc28b90510e1a3ce2088c6a5022200ac15590ab138211ea088c6a510561b2c011813f0222393c42a8e84827f35cc42a8dac822329640888f4110aa3f9a088c3a70e6a145c0514101884208c202ec1010a2d00e627182aa803b4024365900a800f001c0fe8007003a01c4678401d8072001c08885ff0046007400a85c4803b020c0208023003a01743ae80cd0f9d007600e8cad1a1e1c94668405d908e284402e4111800e0b2c42a875c810f16c466c405d99b60edc66b4039800e008c01c8ca918f6005402e8087008233b40158023195233e4855876f19ea0b742328ccc810f0204666405d800e00e40118cef18f632a467c8ccd02f60a8c1ad848b0a3e073c0e34039800e00e4020805d18fe322c1a088df190a021c63b80cd0519021e0468c7680bb008c041805d002a32e41a083a70e6a411c652805f8a42110c1c9405d81060104011805d1a2632e40158a4d2156406c1e38d2f0d960594694405d810601040118341074e1cd4855802b195a1a3c6684039800e00e4640885518ed00e60418039074e411c83b82cb10961d72025c3d1198900e668d885519b900b600980111a9500760428454800f00b42528023005a01840038949003a15e4292401d803a42ac0b2804b11820074855874f0dba1edc020844f0a861c8c01c84af08560f5c249847d05d9012e02083e904520bb2016c007005a008c1898041003a1a9436e90ab00961edc3a783c711823e847398fb30fb23c9a025c041122a08a442d402d805a008c352801d0af6230402090ab0e9e0f1c088402d803a1a94177801106e20b92003c05d094a008c02e8061005a00744a490ab02ca021c0c084cf0ae225242a180230096001c2d88e7a800f00741068e5d070642ac0b280070e32008c3a285b1086a10cc7e6862508ee1a6c0ba8c17182617ac3c1891f008e16040f084930942073c0a1813f073218c40d1861b084e252c49e8211084614e2025c01d129242ac3a780070406369c3a284311f9e093c3d6840514961f34308804b00be12bc1618ee283030edc227408780ba25240118061005a00740c0834d010e39dc73c87651d01021e00e90ab02ca1b743db8023045e0a94043873f0611021e7e487d9010d0a967ed88af1f8d08be2238fbe830325241db82a480ff0604793405d86321234016801d004608bc18982b321561d3c3b783c700ba1ea4500807e80bb123415a8ed71f2e366c02e8e0e856b0edc15a881508ab10dc22a86a8856b3b4c7058f9300ba365a117c319005a0074011845f056a0044698822f1a910ad615a848d21561d3c1e3846288bf0c64246802d003a004c855874f02ca0f1c22f8463a15605942d8857911ad117e2bc8e31076e38ca18cc02d0d4a008c22f8313003a1b7485587990f4e1d3c1e38463063239a473983b70d8e39ba18cc01d00460c4c855876f13520bac16e874f078e001c38c86dd0f4e1edc3cc82b3092a12142d8831909321b1c7664499806a1c2a24aced71e4e366c3ec81431f42124c3128127008d12161db8ed31e4600d43ec870b1f39118e36e87a70f323e547d983b70d8e3eb222fc0230af60074011845f012242ac3a78165078e42ac4e080c7818e395a22fc01d0d4a42ac3a7876f02ca0f1c22f893308c3031c293445f93823d441db8f5480bb017434542b5804637541178e8a805b00b42528023005a098c2d88e7b005a16c47e9802d02ea00742d882b51e5d111e7dc87d91e55098e7ee8fbf1b4e39fc79983450a421552016c6a504c6008c0168313003a1b743d384471f323ec444c843708ab10843224447804600b4189801d2156098c3b786dd083a111c22a82dd063a119441587d11bd9115673487d11ba1111e855874f078e0acc3b780070e321b743d387b7004610447348e4b01f639ba208c9a905ba0bac23284111d55107636e87a70f323eb43638f9484c700b40118313003a42ac3a783c70dba1edc1318fb51f6e39d43658fa30fb23ca2131d0ab0e9e0f1c36e82630f4e1edc35787a70f32107436f8f8f0d963e5a20ece0f0d96381a131d0ab0e9e0f1c0118263070f015c6cc4263a1561d3c1e3876f000e1c6436e88050f6e098c1a1831d0c6e22ea131c2b30046392c4d482dd05d6104413186cb070e3b3a208c0351e4e1c2c78f83878a3625c202bcfb31ce21b2c79286791f3d00b6048802d003a0b940088056805b00740118371002600446a88b191a92355424e8d41005a03346a586cb0e0d)) (q (ReplayFast.packedGroup 6 0xf601e842b041d01be00b81ed0baa16e409c85f102ca23040158237016a0b441d6825d07fa0934246832300de037a191c5b11a7638246e987e3149901be37683231942375c2a9806e864716c464e8dd310a237920b2c01700ce0fbc08b8139005601ec0b280b50b62327469d87891c11019e1f7807b03da019c191802b0b6210dc46943239c5216c40154319886e250a17ec08d0555060626182f70e6d00ae01580b58302433c1aa83a9085e09ec05a8350805700ac7128d3d010a0bf40008e0114a21bf40bc859f04aa04e4018838f1c3e1c242de8e311c6612e408487d285fb34f464f80110056389470c83191c3e007c17e43199bf20004700802b1c4a116c70642fd85be37e2015ce190082387c00b82fd005600a400f8e011bd2327c37e82550b3e049c83e84f5056e0c5e32782e885fb005c71a82fd1c1a0c5c27a8d3c862f004464f800109c6095470042fd9bf2005c71a808f05563832179c2f708f10bbe041801100360aaa00bc2ef05e6005c17e825502f20c5c18c864f036a02540d9431985fa09541aa431785e6005c18442fd85e6005c02082fd0613049c007809510ca119a17ec77111123782179c2f300820fba179c2f305fa38c417984cd05fb194423b8181061216c420b8d3b00b20bf2184c6510302375469e808505fb00543e242f5886e22e2179c86505df00040a742e589861b12168c237081610241d682530b7e036c13181150d6a0a741a98152858b088c112827906490b0e19f875a856b0cfc51142b3803e1d92152c54b04be098c2c8420f84be06f413c820e851b1f7c34e41d78322066c447833103ad097e01d879b0a96044c180825e85130e340a84009801a0024282819084ff048c22e425f8b72152c1928248800f0b1400382e904be1642138c043002604720ecc327146d06d647a8709036a0762136c329060a0692131c325034a1e820f8c1f10d0109762a583ad007a094c215869f034a17b20c6c7230b320a7c1fc818f031a21e2127ca090ac5045e0008116839b024433641178b72045c0e6824f085a215443d424f9eba215478842338b62398a117cf6b0b623db20e6c5b912ad045e2dc80010219030608b80930a420d1406081cd03920d2c38d826b0f4620d2113c1e90bf5062e290834509e6062c0e5843104fa07a43fd421f8026044210dc43711a21e7c3d1902720ea0f843e1880a835b06b412e82f91051075e19a821e82770b6c210846c800304ec011800103030d5413d84f5085e0ea42eb82708277089c000811984f617f403f40cd9a420edc68e40bd86aa09ec03f84f5085e0ea42eb871504e101be6f583b71bcd001e1e083150589000600380010949001e037822d000d01be000806f03ae133a037c001017a3eec09d821b0046000405e8e7b002a0244015806f113a3f0c3b28fd080df000444e8fd10056008c0038e7b002a19ec04883bb18263b7c06682fd0712130c797874f0fd6101c0378233086a192432389cf06460cf41c0827f068d02f600084cf0002008c127813b0436001c00080150056024405e888d0b62113c1db82a4817b0eec0c080150056024444685b10a861e0c3cc81190d26172c20340a9839e00540489051210202a428a826d017904ee000821b045e02440118fd31f7639ec01580151e5e04ec320422f800208ba127c5b11cfd08be2d8802304c5086e00081748433004c00a8c7e84230c4c1088ca882fb0bc40be421180261b0a100c013002a321a0a5c0130ec900b6016814b195d068e04281a283df1904845839283cb02146bc41b58b3a06d20f1c2b10891071e88681b8838b1bec10c83d48347023c6ba41658b6238b20aeccad002235220adc3e707a5052e0168015190104fe399871b0f621e8c425413b8e660a42088c803041a221c38286ed0c71033600a88e08197109c0d28230818f00540088cb4815b07bc1da40ab884201b41358230814b044c0d289dc80ff032c27a406f91c2221c3a7885e80bf36b400a8e848003001c1168000805f1b2c7394001800200bc1bf8d94805f008c000802f002a017639e8e6c80af39a400a8d9080733c8c1db8f26805f001c000805d00ae1a94159802f0776123a017c6a5004600ac372871b056600bc6ad8e391d563b641a1868e805f1a94011802b109a00bc093800f122a025401c85b1070e107202bc0010d4a0acc02e86a5004600ac42680570056115418b83b710b60b7c03f40578056015c6b782df1b25015e01586a508aa0c5c372870521561dbc44687b710b6245416f80a500ae1044725405d8002205201cc6a5004600ac855874f0ede21c4372871b00720b447908e6d1b2a1a3c7d540398dca1c14855876f0f52078c17584991e4e11947db4001800e08b402f80030072001c011800100ba03343bf801510ed01760eb80030046017400a80c7067e21541fd813b00de0eec720406f876e0eec722405d83ae008c456805d05e6056a02ec8ad10aa04ec02e83bb1ac901761db83bb1ad1000602f8003000200e4011805d051204441db806f05ea02ac135872f067e04fc727405d80be00040e280ad067e017409fc0151ae504ee09d8015118d04ee6de83b71b7104466d880151d1101be6da80151d1901760118e4f10aa0174742405f812200e402f802b215627040b2884d08c1017e04882b303ca0176003803907760dca01cc05d0006) (ReplayFast.packedGroup 6 0x2c0d9848f067e225412a8107015302a402541d585ca3b820b2c059025204ac0b2807b03aa081c7808eb5141a3bd2103c6db04b6283410341d59dca3bdc4e888551dad05960948023082901660ea805902ca09dc432827084ef05941ec81d500b200041db800b022e04a413b8ea91bb63b1c5098ebe84ef1754152829d0d6614bc88183710496112c41b83910ada0d320b2c05900021054432812905a20dca02cc1d5001602d419183e70b7204e402c80df02ca0e041da81070e61037e00581bd0c06094c3cd85b90082037a0eac00b001a0f1c1ec83d109ea0f9c2dc81390db2166414f825305d6075430d83bf106e03cc0c184210bc6079c218822504c60b6c083827705aa3b2c47d83c284ef1dbc823812f04ed0f9e0008ebd1d763b246ac846f074e073439a8ea90522257a1e8c001082a0edc005800d0b7204e436c829f10ca094c3d2812903ce14bc06283bf01e50f1e0008415037a063476d8ecd076a189477488551d5d0ed676680911db613d47778d5f039a0e9c1a0877510fe248a0c6c29f0b3216e409c818d09ea063a1d4c023025106ae37e825503561ff21c3cea51a56014e00d80530aa50e0e0468345027e07221c0c0c9004a1dc400c8cc085170e4c7ad84210cf608c409883d704d63da4249828a852b0ea421783510b5205fc23882c90529046608c80b486e3186c29743638552090a19ac27914a216fc01f826d01de094c19a43598bae433c2f686090d420ba2138c001011504761e983d5084e082a06cc11d04e2036210cc597084e056a082c5d707a60414087415d843205721a9c8af0e0d0d362ef806486971b2441b41e7875e0e6c0f343478d3e17940ad4331867620b41358812846708cc02440d9802a31e2045c0490c4a0b1c1198625058e02f40a7808b004a036440c42e585760b94197c865089e1bf4328859f05d22cbc034825500620c9c121827d07fa0ec40bc826b027216f44328437065e3f4419886930f261d5433a84a4866300c423b891f1dbe095c315432f8a8619442d88e7f08ce0eec3528da70f923b8a18dc2e510ca113a172c5f10ca20aec25281fd086e119c00f80610e890aee02084ce815705ec7c38f2f1fa613d40ba82bb0f461d5c055839285770d142908fcf0e36161414886851cf618d431484a70de61a6c540426f86323b82104cd011f9a39f47988ee11fae023c00982e483a3398c2538f111eea0b1c1ea86cb0c4a0ff47bc8f65056a1d6a09dc1311cc50406040831a818316c402440a9803e0a8203fc0011ec501267af826f01823df402483b71efe08247b6807f19ca3ddc7af8be517c219441dd8e67017a3b140488d890052130c00a86410d160d841b686ff21160ff41ff8401086a0f4c78a8421015101260e88f711e2a13d46c48f811ebe0d1429080491cce145c0e7871b06961e8c135810120a10126098804902763d9a03fc2091eda010c03f8d891ebe243c78a89c11ecd09be1378f70852703ec824806c84bb0a3c1b140c181823db4104cf6700823dc412e8f5e820b1a7c0ad40c1820a339406085f11ebe119c6c482091ee219441dd8e671d8a10dc00a883c84df3d9c12ec8551e2904160828f7104133c547b388551ebd041600f80c11ebe19447338437041103067af8f81020a053c0e88f7100823db404884370182339400f80991cce0826009874481833d7c04880411eda3c5407d83450a421bc43d18f7f0e361bcc7338517018236220e8cf811ebe07347b341059f0207447b88f5f00823db421e828f020a3c520e8cf811ebe0824672801903a2195c1a28f1484133e047af851b0dee08247b684db1efd07462f8801108ce36220a0c6e50e0a1ea422b8140835f06bc4f289e30b9a27320d7c1af1586174454d41af8ba609ba0d5c331065e0fd20bec03f0e5a0fcc0db866e80d7140c33b806a80cf05f415d4017805609741ec8067002e00c412a81390dfa05e42cf83550c0616f4384864f02120ba40d581470ea206bc3da4017919a019c00b80b50076049c0e8401784ba019c02c801f002e02d41a382930b6238bc69d82ef1c110d1e1ec8d371c0619f40088744864702d4246406784ba0f6402c80670645097612e854c867b0eb41288253046e0ef41998409007e16fc36b81a50b5a20e4154842b0ac21e9219ac1e706ed0c8e2d88e2f1c4238240e68e1484bb01042d885251c42382442a8df483db094c2eb8325034a17a2037c6e520ea294c17b863b0f51016602c83ef005616e409c88cd04ba00ac2d8801f219e01bc0f68e2f1ba6004c2468e090556149212ec06f005607b42dc813905b616c464e8dd30026385405a848d003e0c742d884ef1c1107b687a805900de17542dc81bd02ca0a9414e825d03da08ec1e983d5084e129c10584a90ef21af41ac865b0c4d0a9687a81a504c608820f6c0590b7204e403780db037a43d415285d5075e1a8c0f684271455097614e81bd0b720884122830703aa189c2f1813083db0a7401585b9082615f430986b90c4e16c470e8de51c2a12dc71641658b7204e40de90f50c06098c14e824b03aa0c1c1ce861b0c4e054c253857d216d016601581650b6201620b2c0411c2601bc71385b90272326c05a803d1a72378c1778e0680b316e409c8c9d00de38bc05a803d1a7601643f188a881bf189c050842b046209e40d2830303ce228c35c829d0749)))) (q (q (q (ReplayFast.packedGroup 6 0x3a3c19f8467011a01444e082dd09a2029c3d388050e6a0cc40e485cf03da3ff20d6c05901e2049c0d685b1200106b602c8127059a08641d685bf14a2048c2d88fff12da256c7498d1908ce01444e0833f0402201416081f3002e400c2e781ec834f01b479e8fbd10aa3e4a05cc0b919a9068e14d81fb02a1062e09181271012062c2cb846b02b5062e0918127082620220bbc06d0145059679d88551f21052e406830503ce065426e8115070a1e4207dccfb1036367a05cccf108b633fa053ce211b6e206c68a406d829601b448a80a700da0164093814b05460f640478521017203ec2f8843702ca283410d860f003e124c1eb83d508d6143c209858d0a12078c4798ab3034e18bc201416580b2049c0d18cee81f702e4053808f00da0164093812301f626c46778e6b003e004c0d681ee81f702e4053806d0296016409180fb02ca33cc44186f7002d03ee05c80a70a4201b40a5805902461bdc07d817719d60d6c67b8c950972210c2cc4177814e01b40a580590246059600f82df09ea084207dc16519e502e60538521011e01b402c812702721bf42dc85bd05b602e47c489b10686199a05cc0fb0f4641842328f85141a3e32053c06d029601640938f29014e04e42dc85bd1e3e3c8c2298f26814f3334790801f00b2049c0a58f29080a029c7918f1f0dee093c6f684b911063c9a053c405003e10dc0d183e10a361e4c3ca908b20ea076c20c406d82960164091809100da029c0bb8f591cb23d3c2de813919ba007c00984050f8a02e47a988831bf905de0bb8059024e029c0488341039a225412a818b19a505de30080a780da052c02c8127014e05dc7e589c91fbe16f409c81e51a0d05de053806d00b20244093834503a6072c7e4894719fa05dc0e041d3814e01b409c81790b7216f413582931fad072e053806d00b2072c68281c10e1e09f426a41cb80b2052c0538123003e0b7c27a8060814f215402c812701220cfc0a5806d014e225412a82cb03170164048814b024e048c00f82ab09ea00b2053c33f0122049c0918855200a3a5c2de81c1027209f40538d1a82ef09f4053c01f072901b602c8091024e052c15181d300b2052c0bb8855097217e4506870f0f021b343ac84210f5e1ec41e990270e66422c1fe8901003e01b47ec83791a0d01b628e800d070601b40c58689014e34da0bbc059024e052c31e817b03963f2c4a383450de23f1412f83b90b3e19cc67e801f02ee004c372864108721c6c2c2908b0391072e02c814b02f6049c091805113820cfc3d388050fa21cd444a825304aa19cc0e48e971a36007c0098286839314841c986870d0a07240e58a8503f214fc1b386290981074e02c81270296024427a81d31e5a3d1c10b8d75074e2254487825519a5074e02c8127029612e40e987e11e6e1df42298421041e3cc20e9c1cd08f5052e02c805503a6052c10cc9550b6225720a5c0590296074c09382190512007c091808f069a3a4400990ab138226c21a6c01f029601641a689b30b62256a1a6c12702462704855802d085e083a144c1270595086602c812703a60b2c0d1c219086e17c402c8127051222e423381a285130164093812308ce00b210cc059024e25644aa8d150026023c30641d383a610dc10c8a0d0512241466a8013003e1d14790428983a6086450680870972007c2f388d9085e1a9210cc1d3029601ec10c88550436007c67b4219886e274466d8013003e1d1479341d3829601ec0e9852710aa04d448641e5803e1f9a0e9c3d900b2049c09184b903a60794513842107a60f5c2838219082507964818cd70026007c15988d9085e07920e9c4b9029617e402c834d0eba097c2c8854b001a007c30282730b320bac0c482d505120b6c0e9434d944e06b6210820e8297052c0fe805900ab049c09c85b90b5616a40bc82550dfa002c091826d020a090c21585e50d220dac02a87670359052e02c812702963f0c2d8896c829701ec02c812302960dcc79a83e506990dce02c807b0296048c047834d0b623f6a1a6c405003e010c3b2874b0cfe01820a5c01f02463cbc7e88e7b011e052a0bbc01f00b2049c7e18f2d128e10140478013113d059600f82df0436004c7374161803e0aaa07bc437003e1d12042c16107ad019e11b840908160bc4033405980b2119c0428001082a05947668d5b045a16fc11b83ad197a0ff4204824d04a2206c0908017067a036c0bb80f6867b01040944165810a0594137c04106e5081e00587e5059a08dc03d833304de10ac26f8115040e1aec19e426f846e0ccc03d83d7046205fc13c85ad10b1081e26f84c9067a06ce183865a82cb1e0c054c87510aa096a042c16500b2081c0428ee11dce3b2c22986f112c902160548085040e01640b2846707ce0a9416282db05fe21d41a184650ede1dac39a87ff0d1e07cc6b240a9810a0164005800d02ca119c1f383af076209bc0d982e90d4a089437e826b020e02a4755834103aa221a042c16500b2119c1f38f031ad63b6477f8437010a22cc664827784aa034c44a42718be6005a103c20704df05942598783091e073412d420780b2002c006816508ce0f9c0d9834f0b7a04e40838875015302a477388fb04dd02a6352848f01a602a20eac01f009505960b28001082a01ec1a741658bae059431285af00b2119c352863d07b2170443a81d5001a) (ReplayFast.packedGroup 6 0x1ec79441018b7a04e403d8cdd1e9e0346009809105e9017602c80bd00ba01ec3658f52807300e4794405d80b2018c05e802f00b601743658f2280bb16f409c805d0d96335a02ec341007a00a40098091054100be017894d0b621f6a017c0bd00b2018c02d8125005e01740688e9d007a39b419f808d06ca01ec74d40d1805e0164031805b01a2023401e802911ee2702068c059024a1cf202ec02f00b2018c02d812500ba00f4014810105f900be05e805900c6016c01e8029024a034433d802f1cde0bf4271825509ea0522017c05b00b2018c05e80d10686049401e85b9027204444a98ca9080a1d6c017411180b2018c05e85b90272016c0688343007a00a409282fd1382014439387ed02220bdc261875b02e6191c02685c91961044602c812502221b2c74d4111824a16c43658ea481a300f409280d1067e04442dc886502723a7465c84050eb61b2c753411181a2023419f81251d46044403d8ea082233a6401e875b112a101445240d1824a39bc09288651ce902f602c80bd01a104061a180290a4210dc0c386e702da1b42068c125046502f602d805900c6034400a80bd009216c40618d86817b049405e80d881a30f2c047803d005242ac4e0843e810300f4040810104c2014a05fc013007a023449287bb00a5029e092800d017d016e02c806312ae12941f2812b00b6004c091405b824604ac053803d0052016402d84050636044441d8fd280b700f40cf8029041a1bb437287050dba1e64320875500161a4c029805b049a0ae4110822304d60b6c07d82650996120c2de853d07c6227c79a8c25097e12d422c80d10202084a095c1fd014f0164053812392d616c44bc40a782f209ac09c85bd04aa1bf4005803d005204940b180a7024619043aa826504fa166c1214123827216f42dc859f04aa1bf4092803d02c6002c00a832f062a166c174833704860ec40d582a8814f05e4135803d0052221c00a832f027216e4092829502e9018e15d806300820494114406380c6010411740638a82029c19f8062814f01040514063811a225412a806280d716c47f94063808200f44e0878d0f9d017e2918cec80b30164086802300c50166053800d00b23f0c7f08f9b00d62534747808d067e22544e082551a2a1c840628db680b30164053883280b300f4195812300c604ac48880590b62400416187da80b3018c87a88731222029c2de805f00b20c1c152405f8b7a04e400686210b62031402f4059807a058c02c412387fa10141ea812700d6048c6574127807a058c37e835f00d1048e1ea800b001a160c37e82ca814f029c01e8163075a094c12882370812081c050c3ad04a216fc528803d02c605f400580a100c612ac04282e70a1a0c92053c2ed007a029c17b8258814f048c7cd81230b7e14b416583ad04a2094c126823708120ff42df852d001600f4006809100a63a3c4a680c5054a212409080a703ce233a091c03d0b7e14b41d6824d0596006c11b83fd001a16c47cf809100a63a4c3ed80c50f7e0a1a07dc21d0492085412340f187fa0674034406d825627d2035c12b00c727d401e405f807a400c7cf8d1905de36ea02cc49f09ca197201ec001007a017c02c81270219017e000805f007a3d74000803d0181017e01e800100be012401e8001079d017e0008855007a0f2a02ac0011eb500f602c8123024e01b401e806b016a03c402f8063140e015c78e8d911c0a073c13c825f03be147415681a710d610ec676893f00aa0a8a031c05f01e20164036803d00d602d40318d731e5637c413c825f039a069c7a0825d00aa3342031c05f01e209ac035803d00da016407d8e1104f2097c28e8063034d03ee42a805f81e209ac02c806d007a01ac05a812702461dd449188ff1f1e36b402f8e1b04f209d440f833f039e097c0ef8019055a21b4684892f0dfa193c0f840f180b201b401e806b016a049c0918179002e03c43ba88ff1f1e017c68482c1138103c6035801700b205e4036803d016a048c07880571e3a232467640f180d6005c02c8221049a05e4036803d016a048c0bb885501f633ec03083fd00321d0a035c059024601ac27a827b085e0d62035c059007a01b4005828d00d60884111826b04da0b6c121827d01e205dc40a82650e1e1d62078c03d00da0164093877511fe29247c7406b80b2049c01e806d0246003412882550346062c2ca859d0b1a056c531842101e2187c0f1806b03da03d43ba8f8f1056296411340f184aa003414f859903120542035c059024e095401e818b0b2a1634294859d0246094c0d2882d04a201b430f81a703c607b40c1882b108229643748a78807b016409185bf046e0eb4228825300d600f416680f10b9e052e23381a5081a10ac41c40f1807a0b341d68251049a08dc1fe8a5101e2123400b819505520b140f6855905b60bac0a581ad017216c466c88551a0506b6091801910360d240ba872b0f520a3c0a4414b824608440a5801910361ea46c741958b7e0eb41298123046e1144205800b0f2e29441d7830503ce1b54174819504fa089425784dd04d6045421583d7092611f43d887b70eaa099410886dd0032052e03880b881e30eb41288253024608dc228840b001616fc3cb8a51001a052a035c059007a086402c80f1024e0eb4129806b049a08dc1fe80670b7e294409182cd035a3f0c7fb8f9b1ff2)) (q (ReplayFast.packedGroup 6 0xaa039c05d008a04d4017804f00ba011402d845b0cc501be168804e80db013c11b83fd00e6005c05a806f00d901ce027803d02c60a6c152833c80df00bc05a8017009e08dc1fe85bf02460934022805b00d2206c22d810a80d300bc027805b08b601a2036c04f0b7e048c126804500da206c1bf406d809e2944038804480d3013c52880870089019e13882c4808b011403380691f51019e027802f00b6019c22d80451e9a01a6033805d80ba013a033c05100cd0116028804500cf3c44028802f00b621547ae4045809e294401780b9009e16fc091803d00b60bdc01784bd08ee058c005801b046e019c0348f211322147416f8785144e1ca43f78557086210840b981e90376011403683d7029a04a2036c03d02c6002c006892d104614dc07e811e80d300f400d802f00b611dc0b1800d10aa02447a58129018a35dc008806e809f013c034802f02ca016a034c05b005e16c40278f9510aa3cfa027c04f00d2014601e802f08ee058c1d4404f807a00bc25d802900b611dc0b1800b009e04e437e825502f216a42d585b90b7a290416d87b300a20b5c19d808107fa242428982d505d6090c036807700e62cbc0a388ea80ef02ec073829b0bca10ac34a82f90d8215fa036c2bd00160e7c154850101c9014601788270079013e0178477007a12ec01483d900b6058c02884e90f6601dc17b88af04e6221439482d502e60b6c1ab831f044a088c2f282530ce60234036808f03520b8c02785b30eed023e31b8631159501b601e802f08ee01b2046c02f007a13dc27d8940809f00f402d85b1063e0bdc01784bb009e0a0c0d086d309020b8c29a818480ef00f4014802f09761ecc21085a121160144403852680a300bc01e84bb00ee013c240808d005e016c01e804f149e1e64028880f005212ec42e807b1aee16c43708dcc811b00bc03d851b122901de03b85b119ea00f401780770b6201ec3708d2c80ef00f4017863d005233c437080911a461f040664069805e00f41e584bb005213ac3d9405b8002016c01e8f651f0e01a47dd83ad046e294412683fd19fe01dc048805280ef016c7b280691f7608dc017803d075a39ec1998f2f00ee294467f801b0816094436682df101612bc25e80dd09260f247e885a50f2204b40d94077807a016c7b280691f76294467f801b046e0ff41d6824d1f0e00343d787b70dda154c73d8f2f114e031406e4069805e016c7b2803d00d21ebc027902719fe1e2c1fe808080d3016c01e802f09761b34797405b80020304252802f00b600f425d802900d207f409c80c30b7225242f3844e80d300bc01e804f101e1b4c249835102e9017611b8409075a0944129803d02c60174103405b80b2016c2674063807a035c017405d805e11dc050405b94a216c40fe802f08ee00f40b1800d003604a479980c505be00440ba405980020302017c00100b200f4031802900b602f4017805d00d201dc19f808d0542029c0478077011a0cfc00a8079067e00f46908c83055e1d6a053c08f00ee023419f85bd027202fc00a8c831a3e0b74409826b044a029c217864a817f16f409c803d00520bf403d8d22811f01dc046833f007a00a410f4077807a00a40b18077017e33c47d480130b7a188c09180d101fe09f429b829f1f4a023c21b803d005223841b687d5033103fe2f985bd02460934009800b007a058c006824b040a0bac07f87870e021bb4830820d135223c2068c123049a004c01e819f0016382450f817103d608ac1ed816702dd02fe03b803d098600a4678819f05e60b747d3407782721bf412a85bd05b604447d4406980d202fc1fe80770103049c1ea407780e2020405f83fd007a00a4005807704fa04042dc813904960bac2d880d11a561c5c26183f0820300f4040808d067e040409285b106ca3492092c5b11a550406046833f00f3095444a4077811a0cfc0058125007a058c2b481010eb21d5c39a906112662214695813904aa01e409380770b5616e45978339028a122416781af0a2604da080c33f2055034619f87530ed2245c3af82d2817f00f42d88081017e33d437e82db0b863eca05fc125007a0cfc046875b112a093412a8386810316c401e80290b7a188c09c85af19ea0a1c153820080d300f400580810b7a188c091824d09fe080c3c786b1095e01a416d80bf049619841d082c4817f0c1c1624081807a00a42028181010202fc06889fd05b601a412681230b723eba034c405002600f40cf806881a300f401484050302020405f80d105b627f2068c405007a00a4009819f01a21e6430b406989fe014c380870520c201a2068c71f0e721b74034c13d037e0b5a02ec02f00b2018c05e805b007a00a402e810104460b6c03480d10202088c16d806904460b6c3318111807a00a400584c30b8625141794069807a00a47a684c30b860bcc1fe819d033e01a466a4101807a00a412a810119aa3d340cf84c305e60b747a5410184aa00f401480d1810e10140c0866280bb00bc05e800b00b2018c02d803d005204940b185bd02721fdc02e81010cf6048c088812b02a203443ae4151868219ec0bd85bd027200f466a819f002622f415582dd11e104ae1a0824d007a0b6c10e82d70ed21dbc376871d0256121c66a412b89fe1d72088cf2102223332091c00b0be9044621b870309ea1a92080c05900c6017405e802f0202) (ReplayFast.packedGroup 6 0x104002807f0002026c7ad8e5f023202441d38d850e6a0a4478640058002001c024809b12ae13d423780d9000a396c66f82dd003e0c7415a8f08800b036402083a706820aac39a801f000a31e43478cca800f0074000895700060eec02481190c4a010440c84f1000e3d6c0888f0c800f17ac312804709420074000895700060e6421383d307fa0eec3288007165e046419480d90d4a022c00f844d0199007631280470ca201ec0de8467003a000c07182e504120aea00ec625037a00ec184800f003a00d2042c25506aa01dc37e859f02020c5c02bc255006b00d41108591044609b4121805d01d2037a028c003006a003c02b86030442088c2c8804704da042412180e900a1015e001825304a2095400e817b00aa129c025405587aa011c04685a70b5a163c36b404b8946128441786bf022a163c065401d84aa094412980350c4a19445458047116e08f41b481fb00a1000e02a805f00aa007404285bd0272000c0258c870de6031a025c01d00aa02142de86230b5e04e40018607002a222c2e2400380ae007404286cb0006012c01480110026025c6e380991aa1025e02b804b0052007400180850d96004400985b11b8202646a6408580aa015c00e80030096025c1c780f109860bdc050808507aa129c1fb40f1803a015404b838f0e0e039625390f501b60f540db808e812f015402b801d009600a404b84c3016a0284042800307a60f5421084a710020522042c04b05ee015c261801d00520ff434985c30f2a0b6c85e85c702e6191c0ce81330c62354425380848143012c02a8057016a0bdc261801d0052005400880e507fa1a4c3ca85c5094e0282072c011002a012c02a8057016a0f5425384c5018d02d637e82db021e03c42e1409780aa015c00e804b0052025c00880a300061c1c04c8d26812f000c6e480a301321c1a00ec05500ae012c0148097016a007431288650216039200ec097016a015c02588e1023617c40858567074e40442d8801c823702d402b804b11c21dbc3ac80290216046c2d8866307163eca08dd00720160c647a6410b8052083481388e10fd6130c17b88250d26191c3d585c909fa18c419085b30fe903960728284816b015402b804b0052188c2de82810d9602b402384a309420454213823107a609e413a83fd06061134015c02b0cb9025e02a808380fa003c01b848c80af015c04180968147095401881390c0616f416380e3008d025e02088c28107015402fc0bd0169017614b829b0225015e02b80550a82020c31280970096010416380470926017402f80e302ba028c19f82a10b62042a071c255006201dc37e83150b360d7c49d80e31465017e0208feb1d0e3fb416e82f713521dbc38e81431e75017602b807b00a9015e04b80550096010402e828d023638147ca81231cd2015c16e88631f2e188c2de80470272017a091c04100ba012c02a811b1c0a025c14682c70de643d425385ab1f2e0f5409c81b719da021400882db10c5046e091809700820174146811b19da0044320873321561dbc7cc804b1e3a20ac34788851cd21bcc7cb411b808201747cc80550236012a091c04100ba3e6402a804b0042006c7028ced0237246c7c98f1d10561484418881d1f2d0176035805d00aa012c020813905de1f3a035c04100d50176020805d00d73fbc02081e080bb01542de85b90b56012c020806b11aa0d0402e406b80823fb4020806a80bb10a435384af00ba1d1a085c01b1a1d0156020810b00aa000408c8f0d0082361408d86251382026c39a904705220a2c72f411b80823614088c041058e011c02489c11cbe124c38e893880ab042c02080548217000421f8001009202440258029021617c408890ab0b620aac04d89db13822202088c10b0be2012402585b10232361c00a81d0821702440258029021601242d88f75023202646c380151cc5043e01484c305e5042e048800121561f144e08f128097012c00084148097123c048826f021609dc259804b09ea0e9c48781f68217042c4328651021e095437e859f0062166c174831504860ec405c82a8821f19444328625012209bc17f804b0026007c15080e5067e3aca085c26f0c461bcc2de81392222024417f84b30096004c0b041018ab604e203fc04100fd03fe23f8a530a3616240298d2e81eb0c04182811281e7134c03140e7874603e2072c4370a320db4257805d8a260172002c0051a86397c3908ca68017002c19a40df8016076206ec00b03ad035e005814081a3002c08d40ad801602b2066c00b14bd0316005837a8187002c2a240bf80161baa05ec00b10f102ee005907c8173002c12b409f8016027a053c00b06ed02860058510811f002c22e408d801614c2043c00b08d1020600590f6808f002c0234077801618ca039c00b21d901be005904280db002c1e240698016197a031c00b032d0176005849080b7002c0c9405180160642027c00b03350116005815e801f002c007403d8d6e0e5a017c3b103cd00ae1968670801b16a4087400b80a2002c06080448017018c039800b009e01bc06f400b808a016c017803d0b62002c0b1804f0b7e08dc20483fd00ba01b43d285590736048c1268a51001a00ac22d806908ce298c6bd80f31036005a015c045005e00f42d884bd0016058c02785bf00ba01b43d28559073629447928fad0f0a10c421d846701ea))) (q (q (ReplayFast.packedGroup 6 0x1447d8e131bbe024447e40698076003c03e8059004201540fe8017003e1cc202dc00319fa00446d040598042017c29d405180ee00c412a8050809b000c16a87a90e720d4c016402180aa0bac01082db05aa236c00b40218042088c112823d009a08ec00780b701290136001834b07ad008602a804d05b6089413682250dfa43d4039837500410136002800305d60b543b4876f0e72409c83b80170112009411c82a5060a0c1c01c825b008602d4349810f009a0b2a021c00304b100e64578a4f069d00d618282a4806711d4531402f8b3e0ba437e4007800e0012013c437080a007c1f04021a19e034200cc043045a095403b804b06aa025200ac00507ba2702004c05d04850016001885b0012000400280c10032015402f8095001e00ec2d88017091e194c7924005801200144338059017a006402a85b1054a36642f980691f6633d4506891b1f5900160028001087d00160048021017a020c001801900aa045c2de8027017a00bc7918d6f1e4e10dc00a88b3071233340028eaa805f000c00c8055022e16f401380bd005e366c7d78015086e22cc2128cf7000a3b5a017c0030a3a045c00c80550972283409f86f91b2e10840828f890e9a3ec2013ce4b1cde283473940218012008402c813900e1008600480010032015400f80210026009c16f8f08804f002400c8055003e02f404188b905661b743d387b7086e1abc16f80388043000472d80bd06260b7c7254019800203044728019007e003c03e83ad0b7e00841e484310b623b5479289fb0f46017c0618095122a06342e782cd03d900862d882370812102c76a84dd022a036c215800b041e0b3441c401990ce00640138a510b62008402f8d988043008467a40278002053c0378f091b0213e466f802180361f5a00cc019004200047848027005e04646c0402f800200cc3eb8cde804f0064064800f0232025200cc03f00be003c0648094801300047ae806b1c120024768801900aa16fc01f8237075a016c00783fd049a01f4029881b1cda009c6ca401980123b440358e09003212ec3d9842109d9002603580011eba00ec00483b107820ee4129830104be0d8a00cc0011eba009400c805514a233c2004c0011eba01d403f8fa900d6382400485bf0bf20152004c0011eba0c1401d800f0272021c0178cf1001206e42fc8055004e00d46ca407f80023d742a58fa5075e00ec007807d00d638242de80bf027212bc2708cf100aa00642f3407580023d7401d800f00fa01ac70480750b7e16f402a8fa9004a12e402f8d95054a1cec736407580023d740358e09027233c400c805f1f4e00047ae803b001e01f46ca801100ea39b424b87f3095e0b1416d80d71f0d01d600082a51eb901ae0008f5d017a00dc4858d951e42147403580550b7e08dc1d6805b031a0ef4129801105c2006c76885cf054a11440a5406b80023d7479080bd1b2a01ac0348cf080d700047ae838f02723e9450685bd1f5101a600f87d680b714b46784057a04e185a02ac4cf0162000c419405191ea02bc0bc404b8096000406084cf009201446828ccf000612e45068549144e34042188421022e1b642cc83d3106e094c238837c80a3246c0288f351fae10dc46e80051dc9014603b807d123601447988057107e3ab2028ca0d089d012e0248cff0096246c7e68f2f1fa228347dd404b80023d92024c00305d9011e001810c80830eb411b824d07fa014a011c29d004500d6077824d0ab209f418788e7103500ae4088268804f056401f83ad013a0c940fa802f004e1374182804e804f02f41d68237023e009c040803f21ea04e401580fb006a448c062403582ae161a015c225016601ca011c5b9064a0a64089401d81f203f40498a62800f03b44948240800b015c03b4003800e001400e80350c4616f402380ad0942128c08a8427046209d413c83030006032401b82bf0e22019a001c0050046007401a8623008e128c25085bd015a045421383d307fa1bcc1e6800311f61b2c003823104f209d4181802b095e13d4030832306c100d60248007000a008c27a80350096018402080370646014400b4041800e001401184f5009200d40258061008223ec007807d00a2005c2cc8209086e1d14252405191f61cc2025c00709ea0392020c00709ea010402584a70262036c1ea84270a1e023a025c035000e0014011804909ea0ca4188839b112e01842cd8223044a08ec067800f00fa025407c80ab086222e40fe4035800a00d4003803b001e13d416382a50b56173c04a4035800e001401d800f00a213d40bd8095006a094c128804b00a90126003800509ea000c01d8085001e0124028c0070076003c2ea85b904be083c2a583b90b22109c2158263038e01441c6806b00b614cc1d5806880d70f7c269816b0362184a028c7bd01e6131a011c0050576000c01d8007003a13d400787630046012602880948047000c003803b0ec6003c03e84f50082097c107854b0f360ee42c884210c9a098c162815d05b6012401188148093001c03540238b720d041d382ab05ae411c3b5841b0eaa10c43e5827d01aa054c0738016803b0014003801d09ea028a00ec085000b00040028957000e13d4024809b103201d400180bb00fa01241d38735208e16c478882910726108409d4005800a008c4ab8003094e0d44098842701b60fb413f4005800e) (ReplayFast.packedGroup 5 0x2e2006c003003204e437e802f0abe045c18a8820801700ec00c801d001609e412f8021001a109c215802907aa01b42094029800600ec00c858b10ae12b40b5850b00c5003600183d307ae00341a5402180060d1c2ed85e50bc205a200ec2250c12285c11082510076006406e800f012a1664074849b0495006600e802100320c2c2de81390be602f4041832901920bac03381a5054a01ec16d823105aa10ac3b4876f09be409c83b805500521ea447081d48053000c0838a4f005900760108019061616f409c85f3017a020c19481a5054a01ec03082310856137c02a88fb0f0623f402440198032007402a80290f06000c0548004805308dc010803714a216fc1d682350aea02f422081210c2a06c400780eb0816070c22280f5013e0b9c0ee820b00890076001802107b2007402580bd010605d42a1801105660bb200ec003000a008405e808305d60074019872f04d6089416d8029006a007c42a82ca806b001400182eb004202f404180330e5e09ac11282db05b21dbc83b8769204e1ce444a823d003a006402682a50b9e00e412d4033800a006419f802905b608941368874805300740108019017a020c17582d50eba1dbc00f8721009a00d46ab401d800a008405e808306520bac09c859f0dfa05e448d80790b5216ac87c82db067e0b54437876f086e411c097841f0842144c1e983d7081e0b240bf80a5073a1a5a00cc005004202f40418329006e0bac0b1801d00aa00a401982550dfa246c11f801905b60ff416a8895067e1da402b886e80670014001801d00aa008405e832902c60c441ce839b07660ebc44b808305d6010406880db05b60c34047849300b2175c02d82d50ede41dc3698033067e1762019c0050e5e2254135803301f210c4021405b800a01540258049101e05d202cc003000a0154014816309d20a8c02c843111de0194021805b0e89010e17d804280cb000c0028217067e0d141f4405981f215fc090847302390106001801d004202f4194816306220e741c8839b112e166c1118225047a033c07c82b1106e17942ee876100ca189c2d7401d800a008405e832902c60c441ce83910736225c01b808305d629440c78237075a139c166840b003a070c06d842b05e20f5c41c84930a9e09ac032804103fa1cbc1a081fe8083000c00283ad049a08dc1fe8a51004202f404182eb0036010402c80ff1cf222fc74b4059800a1ec43db87550dba099c00883488043017c0108051812a0202010c02102f209b401086fd064e05e412a803100aa014402f870902aa038400b405182f2095401880510369008602c802100d2001402a88fb00d60224398406b8006)) (q (ReplayFast.packedGroup 4 0x7f43c1880f05d9003e0018013001600fc02a82a5075e002400b80db00be43d406882db061a023c249800f002a009c3ae886f10ea004434c8d74801f000c16d8873075e002400c8117037a008c2ea8245043a003c31382310d7200f4081400f8006006408b85d500aa002400b910506e21acc2258533074a0cec46d82d68017017c005800e802700ec316805f00170254004c019001201542ac829b054a002402a80190ab20a6c1628005003200dc004805501de094c2ac805d001e03a452880a7046e0ff414d827d049a16641668091017a0b6c1b7800b00560cfc3ae81ed000a0d0419f80d300a63962005c005000602440fe80610f0620e400d8053084239343a48e7880130064004801d0032166405e8021000a000c00c80090122166405e80131382215401388e10016096a009c0050006002404880190b3202f43ae886f003e10dc3a2802d0026002c41f82fe801300642cc80bd006e43d4004802100520b6c00a80270eba00443bf4027800a000c4e0885521760b2c1ae8027002236da00ac005002a1d7407b886e802b001400180151126007c165402987b2000c00c803721ea002411180bd044a033c06482a500ce09e414d80d103f6013c07c857303890086002844f02ea07f400880f6801309542cf8008803b167c37e802f0762) (q (ReplayFast.packedGroup 2 0x4003400b800600044ab400980060004023400790aa0f2a001c00500060064004800b14a201dc09c803104aa05e400682b700aa01f408b85bd002e090c135802504fa001c132835d0ea61d64377902720ee00e2005c0090016017c00b86831122014402a400b800a000c005803f00aa017c009800f02ea) (ReplayFast.packedGroup 0 0x2c00280090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30907 : (runProg 6 (evenMask 217) (s30907,get4 s30907 0) p30907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h37 h50 h66 h77 h82 h85 h89 h98 h101 h116 h118 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3870,(R Z7830 u122 122),(R u1 Z3 1)⟩,⟨(R Z771 u77 77),Z5525,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1826,(R Z6480 u85 85),Z1826,Z1826⟩,⟨Z2827,(R Z7104 u122 122),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z199 1),Z4936,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1151,Z5735,Z1151,Z1151⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6724,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R Z7246 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z354,Z5044,Z354,Z354⟩,⟨Z1394,Z5996,Z1394,Z1394⟩,⟨(R u112 Z2273 112),(R Z6835 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3355,(R Z7392 u122 122),Z3355,Z3355⟩⟩,⟨⟨Z545,Z5265,Z545,Z545⟩,⟨(R u32 Z1575 32),(R Z6224 u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R Z6959 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3613,(R Z7631 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4760,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5551,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1924,(R (R Z6524 u89 89) u122 122),Z1924,Z1924⟩,⟨(R u113 Z2930 113),(R Z7152 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z264,Z4952,Z264,Z264⟩,⟨Z1194,Z5778,Z1194,Z1194⟩,⟨(R u98 Z2164 98),Z6746,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u118 Z3193 118),Z7288,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z405,Z5114,Z405,Z405⟩,⟨(R u32 Z1426 32),(R Z6042 u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u37 Z2315 37),(R Z6872 u116 116),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3424,(R (R (R Z7428 u77 77) u85 85) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z574,Z5299,Z574,Z574⟩,⟨(R u96 Z1607 96),Z6286,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2483 112),(R Z6985 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3665,(R Z7671 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,Z4854,Z139,Z139⟩,⟨Z980,Z5586,Z980,Z980⟩,⟨Z2010,(R Z6630 u116 116),Z2010,Z2010⟩,⟨Z3006,Z7184,Z3006,Z3006⟩⟩,⟨⟨(R Z295 u66 66),Z4983,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1235 96),Z5837,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2208,Z6770,Z2208,Z2208⟩,⟨Z3259,(R Z7326 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R Z483 u9 9),Z5171,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1484,Z6094,Z1484,Z1484⟩,⟨(R u48 Z2363 48),(R Z6902 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,(R Z7460 u77 77),Z3455,Z3455⟩⟩,⟨⟨Z628,Z5356,Z628,Z628⟩,⟨(R u96 Z1652 96),(R (R Z6338 u77 77) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2626 u116 116),(R Z7023 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3758,(R Z7704 u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z173,Z4915,Z173,Z173⟩,⟨Z1044,Z5681,Z1044,Z1044⟩,⟨(R u48 Z2050 48),(R Z6690 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3051,Z7220,Z3051,Z3051⟩⟩,⟨⟨Z328,Z5013,Z328,Z328⟩,⟨Z1330,(R Z5930 u116 116),Z1330,Z1330⟩,⟨Z2235,(R Z6807 u89 89),Z2235,Z2235⟩,⟨Z3321,(R Z7349 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R Z511 u66 66),Z5212,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1532 32),(R Z6158 u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2407 48),Z6925,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3530,(R Z7577 u85 85),Z3530,Z3530⟩⟩,⟨⟨(R Z719 u77 77),Z5397,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6437 u122 122),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u118 Z2775 118),Z7059,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3831,(R Z7776 u116 116),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R Z7839 u116 116),(R u65 Z24 65)⟩,⟨Z775,Z5530,Z775,Z775⟩,⟨(R u98 Z1845 98),(R Z6488 u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2834,(R (R Z7112 u85 85) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z206 1),Z4940,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,Z5746,Z1161,Z1161⟩,⟨(R Z2130 u97 97),Z6729,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3138,Z7261,Z3138,Z3138⟩⟩,⟨⟨Z360,Z5057,Z360,Z360⟩,⟨Z1405,Z6014,Z1405,Z1405⟩,⟨(R u112 Z2280 112),Z6849,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3384,(R (R Z7411 u77 77) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z550,Z5269,Z550,Z550⟩,⟨(R u32 Z1579 32),Z6244,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2471 48),(R Z6968 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3618,(R (R Z7639 u85 85) u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4774,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z941,Z5564,Z941,Z941⟩,⟨(R u98 Z1963 98),(R Z6532 u89 89),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u50 Z2957 50),(R Z7159 u116 116),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z269,Z4968,Z269,Z269⟩,⟨(R Z1198 u85 85),Z5813,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u98 Z2177 98),(R Z6752 u85 85),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3234,(R Z7294 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5130,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1444 96),(R Z6054 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6880,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3430,(R (R Z7433 u77 77) u85 85),Z3430,Z3430⟩⟩,⟨⟨Z591,Z5306,Z591,Z591⟩,⟨(R u32 Z1629 32),(R (R Z6302 u77 77) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2511 113),(R Z6990 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R (R Z7676 u85 85) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z154,Z4880,Z154,Z154⟩,⟨(R Z986 u81 81),Z5611,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z2024 u101 101),(R Z6644 u122 122),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7189 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z300,Z4994,Z300,Z300⟩,⟨(R u96 Z1242 96),Z5859,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2223,Z6778,Z2223,Z2223⟩,⟨Z3264,Z7331,Z3264,Z3264⟩⟩,⟨⟨Z489,Z5186,Z489,Z489⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6110 u77 77),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2377 112),Z6908,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3500,(R (R Z7475 u77 77) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z643 u9 9),Z5363,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1656 96),(R Z6348 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u50 Z2642 50),Z7032,(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3762,(R Z7716 u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z177,Z4924,Z177,Z177⟩,⟨(R (R Z1068 u17 17) u53 53),Z5697,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2065 112),(R Z6702 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3068,(R Z7229 u85 85),Z3068,Z3068⟩⟩,⟨⟨Z340,Z5019,Z340,Z340⟩,⟨(R (R Z1356 u89 89) u122 122),Z5958,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2239,Z6817,Z2239,Z2239⟩,⟨Z3325,Z7363,Z3325,Z3325⟩⟩,⟨⟨Z519,Z5229,Z519,Z519⟩,⟨(R u96 Z1546 96),(R Z6175 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),Z6930,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3555,Z7598,Z3555,Z3555⟩⟩,⟨⟨Z724,Z5404,Z724,Z724⟩,⟨Z1797,Z6442,Z1797,Z1797⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7065 u122 122),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3855,(R Z7783 u116 116),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7852 u122 122),(R u1 Z36 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5543,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1859 98),(R Z6508 u89 89),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2838,(R Z7119 u89 89),Z2838,Z2838⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4944,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1165,Z5751,Z1165,Z1165⟩,⟨(R Z2135 u97 97),(R Z6733 u77 77),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3153,Z7274,Z3153,Z3153⟩⟩,⟨⟨Z377,Z5064,Z377,Z377⟩,⟨(R Z1409 u89 89),Z6024,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2287 112),Z6854,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,(R (R Z7417 u77 77) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z559,Z5275,Z559,Z559⟩,⟨(R u96 Z1599 96),(R Z6252 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),(R Z6973 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3644,(R (R Z7654 u85 85) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4787,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z960 u17 17) u51 51),Z5578,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1977,(R Z6580 u116 116),Z1977,Z1977⟩,⟨(R u50 Z2961 50),(R Z7167 u122 122),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z277,Z4973,Z277,Z277⟩,⟨(R u32 Z1209 32),Z5827,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2191,(R Z6758 u116 116),Z2191,Z2191⟩,⟨Z3251,(R (R Z7301 u77 77) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z472,Z5143,Z472,Z472⟩,⟨(R u96 Z1451 96),Z6066,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6884,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3443,(R (R Z7440 u77 77) u89 89),Z3443,Z3443⟩⟩,⟨⟨Z612,Z5338,Z612,Z612⟩,⟨(R u96 Z1644 96),(R Z6314 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z7005,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3701,(R Z7684 u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,Z4893,Z158,Z158⟩,⟨(R u82 Z1016 82),Z5631,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2028,(R Z6658 u116 116),Z2028,Z2028⟩,⟨Z3043,(R (R Z7196 u77 77) u116 116),Z3043,Z3043⟩⟩,⟨⟨Z310,Z4998,Z310,Z310⟩,⟨Z1255,Z5865,Z1255,Z1255⟩,⟨Z2227,(R Z6784 u77 77),Z2227,Z2227⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7337 u85 85) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z497,Z5193,Z497,Z497⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6126 u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2387 112),(R Z6914 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3506,(R (R Z7483 u77 77) u122 122),Z3506,Z3506⟩⟩,⟨⟨Z692,Z5377,Z692,Z692⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6408 u89 89),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2647,(R Z7041 u85 85),Z2647,Z2647⟩,⟨Z3820,(R (R Z7721 u89 89) u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z187,Z4928,Z187,Z187⟩,⟨(R (R Z1121 u18 18) u54 54),Z5711,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u112 Z2073 112),Z6712,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7235 u85 85) u122 122),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z346,Z5030,Z346,Z346⟩,⟨Z1370,Z5966,Z1370,Z1370⟩,⟨(R u48 Z2243 48),(R (R Z6823 u85 85) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3331,(R Z7377 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R Z534 u9 9),Z5241,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1557 96),(R Z6188 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3561,(R Z7615 u122 122),Z3561,Z3561⟩⟩,⟨⟨Z744,Z5416,Z744,Z744⟩,⟨Z1809,(R (R Z6452 u85 85) u89 89),Z1809,Z1809⟩,⟨Z2787,(R Z7073 u77 77),Z2787,Z2787⟩,⟨Z3860,(R Z7791 u122 122),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4743,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5547,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R Z6512 u89 89) u116 116),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R Z2866 u54 54),(R (R Z7125 u89 89) u122 122),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z258,Z4948,Z258,Z258⟩,⟨Z1181,Z5770,Z1181,Z1181⟩,⟨(R Z2158 u34 34),Z6739,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3181,(R Z7279 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z386,Z5072,Z386,Z386⟩,⟨Z1413,Z6035,Z1413,Z1413⟩,⟨Z2311,(R Z6866 u122 122),Z2311,Z2311⟩,⟨Z3412,(R Z7422 u77 77),Z3412,Z3412⟩⟩,⟨⟨Z563,Z5288,Z563,Z563⟩,⟨(R u96 Z1603 96),(R Z6272 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2479 112),(R (R Z6979 u85 85) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3651,(R Z7659 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4839,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z5582,Z969,Z969⟩,⟨(R u37 Z1990 37),(R Z6592 u122 122),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2965,(R Z7176 u85 85),Z2965,Z2965⟩⟩,⟨⟨Z288,Z4978,Z288,Z288⟩,⟨(R u32 Z1218 32),Z5832,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,Z6763,Z2203,Z2203⟩,⟨Z3255,(R Z7306 u77 77),Z3255,Z3255⟩⟩,⟨⟨Z478,Z5156,Z478,Z478⟩,⟨(R u96 Z1458 96),(R Z6080 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2359 48),Z6894,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3449,(R Z7454 u77 77),Z3449,Z3449⟩⟩,⟨⟨Z617,Z5344,Z617,Z617⟩,⟨(R u96 Z1648 96),(R (R Z6326 u77 77) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2614 113),Z7018,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,(R Z7698 u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z162,Z4905,Z162,Z162⟩,⟨Z1023,Z5658,Z1023,Z1023⟩,⟨(R u48 Z2039 48),(R Z6666 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3047,(R Z7201 u77 77),Z3047,Z3047⟩⟩,⟨⟨Z321,Z5002,Z321,Z321⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5871,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2231,(R (R Z6790 u77 77) u122 122),Z2231,Z2231⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7342 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z506 u66 66),Z5198,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1521 32),(R Z6146 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2401,Z6919,Z2401,Z2401⟩,⟨Z3524,(R Z7488 u77 77),Z3524,Z3524⟩⟩,⟨⟨Z697,Z5381,Z697,Z697⟩,⟨Z1765,Z6424,Z1765,Z1765⟩,⟨(R u113 Z2718 113),(R Z7053 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3827,(R Z7729 u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4932,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u118 (R u82 Z1139 82) 118),Z5727,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨Z2084,Z6718,Z2084,Z2084⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7241 u89 89),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨Z350,Z5035,Z350,Z350⟩,⟨Z1377,(R Z5982 u85 85),Z1377,Z1377⟩,⟨(R u48 Z2259 48),(R Z6828 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,Z7382,Z3339,Z3339⟩⟩,⟨⟨Z541,Z5254,Z541,Z541⟩,⟨(R u96 Z1561 96),Z6206,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2435 112),(R Z6942 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3569,(R Z7621 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z749,Z5518,Z749,Z749⟩,⟨(R Z1815 u97 97),(R Z6468 u85 85),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2807,(R (R Z7079 u77 77) u122 122),Z2807,Z2807⟩,⟨Z3864,(R (R Z7820 u116 116) u122 122),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3871,(R Z7831 u122 122),(R u1 Z4 1)⟩,⟨(R Z772 u77 77),Z5526,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1827,(R (R Z6482 u85 85) u122 122),Z1827,Z1827⟩,⟨Z2829,(R (R Z7107 u85 85) u89 89),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z200 1),Z4937,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1152,Z5743,Z1152,Z1152⟩,⟨Z2110,(R Z6725 u116 116),Z2110,Z2110⟩,⟨Z3121,(R Z7247 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z356,Z5046,Z356,Z356⟩,⟨Z1395,Z6002,Z1395,Z1395⟩,⟨(R u112 Z2274 112),(R (R Z6836 u89 89) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3372,Z7394,Z3372,Z3372⟩⟩,⟨⟨Z546,Z5266,Z546,Z546⟩,⟨(R u32 Z1576 32),Z6226,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2461 48),(R Z6960 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3614,(R (R Z7634 u85 85) u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5560,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u37 Z1933 37),(R Z6526 u89 89),(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨(R u113 Z2933 113),Z7154,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z265,Z4956,Z265,Z265⟩,⟨(R Z1195 u85 85),Z5785,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u98 Z2167 98),Z6748,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3207 u122 122),Z7289,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z5119,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1431 32),(R Z6043 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,(R Z6873 u116 116),Z2327,Z2327⟩,⟨Z3425,(R (R Z7430 u77 77) u85 85),Z3425,Z3425⟩⟩,⟨⟨Z580,Z5302,Z580,Z580⟩,⟨(R u96 Z1608 96),Z6288,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2484 112),(R (R Z6986 u89 89) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3666,(R Z7672 u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z4860,Z141,Z141⟩,⟨(R Z983 u81 81),Z5588,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2020,(R Z6632 u116 116),Z2020,Z2020⟩,⟨Z3009,(R Z7185 u122 122),Z3009,Z3009⟩⟩,⟨⟨(R Z296 u66 66),Z4985,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1236 96),Z5847,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,Z6772,Z2209,Z2209⟩,⟨Z3260,Z7328,Z3260,Z3260⟩⟩,⟨⟨(R Z484 u9 9),Z5178,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1485,Z6102,Z1485,Z1485⟩,⟨(R u48 Z2364 48),Z6904,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,(R (R Z7468 u77 77) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z634,Z5357,Z634,Z634⟩,⟨(R u96 Z1653 96),(R (R Z6340 u77 77) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 Z2639 50),(R Z7025 u116 116),(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3759,(R (R Z7712 u89 89) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z174,Z4921,Z174,Z174⟩,⟨(R (R Z1064 u17 17) u53 53),Z5689,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u112 Z2058 112),(R Z6692 u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,(R Z7221 u116 116),Z3054,Z3054⟩⟩,⟨⟨Z329,Z5016,Z329,Z329⟩,⟨(R Z1333 u18 18),(R Z5942 u122 122),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2236,(R Z6812 u116 116),Z2236,Z2236⟩,⟨Z3322,(R (R Z7350 u89 89) u122 122),Z3322,Z3322⟩⟩,⟨⟨Z512,Z5223,Z512,Z512⟩,⟨(R u32 Z1533 32),(R Z6160 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2408 48),(R Z6926 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3531,(R Z7579 u89 89),Z3531,Z3531⟩⟩,⟨⟨(R Z720 u77 77),Z5399,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6438 u122 122),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u118 Z2776 118),Z7061,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3832,Z7778,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R Z7842 u116 116),(R u65 Z25 65)⟩,⟨Z777,Z5537,Z777,Z777⟩,⟨(R u98 Z1846 98),(R Z6492 u85 85),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2835,(R Z7114 u85 85),Z2835,Z2835⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4941,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1162,Z5748,Z1162,Z1162⟩,⟨(R Z2131 u97 97),Z6730,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3141,(R Z7262 u122 122),Z3141,Z3141⟩⟩,⟨⟨Z372,Z5059,Z372,Z372⟩,⟨Z1406,Z6016,Z1406,Z1406⟩,⟨(R u112 Z2281 112),(R Z6850 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3385,(R (R Z7412 u77 77) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z551,Z5270,Z551,Z551⟩,⟨(R u32 Z1580 32),(R Z6246 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2472 112),Z6969,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3619,(R (R (R Z7640 u85 85) u89 89) u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4775,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z957 u17 17),Z5574,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6574,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2958,(R (R Z7160 u116 116) u122 122),Z2958,Z2958⟩⟩,⟨⟨Z270,Z4969,Z270,Z270⟩,⟨Z1199,Z5815,Z1199,Z1199⟩,⟨(R u98 Z2180 98),(R Z6753 u89 89),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3235,(R (R Z7295 u77 77) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z459,Z5132,Z459,Z459⟩,⟨(R u96 Z1445 96),(R Z6056 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2344 u77 77),(R Z6881 u122 122),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3433,(R (R Z7435 u77 77) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z593,Z5309,Z593,Z593⟩,⟨(R u32 Z1635 32),(R (R Z6304 u77 77) u85 85),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u113 Z2512 113),(R Z6991 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,(R (R Z7677 u85 85) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z155,Z4881,Z155,Z155⟩,⟨(R Z988 u81 81),Z5616,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z2025 u101 101),Z6646,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3038,(R (R Z7190 u77 77) u85 85),Z3038,Z3038⟩⟩,⟨⟨Z306,Z4995,Z306,Z306⟩,⟨(R u96 Z1244 96),Z5860,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2224,(R Z6780 u77 77),Z2224,Z2224⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7332 u85 85) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z491,Z5187,Z491,Z491⟩,⟨(R (R Z1514 u85 85) u89 89),Z6118,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2378 112),Z6910,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3501,(R (R (R Z7476 u77 77) u116 116) u122 122),Z3501,Z3501⟩⟩,⟨⟨(R Z644 u9 9),Z5365,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1657 96),(R Z6402 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u50 Z2644 50),Z7033,(R u50 Z2644 50),(R u50 Z2644 50)⟩,⟨Z3763,(R Z7717 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z184,Z4925,Z184,Z184⟩,⟨Z1095,Z5704,Z1095,Z1095⟩,⟨(R u112 Z2067 112),(R Z6704 u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3075,(R Z7231 u85 85),Z3075,Z3075⟩⟩,⟨⟨Z341,Z5020,Z341,Z341⟩,⟨Z1360,Z5960,Z1360,Z1360⟩,⟨Z2240,(R (R Z6818 u85 85) u89 89),Z2240,Z2240⟩,⟨Z3326,(R Z7364 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z522,Z5235,Z522,Z522⟩,⟨(R u96 Z1547 96),(R Z6176 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2428 112),Z6931,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3557,(R Z7599 u116 116),Z3557,Z3557⟩⟩,⟨⟨Z735,Z5405,Z735,Z735⟩,⟨Z1798,Z6444,Z1798,Z1798⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7066,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3856,(R (R Z7784 u116 116) u122 122),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5544,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1869 u116 116),(R (R Z6509 u89 89) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2839,(R Z7121 u89 89),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z221 65),Z4945,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z5752,Z1167,Z1167⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨Z3155,(R Z7275 u122 122),Z3155,Z3155⟩⟩,⟨⟨Z378,Z5065,Z378,Z378⟩,⟨(R Z1410 u89 89),Z6028,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2295,Z6855,Z2295,Z2295⟩,⟨Z3395,(R Z7419 u77 77),Z3395,Z3395⟩⟩,⟨⟨Z560,Z5277,Z560,Z560⟩,⟨(R u96 Z1600 96),Z6258,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2476 112),(R Z6975 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3645,(R Z7656 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z5579,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u37 Z1978 37),Z6586,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2962,(R Z7170 u122 122),Z2962,Z2962⟩⟩,⟨⟨Z281,Z4974,Z281,Z281⟩,⟨(R u32 Z1210 32),Z5829,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2193,Z6760,Z2193,Z2193⟩,⟨Z3252,(R Z7303 u77 77),Z3252,Z3252⟩⟩,⟨⟨Z473,Z5145,Z473,Z473⟩,⟨(R u96 Z1452 96),Z6074,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2348,Z6885,Z2348,Z2348⟩,⟨Z3445,(R (R (R Z7441 u77 77) u89 89) u122 122),Z3445,Z3445⟩⟩,⟨⟨Z613,Z5339,Z613,Z613⟩,⟨(R u96 Z1645 96),(R Z6316 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u50 (R (R Z2548 u18 18) u34 34) 50) u54 54),(R Z7006 u122 122),(R (R u50 (R (R Z2548 u18 18) u34 34) 50) u54 54),(R (R u50 (R (R Z2548 u18 18) u34 34) 50) u54 54)⟩,⟨Z3703,(R (R Z7685 u85 85) u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z159,Z4900,Z159,Z159⟩,⟨(R u82 Z1017 82),Z5649,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z2029 u101 101),(R Z6660 u116 116),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3044,(R Z7198 u77 77),Z3044,Z3044⟩⟩,⟨⟨Z317,Z4999,Z317,Z317⟩,⟨(R (R Z1275 u9 9) u17 17),Z5866,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2228,(R Z6786 u77 77),Z2228,Z2228⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7339 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z498,Z5195,Z498,Z498⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6134,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2388 112),Z6915,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3519,(R Z7485 u77 77),Z3519,Z3519⟩⟩,⟨⟨Z693,Z5378,Z693,Z693⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6414,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2648,(R Z7047 u116 116),Z2648,Z2648⟩,⟨Z3823,(R (R Z7722 u89 89) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4929,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 Z1133 82),Z5720,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u112 Z2074 112),Z6713,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3100 u116 116) u122 122),(R Z7236 u85 85),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨Z347,Z5031,Z347,Z347⟩,⟨Z1374,Z5968,Z1374,Z1374⟩,⟨(R u48 Z2248 48),(R Z6825 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,Z7379,Z3333,Z3333⟩⟩,⟨⟨(R Z536 u9 9),Z5247,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1558 96),(R Z6190 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),(R Z6937 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3564,Z7617,Z3564,Z3564⟩⟩,⟨⟨Z745,Z5459,Z745,Z745⟩,⟨(R Z1812 u97 97),(R Z6458 u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2795,(R Z7075 u77 77),Z2795,Z2795⟩,⟨Z3861,(R Z7794 u122 122),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4745,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5548,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R Z6518 u89 89),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨(R u118 Z2869 118),Z7138,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z260,Z4949,Z260,Z260⟩,⟨Z1191,Z5771,Z1191,Z1191⟩,⟨Z2159,Z6741,Z2159,Z2159⟩,⟨(R Z3182 u54 54),(R Z7281 u116 116),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z401,Z5078,Z401,Z401⟩,⟨(R u32 Z1414 32),Z6036,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u37 Z2312 37),Z6868,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3417,(R (R (R Z7423 u77 77) u85 85) u89 89),Z3417,Z3417⟩⟩,⟨⟨Z564,Z5289,Z564,Z564⟩,⟨(R u96 Z1604 96),Z6280,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2480 112),(R Z6980 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3658,(R (R Z7667 u85 85) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z5583,Z970,Z970⟩,⟨(R u37 Z1993 37),Z6594,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R u50 Z2966 50),(R Z7177 u89 89),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z289,Z4979,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5833,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,Z6766,Z2204,Z2204⟩,⟨Z3256,(R Z7320 u85 85),Z3256,Z3256⟩⟩,⟨⟨Z479,Z5160,Z479,Z479⟩,⟨Z1466,Z6086,Z1466,Z1466⟩,⟨(R u48 Z2360 48),(R Z6895 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,(R (R Z7455 u77 77) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z621,Z5346,Z621,Z621⟩,⟨(R u96 Z1649 96),(R (R Z6328 u77 77) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2615 113),(R Z7019 u122 122),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3710,(R (R Z7699 u89 89) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,Z4907,Z163,Z163⟩,⟨(R u82 Z1027 82),Z5665,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u48 Z2045 48),(R Z6668 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3048,(R Z7215 u85 85),Z3048,Z3048⟩⟩,⟨⟨Z322,Z5004,Z322,Z322⟩,⟨Z1307,(R Z5895 u77 77),Z1307,Z1307⟩,⟨Z2232,(R Z6791 u77 77),Z2232,Z2232⟩,⟨Z3317,(R Z7344 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z507 u66 66),Z5199,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1522 32),(R Z6148 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2402 48),(R Z6920 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3525,(R Z7569 u85 85),Z3525,Z3525⟩⟩,⟨⟨Z715,Z5389,Z715,Z715⟩,⟨Z1770,(R Z6426 u116 116),Z1770,Z1770⟩,⟨(R u118 Z2769 118),Z7055,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3828,(R (R Z7730 u89 89) u122 122),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4933,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u118 (R u82 Z1140 82) 118),Z5728,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6719 u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3105,(R (R Z7242 u89 89) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z351,Z5036,Z351,Z351⟩,⟨Z1379,(R Z5984 u85 85),Z1379,Z1379⟩,⟨(R u48 Z2260 48),(R Z6830 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3341,(R Z7384 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z542,Z5255,Z542,Z542⟩,⟨Z1572,(R Z6210 u116 116),Z1572,Z1572⟩,⟨(R u112 Z2436 112),(R (R Z6943 u77 77) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3579,(R Z7622 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z767,Z5519,Z767,Z767⟩,⟨(R Z1817 u97 97),(R (R Z6470 u85 85) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7080 u77 77),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3866,(R Z7821 u116 116),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3872,Z7832,(R u1 Z8 1)⟩,⟨(R Z773 u77 77),Z5528,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1828,(R (R Z6484 u85 85) u122 122),Z1828,Z1828⟩,⟨Z2832,(R Z7109 u85 85),Z2832,Z2832⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4938,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1154,Z5744,Z1154,Z1154⟩,⟨Z2112,Z6727,Z2112,Z2112⟩,⟨(R (R Z3130 u53 53) u57 57),Z7258,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z357,Z5053,Z357,Z357⟩,⟨Z1403,(R Z6006 u116 116),Z1403,Z1403⟩,⟨(R u112 Z2275 112),(R Z6837 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3375,(R Z7395 u122 122),Z3375,Z3375⟩⟩,⟨⟨Z547,Z5267,Z547,Z547⟩,⟨(R u32 Z1577 32),(R Z6234 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2462 48),Z6962,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3615,(R (R Z7636 u85 85) u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4770,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5562,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6527 u89 89),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2936 113),(R Z7155 u122 122),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z266,Z4966,Z266,Z266⟩,⟨(R Z1196 u85 85),Z5787,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2169,(R Z6749 u77 77),Z2169,Z2169⟩,⟨Z3211,(R Z7290 u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),Z5126,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1432 32),(R Z6044 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2333,(R Z6878 u122 122),Z2333,Z2333⟩,⟨Z3427,(R (R (R Z7431 u77 77) u85 85) u122 122),Z3427,Z3427⟩⟩,⟨⟨Z588,Z5304,Z588,Z588⟩,⟨Z1624,Z6292,Z1624,Z1624⟩,⟨(R u112 Z2485 112),(R Z6988 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3668,(R (R Z7674 u85 85) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z152,Z4867,Z152,Z152⟩,⟨(R Z984 u81 81),Z5592,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2021,Z6640,Z2021,Z2021⟩,⟨Z3018,Z7186,Z3018,Z3018⟩⟩,⟨⟨(R Z298 u66 66),Z4991,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1238 96),Z5849,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2217,(R Z6773 u116 116),Z2217,Z2217⟩,⟨Z3261,(R Z7329 u122 122),Z3261,Z3261⟩⟩,⟨⟨Z486,Z5184,Z486,Z486⟩,⟨Z1486,Z6106,Z1486,Z1486⟩,⟨(R u112 Z2375 112),(R Z6905 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,(R (R Z7471 u77 77) u122 122),Z3460,Z3460⟩⟩,⟨⟨(R Z639 u9 9),Z5358,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1654 96),(R Z6342 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u50 Z2640 50),(R Z7026 u116 116),(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3760,(R Z7714 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z175,Z4922,Z175,Z175⟩,⟨(R (R Z1065 u17 17) u53 53),Z5694,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u112 Z2061 112),Z6694,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3061,Z7223,Z3061,Z3061⟩⟩,⟨⟨Z334,Z5017,Z334,Z334⟩,⟨(R u82 Z1347 82),Z5954,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2237,(R Z6815 u122 122),Z2237,Z2237⟩,⟨Z3323,(R Z7351 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z517,Z5225,Z517,Z517⟩,⟨(R u32 Z1534 32),Z6168,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2409 48),Z6928,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3533,(R (R Z7582 u89 89) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R Z721 u77 77),Z5400,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6439 u122 122),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u118 Z2780 118),(R Z7062 u116 116),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3852,(R Z7779 u122 122),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7849 u122 122),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5538,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1848 98),(R Z6498 u89 89),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2836,(R (R Z7115 u85 85) u122 122),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z211 1),Z4942,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1163,Z5749,Z1163,Z1163⟩,⟨(R Z2133 u97 97),Z6731,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3145,Z7263,Z3145,Z3145⟩⟩,⟨⟨Z374,Z5061,Z374,Z374⟩,⟨(R Z1407 u89 89),(R Z6020 u122 122),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2285 112),Z6852,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3388,(R Z7414 u77 77),Z3388,Z3388⟩⟩,⟨⟨Z554,Z5271,Z554,Z554⟩,⟨(R u32 Z1581 32),(R Z6248 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2473 112),Z6970,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3620,(R (R Z7641 u85 85) u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4776,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5576,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 Z1968 98),Z6576,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2959,(R Z7161 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z272,Z4971,Z272,Z272⟩,⟨(R Z1200 u85 85),Z5816,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2185 u122 122),Z6755,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3236,(R (R Z7296 u77 77) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z470,Z5133,Z470,Z470⟩,⟨(R u96 Z1446 96),(R Z6058 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6882 u122 122),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3434,(R (R Z7437 u77 77) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z599,Z5332,Z599,Z599⟩,⟨(R u32 Z1642 32),(R (R Z6306 u77 77) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2515 113),Z7002,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3677,(R (R Z7682 u85 85) u122 122),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z156,Z4882,Z156,Z156⟩,⟨Z989,Z5624,Z989,Z989⟩,⟨(R Z2026 u101 101),Z6648,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z3041,(R (R Z7191 u77 77) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z308,Z4996,Z308,Z308⟩,⟨(R u96 Z1245 96),Z5863,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2225,(R (R Z6781 u77 77) u85 85),Z2225,Z2225⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7334 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z492,Z5189,Z492,Z492⟩,⟨(R (R Z1515 u77 77) u89 89),Z6120,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2385 112),(R Z6911 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3503,(R (R Z7477 u77 77) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z671,Z5375,Z671,Z671⟩,⟨(R u96 Z1658 96),(R Z6404 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,(R Z7035 u122 122),Z2645,Z2645⟩,⟨Z3764,(R (R Z7719 u89 89) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z185,Z4926,Z185,Z185⟩,⟨Z1098,Z5706,Z1098,Z1098⟩,⟨(R u112 Z2070 112),(R Z6706 u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3077,(R (R Z7232 u85 85) u116 116),Z3077,Z3077⟩⟩,⟨⟨Z342,Z5021,Z342,Z342⟩,⟨Z1363,Z5962,Z1363,Z1363⟩,⟨Z2241,(R Z6820 u85 85),Z2241,Z2241⟩,⟨Z3327,(R Z7367 u122 122),Z3327,Z3327⟩⟩,⟨⟨Z531,Z5237,Z531,Z531⟩,⟨(R u96 Z1548 96),Z6182,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2429 112),(R Z6933 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3559,(R Z7602 u122 122),Z3559,Z3559⟩⟩,⟨⟨Z741,Z5407,Z741,Z741⟩,⟨Z1799,Z6448,Z1799,Z1799⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7070 u77 77) u85 85),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3857,(R Z7785 u116 116),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4734,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5545,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u37 Z1873 37),(R (R Z6510 u89 89) u116 116),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2861 u54 54),(R (R Z7122 u89 89) u116 116),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4946,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1170,Z5764,Z1170,Z1170⟩,⟨Z2142,(R Z6736 u85 85),Z2142,Z2142⟩,⟨Z3156,Z7276,Z3156,Z3156⟩⟩,⟨⟨Z379,Z5067,Z379,Z379⟩,⟨Z1411,Z6030,Z1411,Z1411⟩,⟨(R u37 Z2304 37),(R Z6863 u116 116),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3397,(R (R Z7420 u77 77) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z561,Z5280,Z561,Z561⟩,⟨(R u96 Z1601 96),Z6260,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2477 112),(R (R Z6976 u85 85) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3647,(R (R Z7657 u85 85) u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z967,Z5580,Z967,Z967⟩,⟨(R u37 Z1988 37),Z6588,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u50 Z2963 50),(R Z7171 u122 122),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z282,Z4976,Z282,Z282⟩,⟨(R u32 Z1212 32),Z5830,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2198,(R Z6761 u122 122),Z2198,Z2198⟩,⟨Z3253,(R (R Z7304 u77 77) u122 122),Z3253,Z3253⟩⟩,⟨⟨Z475,Z5146,Z475,Z475⟩,⟨(R u96 Z1456 96),Z6076,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2349 48),(R Z6889 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3446,(R (R Z7442 u77 77) u89 89),Z3446,Z3446⟩⟩,⟨⟨Z614,Z5340,Z614,Z614⟩,⟨(R u96 Z1646 96),(R Z6322 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2612 113),Z7007,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3704,(R (R Z7686 u85 85) u122 122),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z160,Z4902,Z160,Z160⟩,⟨(R u82 Z1018 82),Z5651,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u48 Z2032 48),(R (R Z6662 u116 116) u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3045,(R (R Z7199 u77 77) u122 122),Z3045,Z3045⟩⟩,⟨⟨Z319,Z5000,Z319,Z319⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5867,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2229,(R (R Z6787 u77 77) u116 116),Z2229,Z2229⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7340 u85 85) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z501,Z5196,Z501,Z501⟩,⟨Z1519,Z6136,Z1519,Z1519⟩,⟨(R u112 Z2389 112),Z6916,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3521,(R (R Z7486 u77 77) u122 122),Z3521,Z3521⟩⟩,⟨⟨Z694,Z5379,Z694,Z694⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6416,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7050 u122 122),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3824,(R (R Z7727 u89 89) u122 122),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4930,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u118 (R u82 Z1134 82) 118),Z5723,(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R u112 Z2076 112),Z6715,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3101 u122 122),(R Z7237 u85 85),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z348,Z5033,Z348,Z348⟩,⟨Z1375,(R Z5970 u77 77),Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R (R Z6826 u85 85) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,(R Z7380 u122 122),Z3335,Z3335⟩⟩,⟨⟨(R Z538 u9 9),Z5250,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1559 96),(R Z6192 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),(R Z6939 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3566,(R Z7619 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z746,Z5487,Z746,Z746⟩,⟨(R Z1813 u97 97),(R Z6460 u85 85),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2796,(R (R Z7076 u77 77) u116 116),Z2796,Z2796⟩,⟨Z3862,(R Z7795 u122 122),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4751,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z920 82),Z5549,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R Z6520 u89 89),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨(R u118 Z2870 118),(R Z7139 u116 116),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z261,Z4950,Z261,Z261⟩,⟨Z1192,Z5775,Z1192,Z1192⟩,⟨(R Z2161 u34 34),(R Z6742 u116 116),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3184 u54 54),(R Z7282 u116 116),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z403,Z5107,Z403,Z403⟩,⟨(R u32 Z1420 32),Z6038,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u37 Z2313 37),(R Z6870 u116 116),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3418,(R (R Z7425 u77 77) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z565,Z5290,Z565,Z565⟩,⟨(R u96 Z1605 96),(R Z6282 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2481 112),(R Z6981 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3661,(R Z7669 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4846,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z971,Z5584,Z971,Z971⟩,⟨Z1996,Z6596,Z1996,Z1996⟩,⟨Z2999,Z7179,Z2999,Z2999⟩⟩,⟨⟨Z293,Z4980,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5834,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2205,(R Z6767 u85 85),Z2205,Z2205⟩,⟨Z3257,(R Z7321 u89 89),Z3257,Z3257⟩⟩,⟨⟨(R Z480 u9 9),Z5162,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1474,(R Z6090 u122 122),Z1474,Z1474⟩,⟨(R u48 Z2361 48),(R Z6898 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,(R Z7457 u77 77),Z3452,Z3452⟩⟩,⟨⟨Z622,Z5353,Z622,Z622⟩,⟨(R u96 Z1650 96),(R Z6334 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2616 113),Z7020,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3713,(R Z7701 u89 89),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z164,Z4911,Z164,Z164⟩,⟨(R u82 Z1029 82),Z5666,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u48 Z2047 48),(R Z6670 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3049,(R Z7216 u89 89),Z3049,Z3049⟩⟩,⟨⟨Z323,Z5006,Z323,Z323⟩,⟨Z1317,Z5903,Z1317,Z1317⟩,⟨Z2233,(R Z6792 u77 77),Z2233,Z2233⟩,⟨Z3319,(R Z7346 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z509 u66 66),Z5201,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1530 32),Z6154,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2404 48),(R Z6921 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3527,(R (R Z7572 u85 85) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z716,Z5394,Z716,Z716⟩,⟨Z1783,(R Z6428 u116 116),Z1783,Z1783⟩,⟨(R u118 Z2770 118),(R Z7056 u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3829,(R (R Z7731 u89 89) u122 122),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z194,Z4934,Z194,Z194⟩,⟨Z1148,Z5730,Z1148,Z1148⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6720 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R Z7244 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z352,Z5042,Z352,Z352⟩,⟨Z1380,(R Z5986 u89 89),Z1380,Z1380⟩,⟨(R u48 Z2261 48),(R Z6832 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3351,(R Z7386 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z543,Z5257,Z543,Z543⟩,⟨(R u32 Z1573 32),(R Z6212 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),(R Z6944 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3589,(R Z7627 u122 122),Z3589,Z3589⟩⟩,⟨⟨Z768,Z5522,Z768,Z768⟩,⟨Z1818,(R (R Z6472 u85 85) u116 116),Z1818,Z1818⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7081 u77 77),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3868,(R Z7822 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3874,(R Z7838 u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z774 u77 77),Z5529,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1844 u34 34),(R Z6486 u85 85),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2833,(R Z7111 u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z205 1),Z4939,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1160,Z5745,Z1160,Z1160⟩,⟨Z2113,(R Z6728 u122 122),Z2113,Z2113⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7259 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z359,Z5055,Z359,Z359⟩,⟨Z1404,(R Z6008 u116 116),Z1404,Z1404⟩,⟨(R u112 Z2279 112),(R Z6838 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3378,(R Z7396 u122 122),Z3378,Z3378⟩⟩,⟨⟨Z548,Z5268,Z548,Z548⟩,⟨(R u32 Z1578 32),Z6242,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2463 48),(R Z6965 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3616,(R (R (R Z7637 u85 85) u89 89) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4772,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z936,Z5563,Z936,Z936⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z6528 u89 89),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R (R Z2942 u89 89) u122 122),Z7157,(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨Z267,Z4967,Z267,Z267⟩,⟨(R Z1197 u85 85),Z5810,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u98 Z2171 98),Z6751,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3222,Z7292,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z447 65),Z5127,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1440 96),Z6050,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2342 u101 101),Z6879,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3428,(R (R Z7432 u77 77) u85 85),Z3428,Z3428⟩⟩,⟨⟨Z590,Z5305,Z590,Z590⟩,⟨(R u32 Z1628 32),(R Z6298 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2487 112),(R (R Z6989 u89 89) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3670,(R (R (R Z7675 u85 85) u116 116) u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z153,Z4868,Z153,Z153⟩,⟨(R Z985 u81 81),Z5610,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2022,(R Z6642 u122 122),Z2022,Z2022⟩,⟨(R (R Z3023 u51 51) u57 57),Z7187,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z299 u66 66),Z4992,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1241 96),Z5857,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2219,(R Z6776 u122 122),Z2219,Z2219⟩,⟨Z3262,Z7330,Z3262,Z3262⟩⟩,⟨⟨Z488,Z5185,Z488,Z488⟩,⟨Z1489,Z6108,Z1489,Z1489⟩,⟨(R u112 Z2376 112),(R Z6906 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,(R Z7473 u77 77),Z3462,Z3462⟩⟩,⟨⟨(R Z640 u9 9),Z5360,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1655 96),(R Z6344 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 Z2641 50),(R Z7031 u122 122),(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3761,(R (R Z7715 u89 89) u122 122),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z176,Z4923,Z176,Z176⟩,⟨(R (R Z1067 u17 17) u53 53),Z5695,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u112 Z2064 112),Z6700,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3066,(R Z7224 u122 122),Z3066,Z3066⟩⟩,⟨⟨Z336,Z5018,Z336,Z336⟩,⟨(R u82 Z1350 82),Z5956,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2238,Z6816,Z2238,Z2238⟩,⟨Z3324,(R Z7352 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z518,Z5227,Z518,Z518⟩,⟨(R u32 Z1535 32),(R Z6174 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),(R Z6929 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3536,(R (R Z7585 u89 89) u122 122),Z3536,Z3536⟩⟩,⟨⟨Z723,Z5403,Z723,Z723⟩,⟨Z1796,(R Z6440 u122 122),Z1796,Z1796⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7064,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3854,Z7781,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3878,(R Z7850 u122 122),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5541,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1857 98),(R Z6506 u89 89),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2837,(R Z7116 u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4943,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1164,Z5750,Z1164,Z1164⟩,⟨(R Z2134 u97 97),Z6732,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3151,(R Z7272 u116 116),Z3151,Z3151⟩⟩,⟨⟨Z375,Z5063,Z375,Z375⟩,⟨(R Z1408 u89 89),Z6022,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2286 112),(R Z6853 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3393,(R Z7416 u77 77),Z3393,Z3393⟩⟩,⟨⟨Z557,Z5274,Z557,Z557⟩,⟨(R u32 Z1582 32),(R Z6250 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3642,(R Z7653 u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4778,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z5577,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z6578 u116 116),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u50 Z2960 50),(R Z7162 u116 116),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z276,Z4972,Z276,Z276⟩,⟨(R u32 Z1203 32),Z5824,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨Z3248,(R Z7298 u77 77),Z3248,Z3248⟩⟩,⟨⟨Z471,Z5140,Z471,Z471⟩,⟨(R u96 Z1450 96),(R Z6060 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6883,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3437,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z606,Z5335,Z606,Z606⟩,⟨(R u96 Z1643 96),(R (R Z6308 u77 77) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7003 u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3699,(R Z7683 u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z157,Z4889,Z157,Z157⟩,⟨Z999,Z5628,Z999,Z999⟩,⟨(R Z2027 u101 101),Z6652,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z3042,(R Z7193 u77 77),Z3042,Z3042⟩⟩,⟨⟨Z309,Z4997,Z309,Z309⟩,⟨(R u96 Z1247 96),Z5864,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2226,(R (R Z6782 u77 77) u89 89),Z2226,Z2226⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7336 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z495,Z5191,Z495,Z495⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6122 u85 85),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2386 112),Z6913,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3505,(R (R Z7478 u77 77) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z676,Z5376,Z676,Z676⟩,⟨(R u98 Z1749 98),(R Z6406 u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2646,Z7036,Z2646,Z2646⟩,⟨Z3780,(R (R (R Z7720 u89 89) u116 116) u122 122),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z186,Z4927,Z186,Z186⟩,⟨(R Z1116 u18 18),Z5707,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R u112 Z2071 112),(R Z6708 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,(R Z7234 u85 85),Z3078,Z3078⟩⟩,⟨⟨Z345,Z5029,Z345,Z345⟩,⟨Z1368,Z5964,Z1368,Z1368⟩,⟨Z2242,(R Z6822 u85 85),Z2242,Z2242⟩,⟨Z3328,Z7369,Z3328,Z3328⟩⟩,⟨⟨(R Z533 u9 9),Z5239,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1556 96),(R Z6186 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),(R (R Z6934 u77 77) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3560,(R Z7612 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z742,Z5414,Z742,Z742⟩,⟨Z1800,(R (R Z6450 u85 85) u89 89),Z1800,Z1800⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7071 u77 77) u89 89),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3859,(R Z7786 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z4739,Z88,Z88⟩,⟨(R u112 (R u96 Z819 96) 112),Z5546,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1886 37),(R (R Z6511 u89 89) u116 116),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R Z2864 u54 54),(R Z7124 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z247,Z4947,Z247,Z247⟩,⟨Z1180,Z5767,Z1180,Z1180⟩,⟨Z2146,(R Z6737 u89 89),Z2146,Z2146⟩,⟨Z3157,Z7277,Z3157,Z3157⟩⟩,⟨⟨Z380,Z5071,Z380,Z380⟩,⟨(R Z1412 u89 89),Z6034,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2308,Z6865,Z2308,Z2308⟩,⟨Z3399,(R Z7421 u77 77),Z3399,Z3399⟩⟩,⟨⟨Z562,Z5286,Z562,Z562⟩,⟨(R u96 Z1602 96),(R Z6270 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2478 112),(R Z6978 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3649,(R Z7658 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z5581,Z968,Z968⟩,⟨(R u37 Z1989 37),(R Z6590 u122 122),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R u50 Z2964 50),Z7175,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z283,Z4977,Z283,Z283⟩,⟨(R u32 Z1215 32),Z5831,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2202,Z6762,Z2202,Z2202⟩,⟨Z3254,(R Z7305 u77 77),Z3254,Z3254⟩⟩,⟨⟨Z477,Z5147,Z477,Z477⟩,⟨(R u96 Z1457 96),(R Z6078 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),(R Z6890 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3447,(R (R Z7443 u77 77) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z616,Z5342,Z616,Z616⟩,⟨(R u96 Z1647 96),(R Z6324 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2613 113),(R Z7016 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3706,(R Z7687 u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z161,Z4904,Z161,Z161⟩,⟨Z1021,Z5653,Z1021,Z1021⟩,⟨(R u48 Z2038 48),(R (R Z6664 u116 116) u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3046,(R Z7200 u77 77),Z3046,Z3046⟩⟩,⟨⟨Z320,Z5001,Z320,Z320⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5870,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2230,(R Z6789 u77 77),Z2230,Z2230⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7341 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z504,Z5197,Z504,Z504⟩,⟨(R u32 Z1520 32),Z6142,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2390 112),(R Z6917 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3522,(R (R Z7487 u77 77) u122 122),Z3522,Z3522⟩⟩,⟨⟨Z695,Z5380,Z695,Z695⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6422,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7051,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3825,(R Z7728 u89 89),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4931,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 Z1138 82),Z5724,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2083,(R Z6716 u77 77),Z2083,Z2083⟩,⟨(R Z3103 u116 116),(R Z7239 u89 89),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z349,Z5034,Z349,Z349⟩,⟨Z1376,Z5978,Z1376,Z1376⟩,⟨(R u48 Z2255 48),(R Z6827 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,Z7381,Z3337,Z3337⟩⟩,⟨⟨Z539,Z5252,Z539,Z539⟩,⟨(R u96 Z1560 96),Z6198,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2434 112),(R (R Z6940 u77 77) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3568,(R (R Z7620 u116 116) u122 122),Z3568,Z3568⟩⟩,⟨⟨Z747,Z5505,Z747,Z747⟩,⟨(R Z1814 u97 97),(R Z6466 u85 85),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2797,(R Z7078 u77 77),Z2797,Z2797⟩,⟨Z3863,(R Z7819 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4754,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5550,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R Z6522 u89 89) u122 122),(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨(R Z2891 u116 116),(R Z7142 u122 122),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z262,Z4951,Z262,Z262⟩,⟨Z1193,Z5776,Z1193,Z1193⟩,⟨(R Z2162 u34 34),(R Z6745 u122 122),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u118 Z3192 118),(R Z7287 u122 122),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z404,Z5111,Z404,Z404⟩,⟨(R u32 Z1425 32),Z6040,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,(R (R Z6871 u116 116) u122 122),Z2314,Z2314⟩,⟨Z3420,(R (R Z7427 u77 77) u85 85),Z3420,Z3420⟩⟩,⟨⟨Z567,Z5298,Z567,Z567⟩,⟨(R u96 Z1606 96),(R Z6284 u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2482 112),(R Z6983 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3663,(R (R Z7670 u85 85) u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,Z5585,Z979,Z979⟩,⟨Z2009,Z6600,Z2009,Z2009⟩,⟨Z3005,(R Z7182 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R Z294 u66 66),Z4981,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1232 96),Z5836,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2207,(R Z6768 u89 89),Z2207,Z2207⟩,⟨Z3258,Z7325,Z3258,Z3258⟩⟩,⟨⟨(R Z481 u9 9),Z5167,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1483,(R Z6092 u122 122),Z1483,Z1483⟩,⟨(R u48 Z2362 48),Z6901,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,(R (R Z7458 u77 77) u122 122),Z3454,Z3454⟩⟩,⟨⟨Z626,Z5355,Z626,Z626⟩,⟨(R u96 Z1651 96),(R Z6336 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2617 113),Z7021,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,(R (R Z7702 u89 89) u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z165,Z4913,Z165,Z165⟩,⟨(R Z1040 u116 116),Z5669,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u48 Z2048 48),(R Z6672 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3050,Z7218,Z3050,Z3050⟩⟩,⟨⟨Z326,Z5007,Z326,Z326⟩,⟨(R Z1328 u18 18),(R Z5907 u85 85),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2234,(R Z6806 u85 85),Z2234,Z2234⟩,⟨Z3320,(R (R Z7347 u89 89) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z510 u66 66),Z5205,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1531 32),Z6156,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),Z6923,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,(R (R Z7575 u85 85) u122 122),Z3528,Z3528⟩⟩,⟨⟨(R Z718 u77 77),Z5396,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6434,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u118 Z2774 118),(R Z7057 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3830,(R Z7732 u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4935,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1149,Z5731,Z1149,Z1149⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6722,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R (R Z7245 u89 89) u122 122),Z3109,Z3109⟩⟩,⟨⟨Z353,Z5043,Z353,Z353⟩,⟨Z1385,Z5994,Z1385,Z1385⟩,⟨(R u112 Z2269 112),(R (R Z6833 u89 89) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3352,(R Z7387 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z544,Z5258,Z544,Z544⟩,⟨(R u32 Z1574 32),(R Z6222 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2453,(R Z6945 u77 77),Z2453,Z2453⟩,⟨Z3595,(R Z7630 u122 122),Z3595,Z3595⟩⟩,⟨⟨Z770,Z5524,Z770,Z770⟩,⟨Z1824,(R Z6478 u85 85),Z1824,Z1824⟩,⟨Z2823,(R Z7101 u116 116),Z2823,Z2823⟩,⟨Z3869,(R Z7827 u122 122),Z3869,Z3869⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30907 ok30907)
