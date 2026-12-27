import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s37516 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 9298077839840896450600) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 1157559254183215118) (lf 120410416439435) (lf 120410416439435)) (node (lf 16779141322) (lf 9002704740385986658318) (lf 16779141322) (lf 16779141322))) (node (node (lf 112709673787531) (lf 6346382602065745772560) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 9297996778346138517550) (lf 3288702993) (lf 3288702993)) (node (lf 7718215763) (lf 945846092506480676) (lf 7718215763) (lf 7718215763)) (node (lf 69827109511223) (lf 1098986069003108374) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 679959) (lf 8043555118842196099096) (lf 679959) (lf 679959)) (node (lf 8254873627) (lf 9298077857433082495048) (lf 8254873627) (lf 8254873627)) (node (lf 52232909905995) (lf 639585915353808904) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389615733) (lf 9076680879959936892964) (lf 8389615733) (lf 8389615733))) (node (node (lf 121506572230797) (lf 9371720695450234617886) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 1157502079175065608) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587343) (lf 882782497342144524) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 9224480037820018114642) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122439) (lf 3342697) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 6862972516317008347180) (lf 97318121808009) (lf 97318121808009)) (node (lf 6241755205) (lf 141300398063638) (lf 6241755205) (lf 6241755205)) (node (lf 1648386740366983214) (lf 9076545759876487626766) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 7527046286980775231620) (lf 8855148803294062952464) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12483739828) (lf 9371873826633658515502) (lf 12483739828) (lf 12483739828)) (node (lf 119311307530437) (lf 1044926379994693665) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050110474928310) (lf 1126034055449444374) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 3691192343) (lf 9298275989428408090648) (lf 3691192343) (lf 3691192343)) (node (lf 12685107373) (lf 8855365009061525962828) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 1107960283042856968) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153061708849987774) (lf 9224480012531250675748) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 855771900802187406) (lf 7527109338470707314718) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1026932878649892996) (lf 1157560353292206088) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1810641) (lf 6125057699778824273932) (lf 1810641) (lf 1810641)) (lf 3162411))) (node (node (node (lf 110512261111943) (lf 3211639) (lf 110512261111943) (lf 110512261111943)) (node (lf 3020201997) (lf 9371783753541599313964) (lf 3020201997) (lf 3020201997)) (node (lf 5436465227) (lf 1157516374034399258) (lf 5436465227) (lf 5436465227)) (node (lf 2007157) (lf 9224317870850037137422) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 7600842263873569800208) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443154597) (lf 9371765743541136310324) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254295) (lf 1157562556342026308) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445854497302812360920) (lf 9224119719063502241818) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50029859676187) (lf 9371657643955939688476) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 8855419053356566134862) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 9224110701968642834440) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 9003056034351061729318) (lf 3449251) (lf 3449251))) (node (node (lf 160532187643941) (lf 8855419026968287068190) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646665) (lf 882794047046451212) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 9002893890470824935436) (lf 15638241445) (lf 15638241445)) (lf 3473729))) (node (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 401455) (lf 9371900847131911159852) (lf 401455) (lf 401455)) (node (lf 7583965257) (lf 1107970178647597082) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 909817289648668694) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849055752) (lf 7600761203478323494936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639465) (lf 9371909859828724056118) (lf 3825639465) (lf 3825639465)) (node (lf 8120901705) (lf 1157562557281550418) (lf 8120901705) (lf 8120901705)) (node (lf 13946306041455445950522) (lf 9003056027753991962650) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 837756402579759242) (lf 9298077833243826683932) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564861) (lf 9150666044325327929434) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 9224317867551502254088) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 9224471022924181962820) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 8855220874082240544808) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906181) (lf 141296773808142) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098120) (lf 693632409685639182) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3244363)))) (node (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 8855392010868080934952) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053955576194228362) (lf 1157562552718147598) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8389238829) (lf 7231862345302922264590) (lf 8389238829) (lf 8389238829))) (node (node (lf 86321394720901) (lf 7895909104260166680592) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703057) (lf 9150485876150976970798) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 1157552658589745188) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 1044946171204288534) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295474329) (lf 7895990173451506008088) (lf 14295474329) (lf 14295474329)) (node (lf 12819325083) (lf 9298086864632337252424) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 7453124191697502322696) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 9002920925262728740900) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8117414157133615939724) (lf 7527055295275178770462) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521466949) (lf 725164211529007112) (lf 178126521466949) (lf 178126521466949)) (node (lf 761937) (lf 1098955282677153804) (lf 761937) (lf 761937)) (node (lf 3309861) (lf 9224480056511715786868) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 8855220876281263800364) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121509793849541) (lf 115459526115350) (lf 121509793849541) (lf 121509793849541)) (node (lf 925777) (lf 8560172033800502018062) (lf 925777) (lf 925777))) (node (node (lf 43432789811215) (lf 8855193839290336739344) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 8855401021365870575662) (lf 1482805) (lf 1482805)) (node (lf 134705007206611) (lf 1157560355305472038) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440295513) (lf 7453223280784909303834) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 47832447000599) (lf 6420178592157042720796) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 9371900864724097204300) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 7231817306008113594376) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 9002893904764476096550) (lf 1056889) (lf 1056889))) (node (node (lf 1318945) (lf 9297996769550045495326) (lf 1318945) (lf 1318945)) (node (lf 15503843529) (lf 1157503178955145228) (lf 15503843529) (lf 15503843529)) (node (lf 2105561) (lf 8560027917512914272268) (lf 2105561) (lf 2105561)) (lf 3326251))) (node (node (node (lf 110512261111941) (lf 3408249) (lf 110512261111941) (lf 110512261111941)) (node (lf 4094009381) (lf 7822338316140471222316) (lf 4094009381) (lf 4094009381)) (node (lf 114912858300559) (lf 1157532866709061658) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329415253) (lf 9224480000436622770190) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 113811198828687) (lf 7600896307069098344464) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443154597) (lf 8855392017465150701620) (lf 16443154597) (lf 16443154597)) (node (lf 12618104422856315822102) (lf 1157559258209747018) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2056315) (lf 9002893898167406329882) (lf 2056315) (lf 2056315))) (node (node (lf 3959676955) (lf 8855211860285916020764) (lf 3959676955) (lf 3959676955)) (node (lf 12819292335) (lf 9372026966613175435342) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 8560036922513145774088) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 9224471006431507546150) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 9298239963929923944478) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101460473106039078920) (lf 945832893064945676) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1099005867796758692) (lf 9076707888363561631756) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3178821))) (node (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 385039) (lf 9371927868729675431980) (lf 385039) (lf 385039)) (node (lf 14027448521) (lf 1125988427864424474) (lf 14027448521) (lf 14027448521)) (node (lf 134705544077493) (lf 1107975676205760534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 97316511015049) (lf 6346391613663047041048) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639513) (lf 9372080996614564446262) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 1157560360539963508) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163867) (lf 9224470999834437779482) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 981886983952621706) (lf 9372026939125384740892) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105535) (lf 9298276037806919712880) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 6051171644292049518604) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 9076743951245441122378) (lf 3424537) (lf 3424537))) (node (node (lf 161631833538599) (lf 7379517376979811090472) (lf 161631833538599) (lf 161631833538599)) (node (lf 1663051) (lf 738678859104550926) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 909805195020648462) (lf 136904835915977) (lf 136904835915977)) (lf 3293523)))) (node (node (node (node (lf 1155205) (lf 3228003) (lf 1155205) (lf 1155205)) (node (lf 97318121824421) (lf 8855419032465845207080) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 141297579147286) (lf 44535388921925) (lf 44535388921925)) (node (lf 200119438377004) (lf 9002749776382260445198) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 112711552868493) (lf 6420178585559972954128) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 7896125293534955274286) (lf 16174686383) (lf 16174686383)) (node (lf 14631485651) (lf 1157560355171254308) (lf 14631485651) (lf 14631485651)) (node (lf 13798732086116386258998) (lf 1044950569250865174) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14295670941) (lf 9371765728147973521432) (lf 14295670941) (lf 14295670941)) (node (lf 4094124085) (lf 8855419050058031251528) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 9076437670186895654920) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523833463) (lf 9002956954059747770404) (lf 8523833463) (lf 8523833463))) (node (node (lf 52228882915343) (lf 8855220868584682405918) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377215173) (lf 909815644542287880) (lf 125908377215173) (lf 125908377215173)) (node (lf 663585) (lf 6125012663782550487052) (lf 663585) (lf 663585)) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959808045) (lf 9371756731943835041836) (lf 3959808045) (lf 3959808045)) (node (lf 121509793800333) (lf 141303619682326) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663295664) (lf 7748542316153569624078) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1216014783430656015) (lf 7527046280379342618640) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11363716799950966136868) (lf 9298140893534214635566) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416787) (lf 1157536168062566468) (lf 16443416787) (lf 16443416787)) (node (lf 66528305946681) (lf 9076536759274302636058) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10330573028833030774806) (lf 7526983236581629083676) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091037) (lf 9298140910026889052236) (lf 16980091037) (lf 16980091037)) (node (lf 8191345281055680184474) (lf 9002704737087451774984) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105593) (lf 8560199068592405823526) (lf 2105593) (lf 2105593))) (node (node (lf 270353) (lf 8855355976573503766558) (lf 270353) (lf 270353)) (node (lf 15503794311) (lf 693631310643806220) (lf 15503794311) (lf 15503794311)) (node (lf 9445732885817342951584) (lf 7231871351402665394188) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359035))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460010125) (lf 9298077842039919706156) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 945840589646340122) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867061) (lf 909811792090447894) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842271574581174410) (lf 8855364976076177129488) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 65424633159703) (lf 9372026952319524274228) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038163) (lf 1157562556744679498) (lf 14967038163) (lf 14967038163)) (node (lf 68727732068443) (lf 8560199061995336056858) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 102815008792731) (lf 7600842270470639566876) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325151) (lf 9150666041026793046100) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 9076680864566774104072) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 9224281871739832057924) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 6862963506918730334248) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1044923633632083980) (lf 14564270277) (lf 14564270277)) (node (lf 2023655) (lf 9076743917160580661260) (lf 2023655) (lf 2023655)) (lf 3342661))) (node (node (node (lf 42333143965709) (lf 5829855753602429288464) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465417232550) (lf 9298276000423524368428) (lf 104465417232550) (lf 104465417232550)) (node (lf 16174948557) (lf 747687706754334756) (lf 16174948557) (lf 16174948557)) (node (lf 1117027413064843444) (lf 945847186716147734) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 114908697043081) (lf 7526983234382605828120) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622839) (lf 8855364999165921312826) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 630578716099051528) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 7748380198661611896868) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10478164982626875817996) (lf 6862963501421172195358) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2105533) (lf 88521021857818) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 7748272099076415275020) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 9076897073632771997770) (lf 3391773) (lf 3391773))) (node (node (lf 100616656707719) (lf 7379535391378320605224) (lf 100616656707719) (lf 100616656707719)) (node (lf 181425459003467) (lf 882783596853862414) (lf 181425459003467) (lf 181425459003467)) (node (lf 132506789159081) (lf 1107963581577740302) (lf 132506789159081) (lf 132506789159081)) (lf 3490133)))) (node (node (node (node (lf 1613957) (lf 3178857) (lf 1613957) (lf 1613957)) (node (lf 128104984289447) (lf 9372026945722454507560) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 91270269943830) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523472943) (lf 7453232281387094294542) (lf 8523472943) (lf 8523472943))) (node (node (lf 6346382602072256233604) (lf 7526983229984559317008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879653521) (lf 8043708253324154880046) (lf 11879653521) (lf 11879653521)) (node (lf 64327672045637) (lf 1157532867514368038) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144050661371723990) (lf 1099005860212703254) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 116560313417880) (lf 9371864807339775852568) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094009373) (lf 9298276015816687157320) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 909801896485765128) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800639) (lf 9076843009546522525732) (lf 8523800639) (lf 8523800639))) (node (node (lf 86441664234464075638292494) (lf 8043591150937750011934) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117111747289221) (lf 945830697196208136) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827025) (lf 8559982881516640485388) (lf 1827025) (lf 1827025)) (lf 3408169))) (node (node (node (lf 92918464454791) (lf 3342703) (lf 92918464454791) (lf 92918464454791)) (node (lf 19998916652) (lf 7527109346167288709164) (lf 19998916652) (lf 19998916652)) (node (lf 990906280989769868) (lf 738675003700289562) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7852679251) (lf 9224281842053018107918) (lf 7852679251) (lf 7852679251))) (node (node (lf 113809185431691) (lf 9297933711458680799248) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685058213) (lf 9372026949020989390894) (lf 12685058213) (lf 12685058213)) (node (lf 16443416773) (lf 1157540566109143108) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554793) (lf 7748380193164053757978) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972878685320454280) (lf 8043492070646436053020) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 9298276018015710412876) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 7231862342004387381256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 8560235097389424853030) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 8855364983772758523934) (lf 1319057) (lf 1319057)) (node (lf 117661570236550) (lf 738678858970333196) (lf 117661570236550) (lf 117661570236550)) (node (lf 1925351) (lf 9002758782482003574796) (lf 1925351) (lf 1925351)) (lf 3350935))) (node (node (node (lf 7379454317793297612932) (lf 3244411) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103365905588364) (lf 9298086849239174463532) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465169) (lf 1044919782924886042) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681396) (lf 1107970178647539734) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9346855575561) (lf 5829873772398985314328) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388711) (lf 9371846809433940754486) (lf 16577388711) (lf 16577388711)) (node (lf 1777753) (lf 1098993768604794962) (lf 1777753) (lf 1777753)) (node (lf 69827243696187) (lf 8560235090792355086362) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 120409073885339) (lf 8043618171436002656284) (lf 120409073885339) (lf 120409073885339)) (node (lf 499745) (lf 9150666042126304673878) (lf 499745) (lf 499745)) (node (lf 14832803997) (lf 9224281838754483224584) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 9224317900536851087428) (lf 3326223) (lf 3326223))) (node (node (lf 1026915284316102788) (lf 8855211866882985787432) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14027399305) (lf 1157560353560641548) (lf 14027399305) (lf 14027399305)) (node (lf 66528037642313) (lf 9224416948942327840780) (lf 66528037642313) (lf 66528037642313)) (lf 3490121))) (node (node (node (lf 1207006484530069517) (lf 7526956208386795044880) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 104465350049934) (lf 7527109347266800336942) (lf 104465350049934) (lf 104465350049934)) (node (lf 16174948497) (lf 1157532867380150308) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511283) (lf 1125991174495322134) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7674638256168252850316) (lf 6862963498122637312024) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 9371927876426256826426) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 7748263089678137262088) (lf 1794139) (lf 1794139)) (node (lf 1144052860663316666) (lf 7453367401470543560740) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10537361549) (lf 7822194193255813709854) (lf 10537361549) (lf 10537361549)) (node (lf 2105521) (lf 141304022384673) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 9224011624975863758860) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 9076843034835289964626) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981128999046) (lf 7600959370658021179432) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 113813212455051) (lf 1157536164438687758) (lf 113813212455051) (lf 113813212455051)) (node (lf 9150634525732254580904) (lf 7231817309306648477710) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490139))))) (node (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 9371864816135868874792) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314768011) (lf 1107974028549603342) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389533773) (lf 9076491716680959082510) (lf 8389533773) (lf 8389533773))) (node (node (lf 95118293049483) (lf 6420169578360718196752) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703085) (lf 9371783754641110941742) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 945846090358997028) (lf 6107619411) (lf 6107619411)) (node (lf 66528440148023) (lf 1107993268392067094) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 679963) (lf 9371720692151699734552) (lf 679963) (lf 679963)) (node (lf 11585104751533025091610) (lf 9371864833728054919240) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909840411) (lf 5682236760618164142088) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672658288700) (lf 9224254832549881741348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861581) (lf 6641611579735509680158) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857270853) (lf 1157503178686709768) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 909804095509020684) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 9076897090125446414440) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 7527055302971760164908) (lf 128104984289417) (lf 128104984289417)) (node (lf 5167947789) (lf 111055640731670) (lf 5167947789) (lf 5167947789)) (node (lf 201219084238894) (lf 9224119712466432475150) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 7527046286980976582788) (lf 9297870661063897497616) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1491124) (lf 8855392014166615818286) (lf 1491124) (lf 1491124)) (node (lf 134704738771155) (lf 1157552658723962918) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 1126035154961088534) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 9372080980121890029592) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 9298086866831360507980) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 1125974681820774408) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105473) (lf 7453367402570055188518) (lf 2105473) (lf 2105473))) (node (node (lf 999903581619609754) (lf 7822257243650597011486) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1026937276696404100) (lf 1157562552315494408) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105565) (lf 7231862344203410636812) (lf 2105565) (lf 2105565)) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 368677) (lf 8043681230626878980140) (lf 368677) (lf 368677)) (node (lf 6375989323) (lf 882790193923629082) (lf 6375989323) (lf 6375989323)) (node (lf 68727597867123) (lf 9076842997451894620174) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 113810124955787) (lf 8855220860888101011472) (lf 113810124955787) (lf 113810124955787)) (node (lf 2007221) (lf 8855355988668131672116) (lf 2007221) (lf 2007221)) (node (lf 65427317907539) (lf 1157540566511796298) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812229816) (lf 7453367395972985421850) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3959660571) (lf 7527046286976412385308) (lf 3959660571) (lf 3959660571)) (node (lf 12819325103) (lf 9371927887421373104206) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 7231871349203642138632) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 9076843010646034153510) (lf 3482023) (lf 3482023))) (node (node (lf 160532187676709) (lf 9298140884738121613342) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259970569) (lf 1157532865769537548) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 9076680866765797359628) (lf 16443547845) (lf 16443547845)) (lf 3506497))) (node (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 3154436111) (lf 9371909854331165917228) (lf 3154436111) (lf 3154436111)) (node (lf 5436416017) (lf 1107974029354909722) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461525) (lf 945846087204503574) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724190736521) (lf 8855139800492854706200) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 9150666024534118629430) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 1157559260223012968) (lf 8120901657) (lf 8120901657)) (node (lf 13946297033705831219258) (lf 9076843004048964386842) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 981871590655615114) (lf 9371864809538799108124) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564857) (lf 9298239996915272777818) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 9224470989938833129480) (lf 6376087631) (lf 6376087631)) (node (lf 3522833) (lf 9224480030123436720196) (lf 3522833) (lf 3522833))) (node (node (lf 1324087980348211239) (lf 9150368779262130241576) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502109321) (lf 725164211931660302) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098088) (lf 738668406630432782) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3293515)))) (node (node (node (node (lf 1122437) (lf 3539297) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 8043744278822639026216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1053962173263995018) (lf 84664610144278) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 200119438671948) (lf 7453223274187839537166) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 112709673787525) (lf 9371648630159615164432) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 9298059828740921819182) (lf 11879702701) (lf 11879702701)) (node (lf 119861130461395) (lf 1098968476816801825) (lf 119861130461395) (lf 119861130461395)) (node (lf 13798732086666477846614) (lf 1098989367538040854) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14295670937) (lf 8855220865286147522584) (lf 14295670937) (lf 14295670937)) (node (lf 16845889723) (lf 9371873840927309676616) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 7748272096877392019464) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606779068) (lf 9076707901557701165092) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1302559) (lf 7600842271570151194654) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1157515273314795528) (lf 117111747322053) (lf 117111747322053)) (node (lf 761889) (lf 1107962482066112524) (lf 761889) (lf 761889)) (lf 3326245))) (node (node (node (lf 22541666230281) (lf 3342701) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118005452542083208) (lf 9297942734051098345516) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713566560397) (lf 141302814277654) (lf 112713566560397) (lf 112713566560397)) (node (lf 925745) (lf 9002893891570336563214) (lf 925745) (lf 925745))) (node (node (lf 43433863553039) (lf 6420241635954756255760) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299813) (lf 9150548926545760272430) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832804051) (lf 1125991177113255974) (lf 14832804051) (lf 14832804051)) (node (lf 66528440295481) (lf 7748371185964799000602) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691241495) (lf 6641539521041959993372) (lf 3691241495) (lf 3691241495)) (node (lf 16980091061) (lf 8855401037858544992332) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 7453178234893030866952) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056881) (lf 9076680881059448520742) (lf 1056881) (lf 1056881))) (node (node (lf 270367) (lf 9371783745845017919518) (lf 270367) (lf 270367)) (node (lf 13893181575) (lf 76968028717068) (lf 13893181575) (lf 13893181575)) (node (lf 1777825) (lf 9002749775282748817420) (lf 1777825) (lf 1777825)) (lf 3391797))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 3020201997) (lf 8043699245025388494892) (lf 3020201997) (lf 3020201997)) (node (lf 14027448463) (lf 909811792090505242) (lf 14027448463) (lf 14027448463)) (node (lf 68727329415221) (lf 738675003700232214) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6420178585566483398790) (lf 7600977371862391160848) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 8855419039062914973748) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 1107996569813041226) (lf 14564384979) (lf 14564384979)) (node (lf 69827377979507) (lf 9076680874462378754074) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 6107160603) (lf 9297933718055750565916) (lf 6107160603) (lf 6107160603)) (node (lf 12819292319) (lf 9298276019115222040654) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 9224119709167897591816) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 9224480013630762303526) (lf 3178765) (lf 3178765))) (node (node (lf 125906229469349) (lf 9372026940224896368670) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101532535098593320968) (lf 945844441829752844) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16577798375) (lf 9224281840953506480140) (lf 16577798375) (lf 16577798375)) (lf 3195205))) (node (node (node (lf 909811796654784651) (lf 3383707) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 3154436111) (lf 9150666019036560490540) (lf 3154436111) (lf 3154436111)) (node (lf 16174948559) (lf 1157562553523453978) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982748884) (lf 1125990074983677974) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 114908697059465) (lf 6420178589958019465240) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639157) (lf 8855355991966666555450) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 1157562559563251828) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163835) (lf 9224480007033692536858) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1286173) (lf 9372080982320913285148) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 9372063014101892137072) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 6124958620587021942796) (lf 6376054815) (lf 6376054815)) (node (lf 3473689) (lf 9224317903835385970762) (lf 3473689) (lf 3473689))) (node (node (lf 100617059377319) (lf 8855256902879259574312) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 1157515273717448718) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608430249) (lf 945833992576483342) (lf 128108608430249) (lf 128108608430249)) (lf 3391829)))) (node (node (node (node (lf 11074117765) (lf 3260771) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 9150566937645734903848) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448843) (lf 90162369667094) (lf 5436448843) (lf 5436448843)) (node (lf 8523751503) (lf 9076536752677232869390) (lf 8523751503) (lf 8523751503))) (node (node (lf 112710479093893) (lf 6641539514444890226704) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686313) (lf 8855355985369596788782) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 1125990077601628196) (lf 1744981) (lf 1744981)) (node (lf 136905775440055) (lf 1098993765584617494) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14295670917) (lf 7600896311467144855576) (lf 14295670917) (lf 14295670917)) (node (lf 4094124061) (lf 9150666034429723279432) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 693629111150755848) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523833439) (lf 9076743930354720194596) (lf 8523833439) (lf 8523833439))) (node (node (lf 34636696838159) (lf 9150368773764572102686) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111478853765) (lf 1157536164036034568) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194915959185433296928) (lf 7231817308207136849932) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260711))) (node (node (node (lf 1188972293469110281) (lf 3260783) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 163831125229612) (lf 7527091331768779194412) (lf 163831125229612) (lf 163831125229612)) (node (lf 990906280989769924) (lf 141303753916438) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1153054011328954544) (lf 8560199055398266290190) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1216014783430770703) (lf 7600833256674315042832) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622757) (lf 9371927869829187059758) (lf 12416622757) (lf 12416622757)) (node (lf 14564368581) (lf 945863679390810145) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445950812216) (lf 9224110711864247484442) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210760) (lf 7600770212876601507868) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 9150666036628746534988) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 9076491713382424199176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105585) (lf 9002920926362240368678) (lf 2105585) (lf 2105585))) (node (node (lf 1319071) (lf 9298077834343338311710) (lf 1319071) (lf 1319071)) (node (lf 15503909071) (lf 725164211797442572) (lf 15503909071) (lf 15503909071)) (node (lf 2900082) (lf 7453232280287582666764) (lf 2900082) (lf 2900082)) (lf 3440955))) (node (node (node (lf 6198790635083801870468) (lf 3539321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 846773498580074636) (lf 9371864818334892130348) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972559) (lf 945844442769276954) (lf 14966972559) (lf 14966972559)) (node (lf 66528305913909) (lf 945840589646282774) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600842271574581174406) (lf 9372026932528314974224) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639143) (lf 9372080995515052818484) (lf 12416639143) (lf 12416639143)) (node (lf 16577650899) (lf 1044950569250865185) (lf 16577650899) (lf 16577650899)) (node (lf 68727732068411) (lf 9002920919765170602010) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 120407194837147) (lf 8855220867485170778140) (lf 120407194837147) (lf 120407194837147)) (node (lf 516157) (lf 9298239993616737894484) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 7748542312855034740744) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 8560235113882099269700) (lf 3211535) (lf 3211535))) (node (node (lf 125905692565637) (lf 7379472340983537303592) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012101) (lf 1157552656979132428) (lf 15638012101) (lf 15638012101)) (node (lf 16577781927) (lf 9224317869750525509644) (lf 16577781927) (lf 16577781927)) (lf 3408201))) (node (node (node (lf 42334217707533) (lf 6346364587667236257808) (lf 42334217707533) (lf 42334217707533)) (node (lf 96768768655502) (lf 9372080991117006307372) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027432081) (lf 1157516374705487908) (lf 14027432081) (lf 14027432081)) (node (lf 1135041811574325428) (lf 1044926379994693654) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 114910844559501) (lf 8043492068447412797464) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416622761) (lf 9371873833230728282170) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 5682227753418909384712) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 8560036937906308562980) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10478164998020239958042) (lf 7379472335485979164702) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515697) (lf 141300800765985) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 8559928838321111941132) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 9224471026222716846154) (lf 3440925) (lf 3440925))) (node (node (lf 127005875314855) (lf 8855274917277769089064) (lf 127005875314855) (lf 127005875314855)) (node (lf 181425459019851) (lf 882794047180668942) (lf 181425459019851) (lf 181425459019851)) (node (lf 9150666052579048063176) (lf 1125977980355657742) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359063)))) (node (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 9298275998224501112872) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241755211) (lf 141298384551958) (lf 6241755211) (lf 6241755211)) (node (lf 201219084517454) (lf 7748380186566983991310) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 7526974222789667537028) (lf 7600770206279531741200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686377) (lf 8855364992568851546158) (lf 16174686377) (lf 16174686377)) (node (lf 12544200349672429731908) (lf 909818394999078950) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050661371723958) (lf 1108013059601661974) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 116560313385092) (lf 9371927857734559154200) (lf 116560313385092) (lf 116560313385092)) (node (lf 8389107757) (lf 9372062992111659581512) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 945830694041600008) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186634616894) (lf 9224416962136467374116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798358) (lf 7527091324072197799966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125907840311429) (lf 1157540562082611208) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105567) (lf 9002704739286475030540) (lf 2105567) (lf 2105567)) (lf 3457321))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (node (lf 19998916654) (lf 7600896322462261133356) (lf 19998916654) (lf 19998916654)) (node (lf 990904631520952460) (lf 738678859909857306) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8255365235) (lf 8560235084195285319694) (lf 8255365235) (lf 8255365235))) (node (node (lf 87420906365063) (lf 9371720687753653223440) (lf 87420906365063) (lf 87420906365063)) (node (lf 1548469) (lf 9298276001523035996206) (lf 1548469) (lf 1548469)) (node (lf 9003002018649834406084) (lf 1157552660737228868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456473) (lf 8560036932408750424090) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 8855148809891132719132) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 9372062994310682837068) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 7453223270889304653832) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 9002956955159259398182) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 9298086841542593069086) (lf 1351717) (lf 1351717)) (node (lf 126457663258758) (lf 1157515273583230988) (lf 126457663258758) (lf 126457663258758)) (node (lf 15705358564) (lf 9076545758776975998988) (lf 15705358564) (lf 15705358564)) (lf 3375425))) (node (node (node (lf 7379454317793767399558) (lf 3277179) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103365704188044) (lf 9371873825534146887724) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436448841) (lf 1044923634571608090) (lf 5436448841) (lf 5436448841)) (node (lf 13724918087124272185396) (lf 1125984577425457174) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 44531361882121) (lf 6346382606463792283672) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974287311014) (lf 9298077847537477845046) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901719) (lf 1157559258746617938) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 9002956948562189631514) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008776331) (lf 9371783744745506291740) (lf 102815008776331) (lf 102815008776331)) (node (lf 466977) (lf 9298239994716249522262) (lf 466977) (lf 466977)) (node (lf 16980353229) (lf 8560235080896750436360) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 9076843027138708570180) (lf 3375377) (lf 3375377))) (node (node (lf 1026919682362613892) (lf 7379481348182792060968) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638143177) (lf 1125988426924900364) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 9076897039547911536652) (lf 66528037642281) (lf 66528037642281)) (lf 3539273))) (node (node (node (lf 1207006484530167821) (lf 7600743184681767469072) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288719401) (lf 7600896323561772761134) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 909817295487451172) (lf 1728595) (lf 1728595)) (node (lf 66528440377431) (lf 909834881834975254) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 7674638256168252850312) (lf 7527046284777389129752) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622825) (lf 9372026955618059157562) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278219) (lf 8559919828922833928200) (lf 51133398278219) (lf 51133398278219)) (node (lf 1135045110511911098) (lf 7748515306650433257508) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 12684861595) (lf 8043555122140730982430) (lf 12684861595) (lf 12684861595)) (node (lf 2105505) (lf 630578716837249032) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 693631310174011404) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 9224416987425234813010) (lf 3359007) (lf 3359007))) (node (node (lf 1035927981531652230) (lf 7896107275837910876200) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314784459) (lf 945844441963970574) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579047833768) (lf 7453178238191565750286) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539291))))) (node (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 8855364989270316662824) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173398221003) (lf 1157560353694859278) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8389533741) (lf 9224065669270903930894) (lf 8389533741) (lf 8389533741))) (node (node (lf 112710479093899) (lf 7526974222785304559632) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288670225) (lf 7600959373956556062766) (lf 3288670225) (lf 3288670225)) (node (lf 7718264915) (lf 1157540563961659428) (lf 7718264915) (lf 7718264915)) (node (lf 69826975260759) (lf 1126007667169984534) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10537345157) (lf 7379481339386699038744) (lf 10537345157) (lf 10537345157)) (node (lf 12685107355) (lf 8855365006862502707272) (lf 12685107355) (lf 12685107355)) (node (lf 67626072694859) (lf 6051171642093026263048) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 7748542328248197529636) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832345229) (lf 6862972508620426952734) (lf 14832345229) (lf 14832345229)) (node (lf 178125984563269) (lf 88519813021704) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587295) (lf 945832893064855564) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 9224471042715391262824) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3195245) (lf 1171591) (lf 1171591)) (node (lf 6789194545579406164104) (lf 7600842279266732589100) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082885) (lf 111061479538710) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 7453367389375915655182) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 9371657637358869921808) (lf 1171471) (lf 1171471)) (node (lf 1523892) (lf 9150539919346505515054) (lf 1523892) (lf 1523892)) (node (lf 14564368595) (lf 1098969576328445985) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393833) (lf 6125057707475405668378) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30238650343447) (lf 6198817663272125448220) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 8855392030659290234956) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356763) (lf 6051225685288554807304) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056895) (lf 7748515307749944885286) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843104910) (lf 8043618172535514284062) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276964839556) (lf 639588115115261964) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1810593) (lf 7453223273088327909388) (lf 1810593) (lf 1810593)) (lf 3244331))) (node (node (node (lf 110510650499205) (lf 3277175) (lf 110510650499205) (lf 110510650499205)) (node (lf 499757) (lf 9371846803936382615596) (lf 499757) (lf 499757)) (node (lf 5302214671) (lf 882794047985975322) (lf 5302214671) (lf 5302214671)) (node (lf 66528306159701) (lf 9076897040647423164430) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 113811198697611) (lf 7527082309176361648144) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443187381) (lf 9371864822732938641460) (lf 16443187381) (lf 16443187381)) (node (lf 65426781003799) (lf 1044946171204288545) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302006923448) (lf 7748515301152875118618) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107144219) (lf 7600833263271384809500) (lf 6107144219) (lf 6107144219)) (node (lf 12819325087) (lf 9150666037728258162766) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 7453232278088559411208) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 9224416963235979001894) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 9371927861033094037534) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 909815644810723340) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 9224254819355742208012) (lf 16443547813) (lf 16443547813)) (lf 3522881))) (node (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (node (lf 385063) (lf 8855419034664868462636) (lf 385063) (lf 385063)) (node (lf 7583965201) (lf 1107970179386490906) (lf 7583965201) (lf 7583965201)) (node (lf 139104664461493) (lf 1044925280483049494) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 97316511015053) (lf 9371648634557661675544) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639541) (lf 9372026953419035902006) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 1157560359734657128) (lf 14564384981) (lf 14564384981)) (node (lf 13946306040905085960250) (lf 9224416956638909235226) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 981886983952629915) (lf 9371927859933582409756) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 9372026973210245202010) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 639588114377064460) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 8560235117180634153034) (lf 3375385) (lf 3375385))) (node (node (lf 161631296618535) (lf 9297942731852075089960) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595131529) (lf 1157509776159227918) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551554600) (lf 747675606019391502) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342667)))) (node (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 8855401018067335692328) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053962173398212746) (lf 88521021014038) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 200119438671916) (lf 7748371179367729233934) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 95118293082253) (lf 6198817656675055681552) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 9371846805035894243374) (lf 11879702697) (lf 11879702697)) (node (lf 14363033811) (lf 1098968477689872420) (lf 14363033811) (lf 14363033811)) (node (lf 13798732086666477846582) (lf 1107996566926999574) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 12147990661) (lf 9371729699350954491928) (lf 12147990661) (lf 12147990661)) (node (lf 16845856923) (lf 8855401035659521736776) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357961242) (lf 8559928836122088685576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204125884) (lf 9224281854147646013476) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 17044242358287) (lf 7822203200455068467230) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907840344261) (lf 1157516372826439688) (lf 125907840344261) (lf 125907840344261)) (node (lf 729169) (lf 1125976880844029964) (lf 729169) (lf 729169)) (lf 3162407))) (node (node (node (lf 40133852274697) (lf 3162479) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034123400) (lf 9371729710346070769708) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793849485) (lf 134148203487254) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789224625) (lf 9076680867865308987406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 43433863667727) (lf 6715389541134645952528) (lf 43433863667727) (lf 43433863667727)) (node (lf 1387141674337476644) (lf 9371909855430677545006) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 134704470319301) (lf 1157562554328760358) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077785) (lf 8560027925209495666714) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838725143) (lf 6862900449926877265948) (lf 5838725143) (lf 5838725143)) (node (lf 12684992669) (lf 9298122895628379537484) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 7748326140072920563720) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105599) (lf 9224254833649393369126) (lf 2105599) (lf 2105599))) (node (node (lf 270365) (lf 9371846796239801221150) (lf 270365) (lf 270365)) (node (lf 15503909065) (lf 88520081457164) (lf 15503909065) (lf 15503909065)) (node (lf 2105553) (lf 9076536751577721241612) (lf 2105553) (lf 2105553)) (lf 3424565))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094009357) (lf 8855355984270085161004) (lf 4094009357) (lf 4094009357)) (node (lf 14966972619) (lf 909815645750247450) (lf 14966972619) (lf 14966972619)) (node (lf 64329148440629) (lf 747682203089190934) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7600770206283894702214) (lf 9298077826646756917264) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65424767508519) (lf 9150666023434607001652) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 1157560357721391178) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979483) (lf 9224254827052323602458) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738740763) (lf 9371720694350722990108) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 9372062995410194464846) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 7748515291257270468616) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 7748542345840383574084) (lf 3244301) (lf 3244301))) (node (node (lf 125905424130181) (lf 9372080983420424912926) (lf 125905424130181) (lf 125905424130181)) (node (lf 99135754527527676485861384) (lf 945832896219463692) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908967) (lf 8560235083095773691916) (lf 1908967) (lf 1908967)) (lf 3227973))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 9298239971626505338924) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 747687700647411745) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982748852) (lf 882796790993436694) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 114910844559503) (lf 6641539518842936737816) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639145) (lf 9298077849736501100602) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 1157562559697469558) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 7231871364596804927524) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 51129237069837) (lf 6346436652957855711262) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548465) (lf 9372081028500401651824) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 7231763265011608305676) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 9076843030437243453514) (lf 3490073) (lf 3490073))) (node (node (lf 96218610196615) (lf 9150404808059149271080) (lf 96218610196615) (lf 96218610196615)) (node (lf 1486237360290627659) (lf 747686058359308302) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132506789388489) (lf 1044913185855029262) (lf 132506789388489) (lf 132506789388489)) (lf 3424597)))) (node (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 9150666016837537234984) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132458688581) (lf 90170758299670) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523751471) (lf 9224110705267177717774) (lf 8523751471) (lf 8523751471))) (node (node (lf 112711552835717) (lf 6862900443329807499280) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 9298077843139431333934) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 1157562554194542628) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 1108000964973576214) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 98966516727940) (lf 8855274908481676066840) (lf 98966516727940) (lf 98966516727940)) (node (lf 8389107771) (lf 9298239987019668127816) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 738665108095549448) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523833407) (lf 9224317882944665042980) (lf 8523833407) (lf 8523833407))) (node (node (lf 52228882882575) (lf 9297942726354516951070) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907571875973) (lf 945830694041690120) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827037) (lf 7453178237092054122508) (lf 1827037) (lf 1827037)) (lf 3309863))) (node (node (node (lf 1188989886728962057) (lf 3285391) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 163831125229612) (lf 9371765739143089799212) (lf 163831125229612) (lf 163831125229612)) (node (lf 8117504253868195217548) (lf 137449758998550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 9002920913168100835342) (lf 7986913395) (lf 7986913395))) (node (node (lf 87420906365067) (lf 8043555114444149587984) (lf 87420906365067) (lf 87420906365067)) (node (lf 1515701) (lf 9150666020136072118318) (lf 1515701) (lf 1515701)) (node (lf 16443449557) (lf 945863684692525124) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445145505848) (lf 7231871359099246788634) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028833030774792) (lf 7822131141761518780444) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341791) (lf 9298239989218691383372) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 9224065665972369047560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 9076707902657212792870) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 9371864810638310735902) (lf 1319069) (lf 1319069)) (node (lf 14430101639) (lf 1157509776025010188) (lf 14430101639) (lf 14430101639)) (node (lf 1892581) (lf 7748380185467472363532) (lf 1892581) (lf 1892581)) (lf 3506491))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103365905588388) (lf 8043708252224643252268) (lf 103365905588388) (lf 103365905588388)) (node (lf 999913480378728590) (lf 945840592800858138) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727329169461) (lf 1044919782924828694) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842271574514024582) (lf 9298275985030361579536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16577405111) (lf 8855337975369133785142) (lf 16577405111) (lf 16577405111)) (node (lf 16577716439) (lf 1044950570928767058) (lf 16577716439) (lf 16577716439)) (node (lf 68727731871803) (lf 9076707896060143026202) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102814874558603) (lf 9371729701549977747484) (lf 102814874558603) (lf 102814874558603)) (node (lf 516129) (lf 9372026969911710318676) (lf 516129) (lf 516129)) (node (lf 14832804045) (lf 9002920909869565952008) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 9002956971651933814852) (lf 3244303) (lf 3244303))) (node (node (lf 810742502202318980) (lf 7822194198753371848744) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13490495625) (lf 1098966829160628236) (lf 13490495625) (lf 13490495625)) (node (lf 1892519) (lf 9003056020057410568204) (lf 1892519) (lf 1892519)) (lf 3424585))) (node (node (node (lf 42334217805837) (lf 6420151563962208682000) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465417232526) (lf 7896026214343152943150) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948553) (lf 882795691481792545) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040562678857908) (lf 1098969576328445974) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114910844559497) (lf 9371657641756916432920) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622745) (lf 8855419042361449857082) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 6051162634893771505672) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663447770) (lf 9076545771971115532324) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 85837127663781805736280076) (lf 7527046288075924013086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 141302814277665) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 9002650696090946486284) (lf 14967070927) (lf 14967070927)) (node (lf 3473693) (lf 9224480033421971603530) (lf 3473693) (lf 3473693))) (node (node (lf 127004935774343) (lf 9150422822457658785832) (lf 127004935774343) (lf 127004935774343)) (node (lf 120410416455883) (lf 1157532865903755278) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063144) (lf 6051225688587089690638) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359067)))) (node (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 9372062974519473537064) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996941) (lf 107756703195158) (lf 5167996941) (lf 5167996941)) (node (lf 201219084517422) (lf 8560036925811680657422) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 7527046280383705464964) (lf 7822131135164449013776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 9150512897748741242926) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230546) (lf 1157536166049300518) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144050661371592886) (lf 1126027458379579414) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 116560313417860) (lf 9150666008041444212760) (lf 116560313417860) (lf 116560313417860)) (node (lf 8389107741) (lf 9372081006510169096264) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 1044909887320145928) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118619870) (lf 9076897052742051069988) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 86441664369572614550798350) (lf 9371765731446508404766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1026937276964864197) (lf 1157552656710696968) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1826977) (lf 9076491715581447454732) (lf 1826977) (lf 1826977)) (lf 3506473))) (node (node (node (lf 92919001325703) (lf 3178869) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 1157515274522755098) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986896979) (lf 9002956941965119864846) (lf 7986896979) (lf 7986896979))) (node (node (lf 113809185431687) (lf 7379481334988652527632) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443220149) (lf 9372062977818008420398) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 1157559257807093828) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 9002758790178584969242) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2080612379) (lf 9150296715071022415900) (lf 2080612379) (lf 2080612379)) (node (lf 8523341871) (lf 9372081008709192351820) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 7748371176069194350600) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 9076743931454231822374) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 9371873817837565493278) (lf 29140078370853) (lf 29140078370853)) (node (lf 126458200129670) (lf 1157516373094875148) (lf 126458200129670) (lf 126458200129670)) (node (lf 16443580645) (lf 7748515293456293724172) (lf 16443580645) (lf 16443580645)) (lf 3408193))) (node (node (node (lf 7379454317793767399556) (lf 3309947) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846773498580074636) (lf 8855392013067104190508) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965261) (lf 1157552657918656538) (lf 7583965261) (lf 7583965261)) (node (lf 13724936101522781667380) (lf 747687700647411734) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 82209907429036952849072140) (lf 6862891440528599253016) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 9371864823832450269238) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 1157560358258262098) (lf 5973385289) (lf 5973385289)) (node (lf 67627683373115) (lf 9076743924857162055706) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 120409073901723) (lf 7600977378459460927516) (lf 120409073901723) (lf 120409073901723)) (node (lf 401441) (lf 9372026971011221946454) (lf 401441) (lf 401441)) (node (lf 14832738461) (lf 9002956938666584981512) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 9224416979728653418564) (lf 3408145) (lf 3408145))) (node (node (lf 1026919682631049348) (lf 7600842277067709333544) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15638012041) (lf 1157562552583929868) (lf 15638012041) (lf 15638012041)) (node (lf 62129453998121) (lf 9224470992137856385036) (lf 62129453998121) (lf 62129453998121)) (lf 3162443))) (node (node (node (lf 86321394720907) (lf 9371630615761105649680) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719377) (lf 8043618181331607306286) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 1157536165915082788) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440377399) (lf 945863679390810134) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 7674638256168252833928) (lf 7822194189957278826520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622809) (lf 9372062984415078187066) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978123) (lf 9002641686692668473352) (lf 67626206978123) (lf 67626206978123)) (node (lf 1144052309766652090) (lf 8560172045895129923620) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 14832345243) (lf 8855211861385427648542) (lf 14832345243) (lf 14832345243)) (node (lf 9445588753034933305504) (lf 725156514947497992) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 738667307118805004) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 9076897078030818508882) (lf 3408159) (lf 3408159))) (node (node (lf 1384489) (lf 9371846801737359360040) (lf 1384489) (lf 1384489)) (node (lf 120410282221707) (lf 1157540562485264398) (lf 120410282221707) (lf 120410282221707)) (node (lf 9150666052578913616040) (lf 7748326143371455447054) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3318163))))) (node (node (node (node (node (lf 9262121092) (lf 3490145) (lf 9262121092) (lf 9262121092)) (node (lf 57727112224777) (lf 9150512894450206359592) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982156300426) (lf 1125988427059118094) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7583932461) (lf 6125057700878335901710) (lf 7583932461) (lf 7583932461))) (node (node (lf 112711552835723) (lf 7600761199080276983824) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 8855337970971087274030) (lf 7583703081) (lf 7583703081)) (node (lf 12470512453668972429395) (lf 1044925280483049505) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 69826975260727) (lf 945866977925742614) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12147990681) (lf 7600842268271616311320) (lf 12147990681) (lf 12147990681)) (node (lf 16845873339) (lf 9150512912042392404040) (lf 16845873339) (lf 16845873339)) (node (lf 50033349713947) (lf 7231763262812585050120) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 8560199067492894195748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14832607389) (lf 7379481342685233922078) (lf 14832607389) (lf 14832607389)) (node (lf 178126521434181) (lf 141296371154952) (lf 178126521434181) (lf 178126521434181)) (node (lf 778273) (lf 1044912086343401484) (lf 778273) (lf 778273)) (node (lf 3227941) (lf 9224480049914646020200) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 3244397) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 8043564137036567134252) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 141300800765974) (lf 114912724082829) (lf 114912724082829)) (node (lf 925801) (lf 7748515294555805351950) (lf 925801) (lf 925801))) (node (node (lf 25840603766799) (lf 6420223621556246741008) (lf 25840603766799) (lf 25840603766799)) (node (lf 1523894) (lf 9298113871936450363438) (lf 1523894) (lf 1523894)) (node (lf 121510330785989) (lf 1157559255793827878) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393785) (lf 7231862351899992031258) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 47830836387863) (lf 6346391615862070296604) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 9298113888429124780108) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 6125012661583527231496) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 8560172046994641551398) (lf 1056893) (lf 1056893))) (node (node (lf 999903581619609742) (lf 8855274911780210950174) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14430101705) (lf 725157614727577612) (lf 14430101705) (lf 14430101705)) (node (lf 1777873) (lf 7748371178268217606156) (lf 1777873) (lf 1777873)) (lf 3309867))) (node (node (node (lf 92919001325701) (lf 3375481) (lf 92919001325701) (lf 92919001325701)) (node (lf 368653) (lf 7600977387255553949740) (lf 368653) (lf 368653)) (node (lf 14027448523) (lf 882790198017556506) (lf 14027448523) (lf 14027448523)) (node (lf 66528306159669) (lf 9224470993237368012814) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 113810124955783) (lf 9371765723749927010320) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058213) (lf 8855364995867386429492) (lf 12685058213) (lf 12685058213)) (node (lf 65427317907479) (lf 1157552661139882058) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854496202495295672) (lf 8560172040397571784730) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 9298239990318203011150) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 7748380183268449107976) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9076897053841562697766) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 9150666011339979096094) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098593321028) (lf 1157536164304470028) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15369543845) (lf 7748542315054057996300) (lf 15369543845) (lf 15369543845)) (lf 3547567))) (node (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 516143) (lf 9298140892434703007788) (lf 516143) (lf 516143)) (node (lf 14027448525) (lf 1157560354500165658) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 1098968476816801814) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059469) (lf 6198817661073102192664) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639529) (lf 9372062982216054931510) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 1157562558757945448) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140459) (lf 9076897047244492931098) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 981886983818403978) (lf 9150666010240467468316) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564833) (lf 9372081016405773746266) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 5682236762817187397644) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 9002956974950468698186) (lf 3408153) (lf 3408153))) (node (node (lf 161631833489447) (lf 9371729708147047514152) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262142083443753096) (lf 738668406630522894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 882783596853772302) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3277139)))) (node (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678565896) (lf 9150548923247225389096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 84671052595222) (lf 1679437) (lf 1679437)) (node (lf 200118633070636) (lf 8560027918612425900046) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 112710479126669) (lf 6346391609265000529936) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702673) (lf 7600977388355065577518) (lf 11879702673) (lf 11879702673)) (node (lf 14631469267) (lf 1157559255659610148) (lf 14631469267) (lf 14631469267)) (node (lf 13798705064518622036022) (lf 1126010965704917014) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14295474309) (lf 7527091320773662916632) (lf 14295474309) (lf 14295474309)) (node (lf 1126004373065261210) (lf 9150548940839411433544) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 9002650693891923230728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 8560235096289913225252) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870927) (lf 8043564129339985739806) (lf 34636696870927) (lf 34636696870927)) (node (lf 112713432342661) (lf 1157532865501102088) (lf 112713432342661) (lf 112713432342661)) (node (lf 729121) (lf 6051225687487578062860) (lf 729121) (lf 729121)) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034107016) (lf 7527082324569524437036) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724033677) (lf 134151224066070) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753663492304) (lf 9224254820455253835790) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1215997190170869775) (lf 6862963493724590800912) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1387172460931514421) (lf 8855419035764380090414) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14295916741) (lf 909834887673495620) (lf 14295916741) (lf 14295916741)) (node (lf 66528306077753) (lf 9002749782979330211866) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945346057) (lf 7379409283991684235292) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091053) (lf 8855419052257054507084) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 8559982879317617229832) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105597) (lf 7748542329347709157414) (lf 2105597) (lf 2105597))) (node (node (lf 270361) (lf 7600977379558972555294) (lf 270361) (lf 270361)) (node (lf 14430052487) (lf 141296639590412) (lf 14430052487) (lf 14430052487)) (node (lf 1712289) (lf 9224110704167666089996) (lf 1712289) (lf 1712289)) (lf 3506485))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197967) (lf 1157536165243994138) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867093) (lf 882790193923571734) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842263877932630150) (lf 9371864802941729341456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65425170161703) (lf 9298239976024551850036) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577667287) (lf 1126010968322555978) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979451) (lf 7748542322750639390746) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6107389979) (lf 7527055294175667142684) (lf 6107389979) (lf 6107389979)) (node (lf 12819226783) (lf 9372081009808703979598) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 8560172030501967134728) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 9076707919149887209540) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 6420241649148895789096) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399365) (lf 1157540562351046668) (lf 14027399365) (lf 14027399365)) (node (lf 15638257831) (lf 9002956940865608237068) (lf 15638257831) (lf 15638257831)) (lf 3293509))) (node (node (node (lf 24740957921293) (lf 5756068777307456864272) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697969049742) (lf 9372026947921477763116) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432137) (lf 747687708901818404) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982617780) (lf 909818389160312854) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 97316510998665) (lf 6862900447727854010392) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639129) (lf 8043708259921224646714) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 5239505895649074839560) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791643) (lf 7453232293481722200100) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10478020867438799962124) (lf 6641602572536254922782) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548449) (lf 9372081032898448162936) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 7453124193896525578252) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 9224416983027188301898) (lf 3375389) (lf 3375389))) (node (node (lf 127005338443943) (lf 9371765736944066543656) (lf 127005338443943) (lf 127005338443943)) (node (lf 181424653697099) (lf 1157516373229092878) (lf 181424653697099) (lf 181424653697099)) (node (lf 128108474212521) (lf 1098956382188781582) (lf 128108474212521) (lf 128108474212521)) (lf 3473749)))) (node (node (node (node (lf 1351813) (lf 3342691) (lf 1351813) (lf 1351813)) (node (lf 97318121824393) (lf 9298239969427482083368) (lf 97318121824393) (lf 97318121824393)) (node (lf 5167996997) (lf 141298250317846) (lf 5167996997) (lf 5167996997)) (node (lf 7583948847) (lf 7231871352502177021966) (lf 7583948847) (lf 7583948847))) (node (node (lf 112711552966797) (lf 7379409277394614468624) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 9371864819434403758126) (lf 16174686381) (lf 16174686381)) (node (lf 64327403610181) (lf 882796790993436705) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310192311) (lf 1126015363751493654) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116558702772356) (lf 9298077831044803428376) (lf 116558702772356) (lf 116558702772356)) (node (lf 8389107765) (lf 9372026963314640552008) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 882780298318888968) (lf 138003542139083) (lf 138003542139083)) (node (lf 8523800671) (lf 9003056033251550101540) (lf 8523800671) (lf 8523800671))) (node (node (lf 52231030431767) (lf 9371729702649489375262) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377247941) (lf 945844441561317384) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827033) (lf 7748326142271943819276) (lf 1827033) (lf 1827033)) (lf 3326247))) (node (node (node (lf 84122371432583) (lf 3309935) (lf 84122371432583) (lf 84122371432583)) (node (lf 19998818348) (lf 7379535393577343860780) (lf 19998818348) (lf 19998818348)) (node (lf 936861435992506508) (lf 141304022384662) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8255348851) (lf 9076707889463073259534) (lf 8255348851) (lf 8255348851))) (node (node (lf 96216999387275) (lf 8855211853688846254096) (lf 96216999387275) (lf 96216999387275)) (node (lf 16443187381) (lf 9298239972726016966702) (lf 16443187381) (lf 16443187381)) (node (lf 14832804037) (lf 945863682545041476) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955257345633878072) (lf 7453232287984164061210) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416393353) (lf 7895918118056491204636) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 9372026965513663807564) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 6125057697579801018376) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3219847) (lf 9224281855247157641254) (lf 3219847) (lf 3219847))) (node (node (lf 1319065) (lf 8043708244528061857822) (lf 1319065) (lf 1319065)) (node (lf 126458200178888) (lf 738667307118895116) (lf 126458200178888) (lf 126458200178888)) (node (lf 1925349) (lf 8560036924712169029644) (lf 1925349) (lf 1925349)) (lf 3522875))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96768634421388) (lf 8855364991469339918380) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465225) (lf 1157540563290570778) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250681428) (lf 1098962979258581014) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1187857) (lf 9372080975723843518480) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 9150485880549023481910) (lf 12819292327) (lf 12819292327)) (node (lf 1108007568621101266) (lf 1157552661676752978) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827243696219) (lf 9224281848650087874586) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 120407060603019) (lf 9371765730346996776988) (lf 120407060603019) (lf 120407060603019)) (node (lf 499761) (lf 9372081013107238862932) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 9076707886164538376200) (lf 16980353237) (lf 16980353237)) (node (lf 3293455) (lf 9076743947946906239044) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682631073957) (lf 8043555127638289121320) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15638077641) (lf 1157559254048997388) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 9076842996352382992396) (lf 1908841) (lf 1908841)) (lf 3457353))) (node (node (node (lf 1206988891270283277) (lf 6862873421732043227152) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 855780697969049742) (lf 9150404811357684154414) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 882795697723179044) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 1107976775717404694) (lf 2023543) (lf 2023543))) (node (node (lf 7674566190327676371080) (lf 6420223625954293252120) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622837) (lf 9298140900131284402234) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 6124949611188743929864) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663447738) (lf 9224119724561060380708) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 10478164998020239958028) (lf 7600833264370896437278) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 141303619682337) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 9076437672385918910476) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 9003056058540317540434) (lf 3490077) (lf 3490077))) (node (node (lf 1035923583082487942) (lf 9371783751342576058408) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129206509478091) (lf 909815644944941070) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855486620552901755048) (lf 6125012664882062114830) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391835)))) (node (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 9372080988917983051816) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436448837) (lf 107762944606230) (lf 5436448837) (lf 5436448837)) (node (lf 201218144714798) (lf 9002758783581515202574) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 7527046286980976582794) (lf 8043492064049366286352) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550856885) (lf 9298086850338686091310) (lf 12550856885) (lf 12550856885)) (node (lf 12544308438262711230532) (lf 1157540564095877158) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1117028512710705334) (lf 1108019656671526934) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2080579607) (lf 9372026936926361485336) (lf 2080579607) (lf 2080579607)) (node (lf 12685107381) (lf 8043708269816829296716) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1098953083653898248) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061709118423230) (lf 9224471005331995918372) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 122606218076303) (lf 7379535385880762466334) (lf 122606218076303) (lf 122606218076303)) (node (lf 954875284611965060) (lf 1157559253780561928) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810649) (lf 9224065668171392303116) (lf 1810649) (lf 1810649)) (lf 3522857))) (node (node (node (lf 110511187370119) (lf 3277173) (lf 110511187370119) (lf 110511187370119)) (node (lf 401453) (lf 9297996777246626889772) (lf 401453) (lf 401453)) (node (lf 1695823) (lf 747686059164614682) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 9076743918260092289038) (lf 8255332435) (lf 8255332435))) (node (node (lf 113811198713999) (lf 7527055287578597376016) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482917) (lf 9372080992216517935150) (lf 1482917) (lf 1482917)) (node (lf 65426915254355) (lf 1157560357318737988) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641238713) (lf 9076545766473557393434) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 32437673631771) (lf 9297870667660967264284) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 8855392031758801862734) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 9076536749378697986056) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 9224317884044176670758) (lf 3416479) (lf 3416479))) (node (node (lf 160531650773029) (lf 9371900839435329765406) (lf 160531650773029) (lf 160531650773029)) (node (lf 126458200178822) (lf 882782497342234636) (lf 126458200178822) (lf 126458200178822)) (node (lf 15638241477) (lf 8560172032700990390284) (lf 15638241477) (lf 15638241477)) (lf 3440961))) (node (node (node (lf 9597722763) (lf 3342715) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 9298113870836938735660) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 1157559254988521498) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 882795691481792534) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849072136) (lf 7526974227183351070744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 9371900852629469298742) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 1126015366369067090) (lf 8120901717) (lf 8120901717)) (node (lf 13946306041455445950554) (lf 9224317877447106904090) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 120409073868939) (lf 8855355975473992138780) (lf 120409073868939) (lf 120409073868939)) (node (lf 96718788214909369626001440) (lf 9372081014206750490710) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 9076743914961557405704) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 9076897070334237114436) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 7895990182247599030312) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 88520215674894) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 9224479999337111142412) (lf 66527500509225) (lf 66527500509225)) (lf 3195211))) (node (node (node (lf 95117487743115) (lf 5829873768000938803216) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288703017) (lf 8855274920576303972398) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 945846087204503585) (lf 6107603027) (lf 6107603027)) (node (lf 69827109511255) (lf 1044942872669356054) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 221207) (lf 7895981166252251250712) (lf 221207) (lf 221207)) (node (lf 1531963) (lf 8855355999663247949896) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 9076428662987640897544) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 9002893903664964468772) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 9297933719155262193694) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 630578723279699976) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 747674506507763724) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 9224471030620763357266) (lf 3490079) (lf 3490079))) (node (node (lf 22542605918217) (lf 8855355982071061905448) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 1157552657113350158) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 8559982882616152113166) (lf 16846250187) (lf 16846250187)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p37516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb2833c5c7086506860d981a0a0cb13b4237838b07cd418e0138006a0c30454804905f89e2416a82ec2bf02293fe61f78ff9047113d60db84f50271416e0db8138a0b306cc1a281a08ea71d4c42b87de90bb1ff442e50138b66404c0f25057863a415a3aac8430ea91ec643587b0a0af1c9c2a5835f02ee1ef482ac8630ee1414e393872b0c194146257848ea09f210c42c504d8b261fd443587fea0970f4c1db50498b8a16ea823c7a11047215441150459ff20fc2821c7a10e6a208c30850418e6a208c305503f8592077281ec7330e5e1cb45a78615168d40ee3978a2b15292a5e399872f0e5a2afc55c8603152d40e631b85b293eb0de41b4827093e70de41b8801b002a09724f8c7330e6227d44f885d913e53ede40887398e723eda81bc25f047540d6131823aa0670074066503183ca40be0e0902da00a1e32814c05f20153e3639987311f191cf639e87a8a04f1ea41c2873d0fa140861f98fe39ff208ea7efc73d0f2d3f2e42b87529f8f003c0034fa3802e001a7d0c7330e6217742ef8ae29f1b17742ef8b589547003c7e149cf9fbe16ca39dc8430fc11cde397872d1f961bd47e5872f0e5a1cec4e79021204e1cdc37b478b8e7a1e2a39bc2ff1546077c7c6836906f209c439983750e6e16f42e28cd7044e3214313820113c11cde0ef8f8d04761e8c39b878f0e621cb47d18fe30d352a8e0ef836906f209c417f85a30b3614c439985a91f8e12ec7d085c104ca040c62f8c4918ba12543138aa29f43077c1b4837904e23e841b8837904aa099451590292057090c64750298e661cb48148a2c9f8f16f42e2810306e20de412a837503be089c3998c3d1f8e3172814ca290c26288c1fa8a24a04f273c7e585baa0433f2c81089cf0b7540867e5873b139e4084397872d0dee0bfc2df85c3204e338c7d0c6391f41409e2e3837106f209540ef836904e216fc1ba837903be171c11387330e62189c1328ab513c228ac2ef8a93071a2a1a810c1df0e660de41ba83710b76171c2df8c85044e095466b8fc78402090c31389d8939f1cec7e581df0e5e1cb41bc83690b6a1bdc17f82711f8e09947c887a50e7220447e48cdb2042273c66b50218b963e8a7e3cfcb0e5e1cb437b85b50e623f1c81050258486070c811d0050f41408680f86390206317a80fc2ff1f41407608980068fd31ff43f4501b8b66204c3f3c8350fcd40661e985f2a02f099411b50158b66404e3c78857101d404610081c0a01f09ac0f4500d99d2125465f473b9f961cbc39685270e761bda805c015000d402600b811ca00f12b4335500590aa1e0a3a5c8550e95400e4f283f09fe73e6c3f04fdb8e621cbc258866a9fb3038c00e8aa580be033a39dcaa505fe13e439d4fd78d122af239dc73b10221ce43d28f908e77174439d49cf8c4e3f5a39dc5b5139e3ff40ef836906f209c42da85cd06f20dc41328f911fb23f6c3d3873b0fc60fc41f98445082e28ac7dd8259197a3fcc6004ffd8e621cbc160866c9fbf20547eecff707e5273e2da81df06d20de413882651f221e9439c88111fba3f6c2e58ffb139d3f767c887a70e761f8c132837106f209540ef836904e20fc4515c7330e5e3f7c5154fd590223eea552c36903be0de413882ff09f216b42d185bb154a17042df84331fba3ff41b8837904aa1ccc3978fd518f9400620b83f11fff3fac1c24ffd9f222a9c7fcc7a71fef1ff43f14fdd86e20de412a87330e5e31e47eac2651fa92a960ef836906f209c427c8fd31fee09947c887a50f4e1ce439d88110fc63fec5538ff90b862a947ee4ffb98fa08046634ff998f2080465d4ff789f217142e382651f221e943d387390e7620443f18aa5199232f4553c41707e12a96398872f0e5a3eec5528abb0b663f64322869909122a9a552c7310e5a3fdc2d98fd90c921a642448aa49fef190c2d94fd78e661cc43978fd693cb1f8c2d9873b1029273e0ef836906f209c4399872f06ea0dc412a822704ca27844f28605139d3f76647820119c53f2e397872d0bfe3f2c7ee86f89feb3f8c1534ff3802a3fc602f8fef804a001a7f6c3f107123fae3ee8fe190aa1f227eecfdd03be0da41bc82711fc13fa6398872d09a61a627f3c05f01c6033a7f0c4f91fc20a9a7f2c1fd03c93f861328fe10e6e1e3c7f1c2cb03d13f863d187df046e0fc47efc7330e5e181c3048ab69fbb313c07f8c269fb7333439987310e5e16b42d1837906e23eec664866b0cda12b421982c118fa09547eac243144628ae515860314513f2e2db82ff06d216e439687311f621a6c0ef837904e21ccc7e582651f223f4c3d187a503fa1cdc39c85f50f1e20447ec8fd503d13f6639987310e5e33a467286271faf16cc55a8643156d3f561688fbb18613f4e1328f911fa31e8c39b878f03c93f3e399872d155e2acc30983f29f9b0b440f34fcb8b6e3f26398872f1f8f0b0c3364fc58012017c7e1c01d000d3f0602f80069f7f105c1c44fbd8486070a7ddc6350b653ee67ca823a9f6f1e9411c4fb58b663e7411d4fb390861e927d8c2cb05fe3e627d7c7a51f5b18d47d5c7391f5320442d94fa7848e10745254fa58c0e18245b14fa399b6337431a8fa19f223e7e2d98f9d8f4a3e6e42188109f3309947cbcf9103d23e563d18f9390ae1e3a7c8c26504753e3e16c85d30d353e361328c9e9f170de41ba81eb044d) (ReplayFast.packedGroup 6 0x89c116800d1f8504ce399872f0e5a2ba45728a350e5a1ccc572872f15d204cc87441918e821da409a41338e5a1cc4573819112220ba40d7867515b213843998ae508c226744f7806d012e02444ab88c70512439c3ae875f0ec21cfc3a087430ee21da43e08805032e04ca4f7c99d0e5a1cc4573872f15d22b743288ac103222444174873315ca19d456c85d909c211842d685a306f20dc421e825d06fe06ec0e283cd13de1f6c143820f0f3f1d1c3cf4add8e5a1cc4573819112220ba43998ae50cea2b642ec84e108c21cbc57487230b5a168c35b8603109e2b743a187d7133a0f3456f837f087926763968191122219d456c8029005a437c4634191933a1cb43998ae50e622b9c33a8ad90bb213843978ae90e460de41b890eb219a042c0848ac112ae0c5c17286b70322212412e873f03764292866c99d0e5a1cc4573872f219a2ba2875c72d0e662b943978a3515d14336328810b158128d63028a3495bf01b4396873315ca1cc4573867515b2176427084610e460ba435b884b0e8206440d7875f12ae0234463828901c10646036872d0e662b943988ae70cea2b642ec84e10e5e2ba40c88603118e024456e499d8e5a1ccc572873115ce19d456c85d90e5e2ba456f864f133a00641d190790b86338a4cec72f0e5a2ba43988ae715be1ccc572867515b217642d685a90b460dd43018add086610f4031806d0c0a28d40488095012e231c4ab899d05ce0ba44f78911000e00f482d46758e5a1ccc572872f15d219d487450718e621cbc2e1866a8ceb1cb43998ae50cea27bc83880290e5e2ba42d483750c0a28d486f88c7005643da831c5bd0e621cbc3354ae18022001a33ad07100521cb43988ae70e662b943978ae90b5a16a42d183750c0a43e451a90df118e19d4219843d07ce018c0368095012e175c4ab8ae103221944560906321552b86396873115ce136c57083af000d0646397872d15d20c742a5873315ca119414481b10e622b9c391837b03212676397872d15d20c742a5873315ca119414481b10e622b9c391837b0c9e137c0c8c6b71092212c39f87410ee21d7c401817501ba164c09d8191014a42a44ce46758e5a1cbc57490f90e622b9c391837f07162b7c32784df0a8a19d42eb86b710921cfc3f5849e8ceb1cbc3968ae907162b7c3988ae70c9e0e343998ae520e200a43028a3506f20dd411781c50cea189c67150718e5a1cc4573873315ca1cbc57485ad0b520de41ba90eb0bae176c4f7907107ce08bc30286030b8e28d456e81c507162b0433a8651173d41c6396873315ca1cbc57490e90e5a1ccc572873115ce43ac2ed89ef009e231c02889110092010487890ef0b5a168c1bd837121f610f421c838b071a41c48668a3500de255c87fc18921fb01a400350718e5e1cb4574873115ce2b7c327873315ca0de41b88bd70c0a19d48388a34a1f71cb43998ae508ca1cc457384e3035e01b4070875d0ebe1d8439f87410e861dc43b487c1100a04cc0cb895721e7021400341978e5e1cb457487230b360dec1b4854b063a164c0ba835f032e04ec0d1899ca1d71cb43998ae50e5e2ba42d685a30c0a180c51a8add21f243cc875843d00da024404b88c712ae06c4144854b063a439c3ae873f0ee205da87cc72d0e622b9c2d4837505d243c487bd05b122143d60438006a1e71cb43988ae715be1cbc574864f21e62e745cf85bd0cd543ce396873115ce2b7c26f872f15d2193c39186b7109e1d0c3cd884b0e821d7c3998ae50c062b743028a350b5a168c1bc837121de439c21e825d071a0f940dd8ce3041e19d40e289eea1cf01b404888c70362439a878c2e705d227bc0288910a1df0a1c14489ef009e231a876c5a906ea416a875c72d0e662b943978ae9071643a63018adca1cf119407050e59092438e4318860a1c33e7c11c50df8b5a0dec1bc809101f9437632784df0a8a1adc24e90831091436686c8388a1b71cd43c181c2a1b31f443c581c2a1af40b40f350d58f12434e3fe87ce8bd717ac2dd50d18baa16ea867c0a504e94336396873115ce1ccc57285d915b2176c4f7805120e6046a865c5b71ff90abe43287410f5a0aba864c4b90cd5431e0a386d518d543162a58176a18716cc3e488551019430618682a6a17f18ec2d950bd8b8a3ff285dc06502d142e61868160a16f018400350b58b5a16a400a800907cd42ce397872d0dea14ac39b50b186f20da4013802504dd42be0328006a15b154c0ab818882b70d140ad81a4a1570a4c0e282248ac31ca426d85610b2542a61b4859b0349429e0aa80068fff018404e453b8e4a14ec36d85930e3621a43ff509d836a154c84e50a58f560ac2851c1b506460d041be50a18b82076a84fc28b04b142762ba85b0a12f15d484e909697872f045e1837c8c671ccc319509d8a9a153c1d2509b8f7a0d7a7cec5b31f3a08da84cc6270c3d425e23483d10b6142560348454a127089411785cf03f542461d58006a11f18042dd508d80c20262845c747101542263a0884aa10f164c3b88863100142160da855d012e0622841c8630fd5201e3a288070b2521a64358868a103009c116507f89e61b1283ecc7918ee0df283dc59f07cd41e62df83a2a0ef0c2c16b82a6a0eb2eec5dc837ca0e70a4c1939071838a094a837cc93192a0df2836c1b720b616a41be506b82ee0ac43b99069909a)) (q (ReplayFast.packedGroup 6 0x44404b808f15a229bc46986510502009485489cb0f7e1adc2eb8191005a00ac58b8041143106460d781908f7f06bc42588510e821d143af87bf0eda03741af81930261063e012818e90c32d540888ad0831f1cb4399820b123e166c1bd8369034e272c0c78861024e415c5ae4c278b5a168c8668fdb0b8610ca430c72d0e621ccc5b5820b123e0ba427181af00da1cbc5b687230b46166c6138131207e1d9c320873f0ee22184865870312d21b240bc85351822142c5b2418f8e5a1ccc2cd836906f6069c4e5873116d6082c48f82e909c606bc3978b6d0e463fcc215911f16ba049c5f081310ece1da439f8741222e1efc4b48179012e023c6088a6f11a6063c140835ea23f1cb4399859b06d20dec0d389cb0416415c48f47f18e8a1fc282bc7330e5a16b41bd8379076a00841d78b4901f62c5c469802d01522e0a7f9c72d0e66166c1b4837b034e272c002820b123e1cc41bc83751fe640fc0938b5d076a10242db85b90042009c1d7906b0be608b281fc72d0e621ccc5b5820b123e0ba427181af00da1cbc5b68c310262193c328876716aa2b4439f81110ee2432c4b447bd8b8217ca3ccc72f0e5a1ccc5b6873116d6193c3288b5502162b42105c37906ea0dc41b4906d001201b4399872d0e5e2db43988b6b0416001c01e803f221a00dc00e8a190bf627f44e588d305ce2dd46158bff050a064c0c6905718ba05e44b4433b8a661b24381420b86f61cbc396873316da166c1b4805f034e272c105827d92d20214041903f119d082e0d5805f005201b4397872d0e662db43988b6b0e460de41b4854b063a432c3b8873f0f321ef413e8a6f223e2864173827f06be0cec19c8335157204cc57d826f03be0a7c10581bd15a1447e396873300a2012c58b88d30502447a13ec72f0e5a1ccc5b6854b035601b486587710e7e1d7402f802906f20dc41b4807f010e234c467845f01c209f41428ab9143209bc1098254a23f1ccc3968463035a1d742d4837501c200a4016911da0b6247a88dc1ad0282159c8438174a2331ccc39685ad0b460dec1bc8371086a0ff4033806907f22d9407c818921522d244698969139602a40a08be4a22f16b42d18771219601b421e511584ca328a889c265193143a62ee90e8a1970c740bb49fd8e661cb44fe85d9219527f6399872d13fa2c5a572c5db15c944462c980dd0e86201287fc5a306f60dc487f8116a21f124c08b47438e861d82886c5a90b360dec1ba836920b600740d347478e8e1fea885c86b0ef5442605c80068e6b1e0c39a9107901a16ca882c083000d440e00c83a4a20304d44ab8176a1f7215c42050f985961a4287bc06121514336398872f0586433446785fd20c543362e2866ca0c71ccc397872d20c643345b650f1802243b60318006a1cf03f446950cb8bbe2862862c5c503b53fce59b80211fe6431487590e7119e0de41ba90ed045e08b40fa90cb209143be65f8417199943b62d685a907ce180c83549fd8bb627f2875c7310e5e0424083866ea1d300bc5ce4ff39fe64312873c72f0e5a16b42d4837b06f20dd401280fb20b6235c4918ff30e5e1cb43988b6f0e662db42d685a907ce2c742ec802d1739437e398872f0e5a2dbc3418b5ea1ab164c35b9089100543363038a72a18b00041618115004243b2852c2db0545418e399872d20c541c61bc837506e20da400f906ca0d71ccc39885fb0e5a2dac48f8a19162e177c0188b9ca0c7180c81fc60914dd3fce2de87310e5e418c088866c966f12e483848cf919e1cb43998b370e5e2cf430285fd14a53f0e1c48b3ba1aa0702594c7330e62173c10f85f496071d1c3b14ae580562e72562c375045e089c00f8a038012001a4b1c18d17fd233e15f87310e5a2cec3998b37119e280c2ed8add00261cbc59e8ac503b619442e285c119c5233e0dd872d0e622cec3978b3d0e662cdc39188cf160613842ec860514a607145628651062e0b9435b90a510912466398872f0cd9233e396872f167a1ccc59b8fc30e5a258c0288919009e233c3988b3b0e5e2cf43288ff292c72b74009872d0e622cec3978b3d12c619443278ac51652071408889b58b5a0dec1bc80a30142017c07d496395ba004c03681bb0e621cb459d872f167a16b41bd8379136a233c07d805f15ca258c050854b063a071456282e5035a41aa572cadd0e5a1cbc59e8733166e02345724ae78b8a40fa4dac72d0e5e2cf43998b3715ce1ccc3968b3708ca0a240d88add00da06ec3988b3b0e5e2cf43918ac5062e0b947f9891905621eac3d6873f0e821d743de877301ba0d7c4da90c512c526d605287310e5e1cb41bd8179021242a433789b5031e317a852c73f21493fce398872d1676138c172872f167a0c5c3998b3708ca0a240d88add00da06ec391859b06f60da415887ab0e7e1d743b387bd01ba04c41af80a50326069c4da404186f20dd402090809f872b14573c1c515cb18145294adf8b821ccc39885cf042a17d256ec37106f21cb43998b370e5e2cf4302825914a52b6637b8ce6958316cc7f983ee946b42f412949ef80ca008c003499d870a43540df419181c206443af49578ee2218c3b341cf86f20dc44ab81cf001209724abc37906e2001c2fe81c500ae01fc12c45fd86f20dc412a45fb8bfa16d42fd491190761f5a463c013000d1f0600d8675801e08ba0cbc37906ea) (q (ReplayFast.packedGroup 6 0x1cc45b585ad06f60de41ba837106d209f407e906d11a6247c06d88cf00e22e040158a19219a2f5c3288ad120e6418a06dc5ad031e036c2d1843884fb1cbc396873316da0c742a5873116d600a439f8b550e8a1d0448f84e304f91dce627841d17691d063a280db0e5e1cb43998b6d063a152c0d6818f0e622dac2d685a306f20dc40858ad102e61dcc3a087ad0fd606ec12e87aa8e8b036c0c787330e5a16b42d1859b06f60da409d81a3139604fc0a08afb16ca14c43df891f0f32309c2578bd7197a332421a8419119d1cfe06d872f0e5a1ccc5b6831d0a961cc45b587230b46166c1bd83690c9e137c39f813b0346272c0a08b650a6a14c4364847b0e0621943a087ed09391cfe39687310e662dac26f872f16da193c06d831d0a9606b40c785ad0b4605cc3b987410fda127c1bf8435119e43342118bd684fb06b4174813512ae05ca06dc72d0e621ccc5b5874516aa137c3978b6d0c9e09f406d806902760c742a581ad02d61c8c0058173000e045c3b8803d007e1cfc50c89fd10920b9c35b474584fa036c399872d0e8a2d942948069031e16b42d485a30ece12ec21e90cc8ecf003c22cc021000d09f6399872d01b604ec22c827d16a9116639687310e662dac1bc836906e20dd4836891f05d2138c2d6837b031e03f4469872f16da0c742a581ad0e4616a4327845902e61cfc3b9876710921d0409a86b70fda00b42eb849f162e0dfc1f3427d8e5a1ccc1bc836906e20dd4836891f0b5a0dec0c780fd11a6036c034827d000e2cdc5ae802b06ae28625aec72d0e6616b41bc837b031e03f40c888d2966f1cb4399837906d20dc41ba906d123e16b41bd818f01fa234c1ab906a84fb1cb4399837906d20dc41ba827d20da247c2d6837b031e03f446980db0e8a2d942948b37162e00b40808b9a8f931f241c44b378e621cbc2d685a90b460e4c1f384bb022616f4336474589f2036c034816b02c6063c2d685a30e8a001c00b8019087a43723a2c59b06d20dec01281a68677006400340db831e1ccc396859b06f60da40d189cb06762d940a08567176a1d1448f872d0e621ccc5b582e909c61cbc5b6831d0a9606b40c787230b5a0dec1bc81730ee21cfc3b38801026a164c01480db21cd1d16396873306d2166c1bd81a3139605040c785ad0b461e6462f90cd166e10f219dc72f0e5a1ccc5b6831d0a9606b40c785ad0b4642ac5ae891f0f3205cc62f8777219a1d14433833b08792d7613e872d0e660da42cd837b0346047c4e547bf8e5a1ccc1b4859b04fa0dec0d189cb0e5e2db43988b6b0e4616a42d184e305d2049c0928b5d0266122426b85330cee1b2488d86510f7d446e18e854b0e06439435950dd86e20de41299056a15703fc13e433b863a152c39185a30b3619042e19007067509f60c78baf0e5a1ccc0c7837106f209f412e8a6f0496305a7c7c5c707452d262d685a306f20dc40348b2984b21eae21c905684fb06ec13e873f0f561cbc396873316da0c743988b6b0fd60afc5684add80ce001a3f5c65105ca0ac222cc72d0e6616b41bc837b031e03f446987eb0ee21cbc5b6854b035a1cc45b585a30c9e137c865849f00e20dfc21e8adc84fb1cb439981ad0e622dac3b3827d123e138c174813084fb1cb4399827d15a21e641618c3084fb1cbc396873316da1cc45b586510552063c2d685a3186219bc866820b897210f20c7c7330e5a082c3978b6d08b200440c7800704fa05ac08a4ab998ba1a9463349b58e621cb47c7445f85b21a6a22cc4590022063c39687310e662dac105891f05d2138c0d7806d0e5e2db415f911f000e017c4da81350ece1da439f87410ee21d7c8658969010601f40428a6f11a6233c140845f01c126d6399872d0b5a0dec1bc8375005208bc07d8a190056234a22cc0111572063c39687310e662dac105891f05d2138c036872f16da16b42d185d715be0b0c88f800700c2018c5948b55022211644b485bf063a17f42199101005226d2594c72f0e5a1ccc5b6873116d61c8c2d1859b0c9e437462f8cc908f6141c2988b6488b31cc43998ab90b9e17cc59483d30e5a16b41bc837b0022063c161800700be03ec469911f2156272c5b5820b123e0ba427181af00da1cbc5b687230b52168c08884bb12d20c7486587710e7e1d9c098812716ba0e9c2448b4916ca116488d479b8ed620ec3cd5101835e440288fc72f0e5a1ccc5b6854b0a8a25a40888b54a22f1cc4396869aa00f1cc43979006a1ef16b41bd8379017e03ea855c18f15c23fce1bd805f21ed2ae60c78011000e1ccc396837b06f20da402f80611fe609bc8548ab91396029c469808100fe415e83188cea07f329c64781ff173d3fce397872d0e662db42d1859b06e20da402f806100c62fbc39b830f0a6a302457d86d516c93f6e2df85f2909709bc55c47bf853e2b421abc00500021ccc39687310b360dec1bc837506d2009401381a7045a08944e585cd0b82415c2f98b5d2122049c5a480a917c1064600280010e661cb42cd837b06d242440128b491706069c05489ca831f1cb4398873316d6082c48f82e909c601b43978b6d06ea0dc40c78357063a0c5c18d896915a229bc0bc9085011a233c469845f032200a40158a19004e42aa0c7c72d0e621ccc5b5820b123e0ba4271806d0e5e2db4391837b031e16242a585450a9225a45aa88cf02f2) (ReplayFast.packedGroup 6 0x235a126c7310e6617342f985bf146a1cbc39683bb077a17ec06d8b1d08c22dbc27085d907961f5c41d876b0fb220243e1810f06f616a42cd837506d2069c4e681ab08ba134c1268b9f02722e8449186a702690936397872d0b360da41bd81a7139a06ac06f8a350e622dbc06d872306ea002c10f80070bfa0b6c5398ae905060b7c19c835f20c6093418c8249167a25ac0428bba88bb037c51a872f0e5a16b42cd845d0016001c2fe9063167a0fe422a420f8e5e1cb458e837b0b5a16a41bc8375005203ec46b802d0272248a098cc0117fe1a9460240df841e1cb439785ad06f20dec06f80fb11ae06c42d4859b06ea0da409c81a712462734016802b163a287c09883a7169e1dec0548be1024a2ba4264c1eb04dd04c6397872d0e622dbc27182e9021e0dd41b48b5f024e15ac61881310eca21ac3f984c90cee1a9486f8c2b15d22b7c16d445d971e043c5cf872f0e5a16a42d18b9b097612545ab420f86f2037c1b4827517061cb43978afc81bf06ec397872d0e622dbc06d80290ec60a1c06f804f009a287c49185db05ce083c0d784e30f3604d206fc10f0e5e1cb43988b6f01b60de41b48afb0bb6287c10980df194e2b4460040df8e5a1cbc3b1873116de036c57d85db143e0144491821311ae06c422e828700520de41b486af0d5a04d43b4884d0ebe037c13b8afd84d22afa107c2e7041d2bee3b183dd146a0de41b487bd0426175413a81f68f7b2ffc397872d06f20da457d4763802e28d4397872d0e622dbc06d837906d22c742ec876317fe1ef402b821315f7328c568c26b15a11ef61bd85ad06f203e43b180db0e5e1cb43988b6f163a176400b8a35000e1dc461547638e661cc42e687bc8b1b17447f445898856018c04d40e189c6119414481b10bb200b407083cd0ec61f1c3ed445d80521cbc396873116de036c1bd85ad06f216342c4846508ba235c59e80f9009e0134048808f00da287c4918a7312d60b9c18c9100850f036c397872d050e0a2450f804f11ad2b965f5872f0e5a17f41218a72946b0084397872d146a2c741bd85ad0b52166c1bc837506d203ec46b80270272069c49189cd005a2e0c0538ad184ee2afa3bdc72f0e5a2d3c3bd80da946b0eac397872d169e1cbc39680db06f20da430b8abf004e09da01dc7330e620dec2d6837901f600ec01c85fa94330a2423280dc92c71cc439685cb0d31219685a80069097235c5728a1e8ef7185c55f47718e5e1cb47f9806100be27344b18c5c821f16b42d190cd021e3f242da85b70b86212c8788432821f043c397872d06f616b41bc837500022b9c01380250042089407d88d7143216f4432416f95d21a74094410f82de043a3b0c00b000d05be8668011010e05bc00345618b7a05c62e585ba82df43340b7872d0e5e024446b809712d60044036837906e21d8406d846503621cbc396873116de41c488689cd0ee22d3c1fa8b670a8205040b887790f8e202c2b083b516bd1dc606d872f0e5a0de41b4861704e22afa3b0c115059209520b7c0db0e5a1cbc866809111ae1194144809712d6021c036837b0b360da43b8813b15c200942b78b4f02de069c4e6456f8b5a166c22a416f836202a42b780dd0eb61d84435883b0ef61dd40ce835302dd1dc6397872d146a2d9c1bd859b06d21dc40d189cc946b168c2cd8c270a611dc606d8465051206c4397872d0b5a166c2a0814102e2313c3b888630eba037422280a508aa2d3a50cc72f0e5a1cc45b780db06f616a41bc8375004e00841138139143e2b9449149f7848632224b4c06115c1255e398872f219a255c2e190c892b7003c1ea83a092af16b44aac5a30879247e2e1900682531cbc39690df02522d7a3bbc8090eed234e2e683e690cb1ccc39885cd0be904a60948c3290c30e6421e484b8b5a168c2dd85c3087921262ea85cd0c4e328a3a0c74112ca256c0a689408e831d044d5814115f11fb63138c5c8fd70b0c15247bf8c2e2bca3d6c14d18d51eae30b8a2c8f330f5402b474581b61cc43968afd0bb627da3a0c147027e271239fc5c30b7509f6396827d12a90d5e180823884fb1cbc3968abf1566431c5414191828e31aa0c7c18f111601d445d418f80e201cc4a6410f86f20dc451a40db8e661cb42d685a306f60de41b8818f01b625a40c4810f0016064487590cd0042001c032911901f2082e1ea80548323043c39f818f06f61cb439985ad0b360de41b48191003a007c07c8c01034e234c4e580a7109506461b8818f0b460dec396873301b625a4087800b03122d24003410f8e7e063c087874117ad043e13e818f0b461cbc39885ad021e082c337410f8e5a1ccc06d8969031e168c08790eb04fa16b4088819121fe10e20c8c72d0e66247c2d6837906f6063c07e88d306ae2864835802b0321043e398872f021a043c337474184fa1cb439985ad06f20dec0c780fd11a61cfc2d18b9f01b230043a0801908791d06396873306f6063c2d1837101b625a40c480651fdd09f639687330b5a0de41bd818f01fa234c39f85a906ea43345cf827d143200ac88e473f8e5a1ccc06d89690e5e2db43988b6b0c9e1944430427d8e5a1ccc2d6837906f6063c07e88d320ae43343978b6d0e622dac8398ad10ca22e7c5eb80d91802168c0c7837106f61cb439980db12d20624032837904ba005c7f740db831e1cbc396873316da)))) (q (q (ReplayFast.packedGroup 6 0x166c29a872f0faa1dcc3eb850b10991f561f485a30b3614d42d6843911ae22fa3bdc3e90ee60c043eb47718b721ccc398872f0e5a1dc43bd805f00ca019c5e3884b048e1f5439b86f7193a0bfc2e785d30472331c66687a50c4e210c06d8a6b102219e42d9484b80ce019402f85b90b6a1cbc396837906e208f412987d50e6e1bdc64e82ff0ba608e47fe8ccd0f4a3eb466447d580ce019462785a306e20dec02f81890e5a166c1bc8369061e14d466887bd04e203043ea47bd989e334418085a30b3614d439787bd0e2233342e98c9d04ca1efe53e86cd15011ef639680db0f7e09f23bdc7710b721ccc397872d06f616b42d1837906e20da413a8bf900c601a407c8ba903121dec12387bd10961bd41fe90570ec62932425cbe50e5a0dc41b48c09061e0c045108a410c3228ea3dec7330e5a063c51586190c2a295a3bdc37100c60de412c47718b721ccc397872d0b5a168c1f4884b0f7a017c21c87710dee1bd417f84f90ef6233c1f887e30ffa1e9c11d86190c2a2c823bdc37906d201741f4877b041e28ac30c860920791eae10981d88ef71ccc11c87a70ffa1f8c1f9877b0c261864514477b8e5a1eac06d47718b460dc41bd805f00ca06242d683e90872166c1bc8369061e14d449188cf12aa1dc40c8861904e203042e9877a8ee31cbc2d683e90b4610e446787710f3525564678733165e184c58f492387d2168c2cd85350e661cb43eb87730602142c5778af50c262be23bdc3e90b460dc410785ad08721cbc2cd8369061e14d43bd88bf11ae248c36686db15d9248e399872f165e181459848d794721b6c52548bf87d2168c2cd85350b5a10e45ee8c6b1f4e091c51c814d12e91dee1f485a30b3614d4399872f0fae1dec3b983010a161fce57a860515ed1dee1f485a30b3614d439782370f4a210c408884d07d61dec28587f2909b28f43678a668faf10745ee47bd90960de41b482750fae0184426884b06f20fa41b482750fae01845f285a30b360dc43de47d787d216b42d187d708722ea41328247083a288a425c84100be0184425884d8e6e1f5a425c84100be01845f283e90b46166c1b883690f7b0c3c29a8c090f7a0c042858aee90830de41b882589077411411c41918322203630c861701b50646399827d0c2629fc4a986db03211fce6358c670a0a3eec62b891f18bd1fbe45f88cb015a22623ebc5d517dd1f563a085d30f9f1c4466647bd8e5a0de41b48be51812142c2ea85d104ee301438880db0c2e2aca3cdcbdd0b5a168c21c841d0ec91e06399872d137a26e430a898a8ef7142c5da872f0b5a168c21a8c490832233c3b8c6cd16451db62dc872f0e5a1bdc0af86f48ed70afc804476996622cbc3028a4a8ecb233c399872f16421d8e3098a470c0a2c8a03fcff30e661cbc54d89b9168e029c468808100fe2c843048a568ebf2a145858615160901762ea827080b70174000805a8cc7198c2dd4747852a03e2357c61f07de3fdc41b46ad8aee1c82353ca771fae2aaa2b5c78f105e21040f1861d0bb61a322a3c1370235140e0b484910afe069a09cc03d0271126e237854f0b61118614a825888bb16542cc84388633139c2bd84690b610b960d68313028e05ca16fc19b0a1a1d1c3c04287802e4282141c4b1091d05b600e80e90442015a06fc0df004a05b40088fc101bd05b61bc837102da096482b424d84ca32720b6c5ad02da2552107c5ad0b460de41b88b2882db04a40b6416f88720e7a0b6c37f01be1cbc396873116de036c391837b0b46166c1b88025041e2c7423085d909c20f1c5ba87d50fae213441d88030fde05bc814800717a601940338c5d0312331c4b5816d0b26140c5b3853108f612bc24d8b5682df003c00d816e841f0f5406f802502de006c1bd85a306e240a4003806503120dd415f906082df037c397872d0e622dbc06d837906ea0dc41178a1f0bb632248148bd304a6090453941298e661cc42e6810f87a63f6a06fc10f01be2b92087c37b0b520dd4107810f07ba04e4397872d12461cb439785ad06f20dec107810f07ba03ec46b859b06ea0da40d389cd014e02a455f8b4f074e2d7c4b1812702522e1c574802b05b607ac50f41358022046a087c20f01be1cbc396873116de036c1bd859b06f20dd41b4810f0bb6287c117804f00a2235c49181a7139a029c0548abf169e3e2c1d3816e821f083c397872d06f616a41ba810f124604d409c410f8e5e1cb43988b6f09c6043a09ac20f0e5e1cb41bd859b06d2002c02688d7034e30ac4e6818d015231745a790910ee22d22087c1350052043a09ac0df0e5e1cb43988b6f01b60dec2d6837906ea03ec117884a821f1cbc396873116de0ba40878ce301be32245ba83c101b61c8c5ce8135050e0f543b68cbb101221443ce86b50c6a1ef42d981df102a203410687fd10aa1f3c3c183850c0e06fa107c72f0e5a1cc45b780db163a11842ec84e1041e0f2c3eb883b0ed609345ba828312460ba409a42838e5a1cbc1418ad301b61cc45b78b1d0bb2083c1268b7508c213841e587d5109a200c391837b0b360da40858107034e30ac5ab896b139a06542a385928507083c06d872f0e5a1cc45b78b1d0bb209345ce80df00162dd40878ce31912118427083cb0fb220243e18a350e460dec2d6859b06f20da417282ab000e069c6158771139a064c07c835f0512) (ReplayFast.packedGroup 6 0x1cc43968bff17de3014132871104fa036c55e83ad0bb22a324efc7330e62277a51ac5db0bba2a22512cab513c2177c5434a1d8c7e33724efcaab13be176c5544a0f98d603fc61b4a0784ca203a502c80d0e661cb4578861515e5217e0d180d4832317540c847a98f521b943dc885e832317441b48371061e0dd40c849f981b6037c4f6c603119d27ae399872d14f62a0c3098a7e93d3040460d4813902616ca3d2c7330e621e947d08ad50bb62b5a4b1c2d11855230631d8fb48f4b1ccc39889eb13da17644f44745a02a079a0f7c1ef17f233443a285cf0ba6331c5128ccc8e8b174464e826506f20da41388cd102b61cc43968ccd0e22036c55e85cd0e8a331a0f7c5d103dd1dc653f86cf156d1b665028a070bb227e2353c7310e5a27f450e41ef8baa07ba341c7110c4509f6398872d0d0507be0f788c10b9a09f2341c6a70d061a0433f8a748d071cb439886a702661a0c556427d86f20da413887a512c609f436c837906d209c40ad87310e5a1c4406d8abd0e8b176c0cb89e68db30de41b482710f4a258c012815b06ea1b643b882ff04761e9c3fe87e31f9e141466e848f05b6407415146d9941e1f843f188430ffa20443d386d9047509f6012815b19ca1c440cb8a3504fa0bfc3a24a359186283c21f8a298fbe188c417c857105d258e3d2911512c62896388862701b5283e27c88c3087e0fca4b1c26519511e962e68cad04ca33b42da87310e5e0de41ba837106d2339c3b882ff04761e94421878710223eec675866d217a0aa4808906e9187056c06a815d0ee123066048c050e22036c2e6862717fd21262ec8a0e908333a466e891f197d203e80a81e88fe7205c2d947cf90ae1efe40785b28f032da450b85df16291d163a28fb7041d1dee36d86d501bd1dc61ba836903211d1611e85b5048e090c5e98c890026076236cc5b30adf1b6436980de841f42fc67241ef841e168c2cd853506e20da4187872f0ade334462783010ee2331c0f787bf04f907be1bc836904e207bc2e987cf0e891dc61bc83690b9e172c138877b199915be2b785a30b3614d41b88369061e1ccc1bc85cd0baa1744138827d0e223394633862706021dc23bdc71104f915be1b88369061e1ccc1bc856f0b9a175467382710c4e29fa2b7cc6b0b46166c29a873306f60de41b485cd0baa339c1388627155e05340d1899087fb103c1f8420f841e09942b7420f8b46166c29a837106d20c3c399820f07fa09942ea884918821dc62858af48edb16d43a0c01507410ff618082650baa3102107c2650baa32b20c8c2db054d056e2dc87330e5e1cb41bd85ad0b360de41b883690e82029413a81910dee1bd40ad820f00c610041fe80f904b2230a107c1910eda1cdc107856f8baa32720c8c3790e8202941b48275041e1ccc2d685a3032201840348bc70ade09a43b88439152e091c3de47719082064213ec72d01be2acc36a8a8283230de43a080a506d209d4399872f06e20c3c3b8878103220fe420085d520ae1dec13489630e8202943b8878103221754031837906d209d41fc840106e20c3c82b877b0f3609a421f82a705961fcc80741918b460dc41bd8063031202941bc85ad01f20da418782750e661cbc51283fd04d2064413e87bd1182254453d8a3f00de2f72512c37b014a0de42d680f906d242a413a87330e5e230e82b82690f7a230c50fca9b0c0a2a7a461c613118602a44c847bd9452184c51247818ee20dc41b4830f06f21d040528275041e313c2b78cd100d609a43de83011456021453c47718e8202941bc83710ee2287c2b74771946a0dc41b4830f06f61d0405290a906f209d439785a3147a018c0c48a4104fa06443c08a9f15321dc453d419184fa1ccc0c88613155d29061348740947b0dc41b4830f06f21d040528275041e01ac04187bc946b168c2cd837906e214d450fc06304b1258e53f860515011fce3ca87fd0eae02cc3f9814d0db631aa3f9c7330e5e2abc3028ab08f37091c5de477b8ef6098c5158a228ef71cbc65687f31881083e3a080a50e5e1cb41bc836907d21dec13a896300c21db41078a1f146a09a43cd8aa1153e1b3454c49bd8e5a28f452d484b937a0fba107c741014a0de44b180610eda0da41f482750ef61cbc0af8a1f041e28d451e879b109628fe11886cf153d28f63998a570c2a289251ac4450e81287e4b1884180c221024dec7e30ffa1e9c4b5c269046d258e3a0877b0b721cbc39687ad0dee1bd417f84f912ab11141f987e30ffa1e9c491c26904751eb61bc80a506d209d41b8830f0f5a1114425c26914f51eb61f485a30b3614d41bd80a521521cbc3968269088a1e045508a9f15321dc636787ac8e831dc43bd884b00ca019c2ea8c9d0e6e212c033805f0b460dc403287710ef6313c1bd818901861cb42cd8369061e14d466887410e221744666484b8ee21dec2dc872f0e5a0de41b8836917f2018c03483f908022ea45f286f504b230241879057048e1fce180884d0fab1b3451f477b800616d439985ad0b460fa42b7805f00ca030c06285d50752210421c877b07421cdc64c8bbd109210641238a4c8ef70fa42d18371041e16b421c87330e5e166c1b4830f0a6a1f543bd87f3109622fe575860515d9212e1f487730a161f5a3f9c7330e5e1fca3bdc7d50b5a0fa42d184390e5e08c43bd8a950d9e22fa3eac3e90b46)) (q (ReplayFast.packedGroup 6 0xe92578c2ff04752bbe1608ae495db091c20e861095d71a9432b86030bc12ba621f83ee95cb0c34152486b80c205e40b3486387aa008402a485b883a0fba42bc013216d21561528843855229e241fc2eb05b520f615482a4906b0aa40e1482782f2004408e42df83560b7a29dc3370a752026393911a8ffb019484a47f980d2216a09cc2f90271151e00585468f33003c3cc47c7835a432a35bc7290d6d1ad639486b482eb06b40ba4173835a05ca0bbc1ad02ed1c6e392871a8d671ca435940dd83620372381c7270e051ede3e387b68ef31f1c3bc47d990121fe23dcc8090fb11dfe404877e8ea31ee43a8474f8ffa1d3a3a4c7fd0e911fde43187f68feb21ac3fa481b906a20fa40cc843104d1d36421874c902b215c40d480b90aa20f2402c855103116ce40a85b28b27202c2c94803900a164a400c8030b251f0e400859286bf1f0c1af4199835606620cdc1ab033506760d5819c8d5b1cb43564ad98e6241fa3a3c1b90e8d162600a858895af006c7c74ad58642427a0b6c00d02d928660d88a1885cb15041724ad3836a42b2568c80d207903f60dc80fc81ef06e407b40fb837203ea07cc1b901f106260da8188834f06cc0d341a38366068a318c7330c6118be399862e8e1b1cbc38646c78e621b1a390c72d0e411b1639886c48d871cc436146c18e621b020d2c1b303491c7e396871e8e3b1cb438e470b8e5e1c2a384c72f0e112afe0ad9116955b0cb48424aab8dfe1bea3e2c35f0b26422c3e24aa9898a39723ddc35f06061ec43dd4aa18f760d7a54ec35f0f8e1f1253fc025077d29ee02f80e3013920c610081e684f316cc7cd883084e709cc1b28278943b105c1c24a0589260e1a4f5c5a30b5a10cc5fc8bf5082e1d9242fc71119a1217631d8a1c902f1cd40df47e38dea13e44e746e58dca21743f147c98c86192c566479790aa1f223acc70119c51d5e20783ee8763056c2dd43a9801242da0fac72f0e5a29ea0f9c7b90eb107263fe8756832328144f5415b8322056c1bc83750752173c0fa81f3000e0a8c0e4800b045d0ea60c8815b06f20dd42e68a7e832317540c8420f901a1b620c8c3b106f20da40c880a504de0ea42dc85cd0ba209a46518ce52166217c67382cb03d21e5c3dc8817041d0ec62eb837906d20644052826f0752056c2d685a904d21f841d883ad000e12341c9800b07cd2a661bd85ad06f203ec00480f8952f007c7e349e38d4a1a3a36cc7330db2278c2ef85db1609278e3998731168a177458349638406079a42fc5cd04fa0eb43f0896319cd216e294840c908b1cbc39685270de91e3e41a88448cf720d442d43a9832202942dc872f0e5a0de41b485d50ba209dc4f184bd04d20ea40fe867b04fa32a466e81e50f2e1e3c3dc8857102e1e8c81a82ff0dee217c676467b8ba217541ba836905b50ea60c885d504d2278c052836906f209dc2e885cd02b616e41d489e70cf633944ee8445199a10345428a968cf717342ea85d1032202941b4837904ee278c13483a90cf6279e398872d194632a44ee8aa113cd2a5e1d481910baa09a4052836906f209dc2e885cd02b616e42d685a3152e19ec67287e1076227742228ccd0812001c85a838f08792776399873113ba2a742ed8a9a8cf70ea40c885d504d2278c25e80a506d20de413b87310e5a09f4165900f0f2e1ee440b8a9915422af433d85b295431ccc398867f0c262ad254cc7310e5a2a8433f8a9c952f1cc43968ca3195232b438889e781b62af42ed89e6875306442ea826913c612f4052836906f209dc2e885cd0b721cbc396843f07521f846518ce504fa0b2c0f487970f1e1ee442b88390f46188c81a871105fe2b62544c8172071278e2ea83790b9a056c1ba8a7f13c52a16296873693c7064413485d10b52166c26b8191014a17541b4837904ee17442e685b90e5e1cb455689df1946339438889e319cd29fe113822d001a116253ec01f000d1f8639887e08db31ccc39886d894f714b437a4a3583fa404a4f1c8c30ded1f863f08a3513c617644ed49fb8e661cbc50f41ef8e6207bc4fd4849882e400a0f7c73103de3e3442449fb83de2c3c2ed89fa94f31cd40e14a778f0e06fa4b1c71102661a9c4b18ca29023193c50446e38c6e1c042d986e3209e20423afc7330e5a1d7a53ac84310611e0e42a8783037d29ce31d871110b121862d685a310c129067c987ca947f430c1c44a3d999a1c4482b4a25878207f42fd4a118a16273a506c50b07e521663728fab10b127f6399873116222d842ef8a1090bf18fc2d947e18e661cc451247cf969a2a7430a8b44832317442ea819083df1ccc3e741918e5a16e439781910dee0de41b489fd04e20c3439b8c411952283439685b90e5e1bdc18687370b9a328c37a84f902b616d43988527193a065c42f843f03de0fcc14f87e10cda210c7ea8ca690bf00940ad837b0b360da442f41ef8e5a16e439786f509f21bdc17f87330e6210fc1d483b320421e9435386150d1207ba506c103193d27f639685b90e5e064437b8bef11870c3439b47818e661cc43978780832317540c847cf941a3e3458646a78e621cb406d89fd0d4e177458d456b9856040466b41ef8d022d620c8c19103de0de41b482710b9a17444618c0917fe2fbc6028a3d04ca18ec38882cb0f9e15aa461c5d102b616e422780251186103251ec5d10b9a) (q (ReplayFast.packedGroup 6 0x449607f8e628eaf16fc1e987570775448e1e081fd1339448639c8786a23f3b6488ec0ff1d21440620b9100a23716cc88cd0d322010ff6247839d09f20ff267acbb903fa080c67a800f00b2015c1d083a309e203ac2aa845d0b61445e20b91159f5216cc39d90d3221b0fc427c9101891e124c1c450ff87ae0f6c28e8491091e134425485b0a1f313442d842df8ace0b7a875c5bf21cf0f4c1d04b1fa0ae16cc21f90d3163d437e295848ea1bb12ac24750cd895e1234247839f09960f3c28e50cb897a1242864c2fb0d85431e2be84908a3b144c28e85b08eaf10fc3ab83a0a17f1bec38683610e41421e1688830a0e7155c2475071894e123a7e3c4ad09192ba627c84908337066c2d98ae921a63ea439d8fc6a0a73ea42d9873b21a63f1a23fc47f07113ffe0728098970f040472542e587de0b947ff4b0787820eea172c3ef0fba208c3a5824700f601e48298ff9035a0b9423190868337066c845907095d3422c0cd90728a03009c2ea8417191a3ea43df8fb30e76206453a881521f6140457486a90791066e0cd8b87160d42ce186886a970f173c01383d3077610fc5c38ac0a15b17cc83fc46b0c612e1e2df840f166300641d04b07970e066c01385d521163ea439d83ef087e0eec1e08b310f7e20543138c87160e17925c3cb870336009c2ea837f211610747d487bf191a1cec40a90fb0a02040c0808e6515d21ca435487b318722c145db4f17804e17543528ae8991b3ea43df8fb30e76206487d82370472097c17f81fb05961a4438786190c2a41fc1f94b878336009c2ea84bd077e10fc7d4873b170d322e78b8c8b191a1eca855c1011bc52d863df85b31f5243ec7fb8fb310320fc411b82390c2213e412f82ff0dfe07ec5b086f8a15313a426b507f89f21be4834c6ff0c192cde31385e4954308640fb418182c606d40c085b08f631b0c2fd472b8b7a16ea167c1c90f4d0b367d48b37220d082601386aa833742a40cd820920d21b24132907f02061efc2d98fa9105e43ec7fb8fb310320fc41f78237047613e411f8247048a0bfc156872b0c261a4416782cd06061ec45508c3910d62eda83fc4c520fe16ca854c2090d92066c834841704ce105c2628e5ea0d3090c8308209841240e2831c60f0c16091438142098336090c2d98fa91fee3ecc40c8237212a090c7d48fb3046e09a420b8e17083a36c4012810312d23ad20cdc2092142066a643c6270f7e16cc7d4882f1fee3ecc40c861d07e208ec305870f09f20bfc37f86f88f671efc7d48815105e3ecc40c83c88cb31cf411b44c3801e0f541d144bf879e0eea0cdc19b04ca0dfc36487bf0b663ea441790fb1fee3ecc40c823b05fe099c1f783f1087e111427c82ad0c4e184c34882d1210a399416ec5cd07a60eea156c60b0c3a1bfc38786f884cf09947d48fb3046e091411f823b0b661fa4081910710161efc4178f930836181c304861f04ce18741f58725090e404c0f4830305ba1a043da87b30f621fc48348aa1055a163c32c849e83371b2426284bd04ca1efc2d98fa91f2620bc7fb8fb3046e08ec11f8245097e17341e986ab076e421421f819a897f130c25f90a90e56189c3148607190e418c1f850a98c3a1a240f450a1848641867d48fb3202d3e760ff81be8413082481c8243004a04046f28c7184d23e72554c00f20f1152623383a08413422c554837f0b663fdc0818ea504123bcc2e683d3077610fc1f7841d160a3682104c5b31fee14040818ea51f5220647d987bf21f620bc40a8c7118da189c13390610a920f2411f824507de0fc422084fb04111406280844307e541863548b570d1d1aae2e690608793189c2a48267047e091420d83c884cf099c38c861c8a93189c11c82370c1a183c19982610a920c541e4c41304131f1440186ab122217842f18209079142561f786170c1d424635285e0a117090c42acfa91f6608e417f8854a10b00946f1506389f6418c0f4507f9fee397c20b848307e141ce20b90718202397a835c2630eff0b440f4419b8b663fdc1f9850703350ce67ca823683371efc2d98fcb1f263fdc05981e907e60ce416885010606066c3bf87b4a0c70b3c16687c4a0c30f4c1de5057882e2b02822c5f70be60bec81ec4e90d8540e60808e5ca01716fc2dd500980160162803c5071d693fae7f583ee9ffb0a4c1124ff384862d3a7f7cfa904c63fa67d982369fb707fc8094fd785fe3f3e16582a69f8f0e2423f83f09f77098c11b4fb7882e3eb61f78fab887e3e9e1dd83c114393e8600d85c7047a3e840fe81d89f43103c30383a107821792575c01b0b8e103c57983a109260f045754f9b8426075232dc6a50cb53e3e18382a49f1b10fc5604f8b88e603ea62bc4f70235313e0808e5498930bfc11c4c278696069a5c3c48307e52dbe20e8b6d81b201e25b5c24316bd2d9e1618ae495d31a3c16581f903fa179c2f183c10c0e2ba41dd4b618e1e43e25afc207037d2d7616581fa96af0b2c8604b5583fa06fa5a7c239169b070c5a4c2ff10792cf61ea839e966f3ecc8028b0a966304047324b298e9e1e9a58fc3bb163b0f041c24b1b83f607e412f81fd046e2c5e81181be96231e243d38b0a961f1f3440c8610961b1cf4585c1bf046e2c1e0fe825f03ed2c16030900a95fb1a9457dc7bf21f61a3a57cc1011c992bde15f82a295eb040473a4af38b8e) (ReplayFast.packedGroup 6 0x17c6fb50e780363ea440c873b1f66171c11b9095081e439a880cfa922ce206439d8fb30036171c0308065220208f412381d903fa08546b5912784ca404a880c23704be099484a9143083a35aa6bacfa922ce1efc40a819b0036171c0039101047a091c0ee81d903fa2bbc6ba805f224e040c6e686270bc60b043528dcea24f45a416086270bc61a946cd4d759aea040c71d86270bc60b043528e3c9aeb37fc16086270bc61a947004aef8276018403291690c4e178c57786a51ae944060cd801b000e3ea48b3910710161efc40a88190e763ecc11b9095083a4404893805f2282040c6e68aeb22a20b046e75141a2d2454457582c11b35449e0cd801b1f52206439d8fb3046e42542078af322ce441c40587bf102a449c25c8103228145b6381909ba1c6426a8b5c6270bc219fc30d51699ae601946cc51019f52206439d8fb3046e42548b3910710161efc40a819b083a44028b3ca750e763ecc22282692293136411b5127a20e202c3df88151f52206439d8fb3003608dc1349095224e103c25c8af2a257124c895407b87e2051c03d50cb895a2bca5b0c5c105ba1aac1e9857b15ae0e8425391488fb30afc15247b59f523ecc5b082368a1b0c0c28687d90f692d867d4873b07e213e411890cb16c143e62e3823d03ba0aa4207860915e6124c32e47058b8e12b456b83d1079e2b6428e866b09161c1487c51658866027a8b1c0071b62017c70b51619d6a457e07f8e6ca277171489d510d882e44327f3cdbf1f8238a2552cfe7154a0394116515d834603528adc32705160df263fc5b321a631fc7a95159802600346e68cf9227e36f2897c6fd0dee15448974bcf979e2f2c1be515789f20fc28aacfa90f7e3ecc7c98237047a3f940ec515385723e3a3c9c78f0f25450e2e79142a2770b0489d504da09a14328a8c01b0b8e44ea8a7cfe71a8d453685b8dcc954f141c553514b88d60eea8a4c467228f10e48a2d02908a9450e10a81f6a28338ec5758e3ca27f0f0c50e513b83ba0a9411e8c48a26b0b0415151279bfe2bac7004d6d90ae35b2880c01b081e2bcc25c8fa312d201946ba8aeb1ae542b60b5807aa10b1f747f08fbe9feb107420b8db11c2e3eae0098fc09e2f091c03c4da9854a1bac3394cf5878212f41de419b8336422c7d487bf1f661cec53a8f93191608dc26c844519061dfc8424c8b84ca09a4641c027004a381a3d9c26503d23f5c11d46598cb21f9226cc3ef0c0e187a0cdcc8b033613642ea908b1f521efc7d9873b103229d487d823b05fe1ecc1f783f1087e13e41df82ad097a184c64147b39f523ecc11b824714ea105c3038da30c3e11143d94c8b89b2175412f81fb05963ea43df873b21f633d4134819b2116107420b8da30f673824317c05f15c10ff620b87bf102a3ea453a8627166e178c1e084e107761ecc21f87170c35066e8458fa91f661cec1fe8237048e066c1f78c87087e111416e862e83373ea47d983fd046e091c3df90fb102a29d439d837f09b217540cd908b0c0e187c30e843f0886111439282dd07760efc1e083d1079e12f431785e11e2e1aa464587b3123e12b40d4912687fb1efc87d8fa90e7613642ea825f03f60b2c1fe8cf587de31be21f8619077e12f434843fd8cee066c26c85d51f521cec12f81f703f607f413487bf102a29d41bf908b083a0ff42eb8627166e178c1e084e10d4a0eec21f83f30c3613e438b848f095a322a1fec62f0b7e0f4c35582dd07fa12242ea848f0922128425683a7225a18bc2df8219215918be70790291b5113660cd908b1f521efc7d9873b103229d487d84d90c5e0fbc1f884f918de08ec17f82ad0c26124425e8c839f9e1a42637cfa90e760fc427c85b321a609948808eec8c5f13643df8f932116105c77682650efe397a26cc7bf1f263ea439d8fb3211631bc11d82ff09b20fbc643843f05ba3fd477944d99f523ecc6378237048e29d40cd908b081e181c30f861d087e110c22283eb0e4a320c31782dd211640a46d4908b033640a45dd8bb717720dfc3df881507d21ecc26c86a91f56178c1e78cf50edb16d41dd462f84e62fa46b48beb0eda0f4c1e883cf0c5e14745574faba26e129c89a476d8eda0eea641cfa914ea31bc7d982370c0e187c222908b1906381a637cfa910321cec0cd908b04be09941348e0718e631bc64183ef07e2425421f84f9048e123c6d084a709422a940739134990710748148da08eaf1cf441c419ba116066c89d8ef10baa16cc86987571df631fe7d590568eaf1efc40a8fa914ea1cec7d9908b033644ec77885d518fe320c1bf913f046e091c6d380150eae3c3c3138c870c3e10fc22183bb0f660f0435485e0a27f0dfc3df90fb102a3ea439d908b033644ec77885d518fe320c12f81f703f607f4165913f097a32343478691048e186438b8da707de00543ab8f0f0d521eca89fc6ab077a3c3c1e08b36a2770994845819b0b66434c89d8efb082e415c643843f1e1e3e9e2e68fa6a277422c0cd82651f3e08dc1238da704760bfc3df8f93227640a4706513d8b9a0eea89dcfcf201d44e601380251c352aa61f28aa88147105c58f409f8146000c04f5137891e1234265851ca26b14742d884d109210b3612182cca2671bec37b834d0d5944c637e86f5064a1c32897c32b0e1944b617886c2a25713e424751298952123a893c51d091d))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc254cc5ad06f203e407d8a9900c211628b1c04501f945668618386a2ab3f743d347cf957a1ccc398872d0f9d45466708101186d453e0808c2aa29b184c55b51498c6e1a94388868d8d1a2b5e3c788128ceb16b42d1837906ea2b5c33a816ea2770fd4297510199ae1254671509382b62a94399873106f20dd4113909307ba17ca87cccdd0e223382873c2691801432e673871119c942460138224a0c7435c0df50078f7e20542f34ff580ca068a3c1c2410f053f9e134826517dd1eb63d68c089f9f008c8144ca58e661cb46524d759f520c046ba4fa78d3233327d0c21315193e5e4da8ce49e831b2c36689ce9aeb3ecc11d4abd901a1ccc398872d156a184c55e4d6d8e5e1cb43d38ff7196f0fc427c86f49967184c54946d18da21b5c06f4ca5991a1ef45164c8d901a1ccc3968a570c2a296a546c01f03ed083e10787e08ebf1ccc396875f101a2a1c3098a8c973b090440b41978046065a5c6cc73191209943f04b8b82b6038c05e81f7171a2e2c639820319112e366468b9d04022e32646c1ff040e328a562c3791589219602f886498ff0bc43624c6f800a000c07c80f705320162623c1890652046a5fac55916c30c8c0c44b5d8a9a14d25abc32d04b12bce2db85b907b60ef427485f295df0df4169821d03f12bae148863092c326cc09f8960954b009c0fd47b384e609d4013828d03f11c9e27684e5076d078e0cd801703c51c9631387178c1e1c1640c8fa88a03111413486a887932fcc5fa85b083c70f240cd8fa91f66459c2808237048e078c2e0915522c5078e7d48fb303360f24280823b05fe08dc123823d0f7e20547c9916714ea1c147f386270c3a1c3c0f181fd03b207542db85c5225d078e0f186810bc51c160cd83c90a023ea48b38f271fea321a280cfa922ce206439d82651fea425412391628793066c00d826707d22d84280819b0036171c7d487bf1f663e4c11b823b047a0bfc0ec81fd07923f3c0f143c98a023ea47d98237048e1aa4222819b04ce0f246438e1d205236da280c3e90336099c00d8b6104d2099412f85c70d923ea43df8fb30e76206440a83c907de42541f8843f0886110430b880d047a091c30581d903ba14fc0fe82f30a021c1438b8725154a36da392c6a50bc51c5e30587271e82418c6528b370bc6219c27088068e0b006c89d45018cee2fb470e87050bc61a9470f43c9a20e202c3df88151f523ecc00d840f083a432c1e48501047243e47d08f408a03006c2078af30926432c17f82a520520aa46db865b1b710f2670f8aeb1c39099e0cd83c90a02099a354cfa91f661cec53a91488a0308548a1825f0b823ea47d98237047a005c0ec44d9854a0a8c1fec2ff05963e5a06ac0d5019a0ab614780fc84cf0f242d990d304ce415c21f8fa684cf099c7d48fb303360f242e08d751e4a099411b8247055a36f2133c267082e414a133cfa90e760ff453a8fb3046e136421f824703360f242e08d750b9a0efc25e810304ce3ad46c982ad80264552133cfa90e7629d47d9823709b208ec17f87bf21f620641568fa922ce066c0dd86c904ce3fd21fec7bf21f63ea48b3873b079235d40cd826521ce173463782cb0206430475a43c99aea140438b83c9082e1aa464383fc8d53415c3df90fb0e490ff62ea8c7e87931c5c6ba85010f7e20547d48a7510323ecc7a98cb71966189c1fe861f190e10fc22183c90d52175458385e087fb32cc65b825f0f7e43ec7d4873b0baa07ec0fb82cb03fa31bc1fe83ee8e2f35d428085b321a63ea48b388190e763ecc5778717082e415c1f8843f16ae321c11d814f1db11c5e3df88150b66434c7d4916714ea20647d9819b1ea632dc6598f251c4e189c132861d190e08dc38b840f083a0f2411e8dbd22b21aa402f87b295df35d428085b321a63ea48b388190e763ecc0cd8aef082e415c21f8b57190e08dc123915922992d5e20b825f04ca425470d8f39048e44fc8a78db495df1efc40a85b321a63ea48b38a7510323ecc0cd8f53196e32cc7928e270c4e0994032861f190e08dc221840f083a0f2411e8dbd22b21aa43d9c09d0bc6038c1018d4c8e4b1754637825f16b914066ba819b0f662bbc00b8b57048e3ea48b38a750e76175439284d9087e0efc25e81030a02321c6cc8fc11bfd140620b8ec71886311c28047258baa1efc87d8fa90e76097c0fb81fb03fa0b2c63783ef0c0e105c7d48a750e760fcc30d85070e4a3b1c62183fc96af3ea440c873b1f6608dc84a84170f7e205453a85d5191a12f41df83bd087e0f041f9916b0a0e3b1a577c7b31aea066c00b87bf21f63ea48b38a7510321cec7d9819b0baa401c1238aef0476136417f843f077e12f46b682ad87e213e4156861316ae1a426b6c417000e01946b64aefa00e091c2ea87bf102a3ea48b3819b04be2bbc0fb50078baa1efc40a8fa910321cec7d98237191a097c84a84bd098a07dc20b83bd03fa0f0459b8e7e8f671efc7c98fa91f6635d40cd91010f661efc40a85b321a63ea440c873b200e10fc0818ebb1d6a0afc3138417227e42443078d27047a00340ee50918b6a17141dd83c102063aec75e86272121401e82b900707e544060cd82bf15c92bbe0fe8aef000d439e7fa83ee9aeb35d47d491670336006c2e380072202439c11e824703b207f410a9151224e36d402f8e1aa2a3040c89391419b22) (ReplayFast.packedGroup 6 0x22a421988cf0c2a2cca0f7c1cf0e661cc439785ad0b460de41b8863503de332485e891f04aa31f42198243149e29ac3018a7083df18d40e783c10bae0de41ba886d157a1b640f7901b03fa0f040e7815b10da2af436c91c30bae0ef435381fb0f4a189c2f1881f1fee0fbc2078417237e32f23d2c7310e5e1cb4335866d09120a7c37c46a78b5a166c1bc8375044e08b422a800d215e42f48da41ef8b1a056c1ba83690d4e1a1c34287a503de0ed40fb82da8db3175c84086d89153175c39987310e5e2aec55a87e10c061814840843f0cb121b60ad87310e5e1cb412f90b1077a0eec21f91b90bb208ec11b82ff048e090c37c8489000e19ac647801317ad17663d1882f21310f160ad83bd0b52166c8ba433d8c6a2bf20e7c8a9039e176406d89f10aca470c1e085d70e460de41ba886d16f245bc65683c5045a2e8c8d6853f06790f16668815b00420f147c683ba90db13e4397872d0df221b4461858d061a1cdc6208507193d230e1868737195242f435291b490db230c64e43c5881e256c8ca433d8fe63f7c27085df078a201c80981e710da0cf455c48a98bb2073c2eb837906ea089c2ef873306e209544ec83c106d209c41218b8c85030de41ba837106d2090c83741cf8bb2036c4f8856509c2177c1e085d702b61ccc39185ad0b360de41ba8371004e0eec0e791d3045e09548d681f713b214fc87b82e5115201b40d884630502164c58180dd014a11528e9d1d304be0f040ad8027077610fc8e191d719a245bc35451d78e5e27c427c872d0df20bfc8e983c102b6009c1dd825f087e176411d91d58f4620bc30f51d3839e0f040ad8027077627c427c872f0e5a16b42cd837906d211548e091d30df2000c00980fd01960c340d151d3804e056c0fd89f109f21cbc39691c10df246161bc8371053e001c0ee805f04b1073e0e783c1004e056c1dd85ad0b36002c02a918501c611528c2c3790b5a442407c4ab98d021c6a172c243048e2eea0e7c3c10bb2009c0ad83bd039e0eec4f884f909c2002c8c287310e5e19b40ad85bb087e009c06d85ad0b46166c003845500be0194300843912b626d42b282e519d2332427fc67903350b962eb86a51572333465f8bd921de13fc17251c98b460dc402f8065031146e62d6859b018a11528c2c5a90b36042c2479175936a135a0e7c213001a07640e781da95971ccc3978b470c862b023d5c00d0f5527c62ec80db159619e42ef83c102b61cc4397872d22ea333434d858d198618e466489f10cd945d656585d901b619e48e183c122ea33b48c291b919d2474421f83f30fca1cf4397872d23921be417f8239048642f464851d18bae056c840820f877642c410751c982b616b42d4859b08aa00941de848909ad46e606d86790bae056c399872f0b5a166c32186390f022d8c66e90810912115401283bca30b036c33c87330e621cbc2d685a3239619ac21990ef19d2190c59a5175959617641e087330e621cbc2d685a322ea472c3358433136a45fc321864516a545fe1bc836904e21ccc65e8ca7082e09945495175959616342ec83c10b52168c7e484bb00320e8420783f10fba208c3058643230927c64da89e18bae1ccc1bc837506e20da413890bd053e095411389f113b208c44f04acb8bb20f042eb8acb0f02204c88385b30fce208c7fb860b22ea0fcc21f908182b60de41ba9080a2eb175c1e08781081e46fc399872f16c6056c65883c307022e4c5a98021077a12f4244917f19852b2e2ef85d90782175c0ad85ad0b362b2c2078609239245a465883c308462e4c5e3802122ea0eea8b4c7f30b661cf47fb9169046d4656668841719812b2e8018acaa1030eec80dc02121012b2e8e18cd10bb20f042d685a3232a10cc8e591b90926056c398872d0d4a1944666869b0d3212f45658cc32036121a565c7330e5e1cb42448acb0df146562ef85d90782175c0ad87330e621cbc59789ff102646fc3f38cb107862e4c01083bd097a45fc661858d091219ac8ca8ccca2ff1cc4397848722fe473e249866b1991473601283baa39716b42d183a3073a005421c51c98e660e844f991bf13b12b2e14f8acaa38f45ac7d4468b8e221a2a8d5c15b23561f3a8e2c15b087e46ac55e51c38d9247060ad908ea37f1f041d051bd9016441a8ddd0bd199146e625c8cc88f830de41ba87c0a36f12e41d151b5994e1cdc675479980421e6222fc63708bd46ce7f183eea363002c02b51af840207928d6c3c10e621cbc3c085dd0bb2286a8d5d0b1077546a631a863919ca163466b51a78c6e16ca8d2cccd199218d42d951a399d645dc2d951a188aa0eea8cfd0c30705467681681e490433f7c410519b8596466615482a2a32f1bdc37a830d0a61196632c83eea32b1a94664519380be09d28c8d0b1000d463e0108a02a31b32644da8cbea317001c02280cca313090411b47a98f5208ea22fc15b0e621cb431d845f19d1461e2c6918599b630c60808c308ad716342b55183936a327a4f1c63513c546062d485a3091212ea67ac26b03c91fa63f490d3092a45fc67a8386a2ff18e424a8486a2fb00841de517b80421d828bcd17719d5277622289dca2ef18d431c8ced0b1a33828bacfc508a945ce13281e4a2df45c4676858d19c218e48b751718c6a45be85e8ceaa2d73ecc39d823b22d320341f94b17962e08e23b8c7330e5e)) (q (ReplayFast.packedGroup 6 0x32fc25d849504aa297a4f4cce50c4e1c1430648d18b8616f42e28cbf19ca32442118bd9220e40140df8b5f04022e844b4801f1951231e06d860301bd1fb642e87330e621fb438880df0e0221842df85bd0b8232f46479107200a3f840df8a250709218606d86270e621cbc3ac85c30b8a32ec6449107200a3f840e1838905522116249866e8fdb21743af475981b6037c31387588ebf441c392882319ca18442de870119d107d6049872d0e5e16dc0fa86f522a107d63f681f501261d7c6768861192a338431e91071f5240147d98281169a2112430cce10e661cc42d485a30b8e17142e08cc1097633ac67384950c4e1a945a84845850208e23f6c75f012616dc397872d0b46166c29986f7150a1fb44228c9f1f3e0bfc049837906ea0dc41b4823b047209a4123824317fa2f3c64280670046231a422c103020230423f6c7ed0c7a040c63347ed8e661cc41bc837119ba18d466d85bd0b8a335c12a8c850c4e090c3b8c0db0cf229aa3afc0930b46166c3af853300d21cc40ad872d0d360b2c4da8cad0ee23024807826b0f223e4c7d987bf046e45bc14047718b6e056c2d685a3089e009420483bb000e103c1c683c1198210f41c290b521a62b1a3afc093150a26d44f491828ebb405480741f58b6e07d2049c5b70b5a168c049818b0fda1d7c2db884506d20dc418787710eba1cbc39683790b1a113c13a88d104d22a0c11d8a811f6618147d48a210d9645bc12a475f8b6e21141b48371061e0a9415487710c4e283c180856f18ba1704883875f21b630f23b8c093031621842db884506d20dc418780db0eba0de42c6844f04ea23441348771141d21862db85ad0b461fb603485290a06058c247839702f210f2049c75d0b6e166c1b48acb15fa1fb4430875d0b6e211404987330e5e27241b88369061e31ac36789a68fdb2b2c2db88450e5e0de41b88b0316f231ac3f685bd0b82317c12a8c3d0e02090c4bf4b798eba024e227809296071d742db859b06d221860d381a3018e14a4430850295fb2b2c3ae859b06d2036c06f8603119e0fd41fc8afd034e068c0638861a15e123c4b4886095fb036c06f8603119e1814396837906e2260412a8259012e17040b187ec959716dc422872d0b360de41b883690276068c1878acb01b6037c3028981054a074412a4acb8b6e21141b4837102760c3c2cd81a30eba10fc39983790b1a113c13a88d104d226144c883010c2a189c0598ce703922b1e2de91a2812716dc049850291a33024602871101b6037c313870117fe16f4600450380d214a420540938b5a168c3ae83f5091e0e5c21e849107f20dec2cd8369034e140c0b18093076a429a167c23b059e02ca3fcc6cd13551d762db884506e20da43fc830f06d216dc1bc83710eba171c18b825d05ca0064468800700ce2af613a8ca491a30da41b8837906ea168c2db87f90eba0c5c0c485c704ba0b9400c84af022e41b400f89f519491d763ae859b06d216dc3fc81a3108a056c1bc837506e20a9c2c682db004e0eec55e8ac704ea3e844684ac780ce462a55ec5b702b616b42d4837906d20f9c2f781f704ea019c0668409000e2ae604580fc91a30954652875f85020c041218c3c8ebb166c1b485b70ff2068c2d685a306f2064413882750046019c0668409087a022c003431780c610ac20440dd82b61ccc39785ad0b360de41b8836908aa09d43e7862701b62d1c54d8f4104c23f9c3af8b210826106c20e8609194a1e9412a80fb11a20374013875d03ee438c0e28ac70ca20c5c381475f8c4e1f3c398872f0b5a168c2078433115230042e1866b039e0e2c3af48c38b5a0de41b482750b361154461840f109527c640a8b3693c30de41b88259137b26f4461c26913f5065e0cb902891531ccc3988acb168921b6397872d1f5245a47d984f904720bfc3bd86f9232920d6257848c8f4b056c1bc837104be323412a82591f423f647f347418cd6281465846a7951a32721e2c609046d07be397872d0b46166c8cb40478782470c02381ef19a21cc4397837906ea0dc41b491d1087e0f1456087dd22de45e4802906f050220d433643c587de33420f7ccd1081e46543a087d683c7009c1de40478782073c02381e30b5a166c8d58455004a07bc1e286270e661cc41bc836904e22ad413287330e620de41b88c9f0c72329c85e825518e6090c53541ef82b616b42cd91ab08aa009431391c51f521efc39d8a75102a42642f1825f03fa07dc1328c9f020631041f79057083a444c5828bbc83c716b42cd83c1039e46ac22a8025008e330c8e286270bae056c398872f0e5a078c66681ef0c7233244da90bd193a3fec34d89e10cd907be313815b1f521efc53a88152132178c12f826503fa07dc64e41e38c7a0782023c1cf0782011c0f781e182b616b42cd8627238a46ac22a8fa90f7e009453a881521f60ef484c85e3097a097c0fe868f03ee078464e905703c507be313815b0b1a011c3df88151f5229d40e783c10b5a166c2f181fd238a46ac84c845504be099401281f71951011e2c681cf0782056c39987310e5e1cb42d6859b06f20dd41b8836903de1a9c31391ab16d211543258649004a2b345a883bd091230cc37c829f061a2b8c39b81a31952271c0fd81f9024a46e448e8007008e41b2353c58d199a11ec0e783c10e661cc42d685a319d22104436891f082e) (q (ReplayFast.packedGroup 6 0xaa4403859310a21acc33c871914f2092454e4a81812616fc1ea8cc7040e2e4a422c09303a231f421f87330e6221142df85c3198e3324313820f07220f545c98811840e204450a420f82b6083a422c0930b5a168c219884513db184c4f648458126074463e8cb10b5a168c21987330e62211466485c90bf60f045078609144a297e31c8635198616346664a258fe6441c3c58fe1038619541c34a0f8e661cc459983850c86430a422c0db0126074463e8cb10b5a168c219880d087e1ccc39885bd198e2114304824b13fe2ccc5498bc7040e177c8588b93070a00248698a0f0b6521160e8837906e2095404985bd198e036c0e88c7d196216b42d1843302b61ccc398872f149a329453589d9084642c42ef8bc7077642d4507910714f23f841548845070d283e04985b70e5e1cb42d1859b0d9619e46688ccd0dea163485b853091a31ccc39780df0c2629b2407c6830c7609e23f6c489053e19ba3e2c25f087e40823cbc29f0d4f009c0fc468b8c762b5c345427f818a001a0e8c5ad0126168c83385c10b8a171c399873104fe32c46648cc70c4e091438a86090d4e190c3258a6b03a22b3238accc7199232c439987310e5e16a42d18b690d4a33342c68cc3097612545a946a78126171c65885ad0b46419c2e28cc90b82331c31382450b6e056c397872d0c121c0466886f50dee0bfc38a91071f5220147d985e1046a0f0c12f82650d4e2e4a38ac0930b82331c2e28cc90b8e056c39987310e5a1a94328864f199a1a648c08ac903a22972122c7330e62091459989ff0c86193c2ef919e84ff16b404985a320ce17042e285c70b6e1ccc398872f0e5a09fc6718cbb082e233c8d4854319ca1c4467386f50bb62cd459982770cfe460459545db8e5a1cbc2db86f509f2184c2b5c9e507d9150e2e0856a84ff17142e380930e661cc439785a30b36189c13f8417197a150c5b486a521de16340f78cb9198214bc2828b628a87105c2e385c5197a024c2db872f0e5a182438091950dea13e40f790ef0c6a45a20f7c5b7012616340f7427f8c4e036c2d680930b46419c2e285c702b61ccc398872d0e46091459989ff05ce177c57f854316ee0e0c59284df0a8a09fc67486b30d3221441d38b210ada1104403427f85ce1c4438c86790e4a0c6c13f916c870732f42d485a3092612ec1c1858d21a633a433c85b28a871ccc3988b330b52168c35282770c86193c25d91070b1a3f841c18cbe84ef1ccc3988b330c9e2c92122c7330e621cbc59a8a010bb62ce211fc06102f202820fac37906ea008484841d38bba06fa049c09303ea074c11f82450e0209dc66d4245847e074c04985430c4e335c2e082448a8707d411f80930d92037c87c880f03a608f42db85a30b360de41ba837106d2182c207824704862f3c64280630026102c05081790a6509de2e282458486321211fc1f504ee23443f681f503a618fc50782770c4e3ea440c860b11a2441c40280db0e2a1c4c04987970e5e1cc43998b690b52168c2e384bb16a608fc1228543197a194c15f8ace8a87150c26f8723092a107c1c08b770f8a0b9c2f248d1941e07d413b862701b61c4404987330e5e16a42d188d1144a171c25d900d16a5289613b862703ea036c388886103a5234613b862703ea036c38888d103a5283e0fa82770c4e036c38881d30e02213467488d18b8a21861218c90909b1c0461887ed8b8a1e5e398815b0e5a1a6c165863f136a1fcc7ef8101183620c460b427783ea074c8a785bd0b8209dc380902a84ef07d406f87110b46453c2de85a9012616fc25d863f03a61ccc397827719d232fc24a8b53220e181c3cb4277a29e056c39687310d3226d43f6827713ea209606f87330e5e453454f427783a608f43f685a30b7e170439987310b5a0de41ba8369089e0ed41d382770bf640ec112843d07f2280a3f6cad10fab113c7f341d383ea024c0e980db01be231c31387010faa18fc43081f50126074c06d862701be1c043ea863f118e233c3f685ad0b4616fc2de85c1087a323c0318011220e40144da81bf000e008481f47d599ae16f466d41d3812607d40e987ed101e209436485b702b6168c2cd884d19ae189c307860d081e1c043ea8cdb0a6617140348c85081210fc7d4910714ea401430f81bf16be097c0fe820117362a3464f484d812607d40e987ed101e209436485b70b52168c2cd837906ea0dc41b485bf0b7a170425d8cb919b632143808611220e103c21190050faa2f3c0e185330552209a412c6370d96336c30685bd0e2d203e398815b0e5a1a6c16581f5012620947c987050c6e336c8c185bd0b8a335c4188c848e2f189c66b41d38fda07d40e9863f0e62056c396869b059626d4426880f0e2d217640c860e909b18fc382860f0c22189c3808ca30b7a329a407c615101d074e2db840f0b4607d436480930b361f54299806908121fb41bc8371109a095412c81d30b461b242cd85330e62056c3968699076a42da426c5b7081e168c0fa86c90126166c3ea853300d210243f689b513ea113c7f38a2a8fab1b24397837906e20da4205806900c60c3c12c884d0ef61f523f6c1f50d92024c2db872f06f20dc41b487ed081e231c38890f910ba102c0348063061e319c12c85091099217636487ed118e43e4388885d0e5e16a42d1859b06f20dc429988d119d21c044f485bf0b82) (ReplayFast.packedGroup 6 0x280432082e70d6d0c6e39785ad0b46166c1e383cb06fe10cc5918a951402115405f802f1199083e0f082050126056c39987310e5e1cb42d6859b16d22d1c50b845505ce0294012831b0cee1a641d385fb162a1e042708cc70d6a213c4888383041e2cd21c1c45b082e0f1a18dc5ad0126166c397873303c208145a384550e622da406f81d10b460c6c2e185bd08662cd487787110cfe46545ad8395074e105c3c08cba8637009405280930e661cbc1bc8371041e2cd41c1831b00da107412e8c7d049629b21c1c72f0e621ccc5b480df0126172487785fb0cfe0e9c5ad431b804a02943978733142e1cc45b480df0b7e0c6c1ea83a716b6108433f8c91040e2e8218dc5bf004a1e041e4420f812616b42d1843908660e3403685bf0f0210820f0c20503a2024c39987310b5a168c0f08433041e0c6c2e485fb0ad6036c2b6868516662c841d38b2b0cfe33a43808643070633b2342c093082e43bc65e87110c6a137c8ca456d82b61ccc398872d0b52168c34c858d074e12ec5a28b21167e105c3278cbc8ad7181430185ad0126168c219856a8637083c2d680930b460784219820506361814301856b919e151630a8658863716f418d81ef0e5a1cbc2db86f509f2036c10785ad0126168c0f08433040a0744399873106f20dc42a2860921de137c33c825514d5151606d87330e622ccc4ff83ed0fba1cec7f08fa90cf233942b68cbe8637036c2de820f0b5a024c2d181e1086608140e887330e621514865831b01261c4436586cd21de15aa2a2c0db0b7a16b404985a308661ccc2cd858d0a5e151465d8ce7082e1b3459745458b46024c2cd858d0a5e056c39687310d32036c2d684330e661514366831b9982465464a8b3313fe0c6c2b6c5df0709151639985451681083e049820f0b1a07bc6618cd10e0233242de884d198d15161d389fc841f07840498ccd041e16f4663862701b6217c1cac0930b7a331c31380db0b6e1ccc398872f0e5a1bd437b83950c7a1a1c342867919862b8c3f68b58872b024c663862703a208140ad85ad0b363ea48838a75100a426412f83950db2115401281f704990e560498cc702b616b42d483c107ce17945468ffb1939083e04981d118fa078465887330e62172466491a50bf6297c86983c1144a18241c241e183a2024c39987310b7e170c107839518fa331c664870119a2297c0f78ccd0d4a285454081e0872b083c06d85c3040a07442db872f0e5a0e54647854519d61bd437b84f905fe090c8aa82388a8b1c448c38ce8872b08142df85c3041e0e54380854522ee3ea43f9881914ea1e2c84c825f03a232542df820501261ccc2d6859b06f20dc412a82810c1e2d7c4ec8a570fae2e8c22a8b8b0f3115162db872f0e5a1bdc186872d0e5e16dc37b86f50126056c2d1859b0a621cdc2c684df0c6a110c3cb8ca889bf1cb439785b70fc5110e39987310f910e5667187012352339c1c1c72d0e5e16dc37b82ff0dea13e48e3420f8b8616fc10280930b6e1cbc39686270c06331c67187012352339c37a84f90ad508160ad843f040a11141c185bf072a083c31389ed17fe0e348e6420f872a0e0c2e185bf040a10fc0e8815b041e00941dd838d07220f54221902909be338c5e9841d04ed137e39985fd20521104172841d1499110e39989ff0c1217f44ec420f872a0e0c2e185bf040a111421f81d10e661cc45f58bff1802083c1c883d510222e0a1cac3830b7e0814222880d087e07440ad87330e5e0de41b480df104a184c8588a1707760e341ca83d5166a10742109191232611065dd8207170110865ff83c9a0522f4a1c1c0930e661cbc2d685a308660e0c46784210c262cd21c1c3830b5a168c1028445087e16a42cd837906ea0dc41b48417083a0f2465d8bc3004a219410744218b5a024c2d1843313da036c0e88205101a10fc2db815b0e661cbc396837906ea0dc41b48a9321620eec1e0842120fa0e143e690d30e7616cc3658cb7192910862d680930b4610cc399837906e209541218a4c86370b9c32087cd21a620642d9860f0d9619e418d81bd158619a4592854509be1c0c87286b2870716b404985a3086608140e887330e62175c2de85fb07ba0f0421089ed0b5a024c2d18433088a1104221843f06f20dd41b88369070641f46478417141d0e0e2d680930b4610cc3998383100e27fc50484170ad90e0e06d85ad0126168c21987330e62211420b8b33141e0e0a422c5b702b61cbc39685ad0b52168c2cd8cbd07921c040128cc1077e460437a48078e660de41b88807164a182412a8a5c900f1ccc39887230a8a15b420b8b3304ee0b9c26f8b7721a9200684488008adb32f413b86490caa182453c4421901a10fc0ad87330e621cbc06f88250c2642c45b48a17166a0efc20b83eb18f232f45c78b6303fe460464c8b530c8a0b32102c80d087e074404985b702b61ccc398872f0e5a16b42d1859b16e631f442280df104a184c2b690b116d2285c1dd83c1150210cc6588b3508462f1c1028cc70b7a0f746648b9303fe32740fc841f16a6194c24a8acf198625a414f848f0dee14d220fc093196216a42d1849309760e1c2c690d323490816399872f0b5a024c2d18433166a107c210873116d20b9c2eb82050b92201c2498669070e2b3c3e681bd10321832403c6410e5e1cc43998b6901be1c8c5a9866f09be)))) (q (q (ReplayFast.packedGroup 6 0x2a1c06d8ab514ea0e9c7d486791f4d072e020815b0b76072c30041cd8e661cbc06d8ab70d9a2aba0e5cbf9193a098c39b90c10596403c3c88fdf1f6608dc12187f318fa071e52f91ba832f0cfc59940c98c0a2c92049c14112e9013e399872f0ed101261bc837506e20da420e84171785010602081d10b5203242f785ad0b8e0f9c109836900a2072c0e685c50b460dd408d84bb0b1a4292020c37106f2095406481d106ea17bc117804f0092010418d8093032e1ffc17290af04ed065e04981d103fa03241e085ef0b6e1cbc39681970dee0bfc0e38cc718fa2cdc12187391039071e0e880c90bde1cb439785b7032e1bd437b82ff09f207f41e0916b103a071c59b89f6838f024c0e881fd01920f041ba83790bde08bc1ea872d0e5e16dc0cb86f509f21bdc17f916b103a01240208371000e172412a804f0e6609dc11c805f23921e9c6b689571fee0fcc30988b7129217940388bd2832f0de406481d106ea17bc11389b50b46166c049853506e2074406485ef06ea0de411783d50b920954020831b078207f40ad85ad0b52065c0f08455077e0a0c26b41978b46166c29a836906e20c3c1bc825506ea0b944ab8197038e33043eb899d20dd071e38890ef11ad065e51e8cd0819307441bc83710192071c12a4105936a3332064c093019207440fe85ad0b46166c08285c70b8a170483381cb19623324663862704fe09242119107178e20142f283c3172642040f08454820b024c06481d10b5a168c63e824304ee041421c843300be16fc0cb41058126032463e824303a207f439987310e5e0de41ba8105198e08bc31381e1070629b453581ef178d09de2d6859b06f20da422a8abc83df024c2118cb1071a170c66441e1801229ea082c093019231f412181d103fa16f466481bf200a297c88340c983a207842e081f503c217042de81d103fa056c0f78417077610fc0648c8f048606fc1f78ff70f11032620b85c106e20de412a85ad0126168c2df8433040a16b4049859b08aa168c2df8433119e17041b8837904aa07440ad87310e5e1cb41b482e500be09dc30a833f0c0a40ec13880c9017e07ac4d9809f013a1a6c56d81050d02245c0928c3283df07842e0837106f209542d680930b4616fc21985bd06ea0da483e8cbd048608141ba837106f20da483e8243197a024c0f7886c84ef16b404985a30b7e10cc399872f04fe2cd480e8276871b190c32887350381081646787330e621cbc5288a4f149a190c3098ac083c30784313838c83c307842e285c31912081465d438d83a20de41ba81e10b8a16b404985a30b8610cc2fe822f0e66166c1b8836901b60e0c20b841d20fa2f0c121800914f6115413a87a50f7908160f085c50b5a024c2d185c30866105c398872f040a19bc15488cf03a207f42db872d03821e243c390051fee20641c686270c26441c1f684f90da21bd4673438d870608f4307420583c2170c2e285fd0926105c2d680930b4610cc102838383a20de41ba822f01261ccc2d6859b06d22934172800914f6115413a8765101a2a4a102c5ad0126168c0f085c30866105c46786131fd63efa0f0c1d1012616b42d181e10b8e419c0e5820519c632ec20b88cf04fe46a42a185db21950cfe398872f1672181452742e788322b02102c20503a207840e585ad0126168c83381cd0b8e166c1bc837506e20da4313908108aa009413f8417083a3f045e1427f8e661cc43978b351666194456142058b5a024c2d181e120ce171c0e882050c4e084c8bf42498e661cc43978443159e191c5b442058e6632f45cf8627082e0f0c57f41e1840a0784647420f99c618d47cb41e183a20de41ba822703c2117c0fe85b70e5e1cb41028ceb0dea1bdc27c82ff048645ac53b420583a20de41ba822703c2117c117801f0b92003c04985b702b61cbc39685ad0b3618e431a89b519ba33b437a9081077a001c22a848900be19d20f0c1d1012616b42cd81e1210210fc22a837906ea0dc41b48ac1083a41d402f8ac483c3090c883900516aa074604987330e6208140f080df041e189c30a824903a217ec6638417067d074610782490c0e078406f86150c4e08140e8827f082e0b9c19fccbb0b86338c8d486a885cf105c2df85bd07ba31e465e8b8f05ce07be31b91770c6a07bc65f42e7882e1fcc26f878b19823e74388918c84ff0f0410782490c0e0784313820503a2024c398872f18fa331c2df85bd1962332452f841f0b661fcc869878b070e070c24a865319862d2c1d3848c8493083c31380930e661cc41248cc70b7e16f42fd8cb119920f041c28a5f218509260f080df041e1854313862b040a0744049815b0e621cbc39687230b5a166c13f831b16462a545008b3908aa0e9c06482e70d322cb44d9867f09b615a40d5833f1922339435a85bd07ba211c4298ba110d22a740ff871b049232a422f875e8637024c2d685a3071a10ca13fc1e101be083c30a820501261ccc398872f0b5a168c2cd85fb04fe2d2c59c8a1b15762c6422a8433073642c405f805721d2235213fc7330e6217ec0f080df041e185410280930e5e16b42d1859b06362c045848a8b08660e6c22a90b104fd0c6e107862703a22dd40f080df0c2a18a410280930e46138418d87b9122221441c185c319c646a47d485db0e76339c1f6871309fa200a1c1c0930e5e16b42d184330b92) (q (ReplayFast.packedGroup 6 0x168c1b88193031206540418394832b168c0c9837103120c6c63580c90e5e0654107839500be0214604818d12fe181c4d9420f832a168c0c9837103120c6c63580c90c0618141ca805f010a30240c68974832b168c0c9837103120c6c63580c90e661cbc1ca805f010a30240c689c9136218244be419381920e540bbc31b020a16b42d1837906e201840328259087203e43eb8bdd181205ae1238975116204ce05480a70cb10326064859b06d2068c0d38065038e0cea089c0e300a903262cd83690346069c03283950b5a168c21980c90b360da40d181a700ca071c082872f00223e8c0b5804905ca2942064c59b06d2068c0d3806501920c74099839500821cc439781128193166c1b481a3034e019402087310e5e03241ca8133022719b4089866a82d7071c1bc837100223e8c12e41338b360da40d1872f0e5a04cc0b5815102a61be20b5c59b06d2069c0d18065072a025c082873306f20dc400b80110032012412e895f0c0a250a04bc1c70b5a168c04b843882670c6c020815b0e661cc467591790c9e04cc2c68ced0d4a339c2f981290782456466041338636040467040c98b360da40d181a700ca071c1bc837506e203243b0906c8193166c1b481a3034e029403280e10b5a168c21c854b02d604ec18d81c7020a0de41b88fa302e609743ba87770e86219c381864f0ca2032409981150016006407e8049118a09fc517806f143104ce0e3901c819316b42d18439020a010439991030092032452440e18b360da40d181c712d1025e81484328123166c1b480970122069c2d685a313f210e41168432812f16b42d189f9086610e400a806d01b6037c302831b038e0104396837906ea0dc41b4906d07aa472c084810b012e0c742a581770eee219c381865121ea28c204bd0f5129902462d685a313f210e403680db01be181418d872d0e4604cc04b80e111ea239448181ab063a152c0ba80910eea1ddc82a887d0e86219c144846514321c0c0c9819506be1ac43e140e1812e04cc2d685a313f210e421980db01be181418d872d023e0dfc03689811282024418e854b114a05d40708777135a219c1c587030c9e26fa093c17514321d0c3ba40978b5a168c4fc843306fe10e403680db01be18140e380410e621cbc3968085012e023c4c089031176049c0708a63148a0e9c1c5866b14b6033453080a90c9e3002099c5ad0b4627e42198439002a071c87980db0266083c31383af020a04ec2d685a313f210cc09480db01be1814463831b038e056c673873719461fcc39e87b504710ebe2c685ad0b4627e4219812901b6189c672420f82060eba099c13b0b5a168c4fc843306fe037c18d81050e5a166c3218133041e14c41d7850712ca246c17484e31011083e23d858d108104ce2d685a313f210cc09480db06ea0da433b863d0cfa04cc16d83af123e189c10743af8b5a168c4fc843302521c5c06d404f8e661cbc0278a4b14ce180c532404f847a1ccc3978fa5009d0eae02089188737080c0f24395838e001a1c6c43f139d0e0e020849322050c6e364815b0082423a13ec30104750936300900a8493097c32c422d838e40a20e5cf93201d071e01380251fce00848588027038e08f4082837906ea08dc3d390d3049209f4651822d049a1f8425e83ab0396279a13ec04102b61ccc39885f302520f0450e8c988493071c010802706e20de412a800100820dd4124822d057e076a124c1c7047a08dc3d18f930082056c39987311fca17d2122c7330e5e2a7c32c86031535071e0138025038e0de41ba836904de091425e824903960b6c4308fe704f9092612284bd004a0de41b4826f038e000400280410b5a168c1ba81d90042072c07d822d05b604a4219809d1fce09f40e84245849200940e3837906d209bc01081f5048a3f9c126c7e1075e277a124c02506f20da413781c700020014082804102b61ccc39885ad0b460dd40ec802101f608b42f98129075e10cc04e80490f36099454842458082056c399873106f20dd44fb82250be907461238bd8838f009413b4105838e01040ad85ad0b46166c01381d1196204141ea895b228e0eea082cb93020a33240e88cb1123e330c1268cc70082011c0e389b5217a333463e863d040e0924803410594be093466386270082011c0e39107100a1784352810483a3093466386270082011c39987310e5e16b42d4837f0636332452f81d107ce2c4c58a864f22b1074618d8cc903a231f42d685a306fe10cc1268cc70c4e071c013815b06f20da47d08213001a09142118bc71f8209d218dc1d1217a31f20e8c24d198e010402381d10f160c6c66480410e621cbc336833f85523ef218dc37f049a331c3138041008e190452f85b3220e434c40283870bc2193c38a424d825232c40e38adf18fa0104399815b0e6217cc1e085f503fa07443c58243037d09262d990d30082011c398872f0d4a332433584b90e6201043978740838f27d40e341ef8c7616ca0e8c0410e621cbc3e887f3070e297c8e741cb82b61cc43968698838f09340e881cb193a01040ad80250776071c8e0873700ca033c00385ad06f242d48b141c783a2056c0e580250776327402087330e620de41ba81c70be9074664e804102b61ccc398837906ea074466385f50be6071e1ee81fd044a071c80941d1887e01040ad87330e621cb402386272132) (ReplayFast.packedGroup 6 0x187c85e843f05020954652409d80821ccc0ad87310be60f042fa81fd00761cbc8bc916f025219ac3368c951982124c154809196760e1a01dc04102b61ccc398809119ce17cc09483c1198216cc8698385070e103c2118bdd008e018c24980410e66056c39885f506f616a40088007004a00ec0fa8139013a071408d40918122032467586a519da26d455f8cad0596281a064c0410e621cbc85e866d192a0a044214091808e189c0484093889e1032048cfa90f7e29d440a85e1078247448e2844f213209a4604407f80820ec2023c091063630dc03f80470b5a168c21c8049802a10ca023c07f002201fc1bc8371008e005c12e404780fe011c0248733149a024c4fc4097887e0922049c14d0209012600b82e4808f041402087330e5e1074024812912b627cc00d813107062f4c2208047012618243038a168127274c1c989d480ff0244082839500fe024c04b818d17c101fe048810506f20da420e8417175e308402f8129028e2f8413a8c2b088a189c03f409381220e5408285ad0b360de41b4809300be2f8422a8275088a09a4547409393f2166c1b483950192068c39987310b460de41b882590312024c0cb40c9812204142d685a30b360de41b8836900c2019421c8baf04b2069c54c8be1083a05aa048c7330e621cbc1bc8371012205dc0708b690c0e29c412c825500260e5404880e10e621cbc1bc837102ee1ccc5b4860714e2096402f80c881c305dc04887330e620de41b886030c1229ac12c80e11f8a0322070c73101221ccc0bb860306f20dc43048a6b04b2041420b81c70b520dd482d819501c2064c5c740e1835e1cc4048873302ee180c1bc83710c1229ac12c82550026041420d841d0826231c0e38723025e03844e385710b261de43e38007019247244b340e18e62024439981770c060de41b8860914d6038412c41958e661cc4397891d0c0624820bbc5ad0b4605dc2198439038e064e81480c9812216b42cd837906d21154064418d888a230a0bbc9f9020a0244399873116661cbc59c8605029b184c2a24147838e16b42cd9144819309d43e74091819200640648105012200440244091828e26d4048814d0b1a168c2d484bb0b5a10cc3978177031a040466d418d8c861914593417786f20da413885ad0b4610cc0828177222608b435441778b1a0414020815b0e661cc486183851f7e0f040e785f32201051e04880c9029a0c6c020815b0e661cc40a38ced19d645e466091950d4a06346734147829a04140bb80490026051a0bbc5ad0b4610cc08281770cf2005c0cd418d8b6617cc8698b1c82ef04141bc837119d205dc009825903a208120bbc10506f20dc412a8861040905360208fc8828f041427f90ee826304a43e040c981920e5206ec9f10f7d032604880c9031a0374098809300ca0de41b882590b5a166c1b4845504ea051c5d4824704ed051e082844513c1024e1bc837104b216b42d18439020a0104397872d0b36024c37c84f90a62051c0a6804902ee0e920a6c7330e5e053445f87330e5e258430289b1027e257a0a6ca39128604fc4ba41478b1a041463387730cf2400a049c06b0e6e0de41b882590b5a168c21c8105038e01040ad85a90b360da417f85bb0de6013c0a3814d04e246e44da84d7091e024c6338773176a1a0433c819b048e4614519409386f20dc412c85ad0b4610e40c981770125064e1bc837104b216b42d18439020a1ccc39781930c12181c1f58b4683271ccc3978763136205044af414d86f20dc412c85ad0b4610e402782ff020a05340c985070b1a460a0c9c37906e209642d685a30872013c2d4859b09ae123c2cd85a909ae0de41b882590b5a168c21c81c70082056c0bb809305ca1e6c8c281fa82ef041425780488127024c4a1414d8b5a168c21c81050ee62ed4123822d1ff1051e1bc837104b216b42d18439009e071c082815b0e621cb41df84910d3210fc0a385070ee62ed41238ff8828f04140e38cdd0cf2099a098c17706362f7408287d70b46166c29a8c6b0b5a10e41bc837106d20964187804f048e04c40a68a3881bb063406e4131924e25ec0a3897081bb017c030813102020372098c5ad0b36115418d87ad020903760e3815b0b5a017c2cd8455077e0de41b4827500c20104398872f0e5a1cdc06e866b0cda04c40c986f9217a0a7c84941938b46166c244853082630de41b482750b5a166c22a81c7020a01040ad87330e6217d40fb8ca317de3f9c4ee40dd80be0de41b482750b5a166c22a8061019202440828131047a021c2fe819301ba01fc30a824481bb041406e8bef15be2ffa0c9c1050e661cbc40684450c2608b455b8be5180226444a983eb0c8604fc8e3413186f20da413a85ad0b36115408285a3194a064c13f844508662ff4094858d0261064e1bc836904ea16b42cd8455020a27ec568861521ce1824454418d819202440e3804102b616b42d1859b06f20dc41b48193072a47240c68ad302ae0214041853108aa09d40ca83bf0912440c652827f041e27aa13fc80d145608b20c6d1c901920244082872f0e5a168c1bc837106d21be40aa8189010a020c0278275032a141c0c683eb045b1ccc4068cb2831b16b42cd8455045a06341078976845b16b42cd845517fa41444f5420f8e5e063403f8605137506561bc836904ea16b42cd8455020a2f9422289bc8327))) (q (ReplayFast.packedGroup 6 0x1ca417484e310021ad2398c1b3134a06d409e89588e5f005404d472d989a10745d94723860a0a9222dc70508b51c6e0d681b1035621fc026892e82a7054c38bc55303111c562bf81a28cc30bdc33086c68e2713c425d4705877a11a41df46d98816119c20646d1801e0e7a365c247083a20ea35bc8150f091ace1ea917c8d6314a4248469b8b2e16641df88d307710e0e1a081dd0706431212ec4670322124412e848e8d0f3ea453a90988d0b17341e985bf0bed19fe0dc81b506de16bc2d28377086619f604f864f04a919d612581be8ca3070c81681e88c9f06e40da8013013519160dc81b306ee0d9c06880cd004609c2321c1b9036640ca303c1b9036617f6012844f019917be0ff919d1f3917ae81681be8bc3004404d45db970a07fc60a45b18d7219b22d6c7010c6e16a638286108b4717540fc459b8b7a1ae42fc4593860e1bda27fc2ef03f102fe23680be85e70bcc17581f8850f0f0c352838709fe179a069c2bf050d0346068800501a5163618280468ae30f7401083ba84b70a8c18f82a684af095c1b6825a8adf0dcc1b582eb04b2075202cc05900a6139c23b807e8adb16140d3456b8ad64164153456b86960df40d28579092115a62dc81fb03f20a8c1538343051a0bcc15e80468a9713b427283bc8a8b175401385370a6a15d426883be8a8716542d0845484a3093c12880468a630d342be86970e4114760e683be89ff434c40f44fd80ce113c20444e18836452c31944df8baa009c13c83bf09ce0f9a13fc29104fe106c13c44db8b9e17da24dc4e90d8111d60fc834905d6056a22fc7090e1a16542a887210df9116e1f383bc888715443854441869a1c7a21dc46f20f610f221bc70b0ce502fe14780bf01f103862b980e08863189c307442188320e1220fc3c3070909e60138278883711d43194413801a084c20942c78aaa01fa0c1c2c70305104e0ec832703b5100e01383be87ff119c22a43fb8876168421b43ed801a3e6a1e4c5810e3d0f1e2ea8aa48763149c24843af843e2a32070c4e701c10eae22283f2872b1e3c419439388520f4403f438385da0dc21bec34b0afe069a1bdc34b0b06069a1bcc44507e61d4c0594375868a069a1b8c2930642011a1b4c1b9036e007c006821300a50d7e00b81b5036e417218dc011022d0c66207838885cb006408b4281836a06dc08b427f88d60a4431942798baa0eea13bc0150b6e16e401083d512b60e8c1de83bb0862119c12ec4e5049315ec03f42458a4e102a116c41707dd083e1a2857902ba068a102c695225907d627486c483a312c426b41cf86420a920e6c0d3019e15fc1a58ff4838f17bc2f54183830607160088114832f091c78b8b29046d0656293848e8327156424741918a9e1554247418d8142026c14a80fa8303167c0c28177895605ae08e811705ea416a01dc03b15dd056e01d915a828f00ec8664139807643fa098c03b030104a601d9136820b00ec28e40e18076126a06fc03b0631036e01d9096819300ec84e409d8076428a03fc03b0b61011e1be803b808e00ec2ff807e809f09e43114041a242070a01dc04102b616ec01d804f0ef6037c38086cd01b6181402389f907ee038404e837906e2041485e80c8820b00ec04e837906e21d6456f80c984aa323406440e180760274020815b0e661cc41bc837106d209c46528255217a1d6465385f504ca28d206fc03b009e1dec04e804706f20da408280df04e204e41fb903b047a032206fc1050076037c388804f0ef613e404e804702b61ccc39785a90b360de41b48129136a04c40e68b5b04ea135c0338023089e0eec24780e1080d04a6082803b009e1dec27c815b0e621cb41bc8369097a1a6409881cd04ea008c25e815b02520efa098c03b01be1c4404e862721962b7c43080c8825300ec023837906d207342278274820b00ec06f8711008e09a45688105136a113c60241058faa011a027c03b008e01040ad87330e621cbc396837906d216ec08281290d3626d41658271009e42f4098813907fe2ac430a8b6282732b44412413180761c043678f99194d013e1bc8369025226d4138873102b61cb434d82cb007601042dd810506e209540278ca5048631cc13281e9104a1b3c7dc4129807601040ad85bb020a1c44398872f06f20dc40948c9104aa21840278c8d02621c043678ce9046a19b43d082a921b504c639788d114b104a601d81050e22027402387330e5e0de41b490bd19d21c040948b6308060ffc568882504e209d456f802313d2001c00981d08253011c397837906d2189c30a861321962b7c1388a9f07fe2ac2082c0470e5a0de41b8836901b6037c4fc860507ee0fec5a18a69101a095455990bd04e22b7c3ac40e18782124c207838b233e32fa064cf9f0469027601d873102b61cb404e869b0ade18fc31b86d1136a27d406490bd0b1a336a064c04102b616ec1b8837904aa1cc4397804f194a064414f866d2055013e02383f7009d02762b7863f0c6e1b4431d80470082056c398872f06f20dc44208ce9075619ac85e85bb0552124c64882550486070c3c4878721a63ecc1c48235081e3234027c3ff009d00ee399873106f20dc401d809d19ce03246769171050209543138770819326d4656873102b61cb401d869b0596027467387330e5e0de41b889f50c4e09940f48ab7156a1e443218a7519d6) (q (ReplayFast.packedGroup 6 0x21e0d981b502ca050c0438243012b0d7c61d4087828606cc0da8165018a06e42d785a502e6021c6268439026601b45f1805f012a2e2400e8643012e032a04ac13317c606e40d9809507e21f9439e8311046d0256093813316e2159c308860f0a7e0252093c82910563fdc39e83ef028a08da04ac1a9036a06dc2328a190eb61d0c8858803033206740978353066a049c46e4087828606cc0da816503720ddc1b781e504b216246228173010e025406281ed0c0e2f8a0f6c1b5036e029c11b87a721a6443c1c441e582e606cc0da8165028603142d785a506ee0d9c1748bb3087a0fac171838f03ca2f8c05380d9015228845c48a3b078a09ba0f2c2390f42208c3d18f93036e23e40338337144214ec5c4802b03ca07b44e8438f836e23e4007838f171200b451b43eb85d22ecc0db890107d60cdc11b87a30f423e4c4118565001e0e3c5c4802d148515960338a27036e240429d8b89005607944eb81ed987e07b4003453b837206dc00e80550c1e0f943138c5a87d70ddc1b38be3014e03640548a2717122954137800f078b0fe453e42e9837206d4031801101310b8e0628567066a0fa40d981b502ca050c1718be3033a1df43fb82e9066e410c11b433780ce06e40d9825f0196008c1328c3e85d314fc36a850e85c7050c0d981b502ca031405382370f42208c30886d505c617fc63442e3836606d40b28aab18d105ce0a181b3036a0594062836f06ee0b8c12c8943149628e42a08567066a0c4c17483370d92143c3fd877902e50cde1b785a50e1631a436a8a5085d304cc0ce877d20aa05ca171c1b9036a0dbc1bb809f04aa193c02f806317c604cc62642898b7a1ae42f9414d905e1872062c143036606d40b283c507d603140a685a506de1c34313872918b50536144814d06260fac1e281b3036a05940a181b90df617fc62682e305d2180c18e8be3066e017c322843f06221962271c25f01950cde0d9836f0b5e16941bb843904b225d218ec44510950ba62ce81b903660dbc2d783771386228c4bf854104b201b409380a5088a11544dd42e3862606e40d9837706ce181411882471386228c4ca8541219e049a0a6c289036626942a081b9112a03141f583c5036a05940a1859d0b5e16941b387210c4e316c0a685ff0dce31344d4831d0c0618144d08ff9087211140368126829b0dbc2d28730818b0fac1e28289028606cc0da81650dfa1be42ff814d135618540628984829b06cc0da816502860f141f5862718b60dbc37e85ff0b6e16e437c86c9051206e41bb83670626138c2a0814d114a0b8c13a80a5024e01b4037825913010b8e0d9836f06ee265c134826504622f8c61f89810046450c12a414d8a823134313862b0c5216941b7870d16e206cc0d481b7066e159430a86130d52031447582e31306197c4c9867905d103163098c4d037206cc1bb836704ea031444d864500be2ecc396814c818b0ddc1b3827104ea189c62d85a506de1c342db85b90c4a031429d83d30d0a17cc0f5865f054114ee62681b9036616bc2d28c45086619fc20b889917660536037814c89c7189c62d8c4d0c5616941b7870d0dfe18945b881b303520ddc1b381b711e6271419b86150c26263c4db83f305c609d43ee8999018a208c32f8aed0be62ecc1e9867e87d7050c0d981b502ca16741b38c6907d61c7c27186d50d9e2712271c7f913490fae0d981b502ca050c63485a506de1c2c2ce8367138626a436d871f1399051612f81b9036610fc0a243c5828606cc0da816506de16bc2d28377078a1c2c6348631134e270436a89c8878b0a240d981b502ca050c1f584e30e1e14ec12f860b0dfe188437d8837107217fc7fb873d189a0f141f7453b836614ec35a89908a77138c1f58289028606cc0da81650b3a06e41b785af06ee18c44d389b90c161bfc37d85ff08aa009429d460b836606e42d783770c62228438781b50c3620b4411860b0c1a103c038823d013e2eca271c3eb028606cc0da81650b3a06e41b785af06ee1bf437c86310bfe1bfc4d389b908aa009427189910a77032c118805f04b225f2271cc4d037206d406284e3081e105c396872f1889138e1f790410fb90fae1448143036606d40b285af0b4a0ddc1b3843f0a761ccc37e86310bfe27044e58619189a26441f5827509c626c2399c5af06ee18c421f81b9036622844e486e70e6626440a2c0d102891cce0d981b911422704387825f087e06e40da861d105a208c305860d081e01c41f5823d080a027c6ca453b887e050c0d981b502ca16bc2d283770dfe18c44e086fb0bfe31341f5844513622f8c271c43900be1912144c1b3036a16bc1bb82890c6224ea144c1b3036a24e44968165028616bc2d28289127e1b54301860518d224c449386fb0bfe313421c808709c610fc222864517c5138e2ce81b9036606d42d789330cb21154188c25f004a032a144c1b3036a05940a1862718b606e443f8465051206dc46c8939125a2dc40d4836f0b4a1c2c38687290d92250437e83370aca185430985ff189a1aa4171892b0cbe199c49e893509c619e429d42e386220b8c3dd414581562f8a0a1c145029e050a398c5610e1a1bea0a2c143036606d4398814512591cc60a5814382861cc235ac5af06ee18c20a1c1430d691ca62ce83670dce158439046b5836606d40a489388d2f0a9c34b849085d3) (ReplayFast.packedGroup 6 0x16d417985b7008e08640fb873108be056c1479133013e06140888545091d00ee01381f9054e086439c803a8adb12f418843b585520ed4394856d0ade090c20b81c30f12434c7fb838507de0f0421f82788adb0aa41da87290ad918ae0138303043e2a340fc82050e5d16361e084bd03c50ed6706858d00c20ed22c6c02715c103ee07d80c8863708040ff8d0c81f703ec2c68493091e13e418d865b0c5519760bc81168637123426584d1091e16dc0318511231e1de42fe81b5063517f6031842700fe111c204458d8552163407d82a900c619748c7875b220e40140e081ff0bfa343a2c6c6cd0bfa163207dc2a901f61aa22b7ce35092a38c22b6c56d0ade040420b8e308f2f03c422a478183fe342a3bec44d084d026604c8f8b01410c9e19382548ef7001400884eb09ce045c03e80548ef30bd43ba477781fe34023bac4eb20b51dc61e187708ee7430c1714771840e02423b7c1b5037202623b4c1c30c221d9640c87868ec738143afc0ff1be51d6e2fe8e1e8cbb384403191071fc2202c1c4865d081e1c041228e148cb70aa407dc24314f1032607d80c90cb51d660c280a08ca710fc18840c986fe032432982a505fe090c87047438e421bd22a0c341008d109e21385408e831134268869a8cb703ec32d837f01911ce61a087388e6f16d439b473986860f1a39bc4cb0a961232124c40d0db20922315c8491c15032606485c8830306dc39b40c98022032426584d1004e16d415282a305a6081431581f70e5e09e418183d7030213d403f8737836a0452397c3a70e5e1cda315c219043e027431540c9804e16d424683110e0a1244255854b0aea032403f81b702291cde1d3907f0bf51cd626583db03c51cce14782748e63064421985a708de11c43d8472f852217ea32dc0fb0b6a14ec32d872d87824562394c02721e1196e01381e3077615ec26b84e50cb51b9e28383f08c0f08142fd453b85b20a8a1dac1031be903ee07d83b50a76124c7d4873b104e1b9c303471584ca1dfa373c5b321a64432303c6071bd11b3e6fb80ff1bc9194e70884951c190ed62b284930a76018c2db8011091a047400384d1099606141da865300fd1ad613291ae890707fc89340fb81f61ad424146cd8ae238d235acfa91f660a9417f8f90890715c470c40fb81f6120a281c3011f2103ee51f840f0b6e018c1228503054a0a8c07d848786820c3a220c4410d3d120e24184870ae238c2243c1010ae237a2241c6b51bd61aa42878def0b6a121c2d987f309063f7c15187e9059600840f381ff1a011ad628786a900c604043f98fdf0022001c15180210596342c0ff81e68d5342ac706450f8a1e386a33fc54d0aaa102a33ec2010c4119866f880ff1c05188616881e70f26278a2b2c4930ac914ee29d86211c7914ee24984950a75197e07f8dfc84bb097420544878b6e204c51f87e7081e121c27c81728cb713ac09a4653884e1022327c527048a097612e840c8c8b13bc24646438a9a01fa29dc011023a05e429d462ba0b60452314c02107ba0ef2310c1011bdd185608181011bc11836269848c8c17070432985e68c0f03fc6fd460598920a922fec8130fe628fc40d878b0cba18240e1458d9c1615c620b8a3e8adf105c6f4456d87121f443c58fbc8acf090c0204565836e06d408c4541885a01fa29fc0e1081914ee6fe853981fe37aa07dc36d06420c8c03185b7081203ec04f4537a0b613d427583b68a3b045482f811c8a1f04046f244d9820237ca264c26509b100ee2e7803a88cb0d042c641d189d60742098c0610261100e012851c870717141c14393879e0e4a0c0c01103010fae31a865a828f00640a343c585da15ba089c00902250a262e582888457170c00c91b6845308ac1b98228871f019c2fe423f802208fa1a9c28b0c6109162ff824486a3091c11b4199868e066219bc34b0e290cd627786608627019c30343118baa100a181c5cd0ae10ba61a8856c83c717540f1420589d20812171c3c3070d082e23680f8825f18ec09741ed8a72165429b41e594ea1e420cec28d0692132207dc46d01f6463c07c41998de205d62bb871e82e7018c2054145848229e20a1c4d3092104be3888690818b12b424740878b5e06d409781b9018a08f40d981650286090c61d80130132018c02f859d028a11540da80c5047a04bc0dc81b302ca050c1218c3b002602640318c4d013e103c1f787df1f96017c5f18087119208c40584145836606d40b28143025e031411e81b9048630ec009809900be2f8c03184451899049e2ce85af08a90316062809786de0ddc04b40c5825e01b40438143036606d40b280c50372027c45788b51102103c19a8567024e150418981750d921dbc88587f5033a0c74287412f810e050c0d981b502ca06e41b785af0b4a0ddc5d98259048e04bc21c872d116104be0d981b502ca050c043837706de09645d98247037222bc45a81270d9222041898541018a159c19a83e90a1e1fec3db8302824f06e41b785a50e1631a436a88b8810f050c0d981b502ca06e40db8087024e31340a28003000a018c0978bb31712108c1058c44828b103c0dc81b506de16941bb83670816101c2ff870b18d20f2433e81b9036a0dbc1bb8bb304b201c4123818f128e1b344a5412f80c6019c5d980d917c5049e20781b9036a0dbc1bb83e90e5a027c04bc35f04a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9044bd417384de2594028c173036206ac041888f04de0bbc005810702120a5c0ce889104622254191809d031201442ae8898852f06ac0d888931306223a0b9c1b10356020c447826f001205cc44c8085020e224c003803d130505ce0d581b102e6225414f889304de0bbc04e80830012223c08482971122260c028c1b1035622742078051042e225c1cf838117e2098c64b4297835606c4449888f033a260a0b9c083001206c40d5888f04de08c4448819d111a041c4c08892810709bc4bb826f065a1d1c0d881ab155a2264157808300120bbc0d48341061e02741b8800714fa0a5c446803f05b6228444b85dd0c06228c2af870d0dda1bac1418561113e05cc6698cc50a0e3162157c58b06b60d640d881ab0e2e06240838109113e157c449889d114619544ca889506820c3c36482ae932b19542c5835b06b21b54157c2af0e0509be0d781b1035621c41378747865a02343a385a1031109be0d881ab035e21c4474826f11de08c447583490e6509be0d581af11d206c44388341053e23b44c8808900fa03bc0038a7d007209bc47381d511d606f60de8be704c631b23a3c08d0e8d247611888ea811f023c48e499382a226465fa800b0235263e00e8760930b157c3864965801625924c1c88d130307540de897f982603fc61c497b976203fc5d54977820e0a9248dc4791235245e160891692e30cb40238293052a014a1b4c5d506d1259e14f8491091e04440b2816700ca0df24b2c037000d25860d781ad036206ac46c804310fd257e244815902321dd6177877492b30bbc82d475980c61dbc03f84270eb11506175854092af0b5415a82a2900f201c11b4953822a046c2ac8188929b17342dd494b8a9a15dc03f494983fe40c2284c9491296141c2848f5092973d642858f4c92933b3476285051d8519fe79184231b65092633f8248928f11ac57543f58a9e0fd429a41d7858217140eb483f854e20fc152493f8fbe24e64178682926b1c44758492f89ae139c1dd492d82c224ae1a582a68f63032c3d880ce924311e4319491f8abe062248ec55d0311246e14e80f89233000416082a3122f0e0c1524911891a00042e180e091eb0d24148804686a708542e081db03ae00041a99142817b026c23680bd031909762dc825c8493139412448f38a9a13942b9807e81c303841d148dd98ae19c246bc41907e103861d280e1091d23562bb8490858f0e8c1d084e5058d234e1eb914b0be5234603180691b1d031e0638168908f16f4423477b89ca1dea436c5d510d90da600f83688a7f019c29f46bd8b9a1af2327c5ff0c9d16c62de85b0914b16f44524113803a044a431c00f10c51d6e034875a8c53173431448cf804a2b72466c17902c1232605984f905fe062c0b4432f85260cbc12c48c78402418a461c8c3118b16f431544758b8211d2315c5cf0c55230e2e783030c520f7410f857b215217e245dc5cf0bfe1caa436c02710d922e682d859f031122de00681da908f172c18183dd108d212e033844f004a212a436c30307ba087c005886c9163113c53f475b8bfe1d6a454c471115122be2fc88a9853618c223ac5cf08e9229635c866a91371664299486d83ee02fc02b48698afa1c72433c7110f51072e0e587ca90cb3f7c80748618832090441d465b8552196c338485f98fe19c242eceeb0c7a2072429c81f0c7a3a8a428c4230709117e22f81be909f0994400484d8fa21f947db46bd87b61af42f9484b877614fc1df43c987921a62398c2a90e61211e35c82890bf20a6c83f47158f7e3e4c38a48458c4e41a2209c8130f1e04ba1b4c3690825210e35c86708a7f0c4c227853f09f9210635c86988eab1d5405847ab9ed618ec7b4441388263e8410987ab03f2076c145834905e6011a23ad143042a076c23a81d8868f0d1c39048338ce619ac17b81f48bfb17fc2fe48258bfe16ea40fce950c763a5a40ecedd0c763b7a408c26523aa3e4201dc03b1ac9074e211824b03a5203631a8266901716d431585c890130f045024807a08e183a401c7f90e5d200612182368fff421411646b78d6e2cda3fdc07f020a12a424547f9882e1fa23fbc4d3077d1fd6229844b00fd1fb63c487e9a1a63fdc7d647e7888a273a37bc2431615199633286f68fc711ec31e82668efb111435745fd8efa148428b85fc8bd7080413285ea8c5718ac314477d881a1df420547e1869209ba3ebc40d0fae10220c3c18702311c3e351870f0d310f2634f834d07911f5e1fa827901c20c423eac2f10d8d1f3e1a281a283cb189c0f241e1881e07823e4c597034d1f1e3e485c10f8d1f2675685bd1d5d1f1e2e28ee08f871d3c3c447c19da616f476847bd8b8a170c75347b7848e08e23dace930b7a3a423d8c58303451eb63d68dbf0b8637523d6c5bd0b7e37023d2ced90b7a3b6a3cdc2010ce91d9610085eb8bd646ba3adc52d08191cc637f87688e5f090c58846cd8946122a32dc6a30bcd187e0fb81fb05da08ba305c2070c1515be02a912300a5074e2d98fa9220e434c40c900503a60e1222fc7650c1d0ed642e87cc83cb187c0f291ae869f0a3c02341d383a6183a07dc34f0345032622f91328077032407d803b076906162ba8b5c80770dfc15d85c9004e16d4008800700c615bc01d82d705b20a7c0c2456f86ee16942d781b503720c9c8b24185804e0044003806312d2) (ReplayFast.packedGroup 6 0xf4c83c44618de61caa22cc06902c10f3612385ac856306e40d982b1079a116403a888f015a22aa22cc1b9036606d444180ad10fd0f360d981b500e602a4038892685630f2c03882b0879706e40da88b300ea221a1c0c52f02c50dee31d886686bb01940b1435b84d2203a1acc44504d21a0a1aac1ab18490d2e186852b010d0d167dd832d9f2a403a175cc4d01fe3092174c031005e21d2158c1b3036a25440538932855f16741b785a506ce0c3c29a8086852f3ecc4b541ad8f121e1c7fb8fb3035a0fca118c2630ec908360808b968417040c61441f585860a8a0f8c101179506f60808bfa8363005c1648180835f0ddc1b7835f04a5069604385ab0b3a06cc1b785af06ce06920d6c23909f20bfc04341ab863a2f7a0d4c48d09f2124c7f641a582620c3a0d0c1b9036e15ba0cec4b3096e01fa0bfc01d15b905ce15982a282af15ec26b415589de315a0a9c4b90b8619c20a8c345125503a6384870d0a2641ca071c00103e20752061c6c503ea1912060c1f9051a07ea05ac21704da2a32047c325061d023639086ad218d014617a82a2809b0a6407e404b89ca155c03f404380c2018c29a40398016010c0268039003a001c1a581ad036203040618065016a220c0d188870b0a18644454043809a007401c81ad036206ac43f8961008602dc0034043835a00e40d581b110fe013407580e912c20074028893b011e00e40d681ab1252010c0d8887f0096249438d85910b1e0d741ad802907961f6c3cf808c811f175c3194051835a06ac49481b100a221fa046c2650419014630b91091265013601c81ad036206ac026805110fe246c49d808d1266082c05f82951252249c1348247174902360d881ab035a21fc3098941069a185c399892880a30d2c0d3837d0b060142026c04d06f6010c01c81ad036206ac43f871b009603c40778925011a175c2ee8633127502360d680390356010c0d8887f009603bc38d8029011a077c3f08150811b06b40d589250b22163c1ae835b010708343ce87b90795013602182ef007206b40d881ab0106023401b804b011e249449b804d0e36038c181827904e632840a8c2651251038e2eb85df127a1a540fa408f869625a40d0408d90fe0df44444083897a014602182ef007200841dc83bf06220f042e8871b06960b6a021c1af007206b40d588d900860d2c0d082e9034e160c041806100a21162041c1ad035e238447281b110de246c30988e280a306b40d7800d0012095c04788da808706b40d78039036221bc0d588d9016a263a01cc051008600e41a581af035202341758329008e054c14f8083052a0d3c074829d06fa038c09d81a705d2160c088815102aa08c44898617122905560d789071216184c48641518b160d641aa8587035e240447c88ff11fa240c23e86db0a19038e0d285950311020e005805100720ca40d781b1053e0d2c0d482eb008e020c1468053003e00741394083810621d44b8801d034e0ba42c1887d0c3221ea046c051008600e44c982a4810721d4439823110ed014601c810700a20544152405180720d2c02181a30b2a041c0c483230549010e01c834b02f23f140d04039835e06a40d881ab00a2010c4388083001205fc04680e301de23a40aa801f0fc223ac11888ef0a8200e40d581af11da23a447381d50379055604183a900a1020e0d881ab035e010c438808311d20cb4230408382aa00340d881ab035e010c438805102ae00e485388ef010624720abc23d02aa00341e281b1035606bc021887103520754194834f11d608c414f88ee810700e4041819c82ab010c0d581af02ae05cc0aa4083810642ea0b9c32d04a5055e0d881ab035e010c438829502ab023c474404380a2041c0ab8037054a0554021415782ae0424083800b0b1e162c1ad8359036206ac449889d114619540b981bb05621ebc3f8849d052e43140808c2c852f0144005829682e701440bc8172852f00f4853897682e706c40d58257011e223a0abc1b10356055c0b9888f020e01440bd817d02f2002c12b826f007a429c152426fa18a1c320b9c10700a205e4005823d12ee429c01e81d5011d055e084810700a205ec0be817900160bbc0d481ab0096013423081d504de0d3c4b28155055e06ac0aa806907020a5c0b98156869f0d241a743818da211cc0b7426f809a012c01b8109020e05f40bc85910b1e162c1ae835b035600a43b0806900ca246c4b6897312f225bc4be85dd04de0f343e987db21061e7c24f820d0c9a4182137c37f070225d40b9c4730869055e0b9838104dd020e0ab800680fb0d0416d40438086001a028c07d131e014203ec051035e06a40d881ab00be01f4041887101d202dc475823111de0c8c2a08990855f267c11889868107014404182ef01d202744bb4297977e090463a426f934608c44c64173931208c44d0408f8486091c5db408380a201f402f808306460ca41524083836206ac0c4855d0abe226430488a280fb014402f81af036206ac03e8871111e0cb4157407d80a2017c0748b5700a203ac033805f000606bc0d588e9009a01f42ae8435021205ba03ec1ab00a2019c02f8975010603fc03e408397621074625407d975610746114051835609bc04180510086012c0268107021207540b9807d052e25cc4bc808f073e25d41c08c1d01fe310a047c473011e0db407c429792fe)) (q (ReplayFast.packedGroup 6 0x17439e892280bb017405580878092040407f8bcb0c062eca02ec7e5014a06e40da8097055e027c5ed8bc507562f143e8859d037206cc0da85af036e13e428281631796000c002848f09260e1c1e0805516fa0b8c5e885cd2341010e2ce85a505fe021c0a0804300ba02541af8bb8812b0bfc09f80950c0618cc02e81a1012e06c420c813d048b0d7c5f4413d836606d4099c20b027a082c02481b5036e047c099823380de237a105c049037206cc0db8899023e21e20d8c35f18f506861af8c7680bb0bfc043813f028216742d28043012a180c3198097054a0ddc1b381a117822fcc657824100ba0aa40d6d0db0fb90686301859d0b4a010c15484f903422f145ed8ba705862f540d5c6370fcd068630184f90482070c3c48ff711ae2fdc2ce85a5008616bc3fe8148812b0bfc04381410b3a1694021853500ce100417f82a5009203fc1548bb317c602540a4c36f06ee06ec12082530386029c3c3825f1fd1050617f82a505520a9c043859d036606d42d281610a6a02ac1af81a102820b640d28c691766318c120863b14f105060d981b505fe05840a0835f034216942ce8087029214d20d2c0ff0091052617f82a706be02ac0d981b502c20b2c15282a902910686649830118750526024814901fe09045d9414984ca012407f8c3f0ca230ea0a0cc3f060232aa09fc0870b3a06cc0da85a50a6611642974121836606d40b140ad809206cc0db80ad1336047c48740ad809206cc0db812b024223c2029c00b14f90126029804880bb09d42b7404980ba30940248417183d017602e805380a630bc25c8053185e170c024840f2205017602e8bad0092108c60f40ab837206d403185e0809301245d68053185e06e40d981b1182a090416182a5030202ac17f80030002002c3e68b850e9a3ecc5b6823309c62f7a055c1b5036e060408c801909260e2460f40778f4e20a411c86110da616ca024c049184a017603180110a1901260298c2f037206d42d785a507d2025c03b80ad013e01240a08433002a1dbc02f80ab0dd61ba40434049815a0fa404b81b9036a0174024876f211a017c6068bdf088a0fbc3f2873d17be16740d981b50b5e1154134898b12a204fc11d4049837206d404f85af0b4a012202ec37706ce01720a0c5af0b4a1cfc21940ad80ee0fa404b81b9036606d40568149034225d44a181a501a2097c11b87a71fee0fc427c8141010e0c3460641a5815a0fa404b8149034206d44a181b312ea10fc7fc82ff027e18cc60641a18b5e169421c415f8c4e29320a4c1ab015b19545d6407787d2025c0298c2f036606d41578077034a2eb40b18003015a0fa4157807706ba0d5203bc3e9055e025c2ce81b9036606d42d281b709f20fc43ee87e50e961cf40a481610c66000c002804317be2eb403b824116da2e140d08863183d01de0298077185d05260298c2f055e025c0dc81b305fe057c11c823b04be09a45ef80cb00021dbc5d680ad848201de5738c1480a7159403b8bad00220aa40dc81b5036e1434002806100c630346128097013e103c08b8493020630a41728c1f06be30547e18fed03fa13e402980870bb60a7c2d140ab984a2f7c2ce85af06ee0d9c1aa84550c6209d42228269143d024617f804080ef182403b8bdf0aca0aa40488c0d020630a417280ad00ce01dc5ef8565055201b40488c0d020630a41728c1f015a1ab40d68245015630d40a4814b0dc506b62d785a5087902ae21181b3036a02ac09ec93100de25d2056cc1f181a06ec03681b3036a0dbc2d785a506ee309421a8419015602b4498806f04a625d2056cc25181a05240a58860815706e40d981b50279024603280aa80ef01b42b282a9037206cc1b78377012201dc1af8c1504a609040e1888f0f0e02b47f4413d910a04f444c407786be15941548c1500ee02ac0348241184a06b40e14077982a19042b2836f0502024403682a90b5606e40d985a506ee303430981c30f121e1c3a78fb300ee01e41058c1f09761064612825306ae223c61a81410a4e22d2140c0910aca0aa43798c150502000c34180ab0e123032055c1b3036a058417f80aa8e13305412087088b47168c60c4709837206cc0da888f027a2202341c06d0d051bce0da81b7002e045a048c1b5036e03645c2800b022e159424980d9170a002c15481b9036e218c0108c1f00a601540fe83c10122182232ac35f0c27090460a420b895e082a304c35f1829180e0d981b50c2515963048565183e180c2118bac8acb19545ef85650c12307c3018bad03020e2400580170f9a2e1460a874d04822db232ac5650c12195460f81b9036606040018001019a10fc379841906263092379c3890f9a1cec18983ef18491ab60dd868386de0ddc12946558c062eb2319c1b3036a18ca322c097211918ce03281608c2714a403481628c1300640c04603802206022efc10101fe314a2eec0ff188908361068b848b23203c665458f84d6203a2c5c29f0301161e1af8c808b0b07fc0e0435d836606d41ae45838482231a016c9db114e00b447b432d81b2090445542b1865a40d2055c2410081029e0dc81b3036a0ac43f780a7144601bc4a740a7814e02ac4d7456f89f20fc41f9843f056115863ef87e51f26157e39e8541a01e3f5c81a450d812e1dba283c097013d0b960da81b7095e0b9224fc399091d12762e7900a88fb) (q (ReplayFast.packedGroup 6 0xa3c07c44e3880a101c2db800307490bee2df847d20321a1400082fb207a1aaa23ac341027111961518341054900c6018913488bf12c4246441b8536106a1f0c3e120f1106e2f8841a88b3090c1238d8e886b0bf427b905a807f00fc27a44278aaa11bc03f440b84d2386a18fc31f0686011a200c63f0a0a273a1efc24b083a0f2e313845e87331de408b4393894201fa1c1c5b70b7241121bbc24715da1b5411c4371840e1adc5b5436f867207a20dcc4ad03710d9e26a83be86bf1224339435d87ae01fa1aac51708150d3e00c84af01c10d2e29590c112ce2b92189c5750d350bae2ea83110e0a15d403f40a78aea1534250807f014e1522172c5790afe1242167c445127e0fca0a6c627029a1efa163c63b0e220c0413287a88437085c10d8046855f119c1ef83a0830b12340c28490850312b4070427787ba008402b4147802e051a12ec85d0c7e2072129c417117e28e2128c5ff10950386070848c84930a9c1518739063e011a122c203050d00c60188916846700c448c40e180620382106c031069d082e01882c6833b00c40ce404b8062012a0f8c03111e906f60188248837300c448841b7806209720dac031129506ce0188474836300c43eb41af80621fea0d2c0310fe9068601885fc831f00c432741818062109a0adc03104a10526018846480b300c402c414780620e0a09fc0310ad104e60188370825300c413b412180620e4a082c03102b5037e018814681b700c409c40d5806204a2056c031020902ae01880de814f00c406d407f806201fa023c031008d025e24a8fec812b00c42da83bf0aea1c1424687370c85021e2da87010c6e204c40d867b0cae1c3c36f405d884a021c0018408809300c4024808705ba0494002805c810f0f3c2128409074200143b640718062009403383b900bb23cc206404980060e64204404380ca067c06a4031836a06e4018809500860054322404380620b940248101012a01c4032800500060174021840f006206e40da81b70b0e2fec08a811704820aa41c58055172e070c03ac7c316d901c602e8043081e02540188049036606d40db81012172029c2c38cdf0032045412082a905861da43808cd880bb012405381f080870124080803100860b945e540438156048404384f90086025c03a859d0b5e017422a80708157048405580a717f5010e021809480e306d405683cb00e601c44a24121812a019409084f9010d04c600c90fc8243048404a41258b9a412a043c095026201a43018031036a06e42c481b710c60c4c0a48087041a060406c8095006201240dc81b3036a0dbc1bb81b7217204fc0558587003204541af8241053e094c4568125111d021e01881b5037216240434181812a180c189814901b206d40db81b9006216240d7824710e504c60988095036606d40c08065217106060988181006206e40db8863012e02540188049037206cc0da81b7003242340558bfb17962e5c06c8587048221cc08f888e83030d2c04a413180620b940db8031037216742d588630b4a14bc04a81b30b5e0d740988097029202ac5e58b970b0e036412088b4829306f402441418b9a402a09ec00500a9025604a80a785ca00c2021c069024100c60218031012e16ac2ce85af0b4a10f400887588087029c2d285af006210d402180110a1a017c0db81b5022e124c0dc8097211a103c02483890f9a03fc39d8be3024f11141f740a7836a16942d78031086a00440dc8097211a0baa021c0431782004404b8043178201240dc81b5211a1772021c5a50b5e00c40368043086901be25882c30ce500c6024806f0bba00c403780490696029a04ac5df009101be0dc81b5034a01bc04a8507176502560378031012e0d2c0dc81b5013e07c4024406f8092025c03a8423023e01ba03ac075012901be0da81b711be06e40db88fb00de21e203ac1b9036606d403a893100de226203ac1b9036606d403a807310fd02ae08080488153002c0bf4031837206d401880a90a0e2f02054c031012e01240dc81b706be31dc1208095023e04f443940a7820232d204ac1b9036606d44ba892700e2223a02ec049037206d40db80a90416047c04a88728087012408080ff196a180c6224031808606e40d9805d01560abc01880a7199e2fdc0328025215e0334065825f04761e84802800b087e2e4412f835f18f609040e18f9d0552326c29d8590814f0abc04b8419024e05041f780ad0fca029c39e9036828306e40d9843f02820d7406884f904be3f8c46b414184820912093c049036606dc47d811f12e902b60dc81b51196291c037895c814f0abc0dc81b3024e18cc03280cb0002162c05640318156025c02e80430b3a16bc052803104be115405341338482448433a4031812e01b40dc81b5036e08ec0a087a70f4210fc869900502660d7c63d8241029219d415481810232002c2498b91070e03640188872826706cc0da84190265050602481b5036e08ec16787a3023e3f2c058813d00e608ca09ec1b5036e236c03888fa8157017418980ab00da0dbc1bb836704ea09641238423144502ae12f831300ba16741b3871f04d209946038bed078e0b64601871106be01b40dc81b506de0ddc1298be9031e0904529409580ea21ba02ec04300ba02545d381b903660c4c01282af178a01941ae80cd019613e43e24095837206d4283405d8086) (ReplayFast.packedGroup 6 0xa8c33782f10d2a030a444c7d12219221e2da831e87c700dc4ac4081803e169c1f1800f0da2015c1d185b5010207da442c63b0fe50c66249831882df0d940b7488384362a32028c2ef00a1220605e896890ff0184466487da28201940308d6a90f712bc25885c890f3091c40348778b6a0bca346c6a50c6a1a3243ac027063d210e2ea86028f633e3c15182d3008d1ae6228807e8d0f17fc39f461f87a2132c1de4299840645ca0b7c2990f61044e2cf84eb022605ba27fc4c506790be617c84fe8bf3141c30f422f86c608ba198c331130917ce21f825f0d0d176612185d885d311142ec402d8bf222a42f9402b805a0ba445e802b1209133e13484ce87330e6408e469f8a2201fa0bac6b9016e1a7c1a6817489df19b433984ef18fd1df6135877c8a771744179c0270a760b6417947c583fe16ba22ec54f08ba14d238dcd7104823832175c54d0a960baa353c2150d4d11d638d82a481a7005c2e082bf0fb2034c151847503b9151e16285468f77081c0e047b9896a2372286c4f30a1908461768210817b018405e4071889e01c2021c5990085180e1ea860285fb12e417e42eb804e0baa3d7c30912591d0e3e286108d7b11bc3dc46b180221af21b4c6390d610b260068368828f0b240a341538586054a1fac57507e91c0e2de884288eb0bb423a4613864a1eba308c54f0c25109e2768426875f173c1d744fb84862c6a209c63b08250cce27684d307ae02dc0da849084ff09fc36b42ab8a2e1d0a003c17f000e01540318c6e84f7090c3c487a7037e070c11c823705c209ec15583330f750c5620b82431fda3efc27d87cd0fa23ecc40c878b047208dc30881bf03860ccc13d83150e060b8484d487384963e72438c8af0be5016602c805490df108c0cb486788d61152431c4e708ee01fa267c2651c2d03de267807e80b301fc27580f901ee0a6402c427186da09c2430c201108121760ff8841848217722bec0ad09210d1e2be8346820b0d0c082483b8a9e15cc03f482981fe3b7240ec7c31a9e08046a1480d8ba2134c1db47fd8e9a147c03f469d8fca1cf43ee90051fe51a5e29d82d90ba60bca19ac2a30922123434e86a10b960cd20bdc17b060a05821ccc39909190ade15b82bd008d14ae29590df15ca0c3486086670df20d3434b808c89130b0c152845f09620a0c08c81350912154c5b047f7804a17443fb44cd889a111c03f84ef09991fee491826912721e8a3fac41d0e491fc62228de48fdf011c0ad822103a90f8627783e083cf079c3f0d19b03811f6e1318fd11f751b5e01385d503ed1af60bc908c8d7714a40348407089a111c247849106ea13942ac807e8bbb45cc7ca901685f717341e985bf0be61af435d84ef05f50e962268447003206742ee81210749188e36b86228faf1b6c31140fb819a03ec06742818b860a022ecc2690bb225aa3e9c24b16dd1f162cb859f227504f6001813c853b0a7449047c39a723bf41018eec8f73011455c47af8dda110a3d4c42500fd1cce39987d88f3f08042d7479d89de0cd463f82a28d3b0a9c0cc869c8ef318fc883431f85460bce17982a680bb111c02e42f3818207ec179831e8edf16fc1a7476d85763e3a09cc5c1002e04e20e2c17903891d86211824b161e0e22244c48902b204623acc373207a16e42db8383053617e20c7c067031d1d36248848f0e8f1344253807e87d718d48de83ea8e7300642e38733857e1c6e09c82a286bf1bb41af470f8b6a19c21b3c5d106cd11a623484770199055e1de815707751c3601386098b7e1822105c4710415127e2e184ad073a127c1d14709803a002c857460380421acc30183ba8de7156425d469b8586093e15282a305fe0b2c158409d8d3605cc15f82a5054614741a08139064602742da821103aa07dc127909e8dc715cc29a46df82b6038a0aac1550d811b4e02f8ffe84230b6c10880468d6f1ac47bf863b1ef91ac631f863d1f111ab63568f610c7e3d52356c6370c723d6234dc2bf0a751a4e31c85008d0703fc73d467b81fe040c73e46659dba3b6c4068ece82e70b4c0b9409380ce024a32ac00500060e8c1cf85b507f20eea328c0010c9f1744269864589221234321c3bf0e0a15d42a6854b00fd18ce1918159123d068603181a08c2715d4233807e89eb13cc36142af8b7e003c3148aa912b60c0c27285550af60abc03f40a787a617342df84d3077a0edc000847d014e12420edc063031d04e61a081dd03b60bb409c40b78b962102040ca7d016e020427a460d8c6a066a304c6ab05ba0f4c301c57b0bb91336247848d0a22133403f457f8afe1ac22f4c2f10d2617a217ec5c30ce219cc00c822b02360a9408e82fd064a247c01f90a68bd317a456c45fd8c6a1a9480345f1888a10641f745e1853e44ca2efc5d50d4d177600c83a10746119c0ce403583c60f0401a45db884628fa2d7d0d7038116ae20c911486eb058c1ba81668b4b11144074565a1a615922d1c24721c1167641d823909f244643d340bd800202f22c8c2691f6906f629481bd0921039e073809a8b17145486e4587895e183204ac095092115be25790de8ad3134c74645659fee44322a4cc47022d06f62db852900d206f205ec179017914ce2db829f0cc906f60de848e86ab17fc1aa451786161bf41a682a68a1b13a40f1450786c20db413a44f78042256c1ea876c89eb)))) (q (q (ReplayFast.packedGroup 6 0x1ee20e8247037e1e2458b874f1fee01ea27bc3d900fd112634c87d50d410e86400902316d501761e7844700ba1d1c1d043439a8e356c1008d3c84e30d0c138830e8157170c2568fc701560e72050c01501410e862db83a0875b112435c439f89ee15f422683ac822f00642578835073e0f5408b43ad8032111c1d3819d073d045e00c870f095e13441cf83cf074e0eb43a6807f0aa6045a3ccc26904ca38623a3c001000610242dc83ba8817099420546bb80d214a435d84068da313f422784e30b7213921e8c3d112b6008436885b50a9515f64ad85b50d65129e25387470afa1ff40c283b68e1f12841e8839d073e000439b44e389c613f2335ce8d1d121a947454437899a1b141b582f7086d133638784cd0cd51c2e313882089c716e445844cd86561c2a214c5d1099a0f221f0c6ab0f5200041f04405899613442148799080a16dc27147998996111c3a3879889c713442658429080a16e427183cf118a12fa271c4d1099610a43a3869f09c5101602e869f080923ae12382431b4d239e00a90ec91c70f5c033869f00fe23860c8840690c7004c87646bb889e1aea272c067004a03ec43183ba8227003c27384e50225231600083a0917b170c419855101891f6e12187da90430e6c410853687470f3c1d1839d000222f2460c3cf0042130c36885b5117b119c25f453fa2620d1c85f40078042003c00340718bfe017401280670126113c425853f00e215cc29683170b6a130c15640f789aa03da3d4c5cd07a616fc438449f87a6127a156c0fb01fa0ab41b2915c85630b44158442988521ea2452c2ff1245226e2698346911341c403f488789fa153c049481d865617823e1c7e5111106a626981a902850bae2ea848d05d6124230ec5cd0e0a18741de45d38ba6050c26982eb091906de0348529036d179640e87c30bca081c793485388f618fc42948838c7e21ee0808e849017040472742f581fe3a1208bc11d05ea045a3e7c1011cb50d462118350876b108c1da83848f5b03fc75c4799891e1a7e28d869e8f27109c247469185a21dfc3c9869086a3409c1a847838202040c72747319cfa03fc76245e583fe1f0a29bc2030bc90bd617a85368e07091c1218da28c3b0f6c03f44f58f061e82178c2410f162c3209ac2fd0972054c1618fc5086a04d2102c20505e213d41de45fd848210642ce91888b1b17f42c6833c8c271c0c39888a48c0b0e2486c87cd05523ecc302459d8f4e1e843a790d3200a01e41c2802f037d14ce26282a9054a0bfc2ce44c5838643643c484931fee455c24743978b6e0e5c153434d8b6e0c2c15382a5069a0e5e299912e872318d431e8f54866318d435b42e585ca1f3a147c021111d08d6100863b03cd08362588612829304046bd40f98422075202bc01f11ca015c1d7888705ae16d444181f703fa085c07c81490576221c16c85c305960a947c782ff098a08346d68daf229236aa106c5b503ee07f405f41eb8c6e18ec6ed41499b46172412182b7054a0bfc58b40f98b6a007c02b81f7042e07f444382d711060ebc472837f0b920adc152872305fe02fc4718d7c817f090c58b4057803e221c1698799054a16d402b80b502920b5c3d888e1003e221c16c8799054a0bfc16b82d300ae16d405a87b10292097c11d873d11d6230445e4057803e221c16b8799054a07ac2db82350b86003c53e820d00d60cc408e8391072e12bc25b8057017e0a3c07c84050f62226a198c2d705b20cc419181890e2e0c3c2ca82aa841b003c152801f110e07ac1698899214e083408e839100ad08d63cc82a505fe097c47282351b4635f411d810101fe1e9c6d38d8f21a63fdc88681bd1b4908d63cc82a505fe097c12182350f4620bc43d8d81003e221c16c8dc30f320a9412f88e5101603fc3208d930f5a0c343138dc50e22187243dc25f0f320a9417f801f110e08d43d38ff721a60b6443d8d8b020203fc6e88d9d221a06f46e4487b84be1e6415282ff046a1cf43f9879911ca18f431d88e7118a21ec2e448e79b0a374c57288e690f721ec30948eb9b1622146c648e98c761c440a648e781fe365a3ccc01f110e07ac47282d305860aec1068798898b13146ec47998f32202a04ec017013923962da8fa1057e1f6456a83ec85d7009c17548e381fe363a305c78b1fbe182a3f0c7cb0fa23e4c3c5860b84021f844184287900a40141e182070c160a1a46fc5b50042237a470cd8d01fe367a46fc3d9077611b48d841e7a20e1fcc8028fdf03cd237616d805105da402209ec13d10e90e4e28d85110726123246dc20111b3098c8094187857612ac0c348cd85a2104a465c637117f1fcc2afcfdf0abd22f607f8d9c827b0b2c19e40f5800a04f480480f5044d00e601c8b7a916b16dc45086f491673e4c35a48af8c6e441a379c11b022a152c37948ad897a0cf2309c48f0b7a0a9430980c28b5f080416885ae91570adc3d848a99f7e105c58748a78b9605d2451c2a70a621be21b0c361060e023437c48a181d20cac7c742fd85860bf244ec003061a2b94296810d02cd131644382d91bae0b2c6c38413097a131444e489f897a104a44ec0951b99226615d8722912f18ec3ae489584ca0dba40bc243102d224e1538967054922462938142911f134c04a488d84be4622445c241169d1fb65a482388d2b10643f686748cdf002487640c3891a) (ReplayFast.packedGroup 6 0x441c6fa843f1fc2009458e913c91e318ec38a8e4a827b045409e8eb91d8218ec15382ff0b563ed46c8826900223fc46fb413d83ea04f236ac6d51d5516b676d8417048616b209ec13d11df18d431d8ee88dab097476f8417048621242d486d521c1237672582650efe1e441538fb315e11e7e154879e91a3183475e48b5804a2b82416c59310431c5472a47bd969208ea2b2c5650e4b1ef42f9c1011cb115962b282cb0e4a3ac42f98ebe8e4b159416587251d6a17cc75347258aca0b2c08a87250be614cc75c45f384862252299c4170a650ef601285f30779201617f87ea8e4b3a947558e4b04ca1c943bf409185460a9c15480908f97080446d8b9d1bf21a846c9461b8c360a8a3e0d1990b5d159608a81f50aca1f047658ee70f8f125431c85708f8315943dec1150ee318f40cd456583ea1b2408a877118c231947588ecb1dba3b9c2b2827a8ee307d43b881148f3b15740cd47718ee21e3e3068ec88ee3105c0cd855d0c6a090c76d82a30552131239cc4591f8a37d2399c1ff0e891bde6948ea70dee3ad2392cfdf0f851c2e15487c48a67090c29946f7854e07fc376c2ff017d1b8683b88aa8cb71fcc88391590f162014249865b03811abe15282a309de0bfc37f86e08d471b5c2ef825f059615b64078413087e15b2350c0111fe11a3e15b82a48cf31ce43ec466d83fe1fcc3a2878b059646643dd46478032054c16184b90d41186e1549010822b04540808e5088eb466c2c2445b8aee1bbc5ae4233842a0b04018823303ae0a940098ad522850fae00b8732866b12441538199066901f6151807d054909160068030827f171c1a7413da03e0a9a08acecf048a0bac12285d5022a3b0c09f8ed11d9e12f426981391da63b542ea813c86ff11d424982a907d5091675b8ecf022a3b0c09f8835048a16d41a7424589a63b5472882d1097a3b44347813989a6134426585c3095a22f41d1807e822b04fc767837f027204542ea8027048a078c04a82c908b613b42464245822a04e409f8ecf09a63b5425e80270baa3b4418f82cb0d1e1754013831f05ae171482482c109de0a9419286eb061d045609c813f1da23b3c75b81150c3616d42e88ed50c8e3b4c2468493048a34ac00687328c8f186c2e885b51daa123424882c10f3a13e4152866d05fe1bb45398ed68c373b4424684910926190c01080251a5637ec13582e2822b04e476784d31daa045419cc0170061045608a8ed282733aa409f8139067217542e88eb70c363942171c2e314820e6a30dced51da2179e1688243118d0ce6767813f1da20ce417580270ba6132c268831f1daa18ec31a8ed71da6080c33c807f1a560f6413c843f0d3217646fd43399d9e04fc7688eb704020ce424684910926190c0108d2b07860b8c3b884b10f963b4c40a86470bcd0ce61008e510996134426983391daa3b4c31d85af1f9a3b5c154879104060a8c1528fb300fe19e417f8d2b206a00841ec8dfb0be71a641dd41398be617542e88eb702723b522f9cea90c3617ca347c33d1da519e601487750911186e75487f30e7a1e2c01386f68be704fc7688eb70b2708040f34339897a134c33e8ed4827f3b3c09f876f1d8504fe76783391d6e04fc2e68027063e0b4c16b85d31daa0bac26887350bae18ec31a8ed71da61f0406d913d040601fc23584db0e1e0af47c7413f8b9a009c18f82d305ae0bac2e98735027e190489682cb1daa12f429884131dae22842f985b7116a164c05680470e1e183e1eb862d0bf517ce2e688d301aa21c4249872c827f174c76a82eb097a009c2e685d71da61f04395813f0596173420988131dae1e3c06d868f0d46234c43843398672034c75443399d9e173419c8ed509a6050c314848d1a56190c0ff80251bf633d43c690050b0a178e154824e86733944132824306721dfa09cc7151ca1046e15182a50682237208aceb70cee005c15f87d905460d0416d813906d60bb41778ed103aa046c08a89530926441412280211a5514de056874c83630f0c385406d80da06c475443b590423492101c513225101b63de84170c821f1c313806d15820fbc35788210fba09a469288231bea183c7e2845881bb186c33c85e280db19043e386270f7a16d421f84451bea009403683bb10420f046928fc501ba363a0d8c6410f8e01b44108d2500421ef42db85b5109619bc6fa8d8f036210fc1dd83c104d20d420d8c5b50b6e212c6fa82690f7a19043e3806d10423494010866f1b1e108c3139099105a208c22c860e81bb11641da406d8c821f1c3de85b70b6a080c03687251d5223448c791070c4e349440283c30a6e037475281fd004e06c42f981f68e4b1c946fa87bd088a415a392c7bd0b6a16dc4258ea9004a105c2da8b1e8407363c3de84230c821f1c22c8724810f223c14785d3004a34947528df5010e080c46c40879d5a16fc75380871d5206a620b81a8810f1f1c269848d0926050c27c83b1010e3aca32ac3d50caa45ea476c5bb0dde1122410c821118b2e1c75548218faa174c2e884d302863a94246864309f200946fa845f1d5e18dc75983b11d5215841d547d58aba3ac431e8eab0c763acc3ea8ea7078612c4247819509f2400475447d58b860d3a2aeceb10c6a3aba042c55d010a0622387c04704320b6a35cd005115d1a8621a811a8d33132c0d2457d848222520dfc5810e39)) (q (ReplayFast.packedGroup 6 0x115421f826908d646cc26d82ff04321a3a043c87d15c100a6014808715f100a604380291d720f9c2c38eb887cf021c75283f51d6907863df8f9304ca4184280839b190e08f422c8df503c23492047c5c309720b0c3f58465011e19ca147c5c309720b0c6d44087851e021c5c38565189d0e3609c84d302861234250838d16b90f96269861f0e0a02b40a1438d8aee1122199c6370cd9079631b8482836b15841f940b785961c2a043c029016e0a3c04381150e6e06d476c820107be365c00a83331a5a0f5401083bb1fe210fc20581e486673b6410083df1b2e3b647f8840b074106d608a84d302861acc19a848d09f20b2c25084490aee06d45ae83cf0de22034152843f05520fcc3e287df1f26186a043ceab1d5a134c0438143027212342dd845b09421122147c28f016e0ccc08a43858c7e18e4774433387ca182401281011cae1a4c6f0428f805202dc14782af014e0e32147c0a71d5502de199828f016e2e1c3e7863f07090cce14780b7170e04543e7863f09062084371428f87ce00a405b828f062a3b12147cec51d9a134c19a848d030a0b2c3fb880d1bf20ccc1478ec887cf04541f384571d563b6420b84971a5a008430587e10fca3eb224bc7e1227d115e1f380b7062a00a21f3c115016e00a41f38eab1dbe090c24d85ac87cf0f9c01443f58a6604521f3c1a902290ed6802901082eb134c0ba8142862b134c248848d030a2d74321880d0e4e166401083e6851f18dc3ae40b7816e202c05b8b87022a0c543e3828e862b190436490a1090204046058c0f06290e168839005189e0804808919b0e890a3e0808e56816f02dc14787911d550a3e08a8029016e0fd40d485651d8d021e14783b5010d02de3648115016e151c7628eab18a2315476d822d882e09ec8698ff71f7e0e1411683f1092e126422b85632099151e08a8547005116c612182630bdd151e269862907ea06a4121826506de0b2c37b43f583523a9a05bc029016e0fd4755449b882e184c24988a921b21bfc15485b087eb211c1c6c2651a5a05c612185ee827b408c7ce40b7805216f40b884d3016e1bbc248402980520bec014838d027a045424f8ebf027223421c6c0290ef20bee57c8eb880530e34014813d0453127c2f9415587ca151a014c2fb0daa045409e838d07ea11ec0f680290a8e006424d88850a0a1e2c0aa83d500421ef20aac2291a6234bc35282010382284c1548154893734d47748ee50d6612f433e8e5a80530bec36a813d071a0fd42a38029045207fc23d81ed0c7a04543e788850a0a1ccc3c582cb093607022a3c5c3003212e4323815305861ee42a386c48e6f170c30186468dab0fd417d813d055e1b54371c1011a251b5631e848287cb08ac1f286468d0b045c25786030d660084460873709a220ec44443f585f604f41c683f50daa127e08b84af20a2064424684d10a690fd6342863b055e1dbc69681ff0f810e761e985bf037212b424f82dd07ea0e72342c5bf069e3b7a17dcb870dc5043e342810f05f64322371c38d027a3aac4188ead018a3acc757893511ba0b2c34640c5895a3f1c06288bd0dc520c675587798ede04f21c6c38d0ef220c42b28ee28f3f0b2c3cf489f85960242418c1150ee21de41c681151062066c31a85651dc1212616888c690631de41c6883102791ba6247848d0dd220ca418c1390f233b642b2c2010ac91de609e87790ede17ce2f98edc8ef304f41c681150ee21dbc34082af1a591a060ff856584ca45cc7ca880088eb408c80b4461874603521c6c13d022a3ac41c684611d62066c2ae813982723f1a1c6ceb1022a0e34230c7711d550e36758819b0aba09942568281091e00542308459054e0b2c1b7413d822a159409e8ecb1d9a3a9c75a838d0d023b347658779200a11d44108d2888eb18ec23a438d827a3b2c75a85651d4e3b14766838d0d033b1c10088851fbe3f34727438d9d9a393c168838d09f2227c248438d9c9e0b44766863b022a1ccc694838d060504f62b28115027a1a0423d825d1dd61cb628288488d0304f457c872d0aca04f423d825d022a1e443e788851fbe120c34088850e7a3f7c41847bd8f7a0eea418c5050b663fdc46b85930d1336642a08fc51bfd1a0669782011f9a344a24dc2a905420bfc42c86810d12284c24d8a0a905b10643f44791822a1f3c23d825d0f21208618187bd887e10023c8c5050b663fdc46b87bf105e1de48028401087e0c0c23a8cf300220d647f88d0288eb11d4399472d970e04f62b2813d0e591b6e1328fb5139e1b6c027472d9d7e3bac39682cb04ca07a43c88f931f661efc11d863705fe1fac773472d854e0bfc1328fb50c6e07d477340959f8a16ac6c8406d80da02544568eae8dab3b6476f8201110a3f7c396461b906234ba2d7cde11af63f14689413d8aca045409e85af1d823ae431d87bf105e16ac1ac8d911bee21f445a45af8c3620b431d8ee50daa396c3c885af04ca3ecc3de461b8c360b2c7568eb30c7622143ae91071fbe37d47f089631a4a3f1400e8d8f08322b041c2843f160d186e30d88dc8f831efc7c9872d9f9a394a30dc61b0c76396c3e08ee48c371efc3f98f930f16186c41888208c370b4430d8e548dab396c8438ee4827b04542b2813d0daa3ae4760863b0596104c25e848d030a124c39683b68dab1b5416585331d6618ec20b875d20ae) (q (ReplayFast.packedGroup 6 0x1e543d3854080c7018c2ff835508121034290818086ab018c22883ad03020d521e5c24302410ece1218fee868b356c2f78cf88243227c1a240e9820603a2045c44f09fa018c0128597011501261d2804880e317fc0498521089e13f4012807102420ee212ec63d1f0504f6131880081d3097407485cd027a019c03183cb223904f609e83b322f609942f5824102e233e21e5c2010fb61c6c2f543b38ba217346e68f790482405c13287a31f261dfc748413d8aca04f2045cff1011603ea09ec5cd0be6090c427813d1ab50c1e6b8824b079506be29383070bfe103436c83b3089a06ba183c4cb0d9903a612e85ff0a4e077c248848f0a2e1744268883f05560c1c25880e884bb097441245f3804219ba12ec5f304ba17fc39582510b7e099430d8063231e18ac15484c88c57252407f8d1a8c3723ac83084750552093c71e8e271ae2193432587608be717fc12e872b0a7f06541d885270bfe050c268853e84bb17cc128825d0aca38ea12ec5e304ca182c3098063231e252412e8d5a8c273734307c2010fb5182e120847588ea070a2fbc3b109a2149c0a181950bfe0aac33188a08be720940ca8527099219a482885c88a7f14fc2ab86fb11361bd22f7c241046116b63f58fb103e915f61da84ff005215f431e85ad0ba2175475f45ad8b5a15942c245ad8ba23b8a2c2c5d11d6115f604a80290afa025475584ff0f2115f62ea8eb8876b0ed401485d505f7025417d43b5876a14de04a88c4876b164c27f8095189e3b6204ac0950ba200a204ac02903c215f404a85d51d7e18ec76040958afa14dc22181e1005216d408a85d51d7e3b0414091070baa16d404a8d270786081c14383b4812b175404a83f51bed15f60f08029088614dc10085b503ce15f47758637064a3b9a2bec02903c214dc221820103ce16d419288ee8a6f078475980290baa3a944788eb0888713fc75681e11dca00a42e88ee30c7622147ef873d0886175475d444384ca46242418442876b196c75e439d9d7e18d475e434f8482106430241e1805217440f0425d876a46ba0f0c1e1005216d408a85d504ba14cc140c34f1d69097608a802903c213fc2da857d0b0a0a0412e85ad0b6a17ac1cd824104520e74261895b094210bc29b45ad9dc618d477042818aca3b1c256828109860054697885d1b31161608a853303c10ed61da878c873709940ff839b0f1a3f4c80282ff107a16122ccc8051fa515f62da857d069e16622d4c8c101a916663e58ec68afb16ac2418fa90f7e3ecc7c9859308871a2469741e1805207842ea8ea483c3045427f80291d5a16d42e881e10faa34943138443081e105c4ad8ea6888709943be8739100d07860f08eac864b01bc14187eb064a110a27fc5cd0051119631a875c8873380c31a8e0087cb0b442be43d1848241821cecd9b0c6a367217bc57d0482227a12ec4651d9508a669986351a61028e13c81570af6169c22a40858d8644b417b82a28053028c0144035804e0f92014c085006a08a40148035073a11ec21c870d010a009c12e8b87067621d416584ff07aa1acc1e8815689ff313c3f9878b16d634c427f8d12887302140478034873b021401a8029011e10e4013825d0032127c3048edf1db63b6412187010d4a16a440987f3081e206c3c5865716d6124c59e8d2c84bb09741ce88ee887300d424f8eaa873b0e7409c43d18b3e169c1e8877b087102163928029006a009c0428665051e1cfa042c027003212bc06f833b0eda1a14042839885e71d6483f4035806a028e179802880db008c1368aa0806b01b401a80a310150ebe2228400843f087c1d7862b07ba0c0c2de89470bed12661788884814700d40148027022a126431e80a280db2e1c01ac0351d8a00a403681148a8f21dc86840358052174c0148115006a3b14036c2491d5500d603680351d963bac01481150b3218dc2a38ee68b333ac477585631b3a00447f88e0307eb1fcc39e87bf105e09a449187e7088a1f5a01ac03500da00a4013831f05d60b2c25e83f5067a104c7748547841a151a1fac4bd08263b92036c06d1d620fd4765457785a60bac83b876d008e03b424bc51321b901b601a811500da00a2232c6351d9101b601382eb063e12f4165806d04923b1c19e82431d92080c37080ed05d237e2106c2c3041903b626884cb00fe009c34c826d01da0732036c027063e0b2c17584cb09a23a9c756806d0f3a16ec0cd86e904061f54249807f1a4a0f6413c83e7887e1ffa036c06d1d5900d624b802907ce00d2124c027100500d676f8edd1ca6230c6968249059611940fe81ef08261d2425e8123006911963518edc8493009c0fc80c1043a0922150c7f31f6a1e2c17f81c105520a821f3c02907ce045424c84970aee3b34014802708c915de1fa83e68ac710641208f9f04722d2426245618826157625e82ea8a8f0a0c03785510a89125e1f38029022a009c24b85471dba3b1476d86350145151e24c85330f1d126e38780470c1e01fa24bc029004e0f9c08a849710063b1224cc02710063b2a24bc02901b71cd42de907705d6036c10184d104f201fc23584db043222aa1f3ceab0052009c75883e71d661196175831f08b712f422b44598dca0fca22bc2cb0825102e03f83d707790f9e7538115082e0f9c2ae91171d4d0f9e101802920ee16f408a82eb01b60ef426882791bea) (ReplayFast.packedGroup 6 0x3972055c0270baa02aa0bbc07f0a2a05dc00182c4843b1b0c896821d0bbd05f673c8de503d239da0bbc17d02ed0b160be8374855701fc28a848b0ab20dd213dc5152251064e28a819306e908b6095812d025d082635582dd095a13441d1845483d311141ad40ab84120b74268854307fe115423580ab021d043617887f2816f0cf477f407b8c723c72039c01d00c6398c03d8e0d04d6111407f857d06aa06d486081c91fee13e416580b1024e42cc1b780731b4d01ee00e8063004a099407f857d15ca43041868065215e25a408682cb0676369c0b381e91df613e43ca8ff711ad00fe22584be80730b1401f401d80f6018c17b827b00720024031801d0816373402f822d1ea62a8c6ad80b7020d08b601c827b0816334c66a80631eca1b2407f857d15ca0b0c1168f76803b09ec01c800900c6102c7b282ab1ea60064420834301fe0074857857c855703fc2be80650555102e03180ff08150bde1a5810781fe15f203dc56500f60bdc01c80090d42361c2d486811cfe041c68e42f7801200e413d86a105ee373213dc10104f5102e2be8ae50f3e430213dc27b00720024031840b004a40a423f85651b0d11fe120806304ca405c20e813d0f4e0aa47fb8ae50dce15f2205c5651d110d167d491071f66401444542f38b6a130a13dc27b007200243508e7f10c2360213dc07b04f60bcc0048063004a1a84678800b215e11d2179c41901221484869847e84f7018c05b847480f700e4004806300f61a846c1407b90c23a2201cc07b069600e20a7c5cd09a2102a09dc30307ba0bca01cc14f068a01ec01c813b016e353209dc07b016e040468b4039868a01ec0318039016e04ec3648d5317322e5457282c3045a357201cc039016e01ea01cc55700f60024032813b0d922b9486082ab058600942e686a100722dfc67e87f904f5155e03181011a3114961548ae489eb0194292819f02c511c624084851fd90d16004870900f50aae120830d0832148404884f90e9e42b40b3407b80f6053e238800881231e9c3c4888a80f701ec15580630afa024434080ff068901ee15580630afa024427a8009029e35340ff807b0d4236f20a7c0090b9a00940a7884e85e7112c2e683bd09a6035428991290aae0d1c1798382868f1bd41a386fa855700242e6830307ba18a422584530bd20ef426584d301aa144c8948557010a0aac2db88708bd300247e284f500c615f407f82f71b0916a61a7912b0a410246031857d0b5203fc12180910596418c0ff8d188b53018c2be80091f8a0bdc07f8d828b470094355459b8fc63a0a2a0c0ff1d19148646b87dd0fca401439e888a89eb018c23ac1030af911c6012860886370c6c5ce8cee879713d48c4439b8a4a309a09ed0251001015602a906a8013018c004857d15ca0aa4121847480ab3e5409e40098796015400480ff073637b2004c00900c60f2c183846101fe14cc6f3405587961ddc1e5805508e1129e6f68df1067a37ba238c0ff0aca37b21afc28308be08343f582c306bd118607f8de880ab04ec004849700c6077c010917b07ba0c0c31484d10996134c02a40df895e037c21780d4872f18d424143458a66345a183c5cd0b7e029c1e98461095a128408784a70c5a11c483f90eb00020b72111c55f0c6a1fca083c4af0b5101ae1cb82a480ab01fc03582af07fe03c4111800b00aa1db408d8255020e027a147c445018d054e0a9828f03ea08ac2f4873e829307f415740c784c60d540e48ff70166052c1f940758b96166a004c1030a72018c0818075018e05243ed826301fe07f40ff80091a35053e39e884c801300241818277087e035c0588fcb0f461f7c11d814f07e50abe00483030c5209dc2bd8796818f098c07f8e910402031a0a4c0ff1d0d031e12791af055240ba03ac0630292040c03a8e311ae210740638d0b055e38ec1008306818f35c40ff807a80eb040c0a480630a42184c09d80c7083a01d403587670689148615782f70d0233e2206c26b1fb50d0e0ef81ff068506c62e88602829319ec08180ff1b0a03fc0818deb00c6040c07f8e87083204ec03a8d1b00d645ea074c9e50be1031e2f78f6480e303fc732406380c6149c24884d10286123c2ff82ab0992199c29f406381d201c4031840d018e3aaa074c07100c610343208eaa80e305240638149031e05240748063036201c476241b181d2018c0a485ff05ee365c29085f31db234b413281b0829305240ed80e900c60f2c3208dfc80eb092c03a88728a5b17342fb41498c8203a403181490a5a359c12085f70bd617346ff452d8a4e17fc0ef862b1af6050c28b883f1b3a0ac617f82b08293365c3158dfc8117031c320406380c6031c32080638c362e1c0a4852d00c617fc045452d8c3604041e58de0829314b406381488a5b19040a4c1490c362e1a0a4c1490a82031e296875b00ce227418680c7215d02de57280b7218115060a4861b0bfe168c2a085211b3a366431e85928b47052430d85a30482019c4c7885d0bd634ba2d1c5ff0a41160617f85a2829317fc0a4875b0a5a01a42c046418eb601a429685ff0b030c3432085810df91906860830d184e05a20a4c61b02921854315c2410241178e2f189488c3711ec20645418ba2212a290c5cd109513f61328451940e3f5c7da444d848e3fba024c0190b7e012423e440d81d20eb6081912486ab))))) (q (q (q (ReplayFast.packedGroup 6 0xb22233c437018a009c04e444b85a60b5c1ae881d008d086e01385d5063e0b5c17584d109961db424b821b11be01fa21bc071018a17541a583e90afa009c18f82cb05d612f42e98191086e03fc253844b067a110c734444b9cce110e12182e8886f031403885d306960fa42be819101fe3a6c3068e9883e30c7c16581f1067a39a42d48d8a864318dc1fa4071818a009c2ea831f05ae01c421b809d057e1f641f68321061d10de03883e9018a009c42b860121a206ae472809c80e30fa406280270baa0c7c16582eb097a174c0c88071086e025407f84a708823a8c74f850b0355110619e84131d410db61b685f8886f03141f4802703221754175835b09960df610a837c876b18ec723439d9d060cf474042818c763a82062c0c506be064406282810b0e0666269848d0286174425284490dde06642dd87d90b910a06062835f088203141f4834b086e0e7407f83b5050110de6f284370a010ed61da85c71d691106062835f06960e7488b44379cee18d473a439d871a0e7431a80ff1ce9109607f8eba818b06441f480c50817174418a84d302860ede28f8353891a255c22f84a50d8e110422440c583220fa41db83530572087406281390b8609ec7e384ad07cf132c21b4353876e3ea41f38a7509f241441a943e79f52400c53a840f022e0d4a1dbc191222e0ae4106c4b108be132c106416582ca3b021c6cebf01fe39da106c20d03ea0b0c42f4379891a20241db4315871a0c52062c2b9018a08721a9c3e71c2d0ae613a8f470c763d2213ac6370c6a3d2a119cef70c763bd210ecf2d0c763caa10ac11720a2184425f41f7848243820f8ce6705e236220c8c0d3032105f60be8269097a2ba416741b38b82173410a8735004e09d40fb81b30ca208cc0b9821d06f217d41a982b903e10f9e79683591e5506462eb807103220bac26885d3004e1cd42e680db010a0c7c83b82d30eda125c24d41918bae01c41f483070b9a0f9c07f81911cb90f9e1f4834b005108262028208868706ec1a141758b9605d2192c20d0649023e0a9808e8493175412443e185da1c3a003c3d5000d0f662da84cc874f1aec36843958b4e0f82146c4ad117905be146816e80971654025421d843a1b0201ac5d50069043e2e6810e86f3173446941138b4e044a1b7c5d510e90d7683b87b0862715cc189433190a6207a10fc5cf043d0af633b833084eb173c353406f841a01ba02ec42500b908960dd801c841709ec322814f8996053a104c0a70b9a06e408784d1000106e62df85cd03720822000c20b0002219c16e420b87a616fc10590ea83a3173408787a920fe0dcc36141c787ae0f6c155418b9d061694742416581fe39e2038c07102ca38747a2818b038e20d20c5c07102ca387477983e91e4e07442468493069e36dc73980ff0886124427c826912aa0de417f818b10fd074603881651e8a38740e3c4bd09a605f47a1416580e20fa40b28e5d01fe110c3b78eed038e12340bb849307cd071e77b8e07097a134c77a817d888a0af47eb87fa82cb0fa42e6807102ca110c0be848d0922061424984f9024a0edc8af83c1070e1f3439d80ff0fe20fca0bec4d302f9064e285830114e505f607f817c832314cc8af416580e2059421f8191092213e434e83f2832301c40b284d309a20fa42e6845508d60e54087807102ca134c21f85331e5a3cac267880e82cb17341f4824d02ee0fa42e6839502c905de2e6848d09220edc276851f0a2a0d720b2c303099613442698165227a05dc15182a90a66133c09e4177800a064c03f808512b2064416d8365044a05da0c8c2ed02ef17ec23c853304e6350c267802a82cb1344265817680e30fa40b2844303a201c4129850b032210fc2e983e901560dbc2a18545091e124c3ff41918baa009c18f82d70ba60bac26884cb07760b741eb807f0322012c28581c684a703fc73541c786de0c0401385d507d218044a681c70bda07dc283827505160c3c12941d18ba605941f4844303a20e9c06285330d3a3d741ec8a0c874f0fa424f835a80971544025848e83a3175417584d107d207441d3845508d60e542ea8027063e0b5c16982eb0996174c04285fb03fa1c3c15d86ed054907462e985d5004e0c7c17584d109960eec18183d712b2074403f43958c021caa0e8c31f05ae0b4c25590dd030e154c387811903ee0aa412f813c82cb1754013831f05960bac25e85d302ca074478d8e0f1e320af6097839506b107460e885d5004e0c7c16b82d305d6134426585d307d20e9c22a846b08160b5c16982bc881702142fd88990e1d0e8e31a8f1e86df3824780832984d20b3a0e8c5d5004e0bac26884cb0651059617584cb02ca0dbc0e8837d08ce045a0e8c3e905d60e9c26585d5004e0c7c2e98c7f05ae134422a846d06b60e8c3f5830503a2086c46f41d185ae0a7c18286710436074402d43a392b212221b7c165004e175418f82eb09960fa41dd836f12b20e8c244835a87b3111471443a385d6132c01385d5097e0df63fe85150e990dbe17584d109960f642c5807e86b7172430090d082cb175401382eb09a2132c0b2832987760c0c0bbc3d702ed05962ea8027063e0b5c16982eb06fa134426585d307d20e9c22a846b02ca44b415ec5bd09b61c3c15e872282cb10fc23585fb03fa1c3c182872305520ca40e081650f1213e47ee42c581fe) (ReplayFast.packedGroup 6 0x232c78440a78696088c786402b80360d2c78685d5004e1a5c175831f08b63c2a002c0db0696006c0c580a7000a38dc70c8e3909a6193c0108d09090618dc22f8e34800b036c1a5818b014e02cc00d80050056193c01080bd02ea157c2d887f30c6e355205ec4d30286147c2e883528057157c3f98637036a3dc2002c01b01b60d2c0c580a71e6a1744269864f02860014010851f1a8a0d4c0bb81c7079211541ff846d12ae02f421a82730f3236cc0158ffd065902ce00d8f751e6e1944327814304d600846ac894905520a8c15282d50165029e0c5801b01b60d2c0538de91c3238e40f3c63b0e29029e00d82590036029c7378e8f04d618ec0f340a78036029c2e687990522088c4748f3085233cdc2f38f6e814f006c053863b03de3ea48698fb305220b2c20984bd06f210fc3cc880e8523229415340a79e6e06d40538f7284b339ec12c8f2283170bac26880270baa0c7c16b82d309961a5c06d818b004e1a5c1a581ca831722644b4858b07c2011c436807f0dae0a443ba83d70912181a08fc6351ee5036e00d809501b603fc73040db812a006c06d82ab023e389471b80090ba2134c18a8e39031605d486991a71c69047e04a8683023e17442a0411f812a03fc746856903ae047c73742ab8036118406d801b05560b3431d80ff1cde09ac0f3c1e70906203c1008d19087e0c0c74442cd81fe3a3a155c01b051f03fc0eb425984463d4206dc01b05d6036c07f856881b70bac01385d5063e0b2c25e801b01b6104c71c835f1c6a18d416640db85d6009c2ea831f059612f400d825901fe09a42098e8f01b63a2c7d7880084b3175417584bd004e0c7c16580ff1d12104c19e8e8f06be3a2a11ac1bd0d7614a417590d1091e13441fb842704f108be1eb869e842b14a435d81e5881e446a0f0c5270bfe175401390d1111e0ec40ca83470cc614fa0ebce61044a39ba004ce190012382a060c0c10bbe08bc3d941ab87d6013c01381aa81f3454c1f582bf092e16d41a682a3031203e41e282110a3a427c54682da839708341ad41b586be0c92096c137021601f2070c4970ade12bc828848d07321524265871706d6416a06ac5d5004e187c257821501a9029e31a871480e3174405383150ba2134c7e380a70c9e050c24680050a3e12841558449079e203438f83c906c61b1a01dc4af05e61a1200dc03b07d2006c0cc81a8803704b403881cb00760fa46f8835f1bde06d46f383070b8e006c070837f1bd906d60e580711be218d488b407187d200ec0da819922a601c40ef81e1006244d41608013054a0c2c16d821106e609640eb41e1807604fc1f481b5007606641a581cb03c203fc21c40f9857e005c07c82a283c316cc07f90d31fee44346fc41998ca2134c2e88491091a00c40cc83070b8e128447641998ca200c40698198839701c401d82bf049d06d601d83e9025a06a6069840a82b3077c02741498c4e3b8a096c07103be00ec027c2bf0fb2005c151834105b60dac028804e8167056428e404f861e07141e2403b80e200ec11280b3009e378a059c03b06960fa4038828f03c1013e1f482f700770fa401d85d109a6050c09680b30076050c27c864f0042134c2e883e9014e05240278e151bc6382470886370b66434c7fb80ff06f2235c014857507fe02f46b4404f816600ec05381430292193c0108071009e38bc68381e51c5502ce01d814309a617441f480b3025b0edc18a40c58c1e39fa059c03b028601c40538149025a02cc0628e5e8293134c453412d8076029c327802100e202cc0628e811d0a0e5468b40c58ba2134c0a184f907d2031408fc335030a0b2c0e58378818b05dc21f81b4816700ec327802109a6123405383e9094a255c82d814309f201c40ef804f04e6133c059843f018902ce1f987df1f9602cc096811f1211013e0d4803b809e00ec7098e150c76378c709871500e100ee027803b0292392411a8637041a391211ac0710b26390a0a4c03b009e05240388ded046a37ca0a4c04f00e21c54192832080770c94038804f0076384c1da8de280770fa40e8804f00e200ec7228e491c5a18dc2d5848303ce35dc0a48d1080770fa40e885cd009e01c41908483081a379c680803b0c520c0c1ee85bb09a211542358382881b01c402783b58e2a0c8631a83b480770a042d5803a85bf39a43078e9a809f0c94027422385a2225a0c5c18506f103a607f8e68809f062c038804f08ce03a41908f20831701c416f822303150b7e038804f055f0abc1688478855f11943ae860f0c763e12104c5c9211d062e78f817d8abe2212074c55f0fe618dc3078f86809f01c40e880e902fa013c734417d82fa3c742068f2082fb0b44232817d1e3d013e23d82810fe616cc0f98ff7088a09ac02783ab024e02cc40787190a7a052c16f40e987d201c4104818b08f23a7c751863701d223642418d8b03fa0abc6904479850222fa0c5c26b03150826104807088cf3e2413184450db606d416486dd0e7a40d2104c2090a663d8c2068f5e84130b44233846504123d82233c2d110ca1f0a206c4450c6e1b6a140c635050103160bb80c4872b18dc2064209888a163a0e8c209021e0e54092846b03a106462cf859709961872062c0ff09fd01c606281910ba60834038443781fe0252164c4450fca20e431183aa843709a41d04071818a01c421b84670436)) (q (ReplayFast.packedGroup 6 0xbac18f90770696011c2988211022a1b5c12f828b006a003400980ff1a32360c73d8e8907860d4201ac1d903aa0a7c035402d8cee001400d85c50a560b0489a8115054a13bc37590d1014d002607f8114800b001405580050ede006c01a802d001238e400280711c6e18ec7058e331c3208043f98fdf1f9a37a2016c035000a006c02a802d1c6d015601a801b000a175409c8e351c661a9401a801b00aa38e42ae868a80ab03540024035800a02ac0428005003600d42c38f0a806b00d4042801b00aa3c341118e6080ab006c01a81df00a9021600280ab006a0894002801b00e2031404282251eea3db405e82011ee218dc46c40c5806a08940028071010a006c0028035044a01c411280bd018a3a2414088da818b089405e82d1044611947b940bd8b8604e42568fc7051a0f9a01ac0050156006c01a80bd00e23cd42ea802705d6187c2b480ff06fa025205ec005015600d400d834b012a02f42c38f34817b02ac01386970a8102ae02e84050726124201ac677000a00d4042c1b903a100d601a808500363cdc798879911d1021601a801b00ab0d2c21b81d6806b19dc002801b006a02ac00d80050baa04e41758027063e0b2c25e802b882600aa01ac0270baa0c7c16582eb097a0c1c1a58139012a03fc744833d1d1500b601a8070800b001402a8085005a384c70484d30ba6193c0ba848d1c0e00846458e0f09260b8c682402d818a021402a800502a202f429486bb00d200b4248814302d2390c26584d105fe08040c081331aed02f60028055017a021433081118ba2134c0a1817502ed03160428055000a0314294823502863882062c055018a174c36740c5810a01543304085800a01540a88677010a03140318e15036a052c38881df04e6099408889968297001402a8085018a018c70a863b042a3822088cdf502960b1a062c055010a00146418e070baa0bac0f0831f097a115c70a408580aa02140628111018a18ec02a8005010a14a435d848f081e124c51f87151bcd044631d84831f523ecc38a83d10a0616ba062c085017a001402a8e2f018a381429486bb091e103c24982651be60e24520877e818b015405e875e810b001402a80bd0cee021431d80c50a521aec0f2822c818b021431d87f30f16031453984f9092212f420982cb067e0a8a062c2ff06020a9c6fb82cb0ac1021671182350ec501560028055010a031408885290d76123c0a1840f092609647804111800a015404280c5022209ac734808500aa0014269864f02ea123472f80211cca124c1718d14822304440a180630a3603fc758858509a605d41a940c5810a05f4042800500c601540a880c50a5201a40b482b11cd5031602a8005010a018c06241518ad605442bf81a6810b01540028085037a062c77a814302ea14a40e3418b800a01540de8eed010a3bdc0f790d3045e062c752422f80aa0b140dec00500aa02142ea802705d60c7c11a84bd0596031420980270d2e0596734811181fe3ac2062c2531d65021604581e11cba03fc7524055800a0314016852d02ea021402a81111d46396418084c90293090c020c2a9008104462af87f30d360a0202ac055022203fc1d986370d363b9a088c0ff1dd5021600280c5005a05d42968165029239dc7268e79060218ec2c8402d82ea173429486bb00d206f411a848f0922132c2688375084e00b40888893010a1afc151830905b505960ba816502920e32116c005036a14a435d8235092209cc2678f2d1e56132c26887110302095c1218a2c82eb14b42e684d3028612342888429101a1c9c11741658ad614b433b81b5029209cc0b2863b0e2209a43df899721f608b20a4c2eb0e6a134406d807f0d3e437206dc44707ae09e2062c005018a05d406d81490c1e0b7c32780210b6234720a4c1490a521aec247840f092609661c4855f0fa1052630780ff1dc616c432780211a5d036e0ba80c501b602f40028149038f0e342e884d3028605de28d835282eb05d431d88bf02ea18ec00280c5042a05d431d80db02ee3aec1348d7482ef05d40a6c63b0e2209a40a641758cee001405e80db018a05d40bb820d055d05de06d80bd1cf105d61398677036a05d4111863b042a15ac0bb8424836b21a446a871c82ef19dc07f820d0e2209a475e899702561a320bac17520d61e5486980ff02ee062e29486bb0632123a0bbc60f1dc905d60b281498a521aec247840f0926090c30240c581b600140a48175018a39b20bac0ff02ea193c0a180210a5234a42d88eb482eb3cac3078f5a829305d406d80bd029218ec3f9855f1cd905d606d80bd000a133c0a4863b1f6a03fc3f982ff0abe0a941538eb50a52259a0a4cf2d0c1e3d7206dc0bd000a009c34b80db02ea052407f8ea304d20c047da8637041a3a7a0a4c235004e09a477181490742090c69988070cde108c6ce4175804e175418f82cb05d612f434b817508263a74106844082eb175407f8027063e0b2c17584bd0826009c2ea831f05960bac25e82350d2e3b9419e820d1dd1036e11a80270d2e036c76580ff1d05036e01385d5063e0b2c17584bd01b6104c74240db804e175418f82cb05d612f411a80ff08263b3205ec00501670d7c29f40a781fe39ba015cf6f067a3dca002c01b01b60d2c0028e0b1cc23be4786802b1dde09ac0538f0b09a6193c2468021092634ec1718f0702ea) (q (ReplayFast.packedGroup 6 0xd9407e40b78eea0cdc08c82b505b60d941a480fd019502ce0258035000a00942e68645029e0644015c31f00560b5c0c3804e810f104c6ac4085800a0094035c5cd0c8a125c0a7404f8b9a009418f82d307c2011c13686d6806b012c0028025014a00d4027806b1a6e3bb477982331cba0f0c2d9915921a6124c20f848d091e103c26880851dde14441d340858b5603fc0438da080d7013c025808d0395013e01a80b30696025416280b30696025401a8005004a1754175804f063e12f4165806b015a18d404240ad81fe399a042c005069602b402f82eb097a013c2ea80b3004a0c7c165834b012a1fcc57d80ff0cd607c4732406b816e3bf201ac04b000a009401a8067089e063c3a08085011a06d403580ed036e14a435d8793077503b615c87f30e7a1d448838005004a03ec06b80ed0d42050c2118f1681db352c693824306ad01ae570806a806b012c01a80ed0396083409c800500ca0ae401287f3220e1e2c09d8145027e050a0a2c2410ac62d7c79841439b720a1c6db413f800a019445a413b9a8a16ac5708cf68273025407f8e79032639ba076c0350096001401281cb043a17945ce862f1b6100d61a580ed05ee00d42998e6e806b001401285d505d6013c056831f097a017c16581390b5200d41a241399b0e0cf46c4413399fa0cf467d40ad800a00942ea831f05a60bac26890770346132c091835d008e0a7c19588a30a2602b423483bc82470094136816f0dad03b6002802505ee39fc73685d505d6013c18f84bd05960e72027c005004a175418f804f05d5023600280250e82113c2ea82eb046a137c2d084e4809f080c07686e0809700147e2804b011a034c3148303097a04ec21f804f0266048c7308d7d1cd61064388826514520fba099cf03119a397a027c629000a0c0c21f813b097a034c7e28133027218ec31a804f048204fc74782650832196209fc0050b9a03fc3848028809f034c2e68d8d009e377209cc0d307a21c546c686db1b0504ce099863b1d0a0f946e2413387a204b66c08dc50e220994348404f81fe013a091c00501fe1c2404a411f8b56398208ac7151af9037e7428f5d1b8a0b442c140c3844a0d2c21b8e5e811b012c04680c3022a037c06a863b0c6a083478f40df800a009412084230a662154302863b0926123424784cb09a2047c033844f0a52037c34f411f9ede2124747411581660d2c04a81150c6a089407f835f1ccd04560ef819b051d030e046804b022a030c78181e71cbd030e12080c31d0a21247ae4115800a3f141128e5f0e060b4444a408d809600147e2808d022a047c6d781e71af9047e299811f0c7618d46e580851bb9047e40b82010e2a361a08ac0b3044a0d2c29b80ff1af902366c08dbf1b460b4410082250e8a18ec6e2404b8096034c04641118826466c0a240eb800a3f14436408d860610fc0028629027617347e2821f0c021cac15c808d1b663cdc33f83cd1e65023604682e7011a3bb4070c69d10b502360888db080970014046801b0152012a062c241018718ec4428a790e7a1fb2035c2571e4e3cb406287030c4e23a4537825f053a033a025c0051f8a36cc7778f231e62074c31d86351e6e0d7c799401b800a1754025801b00ce113c035408d800a02344c7404b800a00942ea82eb063e02d400d82d305ae1684025804701860824289836081870adc25480c2811b0fa410685c901c200147e280eb0222023415c85aa811b001403280031f8a125c4508115003616e42f082a705fe0c2c04686f509f21b2a08ac76d092e062408e812d12a504462998da081d736c47948f270e0618d43fa40e18baa434400d84970c01037e07580fa812708041ef404f809e00a2042c09301090356123906081a7001401281910b9a113c458913d09a2238a062c7111e5902f643481bf077d029e00c80df01c1024e13d8005036e14a435d801b077a419424740858126021200dc005004a006a049c5b9000a0094033844f0126221c20481af0a3603ec239869f0996128c1dc84f307b102160028067089e212c45885b709a2139428884a9080e156c419406b8a222382019c4c70982048c8888032809f0014012820a807f0f0c1b8401b80361912016c025007d006e26884cb000a13dc1de40098a162162002c005003604440044005805a006c027800480370024448801b0a7d00b60048005004e07842e98863035500ae17c905a8037002429381db0bfe00142e29049035e000c1d8819504060d1c383866704de0cbc0ee4009800a034c00d8009005a01ac0158e3680d706a4002402b805a001433b802a805b00140cc801b001200b470c8de91c6e1c5431a84c9058238d2016c01b001200140cc8e370baa009c0d982eb063e38cc25e82cb067a0d7c71a4009800a04fc00280d3001200b40ef80050352013a004c06b0012001400d81991d19002600d834b001101c631d811e80d70014035867702b200b2035c02d000a006c1a5811501fe13242af82c10fe600d631a8e8a805b00b4002801b006a01ac0d48f3480d7001400d85d50ba63dd40388f710c6e09a40354035805a001400d803503323cd201ac0270d2e00d2016c677000a00b4015c04f003600142ea802705d60c7c25e82cb005601c63009048805b006c33b8005005a00d479987990c6a01ae7da805585fe1f6201ac00522a6006c2ea802702e6) (ReplayFast.packedGroup 6 0x944782853b026a3c4c3068f10808b01ec02240fd8baa008c07e4107803a1754128801913de046a062c6971d29025e04b8e94817b2d9c08340b39ece18d484540979d261834743407b8c7a422a038c0230111019631e807a8097070c1208dcd0f7633e2019c63d1ec50076011803300e21a8403280b30afa175434b80bd03da03141808097009600ac00e86370219012e0258dd0821b012c7ab81551ef903160628f811ba63d640aa82bd003902ce019807100ca15f40f685d500463c547828697017a012c78940a58646147204bc6971b8e1eac0fb4071806611d4032c03300e101160808e8c8087115c08c403380461a5c08f8709008a010c21f8065012e02cc06280450baa008c34b80a5021a00ac6c28bc9179a33e46e881ef101e1a8c31d87bf15821d2413081fd023243ec2088415059600cc097410d9b8e1eac08640c59ba600ac7b540b39e2a3c4c6d38f050c760b9a04bc0c500cb008c34b8709023e010c21f804500ca025c059810102463a340158d8a8247048c2008d828247175424c40b382023a3c0158d8c812f019408f80230d2e034c05981011cc235f473484190a0a1c4404b8459100a399a032c02300ca0cec0918101080239ea091c02300ca0cec43d40c5823e008c032833b0d2e3bec7ac8dbd018a3d5a08fc02312d1012e28583010e22012c1bd843f0c2e097c13c8b6508361b5a022c04500e1046e0818028823307ec0fc825f03fa0a8208bcf790c763dea08acd610c76357a089c2bd0d6e18dc7c0406d8b9e01b2088c1011d05022608080888003009c2ea83d3093a1aac16e81570af6000457940fd8b7e00b41e985a310e213a40ab40899cc21f8c734408584d20212021c0270baa0c44021892e80e3009c34b85d5119e22c4227806704f20c7c273833709ae048c1c785730d7a101a022c0270d2e019485785d51162113c13c807109ce011426b8523033e010c044816281f7007c33740f987aa09e454b83f9073d03b601385d504fe0a6c27040eb80e63c12074c69b0abe2a24788405380d2014a06fc1030a6d034e31f863d1e4103361d6857c81974304859839b217102ae03080aa8187040473340b98c7218fc78f40b780d200642158179110216240c6831708ee16dc59840b3820239aa058c1011cd102b600182491b7900ee01d872e81570eac22282691192248a053c0d90be21d4c05840598832414a015c4190baa00aa007c00f07aa008400186b3077615ec0ab85a700b1025620c85b31582434c21f8b07084102361208c70810f090411c40858a0a0b3a00ec7f3173a1cf40fe801c80e3019400183bf019a067c497405989d6167c02c406b87aa000c0f182790af6044c26b403b9fee216a01ac62710f100ae34a87e903fa1e9c00ec88d0dad001607f8e7080070014012864f0005006e6c38cf116d635f2001c005004a000c81480ab067600ec08b905100ca029c22e40038006001401285cd0c8a053c0c88497003600ac05b401b8006001401285cd0c8a053c86e84f901a6162c00d80290d4200d418183dd01d6263c005843f0172046c13b82a903fa00740358f0b0c163722035c3f30fba40140e080e8803b36ec77a8f350d2a3caa001c003003700140128fab03560d2c03540038036001401286a1003a019c227874100060e9c21e84730876021200ec035003601c41068087003a355c7858f6d1ee20ccc7ba401d806a083400e8071000a1a8400d8087011a3c646d68d3f1e423c7420c841f1fc222ba046c035041a007403880050d42006c043808d012a090420c834f098a124c154848d091e0a8c4af82a4812b33fc6ef81eb0905023600286a1006a083400e8071010e02b404a4071803600741068035000a02cc04686a100e102ce00e820d006a001435080710396001401285d50aee0c7a00dc0050152006a043c225069603a42be401b806a083400e80051f8a006c0388709012a021c2a080ad81fe3a7c6c58ea30c6e16aa043c0050e1200d4112816480e3001477a8f431b763d1c2d48f35031e09d40e9401d806a3c047ad801d1aa2081c741820d1ebe00143508dc3173a03fc31b8ecb06963d8a00ec035041a3d7c7808f5b000a3f1400d8dc31e5600743cd86b91ec501ae00280251f5601ac0d54035800a009401a8fab0356001401280351f560d2c035c01701f1012e31d8a10806b01ac0388005004a1734322814f006a012c0028025010e1912035c005004a01ac038408783be02da038c03503be012c03885950b3e168424b858b21ba000c34f80b7030901c602580050d42083401a802500e212442468313094a069403f83b908de138c0438535015a030a043c065203a11a40ae82a480e3001401284bd0996134434c807f00e2019c1d3846f08e602161de81b701f501c602580050d42083401a8085015a021c03880b30fe61c547ef82991cc902ce31d83a280e30e5c241863b00e2377413285fc810f02b40438d41119a3452043c0b305a204cc04382410ac6231c31d86351f0902ce6788d2305020442056c225069602540568635022a03fc08f408583be1794042822501be18ec5ce812c810b3bf472f86211dfd000e2d08005004a1a842c584ab21ba0ab42a98003073100d605980350096021400280250b9a19140a780b78b42001401286a10b1612ac86e85530732000c05b825b054e0b94138830f0196)))) (q (q (ReplayFast.packedGroup 6 0x10e01380890202398473481e91cd500ae01381310037000446283ad0003000c022801b0002013c7184001804e1a5c02280431d2a009c02180450036000434b804b004e03fc015807b0af9014e01389688097009c34b8f688087006c022804b00863a1c0f480451d2d010e01380430096011400d8001005603fc2be81e912d2374a021c04b008a006c0218f6a8097011400d800100960924743404b80360114025804f84920002025c0270cee02f402b834501fe371c4b4857c808b009c000801b008a04046f4802b020615f44b48d64808b0004124807100360404022404384d2010a022c0270d2e3a3200dc01b008a009c02586971c7d012e022801b1bd6009c2ea804b1c82221417890f11ae1012e045865e8037012c00d8045004e031200dc001008a012c00d8269008a010c74b401b803618d4027401b8baa17fc86882690f6a0e84056801b1a35012e0228001009601ac029408185fe159a029c0270d2e03fc0298edc80f725a46e8405384d2090c400805321e2357c06e8dd080d709a402180ff00d63b7a021c0270baa18ec03d804280d7009c13482431002014c8788d6101ba374a025c045011617fc02585471051012e0228001009618d4045834501fe1ca46cb404b8baa022c02588bb104a022c13480ff0f4a01ac056801a809703fc76d40458a760204022804b0202009c2ea87f305e243c46b24081800204040388103004e396402989691a42362c211806c80f712f4329880e80e318f402740338c7e00ca02bcf690c6a3d9a026cd610c6e3572025c63f0c7a3922022c08b0c2900fe0808d008037209407d80568003006c022853b007e01c4000403f803600fc29d8027001e012c6858deb1c7e38ec72082070c762e746b880ff160a37f2025c04d059614ec0808df31bda37c44298d010e221fcc7d4820701661e2c82781c11bde0aa42e186ae801f009c2ea800f07aa1acc47380a2807f00fc022ce270202379a01fc53b007e01ec71d85d5048638fc0138b1b0596012c685837101660f041158e3c807f00fc022407b8a76040403d8df080971754013800f07aa04a40ab844b0a96085c04040298af2069a00dc0270d2e00a4025801b000202347ac8f4d1eae02d419483590482142441b88391b7a07247fb873d0155023600d802900960004064404b804e1a5c014801b009602347ac8f4d03d23d5a046c0bf0c7a040474283f51cf5012e013804b011a3da47c08e9504d203fc2be83f505922c1439e91891ba10236025808d1d0e0cc41fa8e96811b012c013808d03d211142ec8f7a811b1eac04680ff01b6371a025c0970c7a441c802874b004e0404025810301b72c142be40c982023a141d78e7a817f3d3c1d78f62812f040474683af1d45012e2ea800f00961a8c0fe8675075e360a025cd8d1a461f4c74740298036012c038853b00523d647ab863b009d01c606d80270baa16fc1e9853b02ae1434438404b8036012c29d80711eb23d5c31d86a303fa205a038c01b009604047418e85029a39fa025c0270baa239c29d800f009623ac0388f790436357a038cc71022e18ec10d8d60809714ec014c10110a6013a00dc0bf003601142e7804b1cfa03fc13480290a4a04f2025c027020239ec2cd82d909f5011629d8000803702fc00d80451ea6110c7a64045820239ec2218e7e8037006c2e18843008a012c74884431d0d012e2ea802701fe00a45728b050552012a022c5d50a76040c0148ae5008a0aa412181c322ce1e1a00dc5d50a76009c00d809701fe00a45728b050552003c025c8eb00e2012a00dc10101921fcc081878b00522c141a2800f0035032631c863d1d3d02fe05f85cf0bfe127439580270a8e21d410280db0896086436b8aeb0bf60f6c0d081111eae23ac1c88c70817f02fc08c85d50d0d02fe07e85ff021a17fc04585d5004e151c43a80f920ee0db406482ff017e07f436b825f04763ecc88f8fa90c72097207ec10701fa046604587310223022c3c141078bfe041c086c5c921a1041e2ff808b0baa009c2a3887501f241dc1b680c905fe02fc0fe82070dae097c7da822901fe346c31c8d1e81fb022c04740ed8c4a0a2206ec4230b39030627c83748073004425c822b104e00e432e40798496108c03c40b592d61d5c1ac40ad884602b2059c2070b1901a6034917a815b09a401a4071852e1e1a036c2410b3a25aa035ced9074234b2027c24318e1013601385d501820f1a01fc5ff028100ee861841e805b0b9c6be401d80461a5c026803b005a00742ea8251004600fc1248f5704ce0e44370826d00da1b5c7a981fd07be1a84056403f9e9a3da405986e100da02d47b2803f1aa5013601d802d003a17541288f051df60dbc20b86a10eda0b5c12b88eb07f6013c076815f1e1d00ee01d802d009a00743b882490221013600e85d504a2011401dc01d0baa0944038402d8a76041c07e80dd021a090c00e85d504a201ac0118fcf0e5e2c6c3a7802d1ab633e420e803b00f200d421f80d704be0734188402d803a1754128806b1f9e41dc011872f1fee090c58d802d0232081c5b580bf0f0e0bfc7d988191002097c36b804d080610fc22983f30e4213e442286f882333de430681531eed03760868107003a14ec2ea825100d63da46a980fd1eca189c1b8820716d60f0440b878504f22054417843f01b90436083801d0baa) (q (ReplayFast.packedGroup 6 0x359202bc04d117e006402b8071009a04042418d0080af013403280570fe63f7c11280591af235bc41086b51ae5016608080591bd10196026848280af342402c8cee809b089431f863900ae01341318121049e090415481011292363434d85f31ac5015e31f8225009a0d547fb8101090a0eac747404d8c7e089426c402789fa0124017802700ae000c13282250be6013202bc027009200bc00182250032015c01083a90afa0994032860f0abe01cc07f8303087e031c7434065800614e202bc003044a0994026c057049e1a6c15489490099015e13281711a15009e024802f00ae000c1328225004e09041e582370242080439e8e4100de38ec44288471c7d015e024802f00060994112802704820f2c0908780804f009c34d8d7080931a840178033009213f41128064809300bc019804909fa00940178075089e0c0c03e824100ae0eec1e0809121a6214203ec0030032373413288eb0ec901d6012802f0006006403a82410122015c4168e8701fe1c242be40759b0a03fc3848d9680af089400185d10b9a17ac08b4049844a015c080806509060122032c101090218fc6c68091013e434c1c48e8f070e103c22788cf07821d1a02bc00300ae0094112800300ea33e408a80650122174422790d307760f044284075844a000c0ff88410b32009a032c00319f204546a98419012217443f44033805e00cc032800700ea00841d4807d010a43c4081801909fe37e446d8ec6810b1a84032407d80ea00841d48007044a18fc17a8ecc80eb001c04986a1020202340ef84cf202501960178033000e023a019c02f044a000c032802100ea0ea403e80071eb23b147a9830104ca0c0c1ee8fb5087e1ab401980ed102101f601080750752089400180071eb23b1428188b30f4501d61128003000e36f413283d104821ab401983cb0bd607f47a983dd00e90196017800300ca09940038d4d0bc6389a039ce3b1eca0b247bd4065805e000c01280071a9a07fc420862f1b7900be00c801b004a01940338ae10032006c0518073119e019c227898f005e01f4053801901aa36aa017c01900c6000c31f8097005e3502039c0190036019c0128ae10146006403180730c7e001c04240a38032006c0338003000e1a844c78efb1b4e00bc69e406581460192053d01f0fd5028e27e85ad0c720064061408580321c0c83040738032001c781406584ca000c00c8f0508a20064001807300ca07d41fe87ea80e70064001807280ef0e64249857080df01dc31f8084801707d4037848908be002c3ba409582f2004411f809b01de0252037c7eb058601bc25882830c66047204fc41908e10136026863f0c72358a04bcda70c7e36ba019c0331eae18ec7ac409584aa0c9c0e74093844a220a047c225110604041a28d8080cb019405c8f14811b07fc68b408985660f1415140858c72391a03ec49522b228fc1e0840f0e8d01ee20e91071f52400c4118fb306ed01ae18482a6805f0994123835110de00bc2ee405f80be254a034c2bf05460a941a0801702f222640e280510fde147202fc8b90a39006615f84c8800f000c00382250cf2018c0758007044a19e4031801b003201a202ec05f085e039a003c003000d015e89381ff00ad001e33c800680af0f4467c404987a233c2013cdcf0c6e374a003c03903be012402b802700d601ec042805d00420e7c32a917b000e0fe40ce813702160d9c03e4085810a0224047860f00ed01ee02b85f3016e01ec0468103070902361d986148093012403580270072023447590610bd6023e7bb86371ef502360248039004e01ac85086390c7e37747b980931f09022631c863f02023a82042d107200a090c1d98f9d0635012602480191fe201ac013803903be01ec01083d522f6428402785d10362255c35983bb09aa11541ff80f5118203c446f8109044e0a4c04f407b86861f6c40b80779c7a18dc7204071804225a423a404980323fc401c802700d6090c02486390c7e3e141188e468093428403540278b7e0f4c115807100ba0e940248027024a043c3ac863080e31734126406b8036015c00c801b004a42bc0664069804a42bc06f40658c6e18fc78840578032233a013c01908fa12dc02e83a5004d001e02e8006809f0da4089404b80221972022c0032271010e00e8ef0800306ec000401d803a003a00fc24700ed006e00f801b2156007e001801f001e3bc4021806301d5010e0078003003e3bc40748f14803f003c81c869b003d00e604782fd007225a2016c01100c205e40e2917b05de147200fc01f00c6040c2be802b0202399c6be8639089900ae03081790195009e07b8124803f02e445f400f8a76000c007401b80063832007c0010d52009c00f800f0002006c1d4802b1df6369c0348f05083223ac18e402b803e0ea400080690162175431e81011cbe398404a8d7c804f003c0008027003600ac0168efb1a7a3c144b484450086369a016c02b0036009c007800112d200b47808f0b1a7e36b4222804384d2029a016c001001e006c015802d020239840428e6a805b009c4b4830d0fd601940808e5f1cc21114016402b8036009c000864100563c4c69e8f151cc625a46d380d904d222142b6812b03e602ba015c0d3004e25a40808d7d048e31c2007c00f003600040138b05005609a417e80431e26369c7888d3d1e0a03647ea84450ea9) (ReplayFast.packedGroup 6 0x1eda006c00d00063ea439d801900c600446da80131fe201bc03a81268023000c2d990d31f521cec00c841908422b0401d83c1087e3ce489e85f10089003600180191a8e018c1229153004200342d990d3002210846da87d907d60afc18585b500a601440204011800600646a38063078201d47d4873b22a60084006801920062b0409384f9087e01bc1dd8fc502da16e40448517008d0016001801900ae000c00c800501163ae2004c0110006006401f4005800600640024007802a001c004800f002e007c00d84930d920afc3b58025054a0a8c1918486804b000c15f801900221604152401f8006006400f401b8006006400d85db0021006e0018fa91f66005c36480191d720d5c11e82bf03ba07542e082a505463ce41a087730bb60c3c6a38db5030600f43374007802a006431f801b020604047268101002a006400385db1afd006e00a80170032125401940098006006400b801b0012007e31b804c8013000c00c801b001201ec008400980063ea439d8fb30036006475c8301001209f430c8a0c803718fc3964015804e000c02181010059000600180150002458400d8f24802b422c00f8039000639c403e863500523cf401280630006090c01a8db5002a3fc4037831d05d2103c8758f38806b000c2e88243083a038418e843f008a0b741dd8f3907820f541b88d46804b000c04587ac803f00e401b40018376090c0008025006a018c17d8aa71fee007a01ac001211618fc01740258002006e84586390c7e01f45b3804a8003000c7388003000203fc00d401f8f121e9c5a740018006091c211801f00c601840008025006a02142e68f39086220640244035806a007c04f8062809320ac39e82470f0e016c0e140358846091c00f85b31f52018c7fb8fb310324254400401f84860fa421181bb00c20004033844f004a00d412f80cf01ae01e43a7801f00b2012a01ac061000200942118237006a0d442ce83c1227a0122030c42304d225ac056806d0796065c1a887a70f420a1423190d3200a0e240e184dd05c2020a02cc00300b20074045806102060012030c003003a016475c808b15f1017e001807300390176032805f002e0292000c00100dd016e5a4808680a7000c379404b8006015a020c0130fdd00de31c807c8047038c011400f8032018a005c7eb03ea051c00e8023001618bc0074033806201f2016c01d1cb900ae00c8032805318e431b8f3e8047008c007401b9d7200466da80078006004444c8006802300ac0298041004e01a40bc8061005221fc0b182ff0a4600b400d8011029201c2008d0f102f2018400882c3104e016c25a8181013500b6030817902c61464045801102fe00dc0e2851d005a0bbc0fa403790fe0c24030817902c605ec00882b5008e024436980e50e860414068402d904e1c4c0e24029a1e205e403080110052209c0e284f1005a01c425d80bb085a026a016d0f102f200443f5805b02ba00b48464029a1e20ad415d82c30052012c01b86b1047e02ec21684bb0b2e309c02e806b008d017687880370d6202ec014804b058608fc216805d097500de014804b0926014c161807d05760aa40458069002208f412a8091081e00dc7f8801a805301a415d82b521e205e4030807704aa00b41b2820f0d4200a203bc17900c20044358808d0176026482d805d86ca1f2202dc827038a0a8c27883e28083009c031402d8d4221ac182806904aa0244207823d000e0bfc859801b0082014c413849321c208e43d390d307123c9431f8f2c800f00ac029806902f20184003806308560282015c02b005a0a8a015c17900c20ad415d87af008e0d9402d83e902f20184015859700ba1a840d3405d8b2e167c85c8380805700ac085817900c200448bd816a80b700ac08582bb056a0aa4034817900c2004424787af09f2011c1cc80911f8a023a015c2bb056a01840bc802b0f5e011c048840f0022012c25584af0696124c0298027058601f415483e900d210cc079846f211a08f4149805b006e3bdc776863700ed00de86c8f2d0e021da2015c04b05760ad41f4806902f20184008807f00ba3f141d4802b006e0c2404a8047012603bc1c5908d0526016a03fc2bb00d2155404b823e80bb012c1f4808101260aec15a817900c2004458284b300ba01fc27a819f006e058c1848575008e0394369828b01a1024e16182bb056a05e403084bb0f5e169c02384330121020602582c3012612ec0408b048143028404bc09104a90206034801b07d20aa40158081006d024e0298027009605e403080110b4e12cc0c6840f0066012c2cb849302f201840608fec812305e4030801101360a5411f403782f20184008886b10fe15e4297859f0a9a153c025809b006e05aa047c08d0036103c11e81ad07e1023603086b1006e280a042c82d012101f657a80031e75018e737800300c500a60b3802902c101d620b8f2e80e70afc032c17300ca0a8c1f688e505ae056a038c179104e071427884bb0b2a14641ba406f8006143a032c213116d018e0808f2e806700cc792405f82e6027400b8af7057e1b7c02f405780ae3cfa02cc01900c5015e0808e78805f0404017404d80623cea024cf311c3a02a46a4402f805e39e201fc0051d7100ce0808e6c805f040c0458e4c804f00bc0198049004e013445f8057009a016424185f3007d0166026810107a2))) (q (ReplayFast.packedGroup 2 0xc0154005802a001c0048005001e00640174009802a001c00180050032015c8a980170fb20fac15f803105fe0c3418585c1054601f431c85b321c2434c11e810303aa3aec176913f008e088469340058006006402b80050006006400680630012006419c807d00223f844118fbf0c922bb2008c7a100aa) (q (ReplayFast.packedGroup 1 0x1c001801c800f06ec002c0050cf20052002c005002a000c00582bf00be14ec0b9809d05460a9416b802305fe0174186823d009e4382002c005002a) (ReplayFast.packedGroup 0 0x4e000c00080048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37516 : (runProg 6 (evenMask 217) (s37516,get4 s37516 0) p37516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 12] [15] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 12] [63] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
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
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h55 h74 h75 h85 h89 h99 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37516 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,Z5388,Z993,Z993⟩,⟨Z1912,Z6160,Z1912,Z1912⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),Z7079,(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z277,Z4753,Z277,Z277⟩,⟨(R u32 Z1215 32),Z5540,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u9 Z2093 9),Z6374,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3006,(R Z7359 u75 75),Z3006,Z3006⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4961,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u21 Z1486 21),Z5759,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2306,(R Z6732 u75 75),Z2306,Z2306⟩,⟨(R u54 Z3163 54),Z7529,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z706,Z5221,Z706,Z706⟩,⟨Z1723,Z5956,Z1723,Z1723⟩,⟨(R u112 Z2435 112),(R Z6922 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,Z7832,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3800,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1027,Z5420,Z1027,Z1027⟩,⟨(R u54 Z1941 54),(R Z6256 u75 75),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u55 (R Z2811 u53 53) 55),Z7105,(R u55 (R Z2811 u53 53) 55),(R u55 (R Z2811 u53 53) 55)⟩⟩,⟨⟨Z298,Z4780,Z298,Z298⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5565,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2164,Z6425,Z2164,Z2164⟩,⟨(R Z3051 u121 121),(R Z7396 u75 75),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u9 Z515 9),Z5054,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1547 96),Z5792,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z6777 u75 75),Z2335,Z2335⟩,⟨(R Z3262 u119 119),Z7566,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z771 u75 75),Z5259,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R Z1761 u97 97),Z6024,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2478 112),Z6946,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3517⟩⟩,⟨⟨⟨Z177,Z3852,Z177,Z177⟩,⟨(R u21 Z1101 21),Z5463,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u55 Z1980 55),Z6300,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2946,Z7157,Z2946,Z2946⟩⟩,⟨⟨Z340,Z4818,Z340,Z340⟩,⟨(R u89 Z1342 89),Z5597,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2199,Z6568,Z2199,Z2199⟩,⟨Z3099,Z7422,Z3099,Z3099⟩⟩,⟨⟨Z622,Z5072,Z622,Z622⟩,⟨(R u96 Z1599 96),Z5828,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z6805,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,Z7620,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5303,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6998,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z5493,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u48 Z2047 48),Z6341,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,(R Z7312 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z379,Z4913,Z379,Z379⟩,⟨(R u32 Z1424 32),Z5697,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2259 48),Z6652,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3127 u53 53),Z7476,(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R Z665 u73 73),Z5163,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1643 96),Z5863,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),Z6868,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,Z7767,Z3395,Z3395⟩⟩,⟨⟨Z941,Z5336,Z941,Z941⟩,⟨Z1858,(R Z6108 u75 75),Z1858,Z1858⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7053 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,Z5399,Z1009,Z1009⟩,⟨(R Z1920 u97 97),Z6168,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u54 Z2754 54),Z7085,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z284,Z4762,Z284,Z284⟩,⟨(R u32 Z1221 32),Z5548,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z6380,Z2110,Z2110⟩,⟨Z3018,(R Z7371 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z498 74),Z4973,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u89 Z1504 89),Z5766,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2314,Z6740,Z2314,Z2314⟩,⟨(R Z3206 u118 118),Z7543,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z721,Z5226,Z721,Z721⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5970,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6929 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3495,Z7852,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z1038,Z5427,Z1038,Z1038⟩,⟨Z1955,(R Z6266 u75 75),Z1955,Z1955⟩,⟨(R u55 (R u54 Z2843 54) 55),Z7131,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩⟩,⟨⟨Z309,Z4795,Z309,Z309⟩,⟨Z1307,Z5573,Z1307,Z1307⟩,⟨Z2168,Z6444,Z2168,Z2168⟩,⟨Z3060,Z7403,Z3060,Z3060⟩⟩,⟨⟨Z522,Z5059,Z522,Z522⟩,⟨(R u96 Z1557 96),Z5801,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,Z6783,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7594,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z777,Z5266,Z777,Z777⟩,⟨(R u99 Z1797 99),Z6032,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u112 Z2482 112),Z6953,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3525⟩⟩,⟨⟨⟨Z183,Z3859,Z183,Z183⟩,⟨(R u54 Z1113 54),Z5474,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2007,Z6312,Z2007,Z2007⟩,⟨Z2952,Z7172,Z2952,Z2952⟩⟩,⟨⟨Z346,Z4851,Z346,Z346⟩,⟨(R u74 Z1353 74),Z5634,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2214 u35 35),Z6620,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3105,Z7450,Z3105,Z3105⟩⟩,⟨⟨(R u9 Z630 9),Z5098,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1603 96),Z5834,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),Z6812,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3357,Z7631,Z3357,Z3357⟩⟩,⟨⟨Z923,Z5308,Z923,Z923⟩,⟨(R Z1840 u35 35),Z6073,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R Z2574 u118 118),Z7014,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5502,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u112 Z2061 112),Z6346,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2992,(R Z7318 u75 75),Z2992,Z2992⟩⟩,⟨⟨Z385,Z4922,Z385,Z385⟩,⟨(R u32 Z1432 32),Z5707,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),Z6704,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3139,Z7487,Z3139,Z3139⟩⟩,⟨⟨(R Z670 u73 73),Z5189,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1647 96),Z5869,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z6887,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,Z7801,Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5353,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨Z2662,(R Z7060 u75 75),Z2662,Z2662⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3769,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1016,Z5408,Z1016,Z1016⟩,⟨Z1925,(R Z6236 u75 75),Z1925,Z1925⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7092,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z289,Z4770,Z289,Z289⟩,⟨(R u96 Z1236 96),Z5553,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6396,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z3025 u51 51),(R Z7377 u75 75),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u74 Z504 74),Z5001,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1520 32),Z5779,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z6746,Z2326,Z2326⟩,⟨(R u55 Z3222 55),Z7549,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z739,Z5231,Z739,Z739⟩,⟨Z1752,Z5998,Z1752,Z1752⟩,⟨(R u48 Z2469 48),Z6933,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3501⟩⟩,⟨⟨⟨Z161,Z3821,Z161,Z161⟩,⟨(R u21 Z1044 21),Z5442,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1968,(R Z6284 u75 75),Z1968,Z1968⟩,⟨(R (R Z2890 u118 118) u119 119),Z7145,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4804,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1333 u10 10),Z5579,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2172 74),Z6540,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3068,Z7409,Z3068,Z3068⟩⟩,⟨⟨(R Z588 u10 10),Z5064,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1561 96),Z5809,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2343,Z6790,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7606,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5281,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 Z1801 99),Z6041,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u112 Z2487 112),Z6961,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3589⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,⟨Z1138,Z5479,Z1138,Z1138⟩,⟨Z2018,Z6321,Z2018,Z2018⟩,⟨Z2959,(R Z7299 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z350,Z4879,Z350,Z350⟩,⟨Z1380,Z5649,Z1380,Z1380⟩,⟨(R u99 Z2226 99),Z6628,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3111,Z7462,Z3111,Z3111⟩⟩,⟨⟨Z647,Z5107,Z647,Z647⟩,⟨(R u96 Z1608 96),Z5847,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),Z6846,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3380,Z7747,Z3380,Z3380⟩⟩,⟨⟨Z927,Z5316,Z927,Z927⟩,⟨(R u99 Z1846 99),Z6078,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7020,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3641⟩⟩,⟨⟨⟨Z262,Z4734,Z262,Z262⟩,⟨(R (R Z1196 u85 85) u119 119),Z5506,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2070 112),Z6351,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u121 121),(R Z7325 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z392,Z4928,Z392,Z392⟩,⟨(R u96 Z1446 96),Z5728,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R Z6715 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,Z7494,Z3147,Z3147⟩⟩,⟨⟨(R Z693 u10 10),Z5211,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1651 96),Z5895,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z6894,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,Z7815,Z3452,Z3452⟩⟩,⟨⟨Z970,Z5363,Z970,Z970⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6129,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2673,(R Z7066 u75 75),Z2673,Z2673⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3793,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1022,Z5414,Z1022,Z1022⟩,⟨Z1931,(R Z6242 u75 75),Z1931,Z1931⟩,⟨(R u55 Z2807 55),Z7099,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z294,Z4775,Z294,Z294⟩,⟨(R u96 Z1244 96),Z5561,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2153,Z6412,Z2153,Z2153⟩,⟨(R Z3046 u121 121),(R Z7385 u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5028,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1533 32),Z5786,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,(R Z6771 u75 75),Z2330,Z2330⟩,⟨(R u55 Z3229 55),Z7555,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z746,Z5242,Z746,Z746⟩,⟨Z1756,Z6003,Z1756,Z1756⟩,⟨(R u112 Z2474 112),Z6940,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3509⟩⟩,⟨⟨⟨Z173,Z3825,Z173,Z173⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5455,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1974 u118 118),Z6293,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2901 49),Z7151,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z330,Z4811,Z330,Z330⟩,⟨(R u89 Z1338 89),Z5583,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u74 Z2182 74),Z6544,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3080,Z7416,Z3080,Z3080⟩⟩,⟨⟨(R Z616 u75 75),Z5068,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1578 32),Z5814,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,Z6796,Z2347,Z2347⟩,⟨Z3322,Z7612,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5288,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6046,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u113 Z2511 113),Z6968,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩⟩,⟨⟨⟨Z191,Z3869,Z191,Z191⟩,⟨(R (R Z1145 u85 85) u118 118),Z5486,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2039 48),Z6325,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2968 u50 50),(R Z7305 u75 75),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z354,Z4904,Z354,Z354⟩,⟨(R u89 Z1401 89),Z5671,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2242,Z6642,Z2242,Z2242⟩,⟨Z3118,Z7468,Z3118,Z3118⟩⟩,⟨⟨Z654,Z5143,Z654,Z654⟩,⟨(R u32 Z1634 32),Z5857,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2387 112),Z6862,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3390,Z7753,Z3390,Z3390⟩⟩,⟨⟨(R Z932 u81 81),Z5323,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u99 Z1851 99),Z6096,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2645,Z7026,Z2645,Z2645⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4742,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5533,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2076 112),Z6364,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3000,(R Z7331 u75 75),Z3000,Z3000⟩⟩,⟨⟨Z403,Z4955,Z403,Z403⟩,⟨(R u96 Z1456 96),Z5746,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,Z6724,Z2295,Z2295⟩,⟨(R Z3154 u121 121),Z7523,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u74 Z702 74),Z5215,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1656 96),Z5950,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z6900,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3458,Z7821,Z3458,Z3458⟩⟩,⟨⟨(R Z986 u81 81),Z5374,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1901,Z6140,Z1901,Z1901⟩,⟨Z2678,Z7072,Z2678,Z2678⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5389,Z999,Z999⟩,⟨Z1917,Z6162,Z1917,Z1917⟩,⟨(R u54 Z2748 54),Z7080,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z281,Z4754,Z281,Z281⟩,⟨(R u32 Z1216 32),Z5541,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u9 Z2096 9),Z6375,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3009,(R Z7360 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4965,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1489 u25 25),Z5760,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2310,Z6733,Z2310,Z2310⟩,⟨Z3181,Z7530,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z714 74),Z5222,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5960,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6924 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,Z7840,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,Z5422,Z1034,Z1034⟩,⟨(R u54 Z1943 54),(R Z6261 u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z7106,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z299,Z4782,Z299,Z299⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5568,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2165,Z6428,Z2165,Z2165⟩,⟨Z3052,(R Z7397 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u9 Z516 9),Z5056,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1548 96),Z5794,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,(R Z6778 u75 75),Z2336,Z2336⟩,⟨Z3264,Z7589,Z3264,Z3264⟩⟩,⟨⟨(R Z773 u75 75),Z5261,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1762 u97 97),Z6028,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2479 112),Z6949,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3519⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5468,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u55 Z1991 55),Z6309,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2947,Z7161,Z2947,Z2947⟩⟩,⟨⟨Z341,Z4822,Z341,Z341⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5621,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2201,Z6604,Z2201,Z2201⟩,⟨Z3101,Z7445,Z3101,Z3101⟩⟩,⟨⟨(R u9 Z624 9),Z5093,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1600 96),Z5831,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),Z6808,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z7621,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5305,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z6064,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6999,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 Z1160 21),Z5498,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2048 48),Z6342,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2989,(R Z7313 u75 75),Z2989,Z2989⟩⟩,⟨⟨Z380,Z4917,Z380,Z380⟩,⟨(R u32 Z1425 32),Z5702,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z6664,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3130 u53 53),Z7477,(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R Z666 u73 73),Z5164,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1644 96),Z5864,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),Z6882,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3399,Z7768,Z3399,Z3399⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5337,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1859,Z6110,Z1859,Z1859⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7054 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3764,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1010,Z5403,Z1010,Z1010⟩,⟨(R Z1922 u97 97),(R Z6233 u75 75),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7087,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z286,Z4767,Z286,Z286⟩,⟨(R u96 Z1229 96),Z5549,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6389,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3020 u51 51),(R Z7374 u75 75),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u74 Z501 74),Z4975,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 Z1505 89),Z5767,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2315,Z6741,Z2315,Z2315⟩,⟨(R Z3208 u118 118),Z7544,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z724,Z5227,Z724,Z724⟩,⟨Z1749,Z5976,Z1749,Z1749⟩,⟨(R u48 Z2464 48),(R Z6930 u75 75),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3496⟩⟩,⟨⟨⟨Z158,Z3817,Z158,Z158⟩,⟨Z1039,Z5429,Z1039,Z1039⟩,⟨Z1957,(R Z6272 u75 75),Z1957,Z1957⟩,⟨(R u55 (R u54 Z2844 54) 55),Z7134,(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨Z310,Z4799,Z310,Z310⟩,⟨Z1325,Z5574,Z1325,Z1325⟩,⟨(R u74 Z2169 74),Z6446,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3061,Z7404,Z3061,Z3061⟩⟩,⟨⟨(R u9 Z524 9),Z5060,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1558 96),Z5803,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,Z6785,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7595,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5267,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u99 Z1798 99),(R Z6037 u75 75),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u112 Z2483 112),Z6956,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3564⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,⟨(R u54 Z1114 54),Z5476,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u99 Z2010 99),Z6317,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2953,(R Z7293 u75 75),Z2953,Z2953⟩⟩,⟨⟨Z347,Z4868,Z347,Z347⟩,⟨Z1360,Z5643,Z1360,Z1360⟩,⟨(R u99 Z2217 99),Z6622,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3106,Z7451,Z3106,Z3106⟩⟩,⟨⟨(R u9 Z631 9),Z5100,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1604 96),Z5835,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z6817,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,Z7632,Z3372,Z3372⟩⟩,⟨⟨Z924,Z5309,Z924,Z924⟩,⟨(R Z1843 u35 35),Z6074,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2603 113),Z7015,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3881,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u55 Z1167 55),Z5503,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2064 112),Z6348,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2993 u121 121),(R Z7319 u75 75),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z386,Z4923,Z386,Z386⟩,⟨(R u96 Z1440 96),Z5721,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),Z6708,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3140,Z7488,Z3140,Z3140⟩⟩,⟨⟨Z671,Z5192,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5870,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z6888,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3436,Z7802,Z3436,Z3436⟩⟩,⟨⟨Z967,Z5359,Z967,Z967⟩,⟨Z1873,Z6116,Z1873,Z1873⟩,⟨Z2664,(R Z7061 u75 75),Z2664,Z2664⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3771,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z5409,Z1018,Z1018⟩,⟨(R u54 Z1927 54),(R Z6237 u75 75),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u55 Z2795 55),Z7093,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z291,Z4771,Z291,Z291⟩,⟨(R u96 Z1238 96),Z5555,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z6398,Z2136,Z2136⟩,⟨Z3034,(R Z7380 u75 75),Z3034,Z3034⟩⟩,⟨⟨(R u74 Z505 74),Z5004,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1522 32),Z5783,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R Z6764 u75 75),Z2327,Z2327⟩,⟨(R u55 Z3225 55),Z7550,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z741,Z5232,Z741,Z741⟩,⟨Z1753,Z6000,Z1753,Z1753⟩,⟨(R u48 Z2471 48),Z6936,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3822,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5445,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1971 u118 118),(R Z6288 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2892 u118 118),Z7146,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4805,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5580,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u74 Z2177 74),Z6541,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3075,Z7410,Z3075,Z3075⟩⟩,⟨⟨Z590,Z5065,Z590,Z590⟩,⟨(R u32 Z1574 32),Z5811,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,Z6791,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7609,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5283,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 Z1808 99),Z6042,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6963,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3593⟩⟩,⟨⟨⟨Z188,Z3864,Z188,Z188⟩,⟨(R Z1142 u85 85),Z5480,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u99 Z2021 99),Z6322,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2962,(R Z7300 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z351,Z4900,Z351,Z351⟩,⟨(R u89 Z1388 89),Z5652,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u99 Z2229 99),Z6629,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3112,Z7465,Z3112,Z3112⟩⟩,⟨⟨Z648,Z5111,Z648,Z648⟩,⟨(R u32 Z1627 32),Z5848,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z6856,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3384,Z7748,Z3384,Z3384⟩⟩,⟨⟨Z928,Z5317,Z928,Z928⟩,⟨(R u99 Z1847 99),Z6080,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2616 113),Z7021,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3653⟩⟩,⟨⟨⟨Z263,Z4736,Z263,Z263⟩,⟨(R (R Z1197 u85 85) u119 119),Z5508,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 Z2071 112),Z6352,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2997 u121 121),(R Z7326 u75 75),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z395,Z4932,Z395,Z395⟩,⟨(R u96 Z1450 96),Z5731,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),Z6716,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,Z7495,Z3151,Z3151⟩⟩,⟨⟨(R Z694 u10 10),Z5212,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1652 96),Z5922,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z6895,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,Z7816,Z3454,Z3454⟩⟩,⟨⟨Z971,Z5369,Z971,Z971⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6130,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2675,(R Z7067 u75 75),Z2675,Z2675⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5415,Z1023,Z1023⟩,⟨(R u54 Z1932 54),(R Z6244 u75 75),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z7100,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z295,Z4776,Z295,Z295⟩,⟨(R u96 Z1245 96),Z5562,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2158 u10 10),Z6418,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3047 u121 121),(R Z7386 u75 75),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5050,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1534 32),Z5787,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,(R Z6772 u75 75),Z2332,Z2332⟩,⟨Z3234,Z7556,Z3234,Z3234⟩⟩,⟨⟨Z747,Z5249,Z747,Z747⟩,⟨Z1757,Z6004,Z1757,Z1757⟩,⟨(R u112 Z2475 112),Z6943,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3512⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5456,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1975 u118 118),Z6294,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2904 49),Z7152,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z331,Z4812,Z331,Z331⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5584,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2183,Z6548,Z2183,Z2183⟩,⟨Z3086,Z7417,Z3086,Z3086⟩⟩,⟨⟨Z618,Z5069,Z618,Z618⟩,⟨(R u32 Z1580 32),Z5815,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z6798,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,Z7615,Z3326,Z3326⟩⟩,⟨⟨Z883,Z5290,Z883,Z883⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6048,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6969,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3614⟩⟩,⟨⟨⟨Z192,Z3870,Z192,Z192⟩,⟨(R (R Z1146 u85 85) u118 118),Z5487,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2041 48),Z6326,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2970 u50 50),(R Z7306 u75 75),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z366,Z4906,Z366,Z366⟩,⟨(R Z1411 u75 75),Z5678,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2248 48),Z6644,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,Z7471,Z3121,Z3121⟩⟩,⟨⟨Z658,Z5147,Z658,Z658⟩,⟨(R u32 Z1637 32),Z5858,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2388 112),Z6863,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,Z7757,Z3392,Z3392⟩⟩,⟨⟨(R Z933 u81 81),Z5330,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u99 Z1852 99),Z6098,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2646,Z7034,Z2646,Z2646⟩,Z3660⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4743,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5534,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,Z6370,Z2083,Z2083⟩,⟨Z3002,(R Z7354 u75 75),Z3002,Z3002⟩⟩,⟨⟨Z404,Z4957,Z404,Z404⟩,⟨(R u96 Z1457 96),Z5749,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2300,Z6725,Z2300,Z2300⟩,⟨(R Z3156 u121 121),Z7524,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u74 Z703 74),Z5217,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1657 96),Z5953,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),(R Z6917 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,Z7822,Z3460,Z3460⟩⟩,⟨⟨(R Z988 u81 81),Z5376,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1905,Z6142,Z1905,Z1905⟩,⟨Z2679,Z7074,Z2679,Z2679⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1002,Z5393,Z1002,Z1002⟩,⟨(R Z1918 u97 97),Z6164,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u54 Z2749 54),Z7081,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z282,Z4759,Z282,Z282⟩,⟨(R u32 Z1218 32),Z5543,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u9 Z2102 9),Z6376,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3011,(R Z7361 u75 75),Z3011,Z3011⟩⟩,⟨⟨(R u74 Z496 74),Z4969,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u89 Z1498 89),Z5764,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2312,Z6734,Z2312,Z2312⟩,⟨Z3190,Z7539,Z3190,Z3190⟩⟩,⟨⟨(R u74 Z715 74),Z5224,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5966 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z6925 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3811,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1036,Z5423,Z1036,Z1036⟩,⟨Z1951,(R Z6262 u75 75),Z1951,Z1951⟩,⟨Z2840,Z7129,Z2840,Z2840⟩⟩,⟨⟨Z300,Z4783,Z300,Z300⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5569,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u74 Z2166 74),Z6437,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3054,Z7398,Z3054,Z3054⟩⟩,⟨⟨Z518,Z5057,Z518,Z518⟩,⟨(R u96 Z1549 96),Z5798,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2337,Z6779,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7590,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z774,Z5263,Z774,Z774⟩,⟨(R Z1763 u97 97),Z6029,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2480 112),Z6951,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3521⟩⟩,⟨⟨⟨Z180,Z3855,Z180,Z180⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5472,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u55 Z1993 55),Z6310,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2949,Z7170,Z2949,Z2949⟩⟩,⟨⟨Z342,Z4829,Z342,Z342⟩,⟨(R u74 Z1349 74),Z5624,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2205,Z6605,Z2205,Z2205⟩,⟨Z3103,Z7446,Z3103,Z3103⟩⟩,⟨⟨(R u9 Z625 9),Z5094,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1601 96),Z5832,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),Z6810,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z7622,Z3337,Z3337⟩⟩,⟨⟨Z920,Z5306,Z920,Z920⟩,⟨Z1837,Z6070,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z7000,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3876,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5499,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u48 Z2050 48),Z6343,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2990,(R Z7314 u75 75),Z2990,Z2990⟩⟩,⟨⟨Z382,Z4920,Z382,Z382⟩,⟨(R u32 Z1426 32),Z5704,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z6668,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3131 u53 53),Z7478,(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R Z667 u73 73),Z5186,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1645 96),Z5865,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),(R Z6885 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,Z7797,Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5338,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1860,Z6112,Z1860,Z1860⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7055 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1014,Z5404,Z1014,Z1014⟩,⟨(R Z1923 u97 97),(R Z6234 u75 75),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7088,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z287,Z4768,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5550,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6391,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z3021 u51 51),(R Z7375 u75 75),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u74 Z502 74),Z4978,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 Z1511 89),Z5775,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2318,Z6742,Z2318,Z2318⟩,⟨(R Z3210 u118 118),Z7545,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z735,Z5228,Z735,Z735⟩,⟨Z1750,Z5980,Z1750,Z1750⟩,⟨(R u48 Z2465 48),(R Z6931 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3498⟩⟩,⟨⟨⟨Z159,Z3818,Z159,Z159⟩,⟨Z1040,Z5430,Z1040,Z1040⟩,⟨Z1959,(R Z6281 u75 75),Z1959,Z1959⟩,⟨Z2885,Z7135,Z2885,Z2885⟩⟩,⟨⟨Z320,Z4801,Z320,Z320⟩,⟨(R (R Z1328 u10 10) u25 25),Z5576,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2170,Z6448,Z2170,Z2170⟩,⟨Z3066,Z7405,Z3066,Z3066⟩⟩,⟨⟨(R u9 Z525 9),Z5062,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1559 96),Z5805,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,Z6786,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7596,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5276,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u99 Z1799 99),(R Z6038 u75 75),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u112 Z2484 112),Z6957,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3566⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨(R u54 Z1115 54),Z5477,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u99 Z2014 99),Z6318,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2956,(R Z7294 u75 75),Z2956,Z2956⟩⟩,⟨⟨Z348,Z4874,Z348,Z348⟩,⟨Z1369,Z5647,Z1369,Z1369⟩,⟨Z2218,Z6624,Z2218,Z2218⟩,⟨Z3108,Z7452,Z3108,Z3108⟩⟩,⟨⟨Z634,Z5101,Z634,Z634⟩,⟨(R u96 Z1605 96),Z5836,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),Z6841,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3375,Z7741,Z3375,Z3375⟩⟩,⟨⟨Z925,Z5312,Z925,Z925⟩,⟨Z1844,Z6075,Z1844,Z1844⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7016,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3635⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1180,Z5504,Z1180,Z1180⟩,⟨(R u112 Z2065 112),Z6349,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2994 u121 121),(R Z7322 u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z389,Z4924,Z389,Z389⟩,⟨(R u96 Z1444 96),Z5723,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),Z6712,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,Z7491,Z3141,Z3141⟩⟩,⟨⟨Z680,Z5193,Z680,Z680⟩,⟨(R u96 Z1649 96),Z5871,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z6891,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3437,Z7806,Z3437,Z3437⟩⟩,⟨⟨Z968,Z5360,Z968,Z968⟩,⟨(R (R Z1892 u33 33) u53 53),Z6118,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2666,(R Z7062 u75 75),Z2666,Z2666⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,Z5412,Z1019,Z1019⟩,⟨Z1929,(R Z6238 u75 75),Z1929,Z1929⟩,⟨(R u55 Z2796 55),Z7094,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z292,Z4773,Z292,Z292⟩,⟨(R u96 Z1241 96),Z5557,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,Z6400,Z2144,Z2144⟩,⟨Z3035,(R Z7381 u75 75),Z3035,Z3035⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5008,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5784,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R Z6765 u75 75),Z2328,Z2328⟩,⟨(R u55 Z3226 55),Z7551,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z742,Z5233,Z742,Z742⟩,⟨Z1754,Z6001,Z1754,Z1754⟩,⟨(R u112 Z2472 112),Z6938,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3823,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5453,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1972,(R Z6290 u75 75),Z1972,Z1972⟩,⟨(R u49 Z2895 49),Z7149,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z328,Z4808,Z328,Z328⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5581,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u74 Z2178 74),Z6542,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3077,Z7413,Z3077,Z3077⟩⟩,⟨⟨(R Z591 u10 10),Z5066,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1575 32),Z5812,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,Z6792,Z2345,Z2345⟩,⟨Z3318,Z7610,Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5284,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 Z1809 99),Z6044,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u113 Z2506 113),Z6964,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3595⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,⟨(R (R Z1143 u85 85) u118 118),Z5483,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z2027 u119 119),Z6323,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2965,(R Z7301 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z352,Z4901,Z352,Z352⟩,⟨(R u89 Z1390 89),Z5668,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u99 Z2232 99),Z6631,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3115,Z7466,Z3115,Z3115⟩⟩,⟨⟨Z652,Z5114,Z652,Z652⟩,⟨(R u32 Z1630 32),Z5849,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2385 112),Z6860,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3385,Z7751,Z3385,Z3385⟩⟩,⟨⟨(R Z930 u81 81),Z5320,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u99 Z1848 99),Z6090,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7024,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3654⟩⟩,⟨⟨⟨Z267,Z4737,Z267,Z267⟩,⟨(R (R Z1198 u85 85) u119 119),Z5526,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2073 112),Z6361,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2998,(R Z7329 u75 75),Z2998,Z2998⟩⟩,⟨⟨Z398,Z4936,Z398,Z398⟩,⟨(R u96 Z1451 96),Z5743,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),Z6717,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3152 u121 121),Z7499,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z695,Z5213,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5930,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z6898,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3455,Z7817,Z3455,Z3455⟩⟩,⟨⟨Z972,Z5370,Z972,Z972⟩,⟨Z1899,Z6132,Z1899,Z1899⟩,⟨Z2676,Z7068,Z2676,Z2676⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1024,Z5416,Z1024,Z1024⟩,⟨(R u54 Z1934 54),(R Z6253 u75 75),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z7101,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z296,Z4777,Z296,Z296⟩,⟨(R u96 Z1247 96),Z5563,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2159 u10 10),Z6420,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3048 u121 121),(R Z7387 u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5051,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1535 32),Z5788,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,(R Z6773 u75 75),Z2333,Z2333⟩,⟨(R Z3258 u119 119),Z7564,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z748,Z5257,Z748,Z748⟩,⟨(R Z1759 u97 97),Z6008,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2476 112),Z6944,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3514⟩⟩,⟨⟨⟨Z175,Z3842,Z175,Z175⟩,⟨Z1095,Z5459,Z1095,Z1095⟩,⟨(R Z1976 u118 118),Z6296,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u49 Z2907 49),Z7155,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z333,Z4816,Z333,Z333⟩,⟨(R u89 Z1340 89),Z5585,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2189,Z6560,Z2189,Z2189⟩,⟨Z3092,Z7420,Z3092,Z3092⟩⟩,⟨⟨(R u9 Z619 9),Z5070,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1581 32),Z5816,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z6799,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z7616,Z3328,Z3328⟩⟩,⟨⟨Z894,Z5291,Z894,Z894⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6052,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2550 113),Z6994,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3615⟩⟩,⟨⟨⟨Z193,Z3871,Z193,Z193⟩,⟨(R Z1147 u118 118),Z5490,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2044 48),Z6328,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2971 u50 50),(R Z7307 u75 75),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z377,Z4910,Z377,Z377⟩,⟨(R u32 Z1418 32),Z5679,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2253 48),Z6648,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3124,Z7472,Z3124,Z3124⟩⟩,⟨⟨Z660,Z5157,Z660,Z660⟩,⟨(R u32 Z1639 32),Z5859,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2389 112),Z6866,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,Z7758,Z3393,Z3393⟩⟩,⟨⟨(R Z934 u81 81),Z5332,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u99 Z1854 99),Z6100,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2647,Z7035,Z2647,Z2647⟩,Z3661⟩⟩,⟨⟨⟨Z275,Z4750,Z275,Z275⟩,⟨(R u32 Z1209 32),Z5537,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,Z6372,Z2084,Z2084⟩,⟨Z3003,(R Z7355 u75 75),Z3003,Z3003⟩⟩,⟨⟨Z405,Z4959,Z405,Z405⟩,⟨(R u96 Z1458 96),Z5751,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2303,Z6728,Z2303,Z2303⟩,⟨(R Z3157 u121 121),Z7525,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u74 Z704 74),Z5218,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1658 96),Z5954,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),(R Z6918 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3462,Z7830,Z3462,Z3462⟩⟩,⟨⟨Z989,Z5381,Z989,Z989⟩,⟨Z1906,Z6144,Z1906,Z1906⟩,⟨Z2680,Z7075,Z2680,Z2680⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3762,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1005,Z5394,Z1005,Z1005⟩,⟨(R Z1919 u97 97),Z6166,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u54 Z2750 54),Z7082,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z283,Z4760,Z283,Z283⟩,⟨(R u32 Z1219 32),Z5547,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2104 u33 33),Z6377,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3012,(R Z7370 u75 75),Z3012,Z3012⟩⟩,⟨⟨(R u74 Z497 74),Z4971,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1499 89),Z5765,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2313,Z6738,Z2313,Z2313⟩,⟨Z3191,Z7540,Z3191,Z3191⟩⟩,⟨⟨(R u74 Z716 74),Z5225,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5968 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2460 48),(R Z6926 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3491,Z7842,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3813,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1037,Z5426,Z1037,Z1037⟩,⟨Z1954,(R Z6264 u75 75),Z1954,Z1954⟩,⟨(R u55 (R u54 Z2841 54) 55),Z7130,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩⟩,⟨⟨Z308,Z4785,Z308,Z308⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5570,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2167,Z6440,Z2167,Z2167⟩,⟨Z3056,Z7401,Z3056,Z3056⟩⟩,⟨⟨Z519,Z5058,Z519,Z519⟩,⟨(R u96 Z1556 96),Z5800,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,Z6780,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7591,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z775 u75 75),Z5264,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u99 Z1796 99),Z6030,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2481 112),Z6952,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3524⟩⟩,⟨⟨⟨Z181,Z3858,Z181,Z181⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5473,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u99 Z2004 99),Z6311,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2950,Z7171,Z2950,Z2950⟩⟩,⟨⟨Z344,Z4848,Z344,Z344⟩,⟨(R u74 Z1350 74),Z5628,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2208,Z6608,Z2208,Z2208⟩,⟨Z3104,Z7447,Z3104,Z3104⟩⟩,⟨⟨Z628,Z5097,Z628,Z628⟩,⟨(R u96 Z1602 96),Z5833,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z6811,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z7630,Z3339,Z3339⟩⟩,⟨⟨Z922,Z5307,Z922,Z922⟩,⟨(R Z1839 u35 35),Z6072,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2558 113),Z7009,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5501,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u112 Z2058 112),Z6344,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,(R Z7317 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z383,Z4921,Z383,Z383⟩,⟨(R u32 Z1431 32),Z5706,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),Z6672,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3133,Z7486,Z3133,Z3133⟩⟩,⟨⟨(R Z669 u73 73),Z5187,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1646 96),Z5868,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),Z6886,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,Z7800,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5339,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1870,Z6113,Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7058 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1015,Z5405,Z1015,Z1015⟩,⟨Z1924,(R Z6235 u75 75),Z1924,Z1924⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7089,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z288,Z4769,Z288,Z288⟩,⟨(R u96 Z1235 96),Z5551,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6392,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z3023 u51 51),(R Z7376 u75 75),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u74 Z503 74),Z4993,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1516 u85 85),Z5776,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2319,Z6745,Z2319,Z2319⟩,⟨Z3211,Z7546,Z3211,Z3211⟩⟩,⟨⟨Z738,Z5230,Z738,Z738⟩,⟨Z1751,Z5992,Z1751,Z1751⟩,⟨(R u48 Z2467 48),Z6932,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3500⟩⟩,⟨⟨⟨Z160,Z3820,Z160,Z160⟩,⟨Z1041,Z5434,Z1041,Z1041⟩,⟨Z1963,(R Z6282 u75 75),Z1963,Z1963⟩,⟨(R (R Z2887 u118 118) u119 119),Z7136,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4802,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5577,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u74 Z2171 74),Z6538,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3067,Z7408,Z3067,Z3067⟩⟩,⟨⟨Z574,Z5063,Z574,Z574⟩,⟨(R u96 Z1560 96),Z5807,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,Z6787,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7605,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5277,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1800 99),(R Z6040 u75 75),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u112 Z2485 112),Z6958,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3569⟩⟩,⟨⟨⟨Z186,Z3862,Z186,Z186⟩,⟨Z1133,Z5478,Z1133,Z1133⟩,⟨(R u99 Z2016 99),Z6320,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2958,(R Z7297 u75 75),Z2958,Z2958⟩⟩,⟨⟨Z349,Z4875,Z349,Z349⟩,⟨Z1378,Z5648,Z1378,Z1378⟩,⟨(R u99 Z2223 99),Z6626,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3109,Z7461,Z3109,Z3109⟩⟩,⟨⟨(R u9 Z637 9),Z5106,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1606 96),Z5837,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z6842,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3378,Z7746,Z3378,Z3378⟩⟩,⟨⟨Z926,Z5313,Z926,Z926⟩,⟨(R u99 Z1845 99),Z6076,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2605 113),Z7019,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩⟩,⟨⟨⟨Z261,Z4733,Z261,Z261⟩,⟨(R Z1195 u85 85),Z5505,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2067 112),Z6350,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2995 u121 121),(R Z7324 u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z391,Z4926,Z391,Z391⟩,⟨(R u96 Z1445 96),Z5727,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),Z6713,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3145,Z7493,Z3145,Z3145⟩⟩,⟨⟨(R Z692 u10 10),Z5209,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1650 96),Z5872,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z6893,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,Z7807,Z3451,Z3451⟩⟩,⟨⟨Z969,Z5362,Z969,Z969⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6120,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2670,(R Z7065 u75 75),Z2670,Z2670⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3774,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1021,Z5413,Z1021,Z1021⟩,⟨(R u54 Z1930 54),(R Z6240 u75 75),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u55 Z2797 55),Z7097,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z293,Z4774,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5558,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2150,Z6409,Z2150,Z2150⟩,⟨Z3044,(R Z7382 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5027,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5785,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(R Z6769 u75 75),Z2329,Z2329⟩,⟨(R u55 Z3228 55),Z7554,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z743,Z5234,Z743,Z743⟩,⟨Z1755,Z6002,Z1755,Z1755⟩,⟨(R u112 Z2473 112),Z6939,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3506⟩⟩,⟨⟨⟨Z172,Z3824,Z172,Z172⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5454,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1973 u118 118),(R Z6292 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u49 Z2898 49),Z7150,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z329,Z4809,Z329,Z329⟩,⟨(R u89 Z1337 89),Z5582,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u74 Z2180 74),Z6543,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3078,Z7415,Z3078,Z3078⟩⟩,⟨⟨(R u74 Z605 74),Z5067,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1576 32),Z5813,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,Z6793,Z2346,Z2346⟩,⟨Z3320,Z7611,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5287,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6045,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u113 Z2507 113),Z6965,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3596⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,⟨(R (R Z1144 u85 85) u118 118),Z5484,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2035 48),Z6324,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2967 u50 50),(R Z7304 u75 75),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z353,Z4903,Z353,Z353⟩,⟨(R u89 Z1397 89),Z5669,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2238 u75 75),Z6632,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3117,Z7467,Z3117,Z3117⟩⟩,⟨⟨Z653,Z5137,Z653,Z653⟩,⟨(R u32 Z1633 32),Z5852,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),Z6861,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3388,Z7752,Z3388,Z3388⟩⟩,⟨⟨(R Z931 u81 81),Z5322,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u99 Z1850 99),Z6092,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2628,Z7025,Z2628,Z2628⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4740,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1199 u119 119),Z5529,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2074 112),Z6362,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,(R Z7330 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z401,Z4938,Z401,Z401⟩,⟨(R u96 Z1452 96),Z5745,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),Z6718,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3153 u121 121),Z7500,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z697 u10 10),Z5214,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1655 96),Z5942,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z6899,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3456,Z7820,Z3456,Z3456⟩⟩,⟨⟨(R Z985 u81 81),Z5372,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1900,Z6138,Z1900,Z1900⟩,⟨Z2677,Z7069,Z2677,Z2677⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z5417,Z1025,Z1025⟩,⟨(R u54 Z1936 54),(R Z6254 u75 75),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7104,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z297,Z4779,Z297,Z297⟩,⟨(R u89 Z1281 89),Z5564,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2162 u10 10),Z6424,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3049 u121 121),(R Z7395 u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u9 Z513 9),Z5053,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1546 96),Z5791,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,(R Z6776 u75 75),Z2334,Z2334⟩,⟨(R Z3261 u119 119),Z7565,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z765,Z5258,Z765,Z765⟩,⟨(R Z1760 u97 97),Z6020,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2477 112),Z6945,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3515⟩⟩,⟨⟨⟨Z176,Z3847,Z176,Z176⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5462,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1977,Z6298,Z1977,Z1977⟩,⟨(R u49 Z2910 49),Z7156,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z336,Z4817,Z336,Z336⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5586,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2192,Z6564,Z2192,Z2192⟩,⟨Z3093,Z7421,Z3093,Z3093⟩⟩,⟨⟨Z621,Z5071,Z621,Z621⟩,⟨(R u32 Z1582 32),Z5819,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),Z6804,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z7617,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5297,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6061,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u113 Z2551 113),Z6995,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3872,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z5492,Z1148,Z1148⟩,⟨(R u48 Z2045 48),Z6340,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,(R Z7310 u75 75),Z2985,Z2985⟩⟩,⟨⟨Z378,Z4912,Z378,Z378⟩,⟨(R u32 Z1420 32),Z5692,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z6650,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3126 u53 53),Z7473,(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨Z664,Z5161,Z664,Z664⟩,⟨(R u32 Z1642 32),Z5862,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6867,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7766,Z3394,Z3394⟩⟩,⟨⟨Z936,Z5334,Z936,Z936⟩,⟨Z1856,(R Z6106 u75 75),Z1856,Z1856⟩,⟨Z2648,Z7036,Z2648,Z2648⟩,Z3663⟩⟩,⟨⟨⟨Z276,Z4751,Z276,Z276⟩,⟨(R u32 Z1212 32),Z5538,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u9 Z2090 9),Z6373,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3005,(R Z7356 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4960,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1466,Z5757,Z1466,Z1466⟩,⟨Z2304,Z6729,Z2304,Z2304⟩,⟨Z3158,Z7528,Z3158,Z3158⟩⟩,⟨⟨Z705,Z5220,Z705,Z705⟩,⟨Z1712,Z5955,Z1712,Z1712⟩,⟨(R u112 Z2434 112),(R Z6919 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,Z7831,Z3465,Z3465⟩⟩,⟨⟨Z992,Z5386,Z992,Z992⟩,⟨Z1911,Z6148,Z1911,Z1911⟩,⟨(R u113 Z2724 113),Z7076,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37516 ok37516)
