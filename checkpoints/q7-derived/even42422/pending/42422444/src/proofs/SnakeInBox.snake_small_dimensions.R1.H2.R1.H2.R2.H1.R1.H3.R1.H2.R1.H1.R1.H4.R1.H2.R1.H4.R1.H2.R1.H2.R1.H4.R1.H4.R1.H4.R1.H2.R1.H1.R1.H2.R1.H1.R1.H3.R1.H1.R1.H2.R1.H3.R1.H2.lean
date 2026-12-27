import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s16460 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 141304022384748) (lf 1204363) (lf 1204363)) (lf 16980091067) (lf 1827037) (lf 8855364983772758523934)) (node (node (lf 82209907429036952849072136) (lf 7305793435686459179020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 14027399367) (lf 66528305913909) (lf 9371765743541136310324)) (node (node (lf 121508719730843) (lf 137452242026566) (lf 121508719730843) (lf 121508719730843)) (lf 7583965257) (lf 3350935) (lf 9298276022413756923988)) (node (node (lf 12819226767) (lf 1098986069003452484) (lf 12819226767) (lf 12819226767)) (lf 8120901705) (lf 3252619) (lf 17249026170))) (node (node (node (lf 92369178460297) (lf 84671522357256) (lf 92369178460297) (lf 92369178460297)) (lf 12819292319) (lf 1925315) (lf 7822230229749414133804)) (node (node (lf 1252047979033116695) (lf 738668407570071566) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 120410282221707) (lf 135805995245751) (lf 9371900852629469298742)) (node (node (lf 8191210140627843072142) (lf 7231862351899992031258) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 120410953392339) (lf 3293467) (lf 1157502079175065608)) (node (lf 168228903354419) (lf 104576584816600607743361050) (lf 3506557) (lf 1157536165915082788))) (node (node (node (lf 112711552835723) (lf 74774173073416) (lf 112711552835723) (lf 112711552835723)) (lf 1515697) (lf 136355549610152) (lf 9371864818334892130348)) (node (node (lf 10330573028833030774806) (lf 135249997512726) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 114912724082829) (lf 69827377979451) (lf 9371900854828492554298)) (node (node (lf 1425576) (lf 7453367401470543560740) (lf 1425576) (lf 1425576)) (lf 121510330785989) (lf 3309875) (lf 1157515273583230988)) (node (lf 16577454263) (lf 9224371956933029675162) (lf 9371765728147973521432) (lf 141304022384690))) (node (node (node (lf 96217938927759) (lf 1107960283043577864) (lf 96217938927759) (lf 96217938927759)) (lf 954875284611965122) (lf 8523735119) (lf 7600977388355065577518)) (node (node (lf 102814874558603) (lf 14093533234) (lf 102814874558603) (lf 102814874558603)) (lf 114912858267791) (lf 69827243729007) (lf 9298140910026889052236)) (node (node (lf 19998916654) (lf 108858899480626) (lf 19998916654) (lf 19998916654)) (lf 135804250415303) (lf 3342675) (lf 1157560353694859278)) (node (lf 3959840795) (lf 6376087583) (lf 9372080982320913285148) (lf 1157562556476244038)))) (node (node (node (node (lf 303113) (lf 1157560360539963508) (lf 303113) (lf 303113)) (lf 9298010295745849426076) (lf 1810641) (lf 9298239963929923944478)) (node (node (lf 114908697043081) (lf 945832894944395276) (lf 114908697043081) (lf 114908697043081)) (lf 14564270277) (lf 9298276040563618513076) (lf 8855355988668131672116)) (node (node (lf 1302559) (lf 14093762642) (lf 1302559) (lf 1302559)) (lf 14027448521) (lf 3514795) (lf 9372026971011221946454)) (node (node (lf 7583703081) (lf 9224480030123436720196) (lf 7583703081) (lf 7583703081)) (lf 16711885015) (lf 3449251) (lf 1157560354231730198))) (node (node (node (lf 900812294652559497) (lf 108860778528776) (lf 900812294652559497) (lf 900812294652559497)) (lf 17114325151) (lf 1876133) (lf 7822257251347178405932)) (node (node (lf 100615985504407) (lf 9076536752677232869390) (lf 100615985504407) (lf 100615985504407)) (lf 8043708269824413548682) (lf 1144050661371592886) (lf 9372062982216054931510)) (node (node (lf 270353) (lf 84669777723418) (lf 270353) (lf 270353)) (lf 120410953375891) (lf 3359007) (lf 1157532865501102088)) (node (lf 64324987412517) (lf 121510733373595) (lf 927848737299611694) (lf 1157559255659610148))) (node (node (node (lf 774704907479523466) (lf 882780301137838088) (lf 774704907479523466) (lf 774704907479523466)) (lf 2105521) (lf 68727060930605) (lf 8855419034664868462636)) (node (node (lf 972878685320454294) (lf 108861986488346) (lf 972878685320454294) (lf 972878685320454294)) (lf 114912724033677) (lf 1702429936633724986) (lf 9298239979323086733370)) (node (node (lf 1333096279248805896) (lf 9224254832549881741348) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 134705007206597) (lf 3522871) (lf 945844441829752844)) (node (lf 8120639541) (lf 8389369947) (lf 9298275989428408090648) (lf 141300398391364))) (node (node (node (lf 113810124955787) (lf 90169349013516) (lf 113810124955787) (lf 113810124955787)) (lf 1630279) (lf 13577380161132188794928) (lf 8043708253324154880046)) (node (node (lf 102815008776331) (lf 108864805060676) (lf 102815008776331) (lf 102815008776331)) (lf 122609439662223) (lf 9445881521099733975230) (lf 9298276018015710412876)) (node (node (lf 7315234829) (lf 1126008766681628722) (lf 7315234829) (lf 7315234829)) (lf 135804116164807) (lf 3318163) (lf 11007172644)) (node (lf 138001394393243) (lf 14967070935) (lf 9297933719155262193694) (lf 1157559258209747018)))) (node (node (node (node (lf 565285) (lf 76974940848136) (lf 565285) (lf 565285)) (lf 4228309023) (lf 2105561) (lf 9372026945722454507560)) (node (node (lf 10403111059) (lf 9529868302) (lf 10403111059) (lf 10403111059)) (lf 1663051) (lf 9298276040562678857908) (lf 9371927873127721943092)) (node (node (lf 86441664369572614550798358) (lf 16778215534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14027432081) (lf 3293455) (lf 9372026973210245202010)) (node (node (lf 11879702673) (lf 9076707920249398837318) (lf 11879702673) (lf 11879702673)) (lf 16711885001) (lf 3219847) (lf 141297579819034))) (node (node (node (lf 10403045515) (lf 6051207670890045292552) (lf 10403045515) (lf 10403045515)) (lf 1564857) (lf 974959) (lf 9297996777246626889772)) (node (node (lf 118208171532435) (lf 882783599672721422) (lf 118208171532435) (lf 118208171532435)) (lf 1679437) (lf 16712130805) (lf 9371846811632964010042)) (node (node (lf 1319057) (lf 9076680874462378754074) (lf 1319057) (lf 1319057)) (lf 8929206032956583854226) (lf 3424553) (lf 141296371875848)) (node (lf 134152768102564) (lf 122610245066907) (lf 7527046280379342618640) (lf 141300398063666))) (node (node (node (lf 918828892453732493) (lf 7453376393276635529224) (lf 918828892453732493) (lf 918828892453732493)) (lf 1630403) (lf 1639371844329504812) (lf 9372026947921477763116)) (node (node (lf 32437673631771) (lf 108862657576996) (lf 32437673631771) (lf 32437673631771)) (lf 990906280989769868) (lf 9372081034555501134010) (lf 9372026963314640552008)) (node (node (lf 1450153) (lf 9076707901557701165092) (lf 1450153) (lf 1450153)) (lf 1098999269854716100) (lf 3162443) (lf 1157560353560641548)) (node (lf 12416639145) (lf 14832853197) (lf 7527046286976412385308) (lf 1157560357318737988))) (node (node (node (lf 927828394321764490) (lf 111060070252556) (lf 927828394321764490) (lf 927828394321764490)) (lf 117661167575234) (lf 16443662547) (lf 9371873826633658515502)) (node (node (lf 8043618172539944263818) (lf 135253084520516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 999913480378728590) (lf 1056895) (lf 9371927887421373104206)) (node (node (lf 103365905588388) (lf 7748524331441874059332) (lf 103365905588388) (lf 103365905588388)) (lf 135804116066455) (lf 3473761) (lf 17248583748)) (node (lf 1126004373065261210) (lf 14967038159) (lf 9371765731446508404766) (lf 115459526344786)))) (node (node (node (node (lf 92919001391241) (lf 78074452492296) (lf 92919001391241) (lf 92919001391241)) (lf 12819325111) (lf 1925349) (lf 8855220876281263800364)) (node (node (lf 1237015) (lf 134149948997646) (lf 1237015) (lf 1237015)) (lf 120410416455883) (lf 69827109511223) (lf 8855274924974350483510)) (node (node (lf 122606218076303) (lf 9076680872263355498518) (lf 122606218076303) (lf 122606218076303)) (lf 1728595) (lf 3211543) (lf 9372081032898448162936)) (node (node (lf 16174686381) (lf 111058057265226) (lf 16174686381) (lf 16174686381)) (lf 67626072694859) (lf 3375485) (lf 1157562553523453978))) (node (node (node (lf 24740957921293) (lf 7305649318299359805448) (lf 24740957921293) (lf 24740957921293)) (lf 1548473) (lf 136355549839560) (lf 8043699245025388494892)) (node (node (lf 963870386017198226) (lf 90170020102166) (lf 963870386017198226) (lf 963870386017198226)) (lf 59929625469003) (lf 16712114361) (lf 8855364999165921312826)) (node (node (lf 125355869667493) (lf 891802890870865956) (lf 125355869667493) (lf 125355869667493)) (lf 12544308438262711230546) (lf 3260715) (lf 17248124940)) (node (lf 65424633258007) (lf 138003407855771) (lf 9298275985030361579536) (lf 17247862834))) (node (node (node (lf 43433863553039) (lf 9002902895471056437256) (lf 43433863553039) (lf 43433863553039)) (lf 117111747322053) (lf 7584210991) (lf 8043618181331607306286)) (node (node (lf 1270064576834289691) (lf 135250937036836) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 61028197556239) (lf 2072701) (lf 9298086866831360507980)) (node (node (lf 11342749833) (lf 107759522054194) (lf 11342749833) (lf 11342749833)) (lf 47834326425623) (lf 3342667) (lf 1157509776159227918)) (node (lf 12416524441) (lf 16980353229) (lf 8855355975473992138780) (lf 108862456578118))) (node (node (node (lf 26939175854093) (lf 7231862344203410636812) (lf 26939175854093) (lf 26939175854093)) (lf 114912455614661) (lf 1126035163149394130) (lf 9372026949020989390894)) (node (node (lf 10478164998020239958042) (lf 13288439878) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 7583965263) (lf 2105597) (lf 9372062995410194464846)) (node (node (lf 846773498580074636) (lf 9076707919149887209540) (lf 846773498580074636) (lf 846773498580074636)) (lf 9076798001593970114710) (lf 3244397) (lf 2105452)) (node (lf 8389107741) (lf 14966972575) (lf 9371783745845017919518) (lf 1157562557281550418))))) (node (node (node (node (node (lf 1597587) (lf 141303619682414) (lf 1597587) (lf 1597587)) (lf 12685058221) (lf 1827033) (lf 9371873817837565493278)) (node (node (lf 82209907429036952849055752) (lf 7453367388276404027404) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 14564270279) (lf 139104933028053) (lf 7896044232040197341236)) (node (node (lf 990895282853224602) (lf 115462277578826) (lf 990895282853224602) (lf 990895282853224602)) (lf 5436416017) (lf 3416479) (lf 9372081013107238862932)) (node (node (lf 104465417232526) (lf 1107993268392411204) (lf 104465417232526) (lf 104465417232526)) (lf 8120901657) (lf 3375481) (lf 1157532866440626198))) (node (node (node (lf 109961364504713) (lf 90169080578056) (lf 109961364504713) (lf 109961364504713)) (lf 17114325175) (lf 133056612303042) (lf 9371765739143089799212)) (node (node (lf 87421443301523) (lf 7231862345302922264590) (lf 87421443301523) (lf 87421443301523)) (lf 129207314800843) (lf 1144050661371822294) (lf 9150666024534118629430)) (node (node (lf 270367) (lf 9076536759274302636058) (lf 270367) (lf 270367)) (lf 118211795902611) (lf 3375389) (lf 10805641224)) (node (lf 168229171789875) (lf 121510733439179) (lf 3359103) (lf 1157540563961659428))) (node (node (node (lf 112710479126669) (lf 1107960283043086344) (lf 112710479126669) (lf 112710479126669)) (lf 1515681) (lf 16846250187) (lf 8855364991469339918380)) (node (node (lf 10330573028833030774792) (lf 90170288537626) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 121509793849541) (lf 68727731871803) (lf 8855419042361449857082)) (node (node (lf 1491112) (lf 7748515306650433257508) (lf 1491112) (lf 1491112)) (lf 134705007206611) (lf 3326259) (lf 141296639819788)) (node (lf 16577388695) (lf 9224371956933029609626) (lf 9150503878454858579992) (lf 1157533969039278148))) (node (node (node (lf 113810124972175) (lf 6051171644292049518604) (lf 113810124972175) (lf 113810124972175)) (lf 1026932878649893058) (lf 8523735087) (lf 8855355985369596788782)) (node (node (lf 120407060603019) (lf 901170) (lf 120407060603019) (lf 120407060603019)) (lf 122609439695047) (lf 69827243663455) (lf 9150666036628746534988)) (node (node (lf 1417261) (lf 108859033698354) (lf 1417261) (lf 1417261)) (lf 119311441649815) (lf 3391829) (lf 1157562552718147598)) (node (lf 8254873651) (lf 8523604055) (lf 6862963501421172195358) (lf 1157540566511796298)))) (node (node (node (node (lf 565257) (lf 1157562559563251828) (lf 565257) (lf 565257)) (lf 4228341815) (lf 2105565) (lf 9372026940224896368670)) (node (node (lf 7674638256168252850316) (lf 1107962482066833420) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 13490495625) (lf 9298276040563618382004) (lf 9298113875234985246772)) (node (node (lf 17044242358287) (lf 901228) (lf 17044242358287) (lf 17044242358287)) (lf 16174948559) (lf 3547567) (lf 9298276023513268551766)) (node (node (lf 7583703057) (lf 7748542346939895201862) (lf 7583703057) (lf 7583703057)) (lf 14564384921) (lf 3506553) (lf 1157515274522755098))) (node (node (node (lf 9597722763) (lf 111059801817096) (lf 9597722763) (lf 9597722763)) (lf 516145) (lf 16443547845) (lf 8043618180232095678508)) (node (node (lf 118208171548823) (lf 9224110705267177717774) (lf 118208171548823) (lf 118208171548823)) (lf 8634004080183119200394) (lf 1144050111280234678) (lf 9372080996614564446262)) (node (node (lf 1319071) (lf 882790196608270362) (lf 1319071) (lf 1319071)) (lf 8929206034056162730178) (lf 3408159) (lf 1157533965012746248)) (node (lf 103366442524836) (lf 138003542139035) (lf 927848737702264884) (lf 1157560355171254308))) (node (node (node (lf 918820095555379338) (lf 9002893888271801679880) (lf 918820095555379338) (lf 918820095555379338)) (lf 2105505) (lf 62129722466349) (lf 9298140892434703007788)) (node (node (lf 7969822190145161576584) (lf 10335666202) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 121509793800333) (lf 139105067163867) (lf 9372026955618059157562)) (node (node (lf 11342749833) (lf 7748524313849688014884) (lf 11342749833) (lf 11342749833)) (lf 9003002018649834406084) (lf 3350935) (lf 1157540562351046668)) (node (lf 8120639529) (lf 8389369941) (lf 9372080980121890029592) (lf 107762944950340))) (node (node (node (lf 113811198697611) (lf 9395650572) (lf 113811198697611) (lf 113811198697611)) (lf 5839118407) (lf 140753663295664) (lf 8855364992568851546158)) (node (node (lf 120407194820747) (lf 115461874925636) (lf 120407194820747) (lf 120407194820747)) (lf 999913480378728646) (lf 1153061709118423230) (lf 9372081008709192351820)) (node (node (lf 97318390243469) (lf 111058056986674) (lf 97318390243469) (lf 97318390243469)) (lf 118211661586583) (lf 3375457) (lf 17248321572)) (node (lf 138001528610971) (lf 14967070927) (lf 6862972508620426952734) (lf 1157560357721391178)))) (node (node (node (node (lf 1122313) (lf 6051162634893771505672) (lf 1122313) (lf 1122313)) (lf 4228243487) (lf 2105553) (lf 9372080988917983051816)) (node (node (lf 14161207443) (lf 107761669537806) (lf 14161207443) (lf 14161207443)) (lf 181424653697099) (lf 2023543) (lf 9298239976024551850036)) (node (node (lf 86441664369572614550765582) (lf 7231862349700968775702) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16174948553) (lf 3408145) (lf 9298276037806919712880)) (node (node (lf 16174686383) (lf 9224281872839343685702) (lf 16174686383) (lf 16174686383)) (lf 14564270233) (lf 3244411) (lf 141297579835418))) (node (node (node (lf 13624270987) (lf 7231799291609604079624) (lf 13624270987) (lf 13624270987)) (lf 1564849) (lf 909383) (lf 9371783753541599313964)) (node (node (lf 118209782145171) (lf 9076680867865308987406) (lf 118209782145171) (lf 118209782145171)) (lf 59928820162635) (lf 136905775554777) (lf 8855355991966666555450)) (node (node (lf 1351717) (lf 9224254827052323602458) (lf 1351717) (lf 1351717)) (lf 8929206034056095482002) (lf 3162411) (lf 1157559253780561928)) (node (lf 134153036538020) (lf 122610245001371) (lf 9371765723749927010320) (lf 141300532297778))) (node (node (node (lf 1171471) (lf 7748524298456525225992) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 1639378441399271468) (lf 9298276000423524368428)) (node (node (lf 50029859676187) (lf 111061680865316) (lf 50029859676187) (lf 50029859676187)) (lf 990906280989720716) (lf 9372081034555501002938) (lf 9372081006510169096264)) (node (node (lf 12416524425) (lf 1107975676206366756) (lf 12416524425) (lf 12416524425)) (lf 1761367) (lf 3244363) (lf 1157562552583929868)) (node (lf 12416639129) (lf 14832804045) (lf 9371765730346996776988) (lf 1157562556342026308))) (node (node (node (lf 927837190414786698) (lf 9396142092) (lf 927837190414786698) (lf 927837190414786698)) (lf 117661570228418) (lf 16846348531) (lf 9298140893534214635566)) (node (node (lf 8043618171440365453450) (lf 137452107808836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 999913480378695822) (lf 1056893) (lf 9150666037728258162766)) (node (node (lf 96768634421388) (lf 891820485741428804) (lf 96768634421388) (lf 96768634421388)) (lf 8191327264458147414166) (lf 3490145) (lf 17248600134)) (node (lf 137451571470490) (lf 17114587351) (lf 8043618172535514284062) (lf 141301337931858)))) (node (node (node (node (lf 110511187435657) (lf 5534662808028219293704) (lf 110511187435657) (lf 110511187435657)) (lf 12819325087) (lf 1990885) (lf 9297942734051098345516)) (node (node (lf 30238650343447) (lf 137448483930126) (lf 30238650343447) (lf 30238650343447)) (lf 129206509478091) (lf 66528440148023) (lf 9297996782744185028662)) (node (node (lf 8191075032088930599054) (lf 7453376400973216923670) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 185823237144659) (lf 3408153) (lf 141303753916449)) (node (node (lf 11879653521) (lf 1098989367538335818) (lf 11879653521) (lf 11879653521)) (lf 50033349713947) (lf 3391869) (lf 882795697723179044))) (node (node (node (lf 42333143965709) (lf 7748371176069194350600) (lf 42333143965709) (lf 42333143965709)) (lf 1548465) (lf 136355549839528) (lf 8855355984270085161004)) (node (node (lf 963870386419859607) (lf 107762206408726) (lf 963870386419859607) (lf 963870386419859607)) (lf 59928551710733) (lf 9445854497302812229816) (lf 9298086856935755857978)) (node (node (lf 125356406538405) (lf 909817289648783396) (lf 125356406538405) (lf 125356406538405)) (lf 12544308438262711230532) (lf 3309867) (lf 1157507577001721868)) (node (lf 11437512784544570728470) (lf 138003407790235) (lf 9372080975723843518480) (lf 17247879218))) (node (node (node (lf 43433863667727) (lf 9076689871766028861448) (lf 43433863667727) (lf 43433863667727)) (lf 125907840344261) (lf 69826572574799) (lf 8855274920576303972398)) (node (node (lf 87421711769747) (lf 137449960325156) (lf 87421711769747) (lf 87421711769747)) (lf 61028197523471) (lf 68727732084845) (lf 8855401037858544992332)) (node (node (lf 163831125229612) (lf 1107993268392067122) (lf 163831125229612) (lf 163831125229612)) (lf 65426781003799) (lf 3227987) (lf 141296774512654)) (node (lf 16711622825) (lf 14832738461) (lf 9298077833243826683932) (lf 141300532625478))) (node (node (node (lf 26939175854089) (lf 7305649320498383061004) (lf 26939175854089) (lf 26939175854089)) (lf 119310502125765) (lf 2007157) (lf 9298276001523035996206)) (node (node (lf 85837127663781805736280076) (lf 13288456262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5436465169) (lf 2105593) (lf 9372081009808703979598)) (node (node (lf 1433647) (lf 945863681269973060) (lf 1433647) (lf 1433647)) (lf 8120901719) (lf 3342701) (lf 2105454)) (node (lf 12685107381) (lf 17114587295) (lf 8855355976573503766558) (lf 17247879276))))) (node (node (node (node (node (lf 13020315786) (lf 141303753916526) (lf 13020315786) (lf 13020315786)) (lf 16980091061) (lf 1827025) (lf 9371927861033094037534)) (node (node (lf 79724190736521) (lf 882782500161093644) (lf 79724190736521) (lf 79724190736521)) (lf 119310502125705) (lf 136905641074869) (lf 9297996781644673400884)) (node (node (lf 8117414157133615939724) (lf 13556891722) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7583965201) (lf 3449251) (lf 9150666042126304673878)) (node (node (lf 3288702993) (lf 1126007667170328644) (lf 3288702993) (lf 3288702993)) (lf 14564384981) (lf 3408249) (lf 141297311383574))) (node (node (node (lf 109962438246537) (lf 9127215112) (lf 109962438246537) (lf 109962438246537)) (lf 12819226783) (lf 2007269) (lf 7527109346167288709164)) (node (node (lf 100615582834835) (lf 7453223274187839537166) (lf 100615582834835) (lf 100615582834835)) (lf 120410416439435) (lf 1144050661371822262) (lf 9372026953419035902006)) (node (node (lf 270365) (lf 882790193923768346) (lf 270365) (lf 270365)) (lf 120410819158163) (lf 3391773) (lf 17248092168)) (node (lf 168229171806259) (lf 138003542139091) (lf 3383707) (lf 141298250907684))) (node (node (node (lf 112711552868493) (lf 7305793433487435923464) (lf 112711552868493) (lf 112711552868493)) (lf 2105529) (lf 16779141322) (lf 9298086849239174463532)) (node (node (lf 828750302635278472) (lf 10335174682) (lf 828750302635278472) (lf 828750302635278472)) (lf 112713566560397) (lf 69827243499579) (lf 9371927876426256826426)) (node (node (lf 1491118) (lf 882795694300626980) (lf 1491118) (lf 1491118)) (lf 134704470319301) (lf 3359031) (lf 882794047046451212)) (node (lf 1107989974287310998) (lf 9224362949183415074970) (lf 9150666008041444212760) (lf 1157536168062566468))) (node (node (node (lf 113811198713999) (lf 7231763265011608305676) (lf 113811198713999) (lf 113811198713999)) (lf 1026937276696404162) (lf 69826438094895) (lf 9298077843139431333934)) (node (node (lf 102815008776339) (lf 16509747250) (lf 102815008776339) (lf 102815008776339)) (lf 113813078204559) (lf 69827243663423) (lf 9298239989218691383372)) (node (node (lf 3020201997) (lf 1098987168514752562) (lf 3020201997) (lf 3020201997)) (lf 122609976631495) (lf 3424597) (lf 17248206870)) (node (lf 67623924949019) (lf 6376054815) (lf 7527046288075924013086) (lf 141300801044554)))) (node (node (node (node (lf 303117) (lf 1157562559697469558) (lf 303117) (lf 303117)) (lf 4228341791) (lf 1810593) (lf 9298275992726942973982)) (node (node (lf 7674638256168252850312) (lf 82472901722126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 14027399305) (lf 9150688575524852891828) (lf 9150566944242804670516)) (node (node (lf 52228882915351) (lf 16375513198) (lf 52228882915351) (lf 52228882915351)) (lf 14027448465) (lf 3383707) (lf 9372081014206750490710)) (node (node (lf 11879702701) (lf 909835983628353606) (lf 11879702701) (lf 11879702701)) (lf 14564368585) (lf 3539321) (lf 141297579343898))) (node (node (node (lf 10403029131) (lf 9127706632) (lf 10403029131) (lf 10403029131)) (lf 96718788214909369626001440) (lf 16443547813) (lf 8855274919476792344620)) (node (node (lf 118209782161559) (lf 882783596854001678) (lf 118209782161559) (lf 118209782161559)) (lf 8634058123378647646346) (lf 113643749955258445950812216) (lf 7600959380553625829434)) (node (node (lf 1319069) (lf 882790196742488090) (lf 1319069) (lf 1319069)) (lf 8043744303020015894674) (lf 3490079) (lf 141296371859464)) (node (lf 1098981675520925860) (lf 122610245066955) (lf 1144046259834699888) (lf 1125990077601628196))) (node (node (node (lf 918828891648401546) (lf 9076680864566774104072) (lf 918828891648401546) (lf 918828891648401546)) (lf 9445588753034933305504) (lf 68726792233005) (lf 9150666019036560490540)) (node (node (lf 972878685320454280) (lf 11006263332) (lf 972878685320454280) (lf 972878685320454280)) (lf 990906280989769924) (lf 138004481663163) (lf 9298276008120105762874)) (node (node (lf 1384613) (lf 891802893555384356) (lf 1384613) (lf 1384613)) (lf 990910679573217476) (lf 3408193) (lf 141296640294924)) (node (lf 8120639513) (lf 8389369885) (lf 6346391615862070296604) (lf 141300398407748))) (node (node (node (lf 113811198828687) (lf 107761535320076) (lf 113811198828687) (lf 113811198828687)) (lf 118211393167559) (lf 16577896691) (lf 9150512897748741242926)) (node (node (lf 8043492070650799079562) (lf 13154222148) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8191291231262545068174) (lf 1153061708849987774) (lf 8855392031758801862734)) (node (node (lf 103915460010125) (lf 1107996566926999602) (lf 103915460010125) (lf 103915460010125)) (lf 135804116164759) (lf 3408225) (lf 2105394)) (node (lf 104466222637210) (lf 17114587355) (lf 7600842271570151194654) (lf 1157562556744679498)))) (node (node (node (node (lf 22541666230281) (lf 7231754255613330292744) (lf 22541666230281) (lf 22541666230281)) (lf 8523341871) (lf 1712289) (lf 7527055302971760164908)) (node (node (lf 14161240211) (lf 108861181181966) (lf 14161240211) (lf 14161240211)) (lf 181425459003467) (lf 8523817079) (lf 9372026952319524274228)) (node (node (lf 87421577519247) (lf 9076536757075279380502) (lf 87421577519247) (lf 87421577519247)) (lf 14027399313) (lf 3440913) (lf 9372063014101892137072)) (node (node (lf 11879686313) (lf 945864780781600838) (lf 11879686313) (lf 11879686313)) (lf 16711884953) (lf 3309947) (lf 1157559254988521498))) (node (node (node (lf 13624369291) (lf 738665109035188232) (lf 13624369291) (lf 13624369291)) (lf 1564833) (lf 974919) (lf 7600977387255553949740)) (node (node (lf 118209782210711) (lf 9224254820455253835790) (lf 118209782210711) (lf 118209782210711)) (lf 59928551710789) (lf 16712130777) (lf 9298077849736501100602)) (node (node (lf 1315079681447624741) (lf 9224263834251578359834) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1744981) (lf 3195179) (lf 1157503178955145228)) (node (lf 1098981675520925860) (lf 138003407855819) (lf 9150666003643397701648) (lf 141300800766002))) (node (node (node (lf 25840603766799) (lf 891787500258377736) (lf 25840603766799) (lf 25840603766799)) (lf 1728707) (lf 8523751535) (lf 9372080991117006307372)) (node (node (lf 50031738724379) (lf 11006754852) (lf 50031738724379) (lf 50031738724379)) (lf 1695823) (lf 9372081034554964132026) (lf 8855365009061525962828)) (node (node (lf 1515689) (lf 9224480012531250675748) (lf 1515689) (lf 1515689)) (lf 48934106587159) (lf 3260747) (lf 17248141326)) (node (lf 16711622839) (lf 16980353237) (lf 8855274910680699322396) (lf 1157536168196784198))) (node (node (node (lf 927837191354310794) (lf 6051225687487578062860) (lf 927837191354310794) (lf 927837191354310794)) (lf 40136939708425) (lf 16577880275) (lf 9150666020136072118318)) (node (node (lf 8043618172539877081226) (lf 111063962566726) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 999912930287337614) (lf 1056889) (lf 9298239990318203011150)) (node (node (lf 103365905588364) (lf 9076689904751377694788) (lf 103365905588364) (lf 103365905588364)) (lf 9076798002144061571222) (lf 3514795) (lf 13557309514)) (node (lf 137451705688218) (lf 14967038111) (lf 8855274911780210950174) (lf 1157559258746617938)))) (node (node (node (node (lf 110512261177481) (lf 6051171642093026263048) (lf 110512261177481) (lf 110512261177481)) (lf 17114325179) (lf 1876163) (lf 9371729710346070769708)) (node (node (lf 47830836387863) (lf 6051207674188580175886) (lf 47830836387863) (lf 47830836387863)) (lf 113813212455051) (lf 69826975031351) (lf 9371864823832450269238)) (node (node (lf 8191210140627843104918) (lf 909809595483504662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 185823505580115) (lf 3490073) (lf 141304022384673)) (node (node (lf 16174686377) (lf 1126010965705211978) (lf 16174686377) (lf 16174686377)) (lf 67626072694811) (lf 3416479) (lf 1157532867380150308))) (node (node (node (lf 95117487743115) (lf 882780298319118344) (lf 95117487743115) (lf 95117487743115)) (lf 1548449) (lf 131956697792680) (lf 9150503889449974857772)) (node (node (lf 963870386419851410) (lf 108861718052886) (lf 963870386419851410) (lf 963870386419851410)) (lf 44535388872717) (lf 2056315) (lf 9371873833230728282170)) (node (node (lf 125356406571173) (lf 90167335862308) (lf 125356406571173) (lf 125356406571173)) (lf 119311307530437) (lf 3326251) (lf 1157509776025010188)) (node (lf 12416639127) (lf 9224371956933029675210) (lf 7527046284777389129752) (lf 141303619682354))) (node (node (node (lf 1216014783430770703) (lf 909801898902110216) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 125908377247941) (lf 69826572574767) (lf 9297996778346138517550)) (node (node (lf 102814874558611) (lf 13153894450) (lf 102814874558611) (lf 102814874558611)) (lf 114912858300615) (lf 114852675792889672658288700) (lf 9150548943038434689100)) (node (node (lf 19998818348) (lf 1126007667169984562) (lf 19998818348) (lf 19998818348)) (lf 119311441748167) (lf 3277139) (lf 141296774529038)) (node (lf 16711622809) (lf 6376087639) (lf 9371927859933582409756) (lf 1157559257941311558))) (node (node (node (lf 44531361882121) (lf 7453223273088327909388) (lf 44531361882121) (lf 44531361882121)) (lf 13490512069) (lf 68727597867093) (lf 9372062977818008420398)) (node (node (lf 10478164998020239958028) (lf 134153707094086) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 7583965261) (lf 2105585) (lf 9298239993616737894484)) (node (node (lf 7449468943) (lf 107759522381892) (lf 7449468943) (lf 7449468943)) (lf 8120901717) (lf 3285391) (lf 17248977012)) (node (lf 12685107373) (lf 778329) (lf 9150503881753393463326) (lf 141303619682412))))) (node (node (node (node (node (lf 106505) (lf 141304022384750) (lf 106505) (lf 106505)) (lf 12684992669) (lf 2105567) (lf 9150666011339979096094)) (node (node (lf 97316510998665) (lf 9076680866765797359628) (lf 97316510998665) (lf 97316510998665)) (lf 13490512009) (lf 9298276040563618513108) (lf 9371783757939645825076)) (node (node (lf 990895282853224588) (lf 135253487173706) (lf 990895282853224588) (lf 990895282853224588)) (lf 14027448525) (lf 3482023) (lf 9298239994716249522262)) (node (node (lf 3288670225) (lf 9076897070334237114436) (lf 3288670225) (lf 3288670225)) (lf 14564384969) (lf 3424633) (lf 141297311399958))) (node (node (node (lf 109962438312073) (lf 107761266884616) (lf 109962438312073) (lf 109962438312073)) (lf 17114325167) (lf 1876165) (lf 7600896322462261133356)) (node (node (lf 118207768879251) (lf 738668411596603406) (lf 118207768879251) (lf 118207768879251)) (lf 8634058124478226456770) (lf 1117028513516011702) (lf 9298276005921082507318)) (node (node (lf 270361) (lf 891797393312727066) (lf 270361) (lf 270361)) (lf 133604958691475) (lf 3490077) (lf 738678858701897736)) (node (lf 1482805) (lf 121510733439131) (lf 3506559) (lf 141298250924068))) (node (node (node (lf 112711552966797) (lf 7453367386077380771848) (lf 112711552966797) (lf 112711552966797)) (lf 1450145) (lf 68727060930637) (lf 9371873825534146887724)) (node (node (lf 972865490711134344) (lf 107762474844186) (lf 972865490711134344) (lf 972865490711134344)) (lf 121509793849485) (lf 1702428837122097210) (lf 9150666026733141884986)) (node (node (lf 1384489) (lf 9076680879959936892964) (lf 1384489) (lf 1384489)) (lf 134704738771141) (lf 3506487) (lf 1157532865769537548)) (node (lf 8120639543) (lf 9224371956382669815962) (lf 9372026936926361485336) (lf 1157540566109143108))) (node (node (node (lf 96217938911371) (lf 639588120282644492) (lf 96217938911371) (lf 96217938911371)) (lf 1026937276964839618) (lf 1974385) (lf 9371864819434403758126)) (node (node (lf 120407194820755) (lf 16778215474) (lf 120407194820755) (lf 120407194820755)) (lf 122609439694991) (lf 115457138711704186634616894) (lf 9372026965513663807564)) (node (node (lf 7315234853) (lf 1107994367903711282) (lf 7315234853) (lf 7315234853)) (lf 135804653068499) (lf 3359067) (lf 17248239642)) (node (lf 8254873627) (lf 8523603999) (lf 8043555122140730982430) (lf 141300801060938)))) (node (node (node (node (lf 565261) (lf 5239505895649074839560) (lf 565261) (lf 565261)) (lf 4228309039) (lf 1777873) (lf 9371765736944066543656)) (node (node (lf 7674638256168252833928) (lf 90169483231246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7969930299079227113608) (lf 9298262528114529304756) (lf 9298140896832749518900)) (node (node (lf 52228882915343) (lf 16509747310) (lf 52228882915343) (lf 52228882915343)) (lf 14027432137) (lf 3211535) (lf 9298239996915272777818)) (node (node (lf 11879702697) (lf 9002920943954426413126) (lf 11879702697) (lf 11879702697)) (lf 14564368537) (lf 3187075) (lf 1157536165243994138))) (node (node (node (lf 13624254603) (lf 134149546344456) (lf 13624254603) (lf 13624254603)) (lf 1564861) (lf 15369543845) (lf 9150422824656682041388)) (node (node (lf 100615985488019) (lf 7453367389375915655182) (lf 100615985488019) (lf 100615985488019)) (lf 8634058124478159274122) (lf 13872528070710125068344) (lf 8855337977568157040698)) (node (node (lf 1319065) (lf 9002893898167406329882) (lf 1319065) (lf 1319065)) (lf 8929188018558074372242) (lf 3178789) (lf 88519813742600)) (node (lf 134153036562613) (lf 138003676356819) (lf 1144052856904466556) (lf 1157562554194542628))) (node (node (node (lf 918828892453707914) (lf 9224254817156718952456) (lf 918828892453707914) (lf 918828892453707914)) (lf 1614019) (lf 1639378441600868396) (lf 9298239971626505338924)) (node (node (lf 1269787) (lf 107763145932836) (lf 1269787) (lf 1269787)) (lf 8117504253868195217548) (lf 9372081034555501134042) (lf 9372062984415078187066)) (node (node (lf 11879653513) (lf 909817292064899108) (lf 11879653513) (lf 11879653513)) (lf 1098999269854716114) (lf 3490121) (lf 141296640311308)) (node (lf 12416639157) (lf 14832853205) (lf 9371657643955939688476) (lf 1157559257807093828))) (node (node (node (lf 783713206245908618) (lf 108861046964236) (lf 783713206245908618) (lf 783713206245908618)) (lf 113263121064130) (lf 16846332147) (lf 9298086850338686091310)) (node (node (lf 8043618172539944263826) (lf 13154238532) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 936862535504150670) (lf 2105473) (lf 9298140911126400680014)) (node (node (lf 846773498580074636) (lf 7382859826) (lf 846773498580074636) (lf 846773498580074636)) (lf 135804653068487) (lf 3440993) (lf 13154656324)) (node (lf 137451705696443) (lf 14967070879) (lf 6862999530218191224862) (lf 141301337915474)))) (node (node (node (node (lf 40133852274697) (lf 7305541231908302716936) (lf 40133852274697) (lf 40133852274697)) (lf 8523341855) (lf 9445732885817342951584) (lf 7600842279266732589100)) (node (node (lf 115459056910483) (lf 9530359822) (lf 115459056910483) (lf 115459056910483)) (lf 181425459019851) (lf 69827109511255) (lf 9372080995515052818484)) (node (node (lf 105014032031887) (lf 882787997719232534) (lf 105014032031887) (lf 105014032031887)) (lf 16174948497) (lf 3457297) (lf 9372081028500401651824)) (node (node (lf 11879686289) (lf 9002956972751445442630) (lf 11879686289) (lf 11879686289)) (lf 1794139) (lf 3342715) (lf 1157560354500165658))) (node (node (node (lf 1155085) (lf 7231862342004387381256) (lf 1155085) (lf 1155085)) (lf 2105535) (lf 15369576617) (lf 7896125292435443646508)) (node (node (lf 963857191877664914) (lf 7748524301755060109326) (lf 963857191877664914) (lf 963857191877664914)) (lf 42336231399437) (lf 16712114393) (lf 8043708259921224646714)) (node (node (lf 99517413531813) (lf 882795691481907236) (lf 99517413531813) (lf 99517413531813)) (lf 64327135158341) (lf 3244331) (lf 10805673996)) (node (lf 1499191) (lf 120410684874907) (lf 9372026932528314974224) (lf 141301337702450))) (node (node (node (lf 43432789811215) (lf 891787500392595464) (lf 43432789811215) (lf 43432789811215)) (lf 1613893) (lf 7584211023) (lf 7600896323561772761134)) (node (node (lf 50031738740763) (lf 134151425392676) (lf 50031738740763) (lf 50031738740763)) (lf 61028197556295) (lf 9298289549712696230074) (lf 9150512914241415659596)) (node (node (lf 1384585) (lf 891820483057057842) (lf 1384585) (lf 1384585)) (lf 65426781003847) (lf 3293515) (lf 1157507577135939598)) (node (lf 12416622761) (lf 14832803997) (lf 9371783744745506291740) (lf 141300532609094))) (node (node (node (lf 1187857) (lf 7305604284502109274124) (lf 1187857) (lf 1187857)) (lf 12101460473106039095304) (lf 16846315731) (lf 9298239972726016966702)) (node (node (lf 1286173) (lf 115462009143366) (lf 1286173) (lf 1286173)) (lf 5436465225) (lf 2105599) (lf 9372026966613175435342)) (node (node (lf 103365704188044) (lf 909834884250943556) (lf 103365704188044) (lf 103365704188044)) (lf 9076770979996205891734) (lf 3178861) (lf 17248698450)) (node (lf 8389107765) (lf 17114587343) (lf 9297996769550045495326) (lf 1157560358258262098)))) (node (node (node (node (lf 110512261243017) (lf 7231763262812585050120) (lf 110512261243017) (lf 110512261243017)) (lf 12819292335) (lf 1990891) (lf 6862999537914772619308)) (node (node (lf 47832447000599) (lf 7231799294908138962958) (lf 47832447000599) (lf 47832447000599)) (lf 129207314784459) (lf 136905775308983) (lf 9371873831031705026614)) (node (node (lf 8191210140627843104910) (lf 9076707893861119770646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 185823505596499) (lf 3277083) (lf 725156514947497992)) (node (node (lf 16174686353) (lf 1126015363751723090) (lf 16174686353) (lf 16174686353)) (lf 67626072629275) (lf 3441021) (lf 1157533966891794468))) (node (node (node (lf 112709673787531) (lf 891787497708077064) (lf 112709673787531) (lf 112709673787531)) (lf 2105533) (lf 136354744303784) (lf 9298077842039919706156)) (node (node (lf 48929945346057) (lf 10067230742) (lf 48929945346057) (lf 48929945346057)) (lf 114912724082885) (lf 69827377979483) (lf 9298113878533520130106)) (node (node (lf 12282355881) (lf 7305793448880598712356) (lf 12282355881) (lf 12282355881)) (lf 134704738771155) (lf 3277107) (lf 738678858970333196)) (node (lf 16577405111) (lf 8191345281055680184474) (lf 6862999526919656341528) (lf 141303753916466))) (node (node (node (lf 96216999387275) (lf 945830695921139720) (lf 96216999387275) (lf 96216999387275)) (lf 8412670172896167502018) (lf 62129856700463) (lf 9371783754641110941742)) (node (node (lf 120407060603027) (lf 13288128562) (lf 120407060603027) (lf 120407060603027)) (lf 114912858300559) (lf 114852675792886373586534460) (lf 8855419052257054507084)) (node (node (lf 19998916652) (lf 909835981346619442) (lf 19998916652) (lf 19998916652)) (lf 135804250415315) (lf 3293523) (lf 1157559254183215118)) (node (lf 1531963) (lf 6376087631) (lf 9372026939125384740892) (lf 1157560357452955718))) (node (node (node (lf 82209907429036952849072140) (lf 9076536751577721241612) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 110514274869385) (lf 68727597867061) (lf 9372080992216517935150)) (node (node (lf 103914386186381) (lf 135253218738246) (lf 103914386186381) (lf 103914386186381)) (lf 5436448785) (lf 3285391) (lf 9372026969911710318676)) (node (node (lf 11879702671) (lf 1107993268392394820) (lf 11879702671) (lf 11879702671)) (lf 5973385241) (lf 3441009) (lf 17248993398)) (node (lf 12685107357) (lf 106390194915959185433296928) (lf 9298077834343338311710) (lf 141303753916524))))))
set_option maxRecDepth 524288 in
private def p16460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8fc11b80fb0a46149c28685090a52168408884dd041a283e25e81f10d95282e27c84f709fa1c5c0fc83cd024a13bc20584070422282c07d85230a4e143428485290b42044426e83e1097a0f0c3884a0b89ee13f411f8237137303440f686ca8eb313dc27e84f90e2e13ec38a8245047e11ec23f81af0d291cce205824b047e0b3c04881028adf102c125823f0add0b3e125824508220322150c4fd09ee104c205824b049208fc16782a1006600d414e8711011604144f686f70b6e177c305805701a61d62373c033000903f60fc80fc8d5311fc5074517839212ba283c5070a2d03ae07580048d4b13ec27c84f708da128c252848906a606dc0d3831b13720682311c4fb09ee188a350c02d13d9188e1b884a28c1f13f427c84f70c1e188c38b469f883e121a34ec08f0b6d1a063e882b50fd5190627d84f909ee1c6424d870c8c47112c32a460f89fa13dc223844d0ca117c624884f709fa1b9c27c86eb0ef2112423486408ba7091411f81aa8b830a2c13145b389fa13ec0ab843a8b3b092424884f709f21bac27e86e7047e05e4320844913f915fe27d84f90822102c244818908e20d322b7c02d020514c6209824b049200740474491885213f427d814d0875122e292859d0a3511a6124823f02e10f2e27e84fb0876007c21c42fd812a00120c4c4910836122a022c0450efa011427b84fb0d5213e43558245047e11fc0d78680808b13f427d804503110be627e84fb0313109421c404589ee13f435284f90d56011434e84470ef105262128350808b01143bc410f805e0012022c045002613dc27e86a509f21aac2098411081611242348623141616cc0a482d3006e011c2e982f90d42062417e810e8313011400984f709f61aa4208824b048a0e0c0c4410f89f213dc35581f9079a13f43528305031604a427d86a909de092c08742f989f213dc35581f9079a13f43528305031604a427d86a909de092c23e837d021f12bc2c285870a06141429285150ade03ec03f83ff019e043c02989ed0be1052627b84f90d5611a427d86a909de095c12c86a108fa0df41e584af0b0a140c2b1833a826f00d4002404589ee13f435284f90d56104c20581490892111c311869d08d204dc50a82d3006e011402385b30ba604a40c583cd03f20be428985030a4a03f2234c4f709f61aa4208824b048a073434f8189819a170209bc4f709f61aa4350837d09f21aac23e84fd0d4a0524223869d0892188c2778249047e12bc2c385050a2a062450587330b6610940c5849105f204dc0bc418989ee13ec35486a106fa13e4355847d09de12bc2c385050a2a13f43528149088e1a7422486230826102c0c482f905160b4a17cc037008a16cc0948a10829313dc27d86a909fa1a9427c86ab09de1cb4143828b03120be42bf85050b0e1a7c0a486a108fa0df4257414989ee13ec354872d0d3e0a1c14584fd0d4a062417c857f0a0a14c423483830b82007c0a4860e8d3f072c0e6860f003e1702234c72d050e0a2c27b84fd0d4a062417c857f0a0a161c27d86a909de104420584af05fb11ec1a842f989ee13f435284ef0826102c203846905fa0be4182869d0d3e16cc169808505e506260c4818b0c1e00742d94a1589ee13f435284f90d56096434e844705161cb2509c18b14230c140414a0f83ee137a506c5850b3a166a505c41304960924022808e941313ec27e843a940f11c42114137826e10ea502c4fb09fa10e2501c80b03c61ef2500c47f0ef9147e28f858493ff2024218880293fb1d340b287a493f71f8416b880693f3078c4dd49f7806203d24fac1ef01e927ce29b855a93e30dac13949ef812a00c4002421b89ee0fdc20b40e9843603a408f44f589ea0dec1ee83fe93cb0c3c4f249ed846e101c08f49eb825a040a4f4c0e101ba00122c8c02d009915ae1ff84e70b2215aa4f3c12d01be040a4f2c259051d1dae016800481e30e341a740ef81e200040774747849e0c241f5876b13c2105c14c838d04cd1d163a2874704991dae1e783d104cd1da63b587690499278618489e1082d278e127826493c309ec17645a588e6128a2d1c1e3034915ce284857307fd16462d285a28a33164428c479b8f3a1e6c12649df884e09924eec7410e7e09320b7c195040604dc0b747ad8f5a1ebc12649db825e032c208824c93b311cc21149d7826e080c0d640c5825e03124eac21903d9274e12880048afb15f429c49d185620a4a4d9c2931366057a065c12f0195273e1278004939b0a542a9c5530ab516562b485948a3f167429244ff81b2147c27f8555052d164e2ad858f8b02164a139c25104e515de2c78576939713f427c84f70df6117437a466589f2186c332467f8816101c125823701ce0f04049811c8ccf13f427c84f70cfe19e422386668a03140429e49c9852e26cc0b0450f8b22143a4e3c36b0179154e2c08552938b07b426849c384a60b1413349c188fe11f44dfc1a313720c722afc5690abd15762be855c937b09f421c49bb863e06944dcc55f0ad215024dbc809066e1f42297c58f0a5d26d60d481a2935b15f429f461b89fa13e44d6861a936714ec4d8c5690aad26be27d84f706d2128a4d6c4fd09f2112c22686768c37186c2238618935700ac00249a9847e08dc0f645378b0214da4d3c7930fce0e6c3f949a58842107c4d1c36b06652686225844d0e1d) (ReplayFast.packedGroup 6 0x8dc12583e10c1604841728373063213e438b83cd0036033c148807d0a1a159c1d084bd072e025401a80f701e608fc0f7407d89f213dc27e871703f20f34092852301f101ee00d80cf0032026405784fd09ee10441258245019201ec39c401b8032026405784fd09ee101c1258237023a182c00d871101a60f8439e80a900f7171c27b84fb09fa1c540e6838309f21c5c0fc83cd024a02bc27784130496092407c85250a06146c2b680c307fe004c03e869c80371d9c27b84fd046e101c00c809904960474305823f021a0344365807b0dfe006c25e81f08153006404c82ce80f713dc27e8237080e006404c824b023a182c06886cb00f6104412280a38146029e06485c6814713dc27e8237080e006404c824b023a182c27c87170b5a13ec38a84ef0822102c1c181cd013a026c384804506420dd41e08493094212f4211808108f611fc1a58695085e174a040c1f9079a137450684ac803713e427b84fd0e2e07e41e68125015e13ec38a84ef0826092c124847d06fa13742cd859f0b42140c28285090a3615b42b2852707fe0cec07e82bd0b3a0a6437b82fb05ee16dc368808f0a62006c00986110b8e072c061407b847e08dc22181f08033124405784fd09ee0924122823f046e05e4328801900f6059c4ee407b803213dc27e80af047e0924248817902d2194200cc4f709fa124400c85030b3613e438b81f9079a13ec38a84ef0d52137c34a847b0e6501e628e85090b1612ba035c42f04c9019e27b84fd0826092412580af011e16dc2b1852509f21c5c1e6812509f61c54205847d06fa03f419d803b04ae0b4c2ce401989ee13f409284fb0e2a146c00c85c70706073406040198822092c12280c9015e13dc27d84fd0826092c12480670b6e023c00c801b0881019e27b84fb09fa1c5403d870900f21a5406f806703960204308406789ee13f403c869500f61c242a6812509f213dc27e871703f213bc2c280df045a15b4040824b048a1044066807709ee13ec27e871506f616b4277823f004a019c00280a7035e11ec256406789ee13ec27e871506f613e438b83cd024a02bc2778413080e019c30583e504260ffc33c82ff05f6167437b82a100d60a7413f82ec80cf13f427b8407049602a4022820b041e1b2c33c806701d1020612582450822033400984f709f613f438a837b0ada144c27c8717079a04942d684ef003e1b4418183ff09ea02041f2871100a6182c05180eb13d901ee27b84fd0a9a13e438b81f9024a13ec38a84ef015602b43058045038e084411684f709fa01e434a84fb0822092c12280cd00f6037c2db80190881037e05784fd09ee061c0c2861102de194203dc4fd09ee006c00f85b7030e184203cc54d0a56146c27c84f709fa1c5c0fc8125015e13ec38a84ef0826092c12481c901be171c07d83fd06f60e0438486d1059e02ac056860b008a0844116811300a6022c2db807b09fa13dc20882450456061c03c86110226007c30580ab019501ee27b84fd09f61c5407d83810da20dec38483fd0a36037c2e381c90a9a14ac27c871703f2049405784ef0e7602ac056860b008a08441168113030e01ec308801f0e4103ee27b84fd09f61c540e484f90e2e11fc2c284ef095d029e27b84fb09fa1c5405380a50e12126c02240df839204941c180c0815f13e427b84fd0e2e13ec38a80370a16171c0938383039a03ec2a280fb09ee13f4057860b0a16171c09385ad0816092c11f8103019e00b44f481f7000a1b2c2cc80df041a1434388852907c204420fbc4f909ee13f438b84fb0e2a062434a847f03ee16b4277802d13d2001436580df0e220f2426184dc81f713e427b84fd0e2e13ec38a81890d2a11fc057860b0a16171c0e68383006e16b42778245046e026404e809b0e1201140e28493094212b42c285030a4a160c2ef851f005a001404a858d01f610ac2444583824e0f3407e451f8816092c11f81028313091411f84910355036e27d84f9068a11c424340b181221daa057c58309fa13dc2d68245046e02c406d81c5015e001206dc58309ee13f42d680db000903ee27d84f90822102c2c6834d0311036e27b84fd046e101c12580b103860474067849309f61c5428585c7039a0e0c093803709f21c5c27780db0bbe16341e681f908f603ec28f84ac816313dc27d80b1094a11b42c640b1808a160c27b84fd0b5a02c400245458bbe0f3407e848b018102c627b84fb09fa1c542088407049608dc2a2849b0e1202c41ba80950239160e125802b0d41151627b84fd0a16171c20884070a8a024404a878906ea1d622a2c407049608dc2a2811c81b7102c125823f01b6040a2a2c09909ee13ec27e87150a16171c0e6838309f21c5c277840b049608fc11b858d020611ec2ef84ad079a07e42c185850a1a140c2a2859b037613741058a0e9373140c2c284ae8b1b13e427b84fd0e2e13ec38a8245047e06bc2c64759813e1c22399c245047e06d22c6ca010d2915be21384388a9310a421c450b859e15bc04c84fd09ee13e438b84fb0e2a13bc0518733014e029404980910c16177c384804509520dec24d81c704221e5c3fb87bf01a603444e084ad0b1a06ec28585488adf0b3c04c803709fa13dc2d6824b047e08dc002802b005a00bc2b789ed0bbe182c3ac8a0b008a02b438483e5137213e427b84fd0e2e07e41e6812509de)) (q (ReplayFast.packedGroup 6 0x13dc00a41118222072c0e442fb803213f427c82fa839313e427b81c885f71ae426086f485f313e427b83bb08e6133a17bc5690a210bce1a981b709510bb61db82ae85b713e427b83b5099d0b3e1dd84ce857b13f427c866b089219ba150c4db0fb90a7e2058407078602541de427789fa13e400c870f09821b0a132c7f306b21e1a116c4470be1084e1cf829684231be4336845d0de5083e2648593063d083604881150179082e09284fd09ee1ae422e86bc83f314f4264854b0b2d07de32d84c10ced072e26284c30025072608886f109821bba088c4f909ee1adc35e84bf0d75041e30c845b0c2d028e27b864708260a4420582d109fa18d4321861708ba061202dc24900a608dc0c182910816101c11f81f10786028c02d86570d6e05f4088405b8522102c20383c30496014c4f682d9022217cc02d865881470a4420584070786092c02989ed09f213dc086817d05b2041c338866f0cd21304051418b897e18c20c3c74f02d21fea0c2c74f05761fea0bcc62b0982192a0b7c75305762002092c46508be0062088c793073e201a086c79303ce201a083c4fd09ee180c300845d0bd903e637086df089218e207bc5f109fa13e436a80eb88b618d422486d881870fb4276409f84aa03d419983f50241020e18783d1082d01e621385c0802f02b40e98016807706a446f4039805e0aa200bc38b0191005623984d0802713e427b80790822004c20583510e0613ec38c8245047e041c3be401389fa13ec0098427051610e2009c013010600ac39c80790efa13e427b840b006208fc12581050bc201dc27d8719082610441248245011e033439285bb0b96005400b803b0072184c36986eb0caa27940b780c2810713e427b85af000a01e427c84f709f61c641258411048a08fc041877d051603342e5810d00f21044205834f064e0c8c04980f7013d020e2138a0480ef13f427d827d0add004e03b8083002609f403c80eb0ef9004e009801909f213dc369830109f61c641c0808304d209dc2a785750b1601dc03c84fd09de091411f8439084e06d407585170d2d004e27c84f70da6092c20982490026023407c85ba80ef020c27c84f709f613f41258413049201dc2dd808d050e152203bc08302220a1c088807702b20092088c08300f213e427b84fb0e3210442058245047e03e4369877d04fa0d44086c703020f12040d78696820711d44d740f989ee13e412582450822033407c85ca81fb0b1407dc02f009503e600b872481071d543b9877b09f213dc209840705b6020a075c07909f213dc27d87190822102c122823f036a0d44061c69709021c0a041c2f30df501e6212847b09f213dc27d871909fa13bc125840b047e01e417c80c3020e178407585cb039a0e0c25785870b12145404185310875020e0928013003213e427b8249047e16ec010818b060a056404140eb80f210941e540c380f2109427c84f701860f2c2e540c3806e01e4009847b09f213dc27d8719003213bc09381cd070612bc2c385890a2a030c50985ba818713ec03c82f9084a13f400e843a8107020c01c81790ca901e623d84f909ee13ec38c84ef0496104412280cd0b96030c04c807881870be421280c304fa2824212857f048a08fc0a681aa81870be427c84f70496091420880cd0b96104c14780c301d503de27d84f7094503ae208840706e613ec27b809f08da128a04fc4f909ee091411b81c5013d03a601682fc813f027c35540df884a108a06dc25104fe098a061c42b01b5027e27c84f70c82027c38640c188da1a9419a848680f3049c0e6838300f20302057c46d084502ae13f8026813f027c3c4407b80f617742eb80d70b9d01ee03d85f901a61b12054c2510845029e128809308e2268a03ec07d03ce07843e040a381ae1e6203ec79903c61e3203dc0d501a21812022c1e51375006e0f3815e803313f427b840b049608fc0578019020e177a00cc0af09ee13f4209824b0492006404785b7003617c401d87388037104c057801b08160b4200cc4f709fa004c02286ff0152171c27c8717079a07e400c84fb0e2a0e0c03d40678f1e0aec39e40198036006404c84fd09ee104420584070496091411b80cf023a182c06880d30d961c441e184cd0145011600d8019013213e427b84fd0e2e07e41e684fb0e2a13bc2058407049608dc23e837d008a033c08e860b01a61c441e183bf097a0c6426e859f0a0a159419c404589ee13ec27e871509f21c5c00c809903f20f34208824b048a01f200dc019013213e427b84fd0e2e07e41e684fb0e2a104412582450036033c0338013008a1bfc03ec0a706fa01ee09281cd0186122c07c404580ce006c27e84f700f61c4401a8019008a13f427b807c808b0edc1dd809909fa13dc2d684110816101c1258245046e19fc064834d069e182c2e3842b013602740228709038a0dcc250842304fe0a7c1314067803613f427b807b0e220edc1dd80350032026405785ad08261044205824b0492091411f8237011e276c2db85c700ce1bfc055867f0b1a0d34305842b013602740228709038a128421182a3053e05d437b80710be2183c02b875a80cf13dc27d84fd0e2a092411b823f048a006404c89db0b8e07341c184f90e2e13bc23e89b900cd02ae27b84fd003600d403ec5ad000901ee27e84f700f60f7438480190132104420383df0dee) (ReplayFast.packedGroup 6 0x8fc0838601892205c2051c249047e05d405182bd02d205f43a74059849208fc0ba82d9030e16c402c86148bff201408187f28bbb0ac406d85dc8bdb0924122823f046e20040b387ac8bc327f40b381690e81177e205823f005600c408245dd8fda0ad43e945db89c2200a2ebc353063d174e27c84f7099e13441cb81df1391173e0a581388b1b10d421887da8a1313ec27c84f70d1a1a3c2c686908527142414945cb847e08dc0f74015847e08dc00a82f903d90b6e23b82da83f307e40b045c7838a050a2e0c2e5030516ee21887aa8b6f26ec3d845af88aa19aa0fbc4fd09f207da2c0c4f904ee11742c086588b5b094420982490ed6022a2c0c45d0b5908462c084fd09f613dc108446388b619da22cc46308b20062291c5230ab516b626086728b430cdc3bb45998cae13f427b85990cbd167e21887f68b3b1fdc27087f88b3710c4406459988b6196a2cac25700220c9a2c9c78109c21dfa2c6c4c11381162e12282370389162627d858784da10e202dc05b0ec5161621987d4820f13f427b81068b07052c0a04581824a13f427d84f70cea116c33e457f88b6198a083c57d020e18722bec12509fa13dc321845d0c8d15e623f88028aef0f3c1e1457588320a0c1388389087115c60aa81428adf064c1d0456d8bfe03442ed45698306063c0a14567844a047a00fc01f03b203322b2c4770772025419845638322023a2aec17b098515660a68549028604ec0e7821f03890c8e08b818100e90666218806a826b05340a1406b80d604d42ac81590aba0c8a0acc42902b20a1c2a5813904de066428a455d801620b2228c4f301d2219a035c13508a20a4403585588a9b05342a4814309cf05ec0db8320864710a43e6814d0272139c09d406b8852095426a84f104fa0fc4035826306460d0418382d10a670f7417845178772025428b40e984aa03a2279c25513dd13b608e807488a304d42a684f308a1119e101818d04991146214814d08ce1fcc3f88435132a13b4228897a88cf058c09c4451856a0574299857700161144233885e89db15240a68143043e10a42768139031a060a233c4670a95155e3a58749049913ce2a68435026a155c0a684f30852282409c813b02c60574299857709ce0ad422884670016152c41644e784061f2c2a48143031a139a279c4f30ab310d42abc4290fb21f6c0a68549027204ec0a1818d0406139e0e784e68aa30e3c064454f83320e82276c4d509e209f417082e909d91476185826e89e70944278851d04fa0d4c2aa84f300d515360bd85490269152e2148159050e10f22a4c14d0281151618382f08a870ac413345098a12156217ec2fd028914fe0f08320826b10c409a453d85160f2a09ac13511a914c621e852f83261452296c36b13e209c418482710a2e0a0c0a343279046002c4674135864e124c09a843511f504d623b81350a0513d610f8182826b059c21384f104fa0d7413782d509ea04d2061c4d709a2088c061452b827e1102294c1d50701149e140826e8a4b06e40d24327864e242228ec42704fa147413745238a6e057a290c15f060a068a28fc27f04e1146e23b82810506051c28b833106ca0d0c20b44d98856146a0a3c3a5075e105a09ac42705261544297857708a6114426c8467087a10e40a381db026a0e040d38345091d147616a89d104c5146e1a282668a2f11dc199432788620c9c46a41bd82aa06f40a1451586160e82289c2970aa60c72193c431064d144600883568a1b05440a04327864e140e00888ee81bf11bc06f44af873612ba1abc00910910bde17b853a864f140c1ab843511f6109c13e826f05aa0a4c2aa855d064d0d5e1ab835309e223ea281c2b100f210d4285827d0a05142e00488568a1314040ae450584f209ba26ac27d04dd134e26a841f09a5140e21384f58562098a279c3350aba0c6a278c27d04e113b621383cb04c60e141e9841689d70e241c044e9849e109c2114327864e278a273c21f0499137e0e881c483d707a40f5824c89bb0b2c13344c59062002c48944c3836e051225dc35305aa09ca257c2970aa60ffa256c39b139a0ffa250c39b07fe07842ad89bb0a6e06dc0b0849b82f60512245c02d139d02c612880b088d70e6c0f0829708bf06941f6855887ff0e6c18f409f812a027a040c4f301010bb601a82ec825313c4273407f825201fa1fec5750a590fb62a5854287cb15a429043e18b0215e21efc57107fd0f7612789aa8227048c08942f988860be2061c4f7018500e61298038879b0e344f243cb849e277a1e4c1d713ad0ed609289ca811f04c4047408d82620232131c24f04c5022e098808a820b04b408242ab84a60aaa090c12b02410476095811c874313f42354261849e0982133c24f04cd0cbe12a832e865b0954196432b84aa0caa12fc24f04bd09c6128827084df0944137433184aa0cc2199c25506650a9e12982a6855f094c15740cd825e0332063c12f018d032609780c88553094c15442ad84a60ab21c5c4f709d90e0627d84ba86fb024c4d2411b8256046a08fc12b023d0dee27b84ea867713dc2744079849e01e200bc12f002d0ce60d2830502bd0c9e19a831a864306940b083058afa14fa181c11500e10c06015808500990bd6048811513ed0bbe17a840505dd0a8621282a10fad0bfe09f843a85fb06dc0d241c9899216542ab401589f2))) (q (q (ReplayFast.packedGroup 6 0xdc0698585085208fc124817104ea034c27e84f904ee0b5c4fd879f02ce0a84009845b0c9d09de214823f049205c401b8413080e0bac13a80d3081609dc2be83b5051f113412ec0f704b70b3412d825d079509de214823f049205c401b8413080e0bac13a84fd09f209dc2f686450c86111c1494277806e104c20382eb04ea10a4069823f049205c4219879f09f210cc15081670c8909d621487a5084e00443e441a189ee13e420c841b09a2077c267839709f6128c252810306a606dc2db87c681a7109c309407b84da110201bc0370ef5011e3ff81670f5500de01b804700f6068413a801308aa068401b84250fea034c02384fd09f2104420581670f4610bc1a587c70b421bf20d0c07b008e10940d084db0ef906862058425082200dc213834b085201ec20d84fd09f613e427b801309c210cc22c845508c219dc37e86f5136e128c25281a10fba09b429541a189f213ec27e8713048a08fc24081ad0d25062e00984fd09f2118c33740d380f6011c069801309b610943be4045873a0112069c0d300f6011c01b818b034211542278275884a136c3fa41a1806e15ec1f681a0841705ec03a41a189f613dc20d84a5036e1edc212842903421fd40d487a28317034c03d80470316082c0e584bf08a615ec280845902b5082e20d84f709f6128c1a9831f0ab60f8422984fb09ee106c25281b709460d4c26d84c1137610943de418b849208fc147807b097a011c27e823f046e062c22384c103de18b20c5c4fd09f205e622a864e829312f427c8249047e08dc1568035005e07c40ba81790396062a086c019088e004a069c431084e10a404fc7d100221eaa03dc07b083213dc27c841b099e1e0203dc09f00f6027c1cb8047006e106c20c84f909ee102c20383c109a2167c0ef8431084a202421384290fa21eac19b81670a460c7203dc07b0b35027e1cb8037083613ec27b84a3094a0d4c0db809f0ff21f0418f856107da068424887af084a06a4405409f88320052023c0470f0a106c27d84f708621ffc25183710c1d011e023824a80f7106c20c84f909ee0b3a023c0470f22106c01b87ef09f613dc25282f9036e20043dc81e3083601ec0d285410abe109c212831b0f920cdc3fe407b89f613dc1a9835b09461ffa023c0cf006e1fbc20d841909f213dc11f8237008e27144004047819e13dc2058407047e08dc25e839d03ce0f040f886c508aa09da01bc41909ee101c11f823705b60a941058037008e1e1440085bb023a07c43c881e700f6040c17287ff021a138408585f880f7011c3078036808f106420d84110816011c1db8095013e0cc412e8148808f00dc069845508320b6c069827505da08dc11f81f1053a042410584f70492004c223844909b617c4319829902e205d4023842d00f61e5213ac41904e9034e14e81090416106416d823f046e15e40f880d3053201f427e84f9049208fc36486b3089a0a3c31640d388320b6c11b823f021215e40f8801909fa13e4205807d13d61b2436185d5097e034c3cc429d853a106416d84f9049208fc22885bb0f321094214879502e21e2c26d81670bd116ee228857988320b6c11f8237006a0edc04a89f488a30a942038237024213cc08e429d854a106416d84f7080e08fc11b80cf023a07c414e807d0bf10a7620c82db046e08fc06781f1054a101c08e803709fa13e414e84550c1217d426084330fc10bb621384290fa600443d7429d88320b6c11b823f019e07c41528407023a00dc105824902060b940c1810d02fa17ac0f3859a849710c43ff410d8eb61d8c3b084e10026136c212875e806f106401b809f05b613e4124823f046e07c43fd8807021a184c217842b02e21e9c401816705d9027e01a83b7055900de105841b0826102c14c8579012a0cc412e82d3006e027c0298450813f106c1058299012a0a74152841d0496101c11b8121013e27a4076457988320b6c086857885ef0bdc02e457988320b6c11b823f03e213e412487fb100e184c217842b058a05c4401818705db136c318428f885205c2105c41905b6107411f823705da07c420c841d05da0b6c308820b08321074176827585b601f2105c2a5080e08dc20c841d05da047416d841b09fa13ec27b84130822102c12486130416060c0198071055e0aac1698085000a0ca42518273051e185413a8425085215e40b385ba8c2b185435746138f9a10a42ccc0110f4d0a9620c82db083a092411f823701260a9417681f10c2601f430b81830416043c0c3420b8416166230bc41d0dcd1856356845b0d61184e0498613005e107400246138c26106416d8237083a0a94176823f03e213f427c8413081609241698175055600cc0c1810700fa1fec3168631088e1892309c41905b6107415282ed0c2310bc215860b0bc215e611f824902e208dc0f884fd09f613e427b824500fa06b431386330c5a18bc318861f08b615e2305c02f058a0aaa152c2a506d60db404984110816109c0a4823f046e106416d81ef083613f427d84f90492091419883b7053201f42128429035a05c430586290c3e18b431786250c62120422387fc8c1713e43bd860b0c0a183e21987d68c17164c00c46058896112435a42758fae1f2413a872c854b024c20e841b06660a9400246038826092411b8183080e0bc430182bd88b20af2301c413049208dc0c1840705e2) (ReplayFast.packedGroup 6 0x8fc2e8863f0bca16f40e68383013a18dc1ba8493010211ec23e847f069e06bc31040a38146034c124823f02ea104c20582d10ef203ac01b8237064a07b4133807b01a21d9a069c4f909ee08fc11b80e2814702541dc80ec80b7096c00082a105b6037402d80d702de00c42d6812500b3092411f81750ef2104c203823705e2060c02c87350eba05a406940598826102c168877901d601640514125849208fc0ba841308160b443bc80eb080e08dc15d873505e2060c0518125030905be124823f02ea104c20582d10ef213e427b84071352134c1df81f102de034627e84f9057a034430286b281a313f427c856d089217ec06885d8857b18942e880d10bc907c612d810307c105be3bc80eb05761ce206bc3b701ab092c3a980eb02de102c20383c30f32104c1688779049208fc11b817503e20a940b480d501ae189206ac5cd0bce03542f140e188ee041a02dc02b005a03ac3bc825b00b60af4070842e857b016c20384f909ee102c11f82370632041e1df80e383da134a02dc413080e0bc4125805b01d5038601582a101c2124423440e1849208dc0c18413080e0bc43bc825b0816041c070828f0249038612482370306104c20382f1057a1de206ec40b047e0bf406e80e101c627aa092c1250c360ef2070c4f909ee102c11f84d301c227aa217c06b0bfd0ef627e81250afd037617e825b04a213e427b83bd09a60014205823f01ba27aa1f0c4950f2d0ef612d8251081608fc4f38004876f1de412580eb0826102c124823f005a00c40ba82d1011605bc3a9876300af05a42f285b100ae015414942db8132101c11b811d024200c412582db05d90c0e03b825a859f104c20582cf05a10bf6125878085f313e427b80e701ca134a176c9d304b50b6e27c84f701ce03942698780859f0f7416642a184b6104c2058779056e0a3e03b82cc84bb05ec17e424b84b60a3c12e84bd0816101c150824b07790a86075825b051e097415083990fde092e081824a8543096c147825d048a08fc24887a508621ffc08187ef0f72030415087fc851f0974209840b04b601dc16682b709c213f425e80eb080e124414787ab0f3a040c15a83bd0f460e6422a86de856f04342f8428f8922104c205825b00ee0b3425e8407049208fc1478171054a0ef408180110fa10a9627e84f901ee18e432584470c910a860d681a90a110a3e12e84130816096c03b82cd09fa03ac27c8399054a040c14782a0854b0974209840b04b601dc16684fd09f21a04150c5f1097e115437240f782c613f427c89a101ed0a7603b87cd09221662060c03709f613e4060428f8fde0ad43e34277852e0b542eb827284eb079c0b0425d806e16cc248825c84b700dc2d9849104b6097639880090f4d096e01b84910b6610cc39580090f3d03ae07587e70fca13e4208840b048a08fc24880770f421f1412d84310fd6040c239846d0fc60d2c3da87ed0fd206b426d81a9066e1a2a12dc413081601dc166803709fa13ec21c843b0fce1f9427b843108b21fac25284a3027e09b433384610b5d08b6018830283430dac1994179873e079c4e440f982b61b8a07bc4fd09f203e203dc249048a08fc11b80f705761d1415a80f6806f01ec21b803681ef1f2415b874c806f10a401b40d38826101c124823705e2060c0834037806e034c3d0842700221f12075c5850fcd034e213842901a61e9c00887cc81a710a411f824902e209d420980370816109c166842502f20ad4075826f01a600443d440d3856a10a411f824902e2104c01b840b084e0b341168413006e101c178840b084e0b342f88429047e09240b885e10056034c22e84490cca019402640eb8be213f427c8413080e0bac07b80eb04ba0a3a0bcc429047e09240b88275082600dc2058427059a109412282370f36059c116817908661f0a0bcc10d048a08fc12482370f36059c3e784fd09f205e426d82cf03421f4a069c413006e102c21382cd08521094122823f036a034a116c5f109fa115431d415b89f613e437484490c79034e27e84fb09f21b94371847f0d1101ee06982770026115413b822d02b6106c27e84fb09f213dc37a825b00f6128a12dc4f909fa09dc11686f502b609d427e84f904b61b9421384f909f613f43898013006e1a04220849704da1c1a12dc0370826102c12d4277845a056c13a80d3006e106c27e84fb0826102c21382cd053a109422082a100320a9416786e30daa09b436d84971012136c13b880c859f00dc2188680854b13f427d84f70822102c251810304da0d2c37986d50dda0ad423e87ce8543104c01b840b059a111c22a85f0853b056c13a803705420a743f684db084a1fa2150c0d3006e10c43f5429d89ee13e420c841b09a2077c2678397006e13ec25184a502060d4c0db87e313761ed213bc419083611642e9422d884e08b212ec1670c7508b6209803708160b3413a80d304ee08b412e427788c2004a116c45b04590976230801882b709d4214803701a6106c20c84f909ee09dc26784d1072e077c12e8125051e059c0ad853b1362161414a846102190a3e3d082d70f3d0976214823f049205c401b8413080e0bac13a84fd09f2102c12e86450dea112c12d86d884bb10a411f824902e200dc209840705d609d4069840b051e10a411f824902e200dc209840705d609d406984fd0816190c223825c84ef)) (q (ReplayFast.packedGroup 6 0x9240b8863102ce011c27087a680cf026c3c08055047e08dc3f787f300fa11b43fa81ef0f6e078c033409b80aa1e04009809b08da11d43fa84db0fdd026e04d859f0fe5026e00980550f0213ec27b8245047e08dc23881ef01361ee43fe81e309221b3c0d6847f0d0d026e02a847100261e0426d89fe80ff13843df407d8b3a1fca02ac7790ef600f4129803708461e0402a8397007a08fc11b807d097e006415b829b03de115c088407d8f0201540e584fd09f208fc11b807d03de1b2203ec455002501ee1da818a80ab1e0402a84db0026138411f823703de13ec27b806703c61efc2518069806e13f427d843308aa11843d9858705f5019e26d801309fa13e402dc4550d91015627d84f700aa128c02c405580aa016621984310fbe01dc248809e80ab0d4c3c084fb09ee12940db80550f7a27e43fa810308661f7202bc1f70031015627d803709f20624244403d85fa015c01e80550ef2096c12880eb006e102c2038249048a08fc11b800500b200ac018817500b60aec033807b01b601a41df855707360a92034c25b082209141b589f100d2033405b405b806e096c1288055000a0164018807d0846092411f802b02ea177c3bc8057056e00f407584fd00b627c41be8069099a034439e879302d201fa02dc03d04b60154128800500b200c403e8623049208fc01581750ef2015c15b80eb09fa102c20383bf054a269c03f816900b501fe06b863a80fb13e427b840b080e08fc11b80e080b703ac3bc81990ea1016602a803d00b6092411b81830ef2096c075823f016216b40ba80590576186c0c2817d0e69016e12d803d0826101c17889f1046e13e427b840b047e041a02bc25b0826102c147403d80aa00f43bc80eb0f0e016c02b82cf01aa1d5a02dc03d0ef2096c07582b500ee1e0a02bc03d00aa0bb43c380eb0826101c124823700ae00ac3ab82f103060b640be866080af1de415b8407046e01541768057023a13f427d840b049208fc0ba810502de03e202bc03d0ef2096c07584130816101c124823f046e00b401882d10e7605d409085ad0eae0aec02b405580aa00f43b2405589f213dc2058407047e08dc0498091020d00f63bc824b01d600dc27e84fb09f213bc208840b080e0924122823f0132016c03e810d05660ae403f82fd01361c2c389844b0ca605d416d860d024600f417680d301d20dd4064849301c603b41bf87010eda1ddc352834e807b016c04d84fb09f20b6c3068249047e1de403e84fd0e26112c3298175046e00ac01e80dd030616e43ae80550cf5026e3bc807d00b6096c27e84fb049208fc223844d0c9a05c42a5825b01320bf427d805b00fe13f403e8779088e1c14124823f089a19340ba803701d60ad41588411048a032c07180bf0e521cc413180a301ba09b4303802b0136030435140bf824e026427d805b09fa01f43bc844701d60ae4159810d049613bc05f80f10c0e026c07686a30926162a078c09905fa13ec02d84fd00fa1de42238249047e1134326817501d60ad4051877081db0f9c10b856a81c713f427d84f90b8a111c2e4407f8ef201f4086807f093a124c02d809909f613e4122823701c6111c0e286a681c71de403e805b09fa13ec27c8249047e1c4c22686010c9901fe1a9807d0ef2092c12d807f06aa038c08180770d01038e3fc80e30fed01fe125835301da096c139877900fa04341f180eb05720aec159805b09f613e42778413080e15cc1ef85a70a0e04a41158217042a0bc4029807f01e2111c33d80650b7103c627e84fb0c0e018c2da40ed8e3a1c6c071c4fb09ee169203ec25b0826102c147807c81a713e427b840b080e08fc11b81070652034a06ec05b0826101c124823705e2060c10840d585b2180a051c407046e048408e82f907b901f602d877909fa13ec15b86e300fa1b5c22d877a80fb13ec02d80990822091412d803701aa036c06585c304c61de427e86e302b6092411f80a302ea101c11b807d04da1b7404e85fd05f2047206bc45b08ba0a4a06ac05b09fa13ec3718779056e035422a87cc81ab1de402d84fd09f61b8c15b803708aa10e4005825b050e1cc2051c05b0ef2092c27e84fb0826102c18182cd056e1b8c22a8806810313f427d84f90d9a1124363407d8826101c299405b81320a8416d80dd00b6020403e80eb0ef213f427d84f7049208dc0cc877f08e61294251877b014603040c1875505b205f42d740c1806e13f427d82ff00e9028e12d803709fa162203ec24b09f613dc17685cb053e03bc3cc807d0ff2028c06082f304961fe4176829f01d6096c060835304e60b5423587c0818303ac1cd87790496096c01b841304920c7c25784ad0ab60b5415885dd0a6e012c07b808d04160572051c24b0ff203ac12d8411080e0dd44068273092e0b54257407d8b96092c12d8103101a126412d810304961de427e84f9048a08dc04a807d038a1f0434d869908920ce2040c0dd00b60bb416d8081053e172c07780d48103092411f817501ba016c209840b05a20bb416d824b006e091405180c10102035c2f0846f035e04f2060c41308160b443bc80eb006e0aec03d874b0e86099c131819901e203043a840d7806e096c06e805b0826102c16882ed05b6028c124823f02ea092c27d84f90822091404085e1027a06bc24380770699020620882450132032427c840b080e) (ReplayFast.packedGroup 6 0x20400f806d035909760f0839b09420d4c13982d508d615744e441c383c2097205dc093117d007e0e183710332050c00f80ba8567004413282b308522342159c0110852002c411819308f60aca0b9c10b03c205ca174c17d02c10b8617482e1008d0b6e1b782e904e50b4616c8994859f0fd403840d981b20692163c3bb0559064e0c981ca81c304a407042238862248a0f9c4a701a3088c06840f186c207ca070c0f105ca0382160c9430126244a15ec8bb012623aa135c3ff04d60a5a15dc16702bf07840af830513690ae60f18160856710a415942b78866241215ac011001e21f2159c42511ad0abe14f8878854b003c43442a18866222208ec3f902390a7e00688ce81b303641f28540853b10cc465425d84ba058214cc93303c22572132c4330532099214dc08500410a66214829882bf07840af42998022032212dc15704b50a3e0f0828d82ae0a160a184e702810a0e04888ca84cb109c477425b8386050a126c3ed0b2d06ee0dd80248497100420482ea8493031401042458866267a11fc009104d08e621988ee846f089408e422b91a2032621988d4818b03140648393004908a61c2834c8327048c0ab8141028602340c9422786d609c2044c08905e1085e0968131009106d609381b4842b0c441664211846609040a885c68417055c044828d0049080e11384a4838f0b040e3410385c6040a0fbc14509be05020fac157028507ce142827083e310042018350813b1a0c2f7809d0b7d013602582070099064e136819303e107ae0f5889883e309b428a844083db0d7414182708327064c22041eb83522242013c157004d075e141836304e1073e1e783d305590736049888c83970a1c13841c7858e011a070c0e1055d06260178188817f09e405f41a1812606820b5c02f02d504a6019812882db08a40b6408d87120232041c1dd0105007e1c9801e8377076406441b3868a278a0d8c3c708020f120d6c1c3028906661b88270832b11dc211412f826204bc145802283171094258843a83130b1430582ad01e201541314187871e03320c2c3470692011a0bbc271061209ca0b9c2f702c105be1568307055d05b61fd833a82d70b14154416984f6278a0aec36904e5056e13e84270879052620a840d059a04c4096804a828f091c11a8182827f0d6c4dd4129826204ac172807081c70c34071412783ae073c0a14125873a0c7a091c28704dd04860b9823b02ed01fe0c7819300fd044e1bc840306ed0446127825307b20b32086c39d0639041e1c6838504e104161e283c307d6040e1b2827281f3100420482f081ef05ac0b6803c81e300cc17282aa81db0d6418d40138286087c0e7801281d7074c0a140e38322019404540e184de09cc02bc3e900ad03761cc851281af052c06940d587a6011a069c139040604ea068c3f706f503061cc80c08197055c0a04057870e015a060c2970aa60c7a05fc2c304f6011a05ac22107f20bbc1788121061202d413840a3832a07f401e40a1826204bc0a58020813f0fd408d409b80560214180804b040e27aa046c49f0a51020e1ca80c881030dc4139407f883a10ea03ec3d107a60cc203dc04f0096065c046405d8a1e146402e84bb014101de0aa81bf0285004e009846680d3004c28d4067802614b202dc013028d016600981ea80af004c041405580261d1a029c01313c1011e0098416807b004c126403783c6079c462401983e608bc0fa4015836608e40d84013803200f40098443002a0164402401988620a742c640138f0213dc124823f046e00dc00c801303de011c3fd80530f75011e11f823700aa011c0f7846d006e004c00c878109ee092421887ff0f7e014e22481e300a5011e11f823703de011c5018781006e004c02384db03c61ee2023c0370026006427b8249047e011c3fe844900a71804319404789f613dc01b86cf0026011c18c8411081611f41a786c0806f1e0427e84f9047e08dc0f78077006e1ee40f1805b006e1e0402a80670f72078c023846d0ffa01dc11f823703de13f427d84bf13821154363403780aa019c03b823f046e07bc2368781007a0924029803709b610cc22c84610fba015c2e082fa80a7115403b4037806e014c03b823f046e07bc3c081e300d100de27d84fd006e10ec03384f70952014c3c081cb00ee08fc11b81ef007a0924248813f02e201ec2c0829908b21992029c78100ee1394271823f046e019c0f78047063200f401b84fd09f613e412486c908ba116c32e86bb0306014c172806d0bee0bfc27c84fb0d9a124c27b8411080e12a434d8373038e02640dd811307fa151a03bc23f046e015403381ef08da011c18c8781006e13f427d84f909ee104420587fb10061eec26d81e3087601fc35f807d06960d4c03b84a90fb6070c132407f89f213ec3668803007a00dc19a833709021f3434289c30792061c318407d806e13f427d84f90f02015403387bb03c608fc11b81ef0ff611b440184db0d92011c21c8319083e00f4208840b0d7e0c6c1a5855b04b2163c30284c7072e0522033c593100a125403385930ff613ec124823f046e07bc04086010c5d019e3c0859303c61eea023c0550f02026c033847108ea01f402387fb09c21ffa03ec5db1011011e04d805500ce11d43c0807d03c6136c023407d80fe1eea023c491047e08dc02a806703de026c23a878109f2)))) (q (q (q (ReplayFast.packedGroup 6 0x12c42368425090e0814175438f886624a2073c0e702d50c461888562870b10cc439436d81ae08e2169c4330012004c46a404380860b4a0cec19d08710d861b0804680770db44b2803b12710db646881a911f903de1f980f683830ec402341bf838206fc01e424d849a1492110c36905c608841384237876605aa06ac27d01a901ce038823700e500be215802e847b132c11e42bf857e011a198c2dd0a0908561b28341008d01260008049042a013a192c279008d0aae184831500e10a2e16f82aa81ab109c13880d504dd09ae13883c104dd02ce059827084330e6c4d8855f04d507460f185208323004c2ca410f84a6043a0c2c185001e002c4084185904e001c436402582ae00920a5c2730a0a061209ec36902770ccc051c32f04e605dc1f583cf020e011a03cc3910701017e21f814b087500fe258846d05d60f542444027843204f409d81d1014500960a0824f051614f403c8027004a0c44002805f007e064218ec94b0352265a181c303123e0dac4c8430386d20db448d423b84e605dc052422f845e08ec0c1430184fe09ba0c8c19101150b8613e84d509e2075c1f882dd028e011c161825e85270fac178424b8682099c1a0829304c209b420c841b06620004156824a85270cac20d826684af0a9c20c826683b7109c4de815b03b613ac278424787de047a121c0cd008e074c1f880bc847b106434f4235861e011a103c3d3079a0964187804706ca08a2015c02b0602081c02541dd872a07741c04185938606140b541618016003c40940dd8732078c06e831d0ab614dc2c7830302c108861c88309008d086e110811e842f0fac139412d816e02f41c7812c841b099421141f983ce07e20a9c14f02a600f20e3c823104a06a441740d587e2098c18380d4833306dc2d1402f88e20d140174189850e009202bc44301c100be197802f00ad035601780d4830b00bc1c24013805e004a093c02f024d059601782e0829300bc0e34147805e061209cc02f0311028e01780a2817f00bc05f4069805e01a2033c02f00cd016e017805a80b300bc02c4055805e0152052c02f0435014e0178052808f00bc023403d805e00f2013c1f5004e02940e9855082630454106812f816e04b60e980cc81fb09fc11340af849e10ac05740fb86d2145a050c477065501be16b821280830c94133402f808204bc01740418e460104121823d048e08d4004876880830104017812d026203f4037813880a30da42784041805e0104028800d000e04bc3934051808200bc39f8009025e1c7a020c0a1028d00be3b780fb081a105402882d3005e010207dc415081a0b34028c76f01f60524098812d00a103ee0078131025a03ec39b415f82ca057a0bac55d0b45058e26185a2808304c409682170082012a09cc429027101460378050828f1c8c0038736825709f40cc406f828e08f41238257028e058c098812b025a08f4123806f00e205ec16a817500960ac4149877484af00ac0ba4149801e1cda020c04104ae05240a380d706e1051e0a38549047a091c0b842778abe26c413b43c187e20dd2071c0e300510efe0a1818f0289088611080b9023504de1298136862f053c0bf8140833f0c5c0cf43bd87ae0d3a1dbc343076d02d605a83f90ace0512089c11306ea0e1c137411d80de0474039419f833e022a1dbc47106610e161e7838507d2011a02bc9e304ce015c19843b587e20bc206ac9e304c60e1406a43978502147421c4393858a098a1c5c02f006a21d20b7c16f07b60b4a093c02d024d0bce18482f2832b094c0ca429f801e0a7a0d9c42b03650b1e01a82c687130a1c21f4379829a050c1bc8548870710cc416431386260dfe2128192802710a400943138246072c143815707e210fc1c4837481bf094c22180de831712c421281570282062c21f83130add0df60a0814306f305ec0db853e86ef110c12989d886e3094c37340e180660382163c443058d035e005801101020acc1b882b311a2035c41443718866235400980d70e5d0d8e0e0818102890316062829a867310d419c419d887e06741d0435b850a055c41443599192024445e43558866244209fc1b9027d0d3621988e286970e741cd8992868f10d421888fa867723fc19cc433121d0cde46c843112790bfe23682fe84eb126c13a432989c207e2126c24d09910c7e2188954863704342af81c2860b0b8c139405d8216017209cc14d0271070e2a0853b03850c0e23284c885ff12c4068401f8122007a17ec96b086225b217dc431120d0be61728272817702ec484421d886222fa0f9c1f3094502060088080825310c445440818102087203dc3d700f50206094808085ef0e74107845508c21ae2179c409080a0c3c1e082a881030874159800104ae020206bc0a101ad0876159821d04ae0c9a175c46d05d50a0e14188be85d712c42464129856615240098235048e04a40c1421d850e055c0a0843d004a0c5c2b741af873e0a52059c0b30285052e14083a0824f071c02383a90551034e0a68013028604ec09c80d3046a105412181af0a9e062c0e240d781ae160c0a585cf028604ec0c6821f024e00f2009c549029a04ec00981388103053404040d1894e128c068827281ef08741c54081827604e406981430282049c0c68175043e052407b401f803e06b4175808107f2159a0cac44303290bb6218884085d7) (ReplayFast.packedGroup 6 0x63c045824103361544055418785020ae40048810818f23c400888d880d701ac01b8067046101ae01b8191030a085c063818703e203a410288f103c206e402e806b12f9061e04980b1030d074e1e084c4806f074c01b42058322231a0f8c1911175014e11f8326806f004c01b805283ab0a7c0ea886c806f00dc05ac36b0395014e01b829100a602d20edc2050022002c41a40b5852200dc0b080b104ee0dac0c8823b040a09cc05a82d504b207c40db81da840b24dc101c009107907c61018948806f07c40ac8037042a206c00580d5113d07c601b821503e222740088205113d085600981f1042a081613f829104e209bc0ba8365040a008a10ac037043603a413b8215049a228210ac037002222d41cf821484370a5c00883b083e300dc08541bb83762074008881e8377002400588a282172064004888e820b0414004800d101d041640e800710c503f64ad800b1085031e0c888dc806f004c01b40b78862212201bc037043a230201bc0b7066e02dc47288e7052202dc07e80c700120bb413f80e9059609dc085839f020a027c00c80370be503f619b801102b502de05b8291037502de07e88db053203a413b810b03ca0e7c05b84ff03720b644a940fd802203f41e141a98862261207ec01101fa03a413b810b03ca0e7c05b84ff03720b644c140fd802200340d440c7801a21aa05bc10b03ca0e7c06c405381fa024c1b5817713e2014c0ba80f907f2031c05b41d38522047e02881f080a727c4113809306d603f40ba80530436074c08f80cc831f0dac04980fd0a2e061a097c369025d041e0c7810682cb0cfc0b242178322224a021c3db0085084e1f4821683ab0044152416182c2075206dc25501b501060ec8040818f090c063413b88e2091c09d804786ba011a0edc45f042506ce0ed81b30a2a09041c0424d915622a445381e5073e09320f8c36908ea07c210ac8ad116222cc12b889e8407002442741f182ba05dc101829303e20bc20e0c1c104e5058e10981790aaa05ec4d68162838305dc10a405386d603f40ba81c1017a0fe402942bf80a206ea159c4311229092e1c085290ae1091e04a83a7076d014e02983a7049508561788293042908c610881f509ea032a0ddc4f109aa0d942a282f1061613640ed41a18062273a0adc15b12b10626004882a808f0d94023415b8862256a034c1bb00d2056a07bc4cf01ee135a0c3c47703420dac1d7832f043604b40c38231048d022609181cb03120fc404442af88ee110c0ec80a8832b07640ca405580aa0e4a153c00d10dd0a6615282ae852f228c00788628517251c007887e85030ae4434411f8462047a11fc011047d073e162828b039d09ee00888dc83e30d9c0f8832a84ef09dc46180250012208211ac0a106ce08d213cc17f0a1908f611e89308327055c0658193050e048c212853084ef231c00888c284db055c1c4423d886224b2102c30d05e107260e48296808f011c140815a84070da417f416588ea09dc259823c81470dac051415b82ca09c20a8c4b108da109c278815b072e01dc1b78151037e051c102415b89aa0504297815a837f06fc01e8203028906ae10281ab05d5028e23880930146029a0b2c16504dd098e1b580a3034104f623a813c83770e941db40238376008a0a7c087029e00820b2c35d02c9086e10d80b6818313c426a835305aa030205ec36b012602f20e9c0cd018e074c12c40a586120292130c2df056501f60ba807c84b3024c4e3414b83b2098a097c475029501f6097833100fa0a64171835e825f052420c8267067a0d041388279060a011a05ec12f0179070604a8261061e096413d81c10659028602d80a084c30f441e9832c849b1384126425789c207941264221844207840f389688443249c0f18934842b0ccc196847103e107ce23a822103e5082600a8208829305241b2835d057e0b74136821504c10526282836506ba0afc10a829904ad01f61988299054d00e601c810e80e700cc14c80470552052403e809500e50c061868300860f09fc1e5423588560d1426c82c3046a278a165c34105950b0e1a084dc84bf1024207834f04f2097c183850484670dbc1b041b384fa109c0ce408f84fa06ca039c073011e158c11984ec857f0b0c15f437392ba13844ac428b80660a2a1afc24b008d083e0f3839d041d0ae6006800710450a661d6839484770a640f381e3124907560ea800d000e20da0eac87900122052015c085005501e604681d500f209c20d4c887086222120a5c23b094504e60d481d082370e1c1b941078466046a06dc42d140d01ee16c817d139101760be82e900ba14d201cc1d900020b144e18393027200e406d810704f20b94171807b008d04e60ec81390546052a0e7c1d90002270c1c9860b039e0e34159c2e7008d09de19f835f0655076621382b282eb09ec1ae8270823b0e6413b853b0a8205d415c411b8336047204fc09f02360fe413940eb83b203aa0b9c17d02e50b2e165826083a3059c0e843c583fa03ba1e1c985086226221e0c00910650ec60068864874710c445942b384ca0acc1d1823f084a064c47443a388520acc46742cf800209cc1678072872b0e8c0234391847612aa098c09102610b8621382e0840f0e34103420d8852156201fc425007d058600881608007000c10642eb884a0baa033c09300cd034e21480d2840b)) (q (ReplayFast.packedGroup 6 0x34439401b80de006c06b836d11d1006e05480ab045601bc0ec89c3066a029c025801b0442249c4b0810d02ce148a00dc01b086625ba00dc1d913860cd40b3838f021a27cc00d404b83b20e4c4e1838d058a000403480b1077a0d3c027804b08120ea40cb812702e2018c1e240a780de076405589c3066a02a4115831b014e2324058803b03a223e2058c06903b20e4c4e1838d00020d240a3826101ce0aaa053c1d913860cd418d829d03b2270c19a81cf083e0e4c0488069023610d421980a7121e03b41b1856106f60fb40cc84aa815708ac006838510dd02a61aa8900814f033c14140a590ae10c442d407180e225ca04fc0c9129500860a980208117242421988f680df01bc045804706e2240a045c09900de0dc4028809f04ee022c12e8188813f027c037408f811e256a04cc08d11a9011609280450ab606dc29b827480df01bc115890111be078c004835a80df0dc4052809904ee0914481890911c201bc4d881c2814b0dc404c8277056e0d34051c2190385026619c8077006202644e7815704b607540428248813300c404c40a1801a21c204cc005049e014a047c92512ba0dcc1074071886225d2035c42700d6103c25a8289033900ce019807500e20c44154408d84560264047805100cb01940e580df011a07d2010c02101d600f204fc03113a5027600a822a811f233404788db01320794146409984560354029408f9186032404780990116014c46d818711a2011c1cc80b11172078c06e813f066a236404e807b021502760ec89e302d2137416d832481330a4402888d0811f0324469808f03262342047c053030e00e4468408986621354170812b03ae06ca035c4e900d611e203ec08502ae01dc062407980ee06aa039c9ab02c101b6270839f03ce0722020c2c506e20994020814b0586270c0b5838d04c101ae215840f051212dc0ce406985ce08da033c543052900de06a8011006e23ba02fc03105ea017a023c0d50522014400a80471076002c4a140478022011a028c05100bb072c0fa849f00c9016e0188015045a09cc038811902250146028801783960a1c091801703e9014600a81cb050e048c18981f502ae032c056808901c5011e4758015808e0dac00a82f900ce011c049813d00b6017417e8047012601a402e8051027a0bec4a7899d133604e44cc405d80ba016c0c8405d80ba019e02d806680d30144023809306d6005423880a7065e084c2bb81150259019e023836b002a09cc0eb854900da02f202ec05b008e024c09e805d03ae056c0de8015008e0dac4f8813104ee0b540338051008e024c09e81631311019e0288015008e0dac0498131017a033413b823b021202e40db80d9073e06a202dc0b5008d0146033804781a6011c1b480510396014a024c17f020e050200bc1570196005c024404780ba011c4718015008e016c27981ed049601940c8806880cb0dfc136405b808e005402d80690322109413680cb03ea12e40324069925a07841be854d02ae0d5c4a240658302071202fc1c5022e03d202dc09502760052023c04709e6005202cc98912fe04e44c34047808e016c00a81ed0422064c02c82e501c2008c081841f00e5016613b84450852053409a80db00c9011e02d8477002a07b4108820d04ee00c404a851707721594034804704960f5c1ea80f301ee016420c815500bd019603c805e80b7016c02ec175011e092c213827d072e067202dc0a108620de40ac80fc809301940144037886223c200ac013002a00dc15f8014806f052403e827104e60b8c05f402385ba149a00ac01504f6233200ac037002a008c0e6805a806f012446a8049002a0c6401b8081058100de0248015004600dc09e8137063e088c0f2817d064206dc0a28569044a09641594049802a008c18c8049017604dc0878011122e24b444280a302be2602024c0150046012404083190579012609e8137021e004421889191262221c051815f130d00560248015114e228c040813d02510056024889700920264011803700b6076404a809f113601741b4847501a205740f980a901060a8c00c832b068600540f581e301390176011804900b6020402483a280b7043c10d4049804600dc02e806b11aa01240408251027a043c002805b001e0e2a02dc1e500b60a2a024c0a5012a24842188049128d029609e8137128e08ec02d892080d7140c0088037004601ac04a88c701420126024815c814310c4063406b827a04dc087823b001a05f419081b9110d017646d801111e5008e011806b006e0284049811f00b902860748277004602940e0826906d60282052c13d004602944a7893b12a2078402d88a4814b00444bb843112f100de157803681430c0c218891c806f00dc011806b856a220c006894080930b540b94037832a00dc0498053009201761188052806f04f423b82630046065401b80e904ee08c40c881d303b625dc4bc81e100b706e402e4037915e00444524027816e2132011c0ab004603540c24023815601ac1b4803708ee0a4407881d9004609c40bb827300b6028407c80a503aa04bc1a88391090a120c01384d281570a4401b806b009203540098052809303ec1b4847701e2147c09e827102ee09cc02d80a101f2029409783510722120c26989d503fe07f4024408b904a0024466406b81aa01aa011c18f04fe0c1c19e80230602) (ReplayFast.packedGroup 5 0xed2000c1d90002182c1628055055900f60088009108900ee004885080430bbc2d5801b85a222da001c34d0016005c01e801b012a09dc00080c906c6078402180030022075402988ef11da0c5c04282d702ce008402682b11365000e04a847500060764004803b058610cc485882d0576026c48682c9068a059411a40438016065404980a100fa062201ec017003600f40058475088a000a01ec00b019200f4020c4330a0500f6020803a8037006c0648025001609544d5800d08660044442401b8016095400d8072802f002c00a833b002a0d1a005c0170016015c01e8032807f023449e403d81aa002a00ec009102d002e005822b003a00c6031802500570024414401d8016035c11c822b08660024027400b801623dc005809f003a10cc008897a803b002c04f83dd001a0a82005c00b11be0d34005c00b0032007400c801f802223a200ec3dd054d002e1b880c9002e002c00e827703c2028c1468009003d00761b18031003a068418b803b010a00840f480ff005603cc1d5820b059900ee219804a803b061c1ee84330a21002e1b880c9002e002c00e828f04ed0076065818102ae07d4012827900620074042820b0536008402680eb03d20b341d5805e803f10cc42e400b8036002a00ec43508660034445401b87ba061a005c4350866260c0058860803302344a6401780de005c00d8019010223aa00dc0d50033022c00bc03b003601bc00b801901ae0074028827703b609740048846803b035c4a08937023a252200cc06f0002005c00d82e504de0bcc17c83530076035c11d8019007a010c00f823300920b3c1d0801d007e256417b8924807f0114495813903a224bc0d3803e803b035c11d895d00120a1400e884e808701bc00d803b002e0be41a980d70786023c022823c807b035c49b8949008a248200bc03b0036005c019c05100a5005e037801b0086005c16d82e504de0be41c380010646008c13c80770466049c01e83a9024200cc08082a901ca081c1ec80790411010e03780d7003600ec03382e504de0be41c380010646038420f809103b207dc02d837500c20c5420083b304520aa402180ef03de07ec100848f11ba23bc218805880cf02344a2403b81aa006e037801b0076018e06b88e880770db4037401b80c602a401d80cf003201bc00d834b019e06c4033896312be000404b8069035a05ec0bc846103f101a60f3896709c20ca403686c502f60b540b6807480cf076418d81c3066a26c413382b1035e23d201dc0630152006c03788df03c623d41cc8359027e019c01d88ff088a02ba033c1d9034626fc2a083351362019a031c43305a6013e012882c8097))) (q (q (ReplayFast.packedGroup 4 0x401f8001001a003c0088956801f00040068025001220fa006c00101aa064c0ed400580a2076a000c00100660062000c033112a00cc0188033001a0084000802b004a03a4021400184ee07841468001004200cc002802f007900160048852800300840068001006600d400e8277005a03a400282ef132a006c007817d045e16a200ec1e1051a007201ac98b131e263415d80e904ed00860068021006a07d40db80cb02f614fc13b876b051a077c21080cb03ea087c105846f0306062c043818d018604442c84035801a0004019803b008a00d413b404583c20e6c03d850a8043003401081f5019606dc10f817b0a7e09dc3b58183019601fc0a781dd04b6020a010c00d0066008401ac48b007900860198277003b01140048854801f0c740da8020801b00cc0248033000f0034012801c800300cc00c82530886001c0ec89d90066003c0008034808700444b8403581ae01c2007c033009200cc0128042800f00cc01a810f10f6001c007893e800f21ec0128007107100d60198034809300440068880808b0aec0048858806b010c012810f051a077c0f08035001a21da021c03d084e0ddc00480a4806f223c02881bb0086054401b403381aa00cc0228065064d0116032823e806b110c1dd82c7006a05bc0794043802a109c27884d504be) (ReplayFast.packedGroup 3 0x4cc00040058016000600080c90002010401280090706000604c8001000a004401288e8800b00ac000c001001a0354002400d8002004400680d50405000600080370002003400780390375003e00681048003003c02880150002006402389028033002411f80c110550006008800101aa23ca007c001001e0034004882c801f004400c81e305d214e44d6800d0346069400489b5036e05140a183bf045e0554007801b109612c423681be803705440e3400f801e009a00cc8f3001a00e40c3400f8046005413e8089042209ac1d0857500d5003600a805d03960dfc0ab81f5050e0c4c05980ad005210f4087819e8003)) (q (ReplayFast.packedGroup 2 0x5412a80010091000e0048003002a001a000c0011355000e1ee8001800a0004006801500262342000c005012a04cc000800b04ee005447c82bb11fa000c00f400b800a04cc005400d80260002002c0130009002e00a800a8007004c1a280028017000446f400380f2002a000c0030001002e00b80008013) (ReplayFast.packedGroup 0 0x5001a004c04e80090006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16460 : (runProg 6 (evenMask 217) (s16460,get4 s16460 0) p16460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h116 h118 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s16460 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6688 u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1549 96),(R u112 Z2472 112),Z5288⟩,⟨⟨Z378,Z6992,Z378,Z378⟩,(R u116 Z1850 116),Z2962,Z5597⟩,⟨⟨Z707,(R (R Z7264 u10 10) u74 74),Z707,Z707⟩,(R u48 Z2047 48),Z3328,Z5850⟩,⟨⟨(R u83 Z1191 83),(R Z7763 u119 119),(R u83 Z1191 83),(R u83 Z1191 83)⟩,(R u48 Z2259 48),Z3854,(R (R Z6232 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6749 u10 10) u74 74),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1604 96),(R u113 Z2516 113),Z5436⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7084 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1906,Z3041,Z5692⟩,⟨⟨Z775,Z7401,Z775,Z775⟩,Z2110,Z3447,Z5956⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2320,Z3878,Z6372⟩⟩,⟨⟨⟨Z283,(R (R Z6835 u89 89) u119 119),Z283,Z283⟩,(R u96 Z1652 96),(R u116 (R Z2679 u115 115) 116),Z5480⟩,⟨⟨(R Z588 u10 10),(R (R Z7186 u10 10) u74 74),(R Z588 u10 10),(R Z588 u10 10)⟩,Z1954,Z3109,Z5737⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z7523,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,Z2167,Z3560,Z6048⟩,⟨(R u83 Z1404 83),Z2344,Z5001,(R Z6532 u89 89)⟩⟩,⟨⟨⟨Z334,(R Z6879 u119 119),Z334,Z334⟩,(R Z1760 u66 66),(R u51 Z2804 51),Z5551⟩,⟨⟨Z652,(R (R (R Z7241 u10 10) u74 74) u89 89),Z652,Z652⟩,Z2010,Z3222,Z5809⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z7700 u89 89) u118 118),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,Z2223,Z3706,Z6164⟩,⟨(R u21 Z1483 21),(R u48 Z2405 48),Z5192,Z6600⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z6704,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,Z1570,(R u112 Z2478 112),Z5308⟩,⟨⟨Z392,(R Z7018 u119 119),Z392,Z392⟩,(R u116 Z1858 116),Z2994,Z5621⟩,⟨⟨Z724,(R (R (R Z7274 u10 10) u74 74) u119 119),Z724,Z724⟩,(R u112 Z2061 112),Z3337,Z5859⟩,⟨⟨(R u32 Z1219 32),Z7768,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2274 112),Z3861,Z6288⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6755 u10 10) u74 74),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1608 96),(R u116 (R u113 Z2552 113) 116),Z5457⟩,⟨⟨Z544,Z7093,Z544,Z544⟩,Z1919,(R Z3050 u115 115),Z5706⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7440 u89 89) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2122,Z3460,Z5992⟩,⟨Z1316,Z2330,Z4392,Z6392⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6844 u119 119),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1656 96),Z2749,Z5499⟩,⟨⟨(R Z614 u74 74),(R (R Z7193 u10 10) u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1963,(R (R Z3131 u53 53) u57 57),Z5748⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z7530,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,Z2179,Z3579,Z6074⟩,⟨(R u32 Z1426 32),(R u48 Z2351 48),Z5054,(R Z6552 u118 118)⟩⟩,⟨⟨⟨Z341,(R (R Z6903 u10 10) u74 74),Z341,Z341⟩,Z1765,(R Z2866 u52 52),Z5561⟩,⟨⟨Z658,(R (R Z7248 u10 10) u74 74),Z658,Z658⟩,Z2021,Z3260,Z5814⟩,⟨⟨(R u21 Z1105 21),(R Z7704 u89 89),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2229,Z3756,(R (R Z6178 u10 10) u74 74)⟩,⟨Z1502,(R u112 Z2428 112),Z5220,Z6620⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R (R Z6714 u10 10) u74 74),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,(R u32 Z1578 32),(R u112 Z2482 112),Z5414⟩,⟨⟨(R u65 Z443 65),(R (R (R Z7042 u10 10) u74 74) u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1871,Z2998,Z5646⟩,⟨⟨Z747,(R (R (R Z7289 u10 10) u74 74) u119 119),Z747,Z747⟩,(R u112 Z2071 112),Z3388,Z5865⟩,⟨⟨(R u96 Z1235 96),Z7774,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2285 112),Z3868,(R Z6332 u118 118)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6765,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1644 96),(R u51 (R u49 Z2586 49) 51),Z5462⟩,⟨⟨Z551,(R Z7133 u119 119),Z551,Z551⟩,Z1924,(R u116 Z3080 116),Z5716⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7451,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2134,Z3510,(R Z6016 u119 119)⟩,⟨(R (R Z1357 u74 74) u89 89),Z2334,Z4804,(R Z6496 u89 89)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6848,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2757 u50 50) u53 53),Z5505⟩,⟨⟨Z621,(R (R Z7206 u10 10) u74 74),Z621,Z621⟩,(R Z1974 u118 118),Z3153,Z5785⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z7544,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,(R Z2188 u74 74),Z3661,Z6096⟩,⟨(R u96 Z1444 96),(R u112 Z2376 112),Z5093,Z6564⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z6909 u10 10) u74 74),(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1815 u67 67) u115 115),(R u113 Z2927 113),Z5565⟩,⟨⟨Z668,(R (R Z7255 u10 10) u74 74),Z668,Z668⟩,(R Z2027 u119 119),(R u48 (R u32 Z3274 32) 48),Z5831⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z7734,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2235,Z3761,(R (R Z6196 u10 10) u74 74)⟩,⟨(R Z1516 u85 85),(R u112 Z2432 112),Z5257,(R Z6638 u119 119)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z6731 u10 10) u74 74),Z184,Z184⟩,(R u96 Z1599 96),(R u113 Z2507 113),Z5427⟩,⟨⟨Z512,(R (R Z7050 u10 10) u74 74),Z512,Z512⟩,Z1899,Z3006,Z5659⟩,⟨⟨Z765,Z7360,Z765,Z765⟩,Z2083,Z3424,Z5872⟩,⟨⟨(R u96 Z1242 96),(R (R Z7808 u118 118) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2312,Z3873,Z6348⟩⟩,⟨⟨⟨Z261,Z6797,Z261,Z261⟩,(R u96 Z1648 96),(R u116 (R Z2675 u115 115) 116),Z5476⟩,⟨⟨(R Z562 u67 67),(R (R Z7174 u10 10) u74 74),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1932,(R u116 Z3093 116),Z5728⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7513 u89 89),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R Z2159 u10 10),Z3522,(R (R Z6036 u10 10) u74 74)⟩,⟨Z1376,Z2340,Z4901,(R (R Z6516 u89 89) u118 118)⟩⟩,⟨⟨⟨Z310,Z6853,Z310,Z310⟩,Z1749,(R u51 Z2794 51),Z5537⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7213 u10 10) u74 74),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1993,Z3158,Z5794⟩,⟨⟨(R u116 Z1031 116),(R (R Z7693 u89 89) u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2204,Z3670,Z6112⟩,⟨(R u96 Z1456 96),(R u112 Z2388 112),Z5161,(R Z6586 u119 119)⟩⟩,⟨⟨⟨Z356,Z6949,Z356,Z356⟩,Z1845,(R Z2942 u89 89),Z5583⟩,⟨⟨(R Z694 u10 10),(R (R (R Z7260 u10 10) u74 74) u118 118),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u48 Z2038 48),(R u112 (R u96 Z3306 96) 112),Z5836⟩,⟨⟨(R Z1147 u118 118),Z7746,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2241,Z3813,(R (R (R Z6216 u10 10) u74 74) u118 118)⟩,⟨(R u32 Z1535 32),(R u112 Z2436 112),Z5267,Z6652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z6692 u119 119),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1556 96),(R u112 Z2473 112),Z5291⟩,⟨⟨Z379,Z6993,Z379,Z379⟩,(R u116 Z1852 116),Z2984,Z5602⟩,⟨⟨(R Z720 u74 74),(R (R Z7265 u10 10) u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u48 Z2048 48),Z3331,Z5852⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7764 u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2261 48),Z3858,Z6256⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6750 u10 10) u74 74),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1605 96),(R (R u113 (R Z2521 u81 81) 113) u115 115),Z5453⟩,⟨⟨Z539,Z7085,Z539,Z539⟩,Z1911,(R Z3046 u115 115),Z5702⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7409,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2113,Z3451,(R (R Z5962 u10 10) u74 74)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2326,Z3880,Z6376⟩⟩,⟨⟨⟨Z288,(R Z6837 u89 89),Z288,Z288⟩,(R u96 Z1653 96),(R u113 Z2724 113),Z5484⟩,⟨⟨(R Z591 u10 10),(R (R Z7188 u10 10) u74 74),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1955,Z3115,Z5743⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z7524,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,Z2168,Z3561,(R Z6060 u89 89)⟩,⟨(R u83 Z1406 83),Z2345,Z5026,Z6536⟩⟩,⟨⟨⟨Z335,Z6887,Z335,Z335⟩,(R Z1761 u66 66),(R u51 Z2805 51),Z5555⟩,⟨⟨Z653,(R (R (R (R Z7244 u10 10) u74 74) u89 89) u119 119),Z653,Z653⟩,Z2014,Z3225,Z5811⟩,⟨⟨Z1095,(R (R Z7701 u89 89) u119 119),Z1095,Z1095⟩,Z2224,Z3708,Z6168⟩,⟨(R u21 Z1484 21),(R u48 Z2407 48),Z5211,Z6604⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z6708,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,(R u32 Z1573 32),(R u112 Z2479 112),Z5309⟩,⟨⟨Z403,(R Z7032 u119 119),Z403,Z403⟩,(R u116 Z1860 116),Z2995,Z5636⟩,⟨⟨Z735,(R (R (R (R Z7283 u10 10) u74 74) u118 118) u119 119),Z735,Z735⟩,(R u112 Z2064 112),Z3339,Z5860⟩,⟨⟨(R u32 Z1221 32),Z7769,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2275 112),Z3863,Z6296⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6756 u10 10) u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1629 32),(R u113 Z2556 113),Z5459⟩,⟨⟨Z545,Z7094,Z545,Z545⟩,Z1920,(R Z3051 u115 115),Z5707⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7448 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2130,Z3462,Z5996⟩,⟨(R (R Z1354 u74 74) u89 89),Z2331,Z4440,Z6396⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6845,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1657 96),Z2750,Z5501⟩,⟨⟨Z616,(R (R (R Z7198 u10 10) u74 74) u119 119),Z616,Z616⟩,Z1968,Z3139,Z5749⟩,⟨⟨(R u83 Z1018 83),Z7532,(R u83 Z1018 83),(R u83 Z1018 83)⟩,Z2183,Z3613,Z6076⟩,⟨(R u32 Z1431 32),(R u48 Z2360 48),Z5056,(R Z6554 u119 119)⟩⟩,⟨⟨⟨Z342,(R (R (R Z6906 u10 10) u74 74) u89 89),Z342,Z342⟩,(R u51 Z1782 51),(R (R Z2890 u118 118) u119 119),Z5562⟩,⟨⟨Z659,(R (R Z7250 u10 10) u74 74),Z659,Z659⟩,(R Z2024 u119 119),(R Z3261 u119 119),Z5816⟩,⟨⟨Z1133,(R (R Z7708 u89 89) u119 119),Z1133,Z1133⟩,Z2230,Z3758,(R (R Z6180 u10 10) u74 74)⟩,⟨Z1508,(R u112 Z2429 112),Z5224,Z6624⟩⟩⟩,⟨⟨⟨⟨Z141,Z6717,Z141,Z141⟩,(R u32 Z1580 32),(R u112 Z2484 112),Z5417⟩,⟨⟨(R u65 Z447 65),(R (R Z7043 u10 10) u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z2999,Z5648⟩,⟨⟨Z749,Z7310,Z749,Z749⟩,(R u112 Z2073 112),Z3393,Z5869⟩,⟨⟨(R u96 Z1236 96),Z7775,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2286 112),Z3869,(R Z6336 u119 119)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6769,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1645 96),(R u51 (R u49 Z2587 49) 51),Z5463⟩,⟨⟨Z554,Z7135,Z554,Z554⟩,Z1927,Z3081,Z5721⟩,⟨⟨Z883,Z7452,Z883,Z883⟩,Z2135,Z3517,Z6020⟩,⟨(R (R Z1358 u74 74) u89 89),Z2336,Z4848,(R Z6500 u89 89)⟩⟩,⟨⟨⟨Z300,Z6849,Z300,Z300⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2759 u50 50) u53 53),Z5506⟩,⟨⟨Z622,(R (R Z7207 u10 10) u74 74),Z622,Z622⟩,(R Z1976 u118 118),Z3154,Z5788⟩,⟨⟨(R u83 Z1023 83),(R Z7562 u119 119),(R u83 Z1023 83),(R u83 Z1023 83)⟩,Z2189,Z3665,Z6100⟩,⟨(R u96 Z1445 96),(R u112 Z2385 112),Z5137,Z6568⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R (R Z6913 u10 10) u74 74) u119 119),(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R Z1817 u67 67) u115 115),(R u113 Z2930 113),Z5579⟩,⟨⟨Z669,(R (R Z7256 u10 10) u74 74),Z669,Z669⟩,(R Z2028 u119 119),(R u48 (R u32 Z3280 32) 48),Z5832⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z7737 u119 119),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z2237,Z3762,(R (R Z6200 u10 10) u74 74)⟩,⟨(R (R Z1517 u85 85) u89 89),(R u112 Z2433 112),Z5263,(R Z6640 u119 119)⟩⟩⟩,⟨⟨⟨⟨Z185,Z6732,Z185,Z185⟩,(R u96 Z1601 96),(R u113 Z2508 113),Z5429⟩,⟨⟨Z518,(R (R Z7052 u10 10) u74 74),Z518,Z518⟩,Z1900,Z3009,Z5661⟩,⟨⟨Z772,Z7362,Z772,Z772⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3433,Z5946⟩,⟨⟨(R u96 Z1244 96),(R Z7812 u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2313,Z3874,Z6362⟩⟩,⟨⟨⟨Z262,Z6799,Z262,Z262⟩,(R u96 Z1649 96),(R u116 (R Z2676 u115 115) 116),Z5477⟩,⟨⟨(R Z563 u67 67),(R (R Z7178 u10 10) u74 74),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1934,Z3101,Z5730⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7514 u89 89),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R Z2162 u10 10),Z3524,Z6040⟩,⟨(R Z1385 u19 19),Z2341,Z4903,(R (R Z6520 u89 89) u119 119)⟩⟩,⟨⟨⟨Z320,Z6854,Z320,Z320⟩,Z1750,Z2795,Z5538⟩,⟨⟨Z645,(R (R Z7214 u10 10) u74 74),Z645,Z645⟩,Z1996,Z3163,Z5803⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z7695 u89 89),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,Z2205,Z3701,(R Z6152 u118 118)⟩,⟨(R u96 Z1457 96),(R u112 Z2389 112),Z5163,(R Z6588 u119 119)⟩⟩,⟨⟨⟨Z359,Z6950,Z359,Z359⟩,Z1846,Z2946,Z5584⟩,⟨⟨Z695,(R (R (R Z7261 u10 10) u74 74) u119 119),Z695,Z695⟩,(R u48 Z2039 48),(R u112 (R u96 Z3309 96) 112),Z5837⟩,⟨⟨Z1148,(R Z7750 u119 119),Z1148,Z1148⟩,(R u48 Z2248 48),Z3817,(R (R (R Z6220 u10 10) u74 74) u119 119)⟩,⟨(R u96 Z1546 96),(R u112 Z2437 112),Z5281,(R (R Z6676 u118 118) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R Z6696 u119 119),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,(R u96 Z1558 96),(R u112 Z2474 112),Z5306⟩,⟨⟨Z380,(R Z6997 u119 119),Z380,Z380⟩,Z1853,Z2988,Z5606⟩,⟨⟨Z721,(R (R (R Z7268 u10 10) u74 74) u119 119),Z721,Z721⟩,(R u48 Z2050 48),Z3333,Z5857⟩,⟨⟨(R u32 Z1215 32),(R Z7765 u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2269 112),Z3859,(R Z6276 u118 118)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z6753 u10 10) u74 74) u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1606 96),(R u116 (R u113 Z2550 113) 116),Z5455⟩,⟨⟨Z541,Z7087,Z541,Z541⟩,Z1912,(R Z3047 u115 115),Z5704⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7434 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2116,Z3452,(R (R Z5964 u10 10) u74 74)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2327,Z3881,(R Z6384 u118 118)⟩⟩,⟨⟨⟨Z289,Z6839,Z289,Z289⟩,(R u96 Z1654 96),(R (R (R Z2731 u85 85) u118 118) u119 119),Z5486⟩,⟨⟨(R Z612 u74 74),(R (R (R Z7191 u10 10) u74 74) u89 89),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1957,Z3121,Z5746⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z7527 u119 119),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,Z2170,Z3572,Z6062⟩,⟨(R Z1409 u89 89),Z2346,Z5051,Z6540⟩⟩,⟨⟨⟨Z336,Z6891,Z336,Z336⟩,(R Z1762 u66 66),Z2807,Z5557⟩,⟨⟨Z656,(R (R (R Z7246 u10 10) u74 74) u89 89),Z656,Z656⟩,Z2016,Z3226,Z5812⟩,⟨⟨(R u21 Z1101 21),(R Z7702 u89 89),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2226,Z3710,(R (R Z6172 u10 10) u74 74)⟩,⟨Z1485,(R u48 Z2408 48),Z5213,(R Z6612 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z6712,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,(R u32 Z1575 32),(R u112 Z2480 112),Z5310⟩,⟨⟨Z404,(R (R Z7037 u10 10) u74 74),Z404,Z404⟩,(R u116 Z1863 116),Z2996,Z5644⟩,⟨⟨Z737,(R (R (R Z7287 u10 10) u74 74) u119 119),Z737,Z737⟩,(R u112 Z2065 112),Z3341,Z5862⟩,⟨⟨(R u96 Z1229 96),(R Z7771 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2279 112),Z3864,(R Z6308 u89 89)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z6760 u10 10) u74 74) u119 119),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1642 32),(R u113 Z2557 113),Z5460⟩,⟨⟨Z548,(R Z7118 u89 89),Z548,Z548⟩,Z1922,Z3075,Z5709⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7449 u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2131,Z3465,(R Z6012 u118 118)⟩,⟨(R Z1355 u89 89),Z2332,Z4720,Z6398⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6846,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1658 96),Z2754,Z5503⟩,⟨⟨(R Z617 u74 74),(R (R (R Z7204 u10 10) u74 74) u89 89),(R Z617 u74 74),(R Z617 u74 74)⟩,(R Z1971 u118 118),Z3151,Z5750⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),(R Z7535 u119 119),(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,(R Z2184 u74 74),Z3615,(R Z6084 u118 118)⟩,⟨(R u32 Z1432 32),(R u48 Z2364 48),Z5058,(R Z6556 u119 119)⟩⟩,⟨⟨⟨Z346,(R (R Z6907 u10 10) u74 74),Z346,Z346⟩,Z1796,(R u113 Z2921 113),Z5563⟩,⟨⟨Z666,(R (R (R Z7252 u10 10) u74 74) u118 118),Z666,Z666⟩,Z2025,(R Z3262 u119 119),Z5819⟩,⟨⟨Z1138,(R Z7710 u89 89),Z1138,Z1138⟩,Z2231,Z3759,(R (R (R Z6192 u10 10) u74 74) u89 89)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u112 Z2430 112),Z5227,Z6628⟩⟩⟩,⟨⟨⟨⟨Z158,Z6721,Z158,Z158⟩,(R u32 Z1581 32),(R u112 Z2485 112),Z5422⟩,⟨⟨(R u65 Z450 65),(R (R Z7044 u10 10) u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u51 Z3004 51),Z5649⟩,⟨⟨Z761,Z7318,Z761,Z761⟩,(R u112 Z2074 112),Z3394,Z5870⟩,⟨⟨(R u96 Z1238 96),(R Z7778 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2287 112),Z3871,Z6340⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6795 u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1646 96),(R u51 (R u49 Z2589 49) 51),Z5473⟩,⟨⟨Z557,Z7136,Z557,Z557⟩,Z1930,(R u116 Z3086 116),Z5723⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7460,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2136,Z3519,Z6032⟩,⟨(R Z1359 u74 74),Z2338,Z4898,(R Z6504 u89 89)⟩⟩,⟨⟨⟨Z308,(R Z6851 u118 118),Z308,Z308⟩,(R u113 (R u65 Z1705 65) 113),(R u51 Z2792 51),Z5508⟩,⟨⟨Z628,(R (R (R Z7211 u10 10) u74 74) u119 119),Z628,Z628⟩,Z1977,Z3155,Z5792⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z7566,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,Z2193,Z3666,(R (R Z6104 u10 10) u74 74)⟩,⟨(R u96 Z1446 96),(R u112 Z2386 112),Z5144,Z6572⟩⟩,⟨⟨⟨(R Z352 u67 67),Z6932,(R Z352 u67 67),(R Z352 u67 67)⟩,Z1822,(R u113 Z2933 113),Z5581⟩,⟨⟨Z670,(R (R Z7257 u10 10) u74 74),Z670,Z670⟩,(R Z2029 u119 119),(R u48 (R u32 Z3283 32) 48),Z5833⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7739,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2238,Z3763,(R (R Z6202 u10 10) u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),(R u112 Z2434 112),Z5264,Z6644⟩⟩⟩,⟨⟨⟨⟨Z186,Z6734,Z186,Z186⟩,(R u96 Z1602 96),(R u113 Z2509 113),Z5430⟩,⟨⟨Z519,Z7054,Z519,Z519⟩,Z1901,Z3018,Z5679⟩,⟨⟨Z773,(R Z7373 u119 119),Z773,Z773⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3437,Z5950⟩,⟨⟨(R u96 Z1245 96),(R Z7814 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2314,Z3875,Z6364⟩⟩,⟨⟨⟨Z276,(R Z6829 u89 89),Z276,Z276⟩,(R u96 Z1650 96),(R u116 (R Z2677 u115 115) 116),Z5478⟩,⟨⟨(R Z564 u67 67),(R (R Z7179 u10 10) u74 74),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1937,Z3105,Z5731⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z7518 u89 89) u119 119),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z2164,Z3525,Z6044⟩,⟨(R u83 Z1394 83),Z2342,Z4957,(R Z6524 u89 89)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6859 u119 119),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1755,Z2796,Z5540⟩,⟨⟨Z650,(R (R (R Z7238 u10 10) u74 74) u89 89),Z650,Z650⟩,Z2004,Z3181,Z5804⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7696 u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2217,Z3703,(R Z6156 u119 119)⟩,⟨(R u96 Z1458 96),(R u48 Z2402 48),Z5186,Z6592⟩⟩,⟨⟨⟨Z366,Z6951,Z366,Z366⟩,(R u116 Z1847 116),Z2958,Z5585⟩,⟨⟨(R Z697 u10 10),(R (R Z7262 u10 10) u74 74),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u48 Z2044 48),(R u112 (R u96 Z3310 96) 112),Z5848⟩,⟨⟨(R u21 Z1164 21),(R (R Z7759 u118 118) u119 119),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2254 48),Z3823,(R (R Z6224 u10 10) u74 74)⟩,⟨(R u96 Z1547 96),(R u48 Z2457 48),Z5282,(R Z6680 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z6700 u119 119),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,(R u96 Z1559 96),(R u112 Z2475 112),Z5307⟩,⟨⟨Z391,Z6999,Z391,Z391⟩,(R u116 Z1854 116),Z2993,Z5607⟩,⟨⟨(R Z723 u74 74),(R (R Z7270 u10 10) u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u112 Z2058 112),Z3335,Z5858⟩,⟨⟨(R u32 Z1218 32),Z7766,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2273 112),Z3860,(R Z6280 u119 119)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6754 u10 10) u74 74),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1607 96),(R u116 (R u113 Z2551 113) 116),Z5456⟩,⟨⟨Z542,(R Z7091 u119 119),Z542,Z542⟩,Z1918,(R Z3049 u115 115),Z5705⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7435 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2119,Z3456,Z5974⟩,⟨Z1307,Z2328,Z3885,(R Z6388 u119 119)⟩⟩,⟨⟨⟨Z293,Z6840,Z293,Z293⟩,(R u96 Z1655 96),Z2748,Z5487⟩,⟨⟨(R Z613 u74 74),(R (R Z7192 u10 10) u74 74),(R Z613 u74 74),(R Z613 u74 74)⟩,Z1959,(R (R Z3130 u53 53) u57 57),Z5747⟩,⟨⟨Z989,Z7529,Z989,Z989⟩,Z2176,Z3578,Z6064⟩,⟨(R u32 Z1420 32),Z2347,Z5053,Z6544⟩⟩,⟨⟨⟨Z340,(R Z6897 u119 119),Z340,Z340⟩,(R Z1763 u66 66),Z2840,Z5558⟩,⟨⟨Z657,(R (R (R Z7247 u10 10) u74 74) u89 89),Z657,Z657⟩,Z2018,Z3234,Z5813⟩,⟨⟨(R u21 Z1102 21),(R Z7703 u89 89),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2227,Z3733,(R (R Z6176 u10 10) u74 74)⟩,⟨(R u21 Z1486 21),(R u48 Z2411 48),Z5217,(R Z6616 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z6713,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,(R u32 Z1577 32),(R u112 Z2481 112),Z5362⟩,⟨⟨Z405,(R (R Z7039 u10 10) u74 74),Z405,Z405⟩,Z1866,Z2997,Z5645⟩,⟨⟨Z739,(R (R (R Z7288 u10 10) u74 74) u119 119),Z739,Z739⟩,(R u112 Z2067 112),Z3384,Z5864⟩,⟨⟨(R u96 Z1232 96),Z7773,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2281 112),Z3866,Z6320⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6761 u10 10) u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1643 96),(R u113 Z2558 113),Z5461⟩,⟨⟨Z550,Z7129,Z550,Z550⟩,Z1923,(R Z3078 u52 52),Z5713⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7450,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2133,Z3488,(R Z6014 u119 119)⟩,⟨(R (R Z1356 u74 74) u89 89),Z2333,Z4732,Z6400⟩⟩,⟨⟨⟨(R Z298 u66 66),Z6847,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2756 u50 50) u53 53),Z5504⟩,⟨⟨Z618,(R (R Z7205 u10 10) u74 74),Z618,Z618⟩,Z1972,Z3152,Z5751⟩,⟨⟨(R u83 Z1021 83),(R Z7542 u119 119),(R u83 Z1021 83),(R u83 Z1021 83)⟩,(R Z2185 u74 74),Z3658,(R Z6088 u119 119)⟩,⟨(R u96 Z1440 96),(R u112 Z2375 112),Z5072,Z6560⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z6908 u10 10) u74 74),(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R Z1814 u67 67) u115 115),(R u113 Z2924 113),Z5564⟩,⟨⟨Z667,(R (R (R Z7253 u10 10) u74 74) u119 119),Z667,Z667⟩,(R Z2026 u119 119),Z3264,Z5830⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z7723 u89 89) u118 118) u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2232,Z3760,(R (R Z6194 u10 10) u74 74)⟩,⟨(R (R Z1514 u85 85) u89 89),(R u112 Z2431 112),Z5236,(R Z6636 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6722,Z159,Z159⟩,(R u32 Z1582 32),(R u112 Z2487 112),Z5423⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R (R Z7049 u10 10) u74 74) u119 119),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3005,Z5652⟩,⟨⟨Z764,(R Z7358 u119 119),Z764,Z764⟩,(R u112 Z2076 112),Z3395,Z5871⟩,⟨⟨(R u96 Z1241 96),Z7779,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2295,Z3872,Z6344⟩⟩,⟨⟨⟨Z247,Z6796,Z247,Z247⟩,(R u96 Z1647 96),(R u116 Z2670 116),Z5475⟩,⟨⟨(R Z560 u67 67),Z7138,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1931,(R u116 Z3092 116),Z5727⟩,⟨⟨Z920,(R Z7512 u89 89),Z920,Z920⟩,Z2144,Z3521,(R (R Z6034 u10 10) u74 74)⟩,⟨Z1360,Z2339,Z4900,(R Z6508 u89 89)⟩⟩,⟨⟨⟨Z309,(R Z6852 u119 119),Z309,Z309⟩,Z1712,(R u51 Z2793 51),Z5534⟩,⟨⟨Z634,(R (R Z7212 u10 10) u74 74),Z634,Z634⟩,Z1989,Z3156,Z5793⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),(R Z7688 u89 89),(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,Z2203,Z3668,Z6108⟩,⟨(R u96 Z1450 96),(R u112 Z2387 112),Z5147,(R Z6584 u118 118)⟩⟩,⟨⟨⟨Z353,Z6937,Z353,Z353⟩,(R Z1843 u52 52),(R u113 Z2936 113),Z5582⟩,⟨⟨Z671,(R (R Z7258 u10 10) u74 74),Z671,Z671⟩,(R u48 Z2035 48),(R u112 (R u96 Z3300 96) 112),Z5834⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7744 u119 119),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,Z2239,Z3810,(R (R Z6208 u10 10) u74 74)⟩,⟨(R u32 Z1532 32),(R u112 Z2435 112),Z5266,Z6648⟩⟩⟩,⟨⟨⟨⟨Z187,Z6738,Z187,Z187⟩,(R u96 Z1603 96),(R u113 Z2515 113),Z5432⟩,⟨⟨Z522,Z7058,Z522,Z522⟩,Z1905,Z3035,Z5686⟩,⟨⟨Z774,Z7375,Z774,Z774⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3446,Z5954⟩,⟨⟨(R u96 Z1247 96),(R Z7829 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2315,Z3876,Z6368⟩⟩,⟨⟨⟨Z277,(R Z6830 u89 89),Z277,Z277⟩,(R u96 Z1651 96),(R u116 (R Z2678 u115 115) 116),Z5479⟩,⟨⟨Z574,(R (R (R Z7184 u10 10) u74 74) u119 119),Z574,Z574⟩,Z1951,Z3108,Z5736⟩,⟨⟨(R u83 Z967 83),Z7522,(R u83 Z967 83),(R u83 Z967 83)⟩,Z2165,Z3559,Z6046⟩,⟨(R u83 Z1395 83),Z2343,Z4980,(R Z6528 u89 89)⟩⟩,⟨⟨⟨Z329,(R Z6865 u119 119),Z329,Z329⟩,Z1759,Z2797,Z5541⟩,⟨⟨Z651,(R (R (R Z7239 u10 10) u74 74) u89 89),Z651,Z651⟩,Z2007,Z3184,Z5807⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7697 u89 89),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2218,Z3704,Z6160⟩,⟨Z1466,(R u48 Z2403 48),Z5189,Z6596⟩⟩,⟨⟨⟨Z377,Z6957,Z377,Z377⟩,Z1848,Z2959,Z5586⟩,⟨⟨Z705,(R (R Z7263 u10 10) u74 74),Z705,Z705⟩,(R u48 Z2045 48),Z3324,Z5849⟩,⟨⟨(R u83 Z1180 83),(R Z7761 u118 118),(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R u48 Z2255 48),Z3828,(R (R Z6228 u10 10) u74 74)⟩,⟨(R u96 Z1548 96),(R u48 Z2471 48),Z5283,(R Z6684 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16460 ok16460)
