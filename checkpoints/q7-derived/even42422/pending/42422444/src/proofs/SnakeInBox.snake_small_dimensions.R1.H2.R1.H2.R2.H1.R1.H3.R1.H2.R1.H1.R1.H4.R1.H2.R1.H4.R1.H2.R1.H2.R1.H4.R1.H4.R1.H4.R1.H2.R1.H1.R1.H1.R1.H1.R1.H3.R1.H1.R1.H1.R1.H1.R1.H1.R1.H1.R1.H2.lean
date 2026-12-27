import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22236 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 756688308335345688) (lf 1204359) (lf 1204359)) (node (lf 64325255864371) (lf 78072707710990) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901719) (lf 127550328487972) (lf 8120901719) (lf 8120901719)) (lf 3293515)) (node (node (lf 7600842271574514024582) (lf 10804871188) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 137451705696443) (lf 84664811470868) (lf 137451705696443) (lf 137451705696443)) (node (lf 66528037642313) (lf 1126008766681628710) (lf 66528037642313) (lf 66528037642313)) (lf 734172510832263184)) (node (node (lf 120409073901723) (lf 135247849226248) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 1126034055449444372) (lf 1630279) (lf 1630279)) (node (lf 134706416484532) (lf 1107994367903711282) (lf 134706416484532) (lf 134706416484532)) (lf 783718705078321192)) (node (node (lf 12349472937) (lf 127550731649032) (lf 12349472937) (lf 12349472937)) (node (lf 113813078204559) (lf 84664945770522) (lf 113813078204559) (lf 113813078204559)) (lf 3375385) (lf 981886984287633466))) (node (node (node (lf 565285) (lf 7379517368183718068248) (lf 565285) (lf 565285)) (node (lf 31339772698647) (lf 78068144439310) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 1044942872669356068) (lf 51133398278219) (lf 51133398278219)) (lf 3408225)) (node (node (lf 46731190542357) (lf 8657453092) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548469) (lf 7382269972) (lf 1548469) (lf 1548469)) (node (lf 7315742763) (lf 1126034055449444390) (lf 7315742763) (lf 7315742763)) (lf 734173610880778264)) (node (node (lf 103364831715468) (lf 1125984577425457160) (lf 103364831715468) (lf 103364831715468)) (node (lf 1646665) (lf 1107967979624366102) (lf 1646665) (lf 1646665)) (node (lf 66528440393833) (lf 8560181070686570725444) (lf 66528440393833) (lf 66528440393833)) (lf 819749701120606252)) (node (node (lf 59926403964965) (lf 1062926485121302540) (lf 59926403964965) (lf 59926403964965)) (node (lf 185823237144659) (lf 1098962979258679322) (lf 185823237144659) (lf 185823237144659)) (lf 3490079) (lf 112161125810252))) (node (node (node (lf 13624270987) (lf 7896134288639582126104) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 78068681359374) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 1126015363751493668) (lf 6241869909) (lf 6241869909)) (lf 3211631)) (node (node (lf 118208171548823) (lf 1098993765584617505) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 107756703268884) (lf 12819325103) (lf 12819325103)) (node (lf 16175177933) (lf 909835981346619434) (lf 16175177933) (lf 16175177933)) (lf 981874339165716504)) (node (node (lf 855771900802187406) (lf 108856349081608) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1486246157188972619) (lf 891795194289405974) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16779149500) (lf 1044943972583931974) (lf 16779149500) (lf 16779149500)) (lf 927837191689322542)) (node (node (lf 61026049810447) (lf 909804095509135372) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632852) (lf 1062934181702942746) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3457327) (lf 131952335061104))) (node (node (node (lf 918828892453707914) (lf 7822257256844736544822) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416524441) (lf 909805197436993550) (lf 12416524441) (lf 12416524441)) (node (lf 106390194915959185433296928) (lf 108856349179942) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3449251)) (node (node (lf 972878685320454294) (lf 882783596853706760) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548449) (lf 137447141163028) (lf 1548449) (lf 1548449)) (node (lf 111225898279995991730552880) (lf 135247849963562) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 89620667678748)) (node (node (lf 161631296618535) (lf 111055640870920) (lf 161631296618535) (lf 161631296618535)) (node (lf 130305886871749) (lf 8707745990788493377558) (lf 130305886871749) (lf 130305886871749)) (node (lf 3350935) (lf 1126027458379628648) (lf 3350935) (lf 3350935)) (lf 98966986276916)) (node (node (lf 7583703081) (lf 909804095509184524) (lf 7583703081) (lf 7583703081)) (node (lf 65426780905495) (lf 2818883620) (lf 65426780905495) (lf 65426780905495)) (lf 3408193) (lf 7600770210677578252312)))) (node (node (node (node (lf 1335443) (lf 6862972505321892069400) (lf 1335443) (lf 1335443)) (node (lf 64324987412517) (lf 675618012249899022) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 137447141097508) (lf 5973385241) (lf 5973385241)) (lf 3195219)) (node (node (lf 82209907429036952849072140) (lf 111061479538708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 84669777526804) (lf 4094124085) (lf 4094124085)) (node (lf 1621361844068098120) (lf 1126010965704917030) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 783715955024183312)) (node (node (lf 8043618171440365453450) (lf 82466727706632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 179226167279687) (lf 693636813369327638) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528440148023) (lf 1062964968028782642) (lf 66528440148023) (lf 66528440148023)) (lf 837761900606865448)) (node (node (lf 127555698294953) (lf 134148204118024) (lf 127555698294953) (lf 127555698294953)) (node (lf 13893157006) (lf 891797393312612378) (lf 13893157006) (lf 13893157006)) (lf 3490073) (lf 918844286085726280))) (node (node (node (lf 108861718642823) (lf 7896026202248525037592) (lf 108861718642823) (lf 108861718642823)) (node (lf 30239992635415) (lf 1044913185855143950) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 945864778902454308) (lf 67626072694811) (lf 67626072694811)) (lf 3514795)) (node (node (lf 5704491029) (lf 108856349065249) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 2818883604) (lf 1564735) (lf 1564735)) (node (lf 8255266891) (lf 115454224252970) (lf 8255266891) (lf 8255266891)) (lf 878296495538143256)) (node (node (lf 52228882882575) (lf 107756703219720) (lf 52228882882575) (lf 52228882882575)) (node (lf 57729259970569) (lf 882787994900414486) (lf 57729259970569) (lf 57729259970569)) (node (lf 113643749955258445145505848) (lf 9076743947946906239044) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 927836092177694764)) (node (node (lf 59926403915789) (lf 675616912335618060) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056162730178) (lf 882790193923702810) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3227943) (lf 1080977171206242382))) (node (node (node (lf 24740957921293) (lf 6862945487022662680606) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639543) (lf 78072707891214) (lf 8120639543) (lf 8120639543)) (node (lf 6241755165) (lf 129749754937380) (lf 6241755165) (lf 6241755165)) (lf 3457393)) (node (node (lf 7895918115861830975622) (lf 76968632614920) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 7382319124) (lf 12819226783) (lf 12819226783)) (node (lf 1080994218401956012) (lf 1044946171204288554) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 756694358065217564)) (node (node (lf 270361) (lf 7382286344) (lf 270361) (lf 270361)) (node (lf 120410416439435) (lf 82470754402326) (lf 120410416439435) (lf 120410416439435)) (node (lf 69826975227967) (lf 9076743951245441122378) (lf 69826975227967) (lf 69826975227967)) (lf 1080959579020197934)) (node (node (lf 12752126127) (lf 76973196214284) (lf 12752126127) (lf 12752126127)) (node (lf 134704470319301) (lf 9076680874462378754074) (lf 134704470319301) (lf 134704470319301)) (lf 3309875) (lf 6198808653873847435288))) (node (node (node (lf 43432789811215) (lf 10804690952) (lf 43432789811215) (lf 43432789811215)) (node (lf 33539064422427) (lf 1107963581578461198) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 7382384678) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 50029859676187) (lf 84664140333064) (lf 50029859676187) (lf 50029859676187)) (node (lf 855787295642878112) (lf 1107993268392067092) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16175136944) (lf 909834881834975282) (lf 16175136944) (lf 16175136944)) (lf 810737553727979550)) (node (node (lf 26940786663461) (lf 135247849472008) (lf 26940786663461) (lf 26940786663461)) (node (lf 129756131049668) (lf 9076689879462610255894) (lf 129756131049668) (lf 129756131049668)) (lf 3514795) (lf 927841589735833654)) (node (node (lf 11879702673) (lf 1107962482066341900) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 111055640772644) (lf 119311441748119) (lf 119311441748119)) (lf 3522881) (lf 711652312061558808)))) (node (node (node (node (lf 172041) (lf 7822203197156533583896) (lf 172041) (lf 172041)) (node (lf 93091568025198314593337364) (lf 693632410356760590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384981) (lf 115454224252964) (lf 14564384981) (lf 14564384981)) (lf 3342675)) (node (node (lf 87970662170764) (lf 134149076582420) (lf 87970662170764) (lf 87970662170764)) (node (lf 4094074909) (lf 2818867220) (lf 4094074909) (lf 4094074909)) (node (lf 132506789159081) (lf 127550731649062) (lf 132506789159081) (lf 132506789159081)) (lf 900809545336029200)) (node (node (lf 85835946946058649289785356) (lf 84664811470856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 82466190950422) (lf 113812943986823) (lf 113812943986823)) (node (lf 1684412239320891446) (lf 127550731649074) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 954855490918711336)) (node (node (lf 1342130966160048171) (lf 639588116256112652) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436465169) (lf 84669777608730) (lf 5436465169) (lf 5436465169)) (lf 3391773) (lf 963880282359513160))) (node (node (node (lf 22541666230281) (lf 7600896311467144855576) (lf 22541666230281) (lf 22541666230281)) (node (lf 65425170161703) (lf 882783596853903374) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410684874907) (lf 1098987168514752548) (lf 120410684874907) (lf 120410684874907)) (lf 3228003)) (node (node (lf 30238650343447) (lf 135247849357345) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 111055640772628) (lf 8523341883) (lf 8523341883)) (node (lf 15906726091) (lf 134148203626538) (lf 15906726091) (lf 15906726091)) (lf 819744752580083736)) (node (node (lf 86441664369572614550765582) (lf 127550328438792) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128106595147973) (lf 1044917583901671446) (lf 128106595147973) (lf 128106595147973)) (node (lf 1702428286225432634) (lf 1107993268392411204) (lf 1702428286225432634) (lf 1702428286225432634)) (lf 1080958479508570156)) (node (node (lf 129754184654988) (lf 693631311784656908) (lf 129754184654988) (lf 129754184654988)) (node (lf 8929206034056095482002) (lf 1044919782924959770) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3522857) (lf 981901277938794580))) (node (node (node (lf 112710479093899) (lf 7896017198347805163550) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825541145) (lf 909805195020877838) (lf 3825541145) (lf 3825541145)) (node (lf 6376087583) (lf 135247849963556) (lf 6376087583) (lf 6376087583)) (lf 3178869)) (node (node (lf 13745439023113) (lf 1062926485121237000) (lf 13745439023113) (lf 13745439023113)) (node (lf 499761) (lf 108856349179924) (lf 499761) (lf 499761)) (node (lf 61030076637231) (lf 1098993765584617514) (lf 61030076637231) (lf 61030076637231)) (lf 819744752848519196)) (node (node (lf 1319065) (lf 3355787272) (lf 1319065) (lf 1319065)) (node (lf 8634058124478159274122) (lf 891795194289471510) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 115457138711701987074490430) (lf 9224480033421971603530) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 837768497676632116)) (node (node (lf 1450033) (lf 76969169698828) (lf 1450033) (lf 1450033)) (node (lf 134154915848388) (lf 9224263834251578359834) (lf 134154915848388) (lf 134154915848388)) (lf 3424565) (lf 6198817661073102192664))) (node (node (node (lf 1216014783430770703) (lf 675616918576742412) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 67623924949035) (lf 82466190835732) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 107759522054182) (lf 1925283) (lf 1925283)) (lf 3342715)) (node (node (lf 1270064576834289691) (lf 3355607048) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1728707) (lf 111058056986644) (lf 1728707) (lf 1728707)) (node (lf 16846348531) (lf 107759522054194) (lf 16846348531) (lf 16846348531)) (lf 900809546275553310)) (node (node (lf 26940786663433) (lf 107759522054152) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 9224281846451064619030) (lf 1695823) (lf 1695823)) (lf 3293455) (lf 1080963977066709046)) (node (node (lf 16174686381) (lf 8707754992490189996044) (lf 16174686381) (lf 16174686381)) (node (lf 135804116164807) (lf 7382286372) (lf 135804116164807) (lf 135804116164807)) (lf 3293511) (lf 6715371531134182948888)))) (node (node (node (node (lf 303117) (lf 6715425574329711493144) (lf 303117) (lf 303117)) (node (lf 16376070325) (lf 693632415322816526) (lf 16376070325) (lf 16376070325)) (node (lf 14564368537) (lf 135247849472036) (lf 14564368537) (lf 14564368537)) (lf 3359067)) (node (node (lf 10403111059) (lf 2550431777) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 111055640756244) (lf 12685107357) (lf 12685107357)) (node (lf 128108541313192) (lf 1126029657402867750) (lf 128108541313192) (lf 128108541313192)) (lf 963859940119330832)) (node (node (lf 85837127663781805736230924) (lf 882790193923571720) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 945838390623109142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805928128694) (lf 134148204118066) (lf 135805928128694) (lf 135805928128694)) (lf 92369916461096)) (node (node (lf 26941055131685) (lf 76968364245004) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416017) (lf 891797393312628762) (lf 5436416017) (lf 5436416017)) (lf 3359007) (lf 927853684363739212))) (node (node (node (lf 9597722763) (lf 7896107267041817853976) (lf 9597722763) (lf 9597722763)) (node (lf 104465954168982) (lf 78072707858446) (lf 104465954168982) (lf 104465954168982)) (node (lf 120410617757850) (lf 1126010965704917028) (lf 120410617757850) (lf 120410617757850)) (lf 3211625)) (node (node (lf 1252030385236410391) (lf 1098986069003108385) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228243487) (lf 134148203528212) (lf 4228243487) (lf 4228243487)) (node (lf 1639371844329750604) (lf 1062957271447273514) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 900827138058944536)) (node (node (lf 105014031999119) (lf 135247849357320) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663051) (lf 1107967979624382486) (lf 1663051) (lf 1663051)) (node (lf 16846332141) (lf 8560235114981610897478) (lf 16846332141) (lf 16846332141)) (lf 819750800632234030)) (node (node (lf 34637770743847) (lf 76968632811532) (lf 34637770743847) (lf 34637770743847)) (node (lf 46734814781461) (lf 1125984577425588250) (lf 46734814781461) (lf 46734814781461)) (lf 3260715) (lf 981902377450422358))) (node (node (node (lf 112711552966797) (lf 900812292504485928) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 7305793436785970806798) (lf 12416639145) (lf 12416639145)) (node (lf 8523604047) (lf 107756703268902) (lf 8523604047) (lf 8523604047)) (lf 3277175)) (node (node (lf 119309428007063) (lf 78067741605896) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564849) (lf 129749620244500) (lf 1564849) (lf 1564849)) (node (lf 13503584176538449985582) (lf 1126027458379579434) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 927831143905607708)) (node (node (lf 3557105701) (lf 7382319112) (lf 3557105701) (lf 3557105701)) (node (lf 59929625469003) (lf 1098960780235522070) (lf 59929625469003) (lf 59929625469003)) (node (lf 3187075) (lf 9076897078030818508882) (lf 3187075) (lf 3187075)) (lf 954862087988478004)) (node (node (lf 3288703017) (lf 1107962482066243596) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003847) (lf 9224434971037418749978) (lf 65426781003847) (lf 65426781003847)) (lf 3506491) (lf 6715326495137909162008))) (node (node (node (lf 113811198828687) (lf 78073983025166) (lf 113811198828687) (lf 113811198828687)) (node (lf 94905178124558541550600218) (lf 945838390622994452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 945864778902454310) (lf 16577798375) (lf 16577798375)) (lf 3441023)) (node (node (lf 120407194837147) (lf 115454224007176) (lf 120407194837147) (lf 120407194837147)) (node (lf 954875284611965122) (lf 1108013059601661972) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66528305913909) (lf 945864778902454322) (lf 66528305913909) (lf 66528305913909)) (lf 981874339568369694)) (node (node (lf 57727112224777) (lf 1044946171204288520) (lf 57727112224777) (lf 57727112224777)) (node (lf 61029271330891) (lf 1107967979624972310) (lf 61029271330891) (lf 61029271330891)) (lf 3490065) (lf 918836589504331834)) (node (node (lf 32439284441139) (lf 78067741655054) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108003719927611542) (lf 3355787300) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3539273) (lf 7600815246673852039192))))) (node (node (node (node (node (lf 1335431) (lf 756688308737998872) (lf 1335431) (lf 1335431)) (node (lf 33538661834789) (lf 1098956382188765198) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401625) (lf 7382319140) (lf 5973401625) (lf 5973401625)) (lf 3391821)) (node (node (lf 1187857) (lf 8657453076) (lf 1187857) (lf 1187857)) (node (lf 137451571470490) (lf 84664945688596) (lf 137451571470490) (lf 137451571470490)) (node (lf 66528037642281) (lf 945866977925742630) (lf 66528037642281) (lf 66528037642281)) (lf 734173610343907344)) (node (node (lf 6862900449933387776138) (lf 137447140917256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 47834058006599) (lf 693636808403271702) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023543) (lf 1126008766681628722) (lf 2023543) (lf 2023543)) (lf 878297596123529256)) (node (node (lf 127555698294953) (lf 1099005860212703240) (lf 127555698294953) (lf 127555698294953)) (node (lf 13893189830) (lf 84665214205978) (lf 13893189830) (lf 13893189830)) (lf 3408153) (lf 1080966176089964602))) (node (node (node (lf 10134610055) (lf 7527091320773662916632) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508519) (lf 78068681310222) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232909905995) (lf 107759522054180) (lf 52232909905995) (lf 52232909905995)) (lf 3440993)) (node (node (lf 3556974613) (lf 107756703219745) (lf 3556974613) (lf 3556974613)) (node (lf 12684992669) (lf 134148203511828) (lf 12684992669) (lf 12684992669)) (node (lf 8255299691) (lf 1126035154961088550) (lf 8255299691) (lf 8255299691)) (lf 756694357796782104)) (node (node (lf 1302559) (lf 2550431752) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 1125982378402283542) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528440295513) (lf 8707755023276515573828) (lf 66528440295513) (lf 66528440295513)) (lf 837764099630121004)) (node (node (lf 59927477723179) (lf 76973196083212) (lf 59927477723179) (lf 59927477723179)) (node (lf 185823505580115) (lf 1107970178647638042) (lf 185823505580115) (lf 185823505580115)) (lf 3522847) (lf 954876381639639118))) (node (node (node (lf 13624369291) (lf 7896161310237346398232) (lf 13624369291) (lf 13624369291)) (node (lf 3825655861) (lf 882783596853936142) (lf 3825655861) (lf 3825655861)) (node (lf 6241869901) (lf 127550731649060) (lf 6241869901) (lf 6241869901)) (lf 3244399)) (node (node (lf 118209782161559) (lf 76967156219912) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 115454224187412) (lf 12819325087) (lf 12819325087)) (node (lf 16175177901) (lf 1062958370958917674) (lf 16175177901) (lf 16175177901)) (lf 1080953530968047640)) (node (node (lf 855771900802154638) (lf 111055640772616) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 120410416455883) (lf 909809593067323414) (lf 120410416455883) (lf 120410416455883)) (node (lf 16376496316) (lf 1107994367904038982) (lf 16376496316) (lf 16376496316)) (lf 954858789453594670)) (node (node (lf 61026049777679) (lf 945832893064970252) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400518164) (lf 84669777723418) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3162419) (lf 131952335110256))) (node (node (node (lf 918828892453732493) (lf 954863185017077814) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 833265998702641304) (lf 9002956941965119864846) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1769632) (lf 115454224252966) (lf 1769632) (lf 1769632)) (lf 3473785)) (node (node (lf 118759605141657) (lf 1044913185854963720) (lf 118759605141657) (lf 118759605141657)) (node (lf 1515697) (lf 891820483057057812) (lf 1515697) (lf 1515697)) (node (lf 111225898279994892218925104) (lf 137447141654570) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 756694358199435294)) (node (node (lf 161631833489447) (lf 127550328553480) (lf 161631833489447) (lf 161631833489447)) (node (lf 112713566560397) (lf 9002893895968383074326) (lf 112713566560397) (lf 112713566560397)) (node (lf 3416479) (lf 1108019656671527022) (lf 3416479) (lf 3416479)) (lf 837769597188259894)) (node (node (lf 7583703057) (lf 1107962482066276364) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151126) (lf 3355754532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440961) (lf 7822131139562495524888)))) (node (node (node (node (lf 1597587) (lf 7379481339386699038744) (lf 1597587) (lf 1597587)) (node (lf 64324987412501) (lf 7231799294908138962958) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 107756703334436) (lf 8120901705) (lf 8120901705)) (lf 3227987)) (node (node (lf 82209907429036952849072136) (lf 115454224113684) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 1107970178647539732) (lf 4094124077) (lf 4094124077)) (node (lf 1621361844068098088) (lf 1098993765584617510) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 810737552788455440)) (node (node (lf 8043618172539877081226) (lf 891795194289242120) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 179226167328839) (lf 9076491721079005593622) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826975031351) (lf 115456103563314) (lf 69826975031351) (lf 69826975031351)) (lf 900812295390167080)) (node (node (lf 32438747504683) (lf 1126035154961088520) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813011087502) (lf 909811792090529818) (lf 113813011087502) (lf 113813011087502)) (lf 3522841) (lf 918844288233209928))) (node (node (node (lf 1677860873) (lf 8043600154838469885976) (lf 1677860873) (lf 1677860873)) (node (lf 65424633258023) (lf 78072707842062) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072629275) (lf 1044943972181000228) (lf 67626072629275) (lf 67626072629275)) (lf 3539297)) (node (node (lf 46732801187861) (lf 108860308766756) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341815) (lf 3355754516) (lf 4228341815) (lf 4228341815)) (node (lf 8255266859) (lf 127550328553514) (lf 8255266859) (lf 8255266859)) (lf 783715955561054232)) (node (node (lf 86440483642843358226989070) (lf 108856349065224) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 99135164195684672269221896) (lf 891795194289373206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 113643749955257345633878072) (lf 1044942873072304196) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 954857689941966892)) (node (node (lf 90673421238059478307602444) (lf 9076473701182937939980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8043744303020015894674) (lf 891797393312661530) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260711) (lf 113260637388878))) (node (node (node (lf 42333143965709) (lf 7379454321087469649950) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639465) (lf 1098956382188945422) (lf 3825639465) (lf 3825639465)) (node (lf 6376087639) (lf 1108015258624950308) (lf 6376087639) (lf 6376087639)) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 76969169485832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 860289795624386718) (lf 134148203560980) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69826572574799) (lf 1062960569982205994) (lf 69826572574799) (lf 69826572574799)) (lf 774708756574732316)) (node (node (lf 270353) (lf 134148203528200) (lf 270353) (lf 270353)) (node (lf 8043708269824413548682) (lf 1098960780235456534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 115457138711704186634747966) (lf 1062960570116702282) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 95668451344430)) (node (node (lf 11812593806) (lf 1098955282677268492) (lf 11812593806) (lf 11812593806)) (node (lf 134704738771141) (lf 7453376403172240179226) (lf 134704738771141) (lf 134704738771141)) (lf 3326259) (lf 6420169582758764707864))) (node (node (node (lf 43433863553039) (lf 10804822024) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624059232299) (lf 1125977980356378638) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 135247849472038) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 50031738724379) (lf 2416082952) (lf 50031738724379) (lf 50031738724379)) (node (lf 1614019) (lf 108859033698324) (lf 1614019) (lf 1614019)) (node (lf 132506990739632) (lf 945863679390810162) (lf 132506990739632) (lf 132506990739632)) (lf 819744752982736926)) (node (node (lf 31338833174565) (lf 137447141163016) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713499443340) (lf 9224263832052555104278) (lf 112713499443340) (lf 112713499443340)) (lf 3547567) (lf 954863187500105782)) (node (node (lf 16174686383) (lf 1125976880844259340) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 115454224154660) (lf 135804250415303) (lf 135804250415303)) (lf 3547567) (lf 711652312464211992)))) (node (node (node (node (lf 303113) (lf 7895990173451506008088) (lf 303113) (lf 303113)) (node (lf 93091568025198314593222676) (lf 693632410490978318) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384969) (lf 127550328553508) (lf 14564384969) (lf 14564384969)) (lf 3391829)) (node (node (lf 792721505079378060) (lf 1044917583901630486) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4094009373) (lf 3355738132) (lf 4094009373) (lf 4094009373)) (node (lf 131957033582792) (lf 1108013059601661990) (lf 131957033582792) (lf 131957033582792)) (lf 918823943845543952)) (node (node (lf 85837127537679366701088780) (lf 84664945688584) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118210990497927) (lf 82466727821334) (lf 118210990497927) (lf 118210990497927)) (node (lf 1684415537855774774) (lf 1099005860212703282) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 963862690173468712)) (node (node (lf 1342130966965354539) (lf 639588120282644492) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5436448841) (lf 1125984577425539098) (lf 5436448841) (lf 5436448841)) (lf 3440925) (lf 1080973872671359048))) (node (node (node (lf 40133852274697) (lf 7896044216647034552344) (lf 40133852274697) (lf 40133852274697)) (node (lf 65425170161687) (lf 891790796242862094) (lf 65425170161687) (lf 65425170161687)) (node (lf 138003407855771) (lf 1107994367903711268) (lf 138003407855771) (lf 138003407855771)) (lf 3260771)) (node (node (lf 47830836387863) (lf 108860308766758) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 115454224154644) (lf 4228309039) (lf 4228309039)) (node (lf 16846250187) (lf 135247849472042) (lf 16846250187) (lf 16846250187)) (lf 837759151089598488)) (node (node (lf 87421577519247) (lf 129749620129800) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107668906183) (lf 1062931982679588886) (lf 128107668906183) (lf 128107668906183)) (node (lf 13946306040904549089338) (lf 9224480030123436720196) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 94568939716652)) (node (node (lf 129754989961356) (lf 9076491715581447454732) (lf 129754989961356) (lf 129754989961356)) (node (lf 1744981) (lf 1062934181702877210) (lf 1744981) (lf 1744981)) (lf 3162411) (lf 1080980469741125716))) (node (node (node (lf 95118293082253) (lf 7379517376979811090472) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 1062927584633176078) (lf 8120639529) (lf 8120639529)) (node (lf 6376054863) (lf 137447141654564) (lf 6376054863) (lf 6376054863)) (lf 3277173)) (node (node (lf 84628054252200188107210772) (lf 76973196017672) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 111055640870932) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69826438094895) (lf 1126015363751493674) (lf 69826438094895) (lf 69826438094895)) (lf 837759151358033948)) (node (node (lf 1319057) (lf 107756703268872) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 945838390623223830) (lf 1679437) (lf 1679437)) (node (lf 1056895) (lf 1044950569653698642) (lf 1056895) (lf 1056895)) (lf 900818892459933748)) (node (node (lf 3288719405) (lf 882782497342275596) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 9076707896060143026202) (lf 1761367) (lf 1761367)) (lf 3359031) (lf 6346391613663047041048))) (node (node (node (lf 96217938927759) (lf 76968230133772) (lf 96217938927759) (lf 96217938927759)) (node (lf 67623924949019) (lf 82466727706644) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990819) (lf 1098986069003108390) (lf 1990819) (lf 1990819)) (lf 3416479)) (node (node (lf 87421711769747) (lf 107756703088648) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 1098993765584617492) (lf 1613893) (lf 1613893)) (node (lf 16577880275) (lf 1098986069003108402) (lf 16577880275) (lf 16577880275)) (lf 927831144039825438)) (node (node (lf 57727649128487) (lf 1044943972181000200) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806795) (lf 9002956946363166375958) (lf 61028331806795) (lf 61028331806795)) (lf 3375377) (lf 100066497855542)) (node (node (lf 11879653521) (lf 9076842996352382992396) (lf 11879653521) (lf 11879653521)) (node (lf 118211661586583) (lf 134148203528228) (lf 118211661586583) (lf 118211661586583)) (lf 3342663) (lf 6862945483724127797272)))) (node (node (node (node (lf 565261) (lf 7379508360984463310872) (lf 565261) (lf 565261)) (node (lf 16376103093) (lf 9076491716680959082510) (lf 16376103093) (lf 16376103093)) (node (lf 14564270233) (lf 137447141163044) (lf 14564270233) (lf 14564270233)) (lf 3391835)) (node (node (lf 14161207443) (lf 10804838436) (lf 14161207443) (lf 14161207443)) (node (lf 1548475) (lf 115454224138260) (lf 1548475) (lf 1548475)) (node (lf 7449976939) (lf 135247849963558) (lf 7449976939) (lf 7449976939)) (lf 89619862323216)) (node (node (lf 87971467575436) (lf 909811792090447880) (lf 87971467575436) (lf 87971467575436)) (node (lf 8486430125394151096454) (lf 1044917583901655062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1112522164304265398) (lf 135247849963570) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 92369916510248)) (node (node (lf 59926672416811) (lf 76968632680460) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965201) (lf 909811792090546202) (lf 7583965201) (lf 7583965201)) (lf 3408159) (lf 954875282128011340))) (node (node (node (lf 10403029131) (lf 8043681219631762702360) (lf 10403029131) (lf 10403029131)) (node (lf 135252682408119) (lf 1098956382188912654) (lf 135252682408119) (lf 135252682408119)) (node (lf 137453652033690) (lf 115456103563300) (lf 137453652033690) (lf 137453652033690)) (lf 3342697)) (node (node (lf 1252047979033067543) (lf 1107993268392067105) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341871) (lf 135247849373716) (lf 8523341871) (lf 8523341871)) (node (lf 1639371844329750572) (lf 107759522054186) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 918823944382414872)) (node (node (lf 7010483411371519295630) (lf 137447141048328) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 50033081294923) (lf 1125982378402299926) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846332093) (lf 9076743949046417866822) (lf 16846332093) (lf 16846332093)) (lf 837765199141748782)) (node (node (lf 25841409253391) (lf 76969169682444) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 882790193923768346) (lf 64327135158293) (lf 64327135158293)) (lf 3309867) (lf 1080981569252753494))) (node (node (node (lf 774704907479523466) (lf 92367433433128) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416639129) (lf 8560172033800502018062) (lf 12416639129) (lf 12416639129)) (node (lf 6375989279) (lf 108856349114406) (lf 6375989279) (lf 6375989279)) (lf 3375481)) (node (node (lf 101165808427158) (lf 78067875823624) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564833) (lf 7382384660) (lf 1564833) (lf 1564833)) (node (lf 1974385) (lf 129749754937386) (lf 1974385) (lf 1974385)) (lf 954852741669879836)) (node (node (lf 1315079681447624741) (lf 135247849406472) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59928551710733) (lf 1107967979624480790) (lf 59928551710733) (lf 59928551710733)) (node (lf 3219847) (lf 9224480037820018114642) (lf 3219847) (lf 3219847)) (lf 963869287243235380)) (node (node (lf 3288702993) (lf 76969169731596) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 1098962979259269146) (lf 47834326425623) (lf 47834326425623)) (lf 3522875) (lf 6862900447727854010392))) (node (node (node (lf 6420178585566483398790) (lf 1098956383061966862) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 138001394393243) (lf 82470754238484) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638257863) (lf 1044943972181000230) (lf 15638257863) (lf 15638257863)) (lf 3506559)) (node (node (lf 120407060603027) (lf 127550328307720) (lf 120407060603027) (lf 120407060603027)) (node (lf 112163609419970) (lf 134148204118036) (lf 112163609419970) (lf 112163609419970)) (node (lf 1675405039931916340) (lf 1044943972181000242) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 89620801847326)) (node (node (lf 57727649128457) (lf 1044950569250865160) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197556239) (lf 1125982378402889750) (lf 61028197556239) (lf 61028197556239)) (lf 3522833) (lf 927843788759089210)) (node (node (lf 168228903354419) (lf 78068144308238) (lf 168228903354419) (lf 168228903354419)) (node (lf 1777753) (lf 108856349114404) (lf 1777753) (lf 1777753)) (lf 3195211) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 1204363) (lf 6641611576436974796824) (lf 1204363) (lf 1204363)) (node (lf 64325524299827) (lf 675618011847245838) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973385289) (lf 134148203560996) (lf 5973385289) (lf 5973385289)) (lf 3457357)) (node (node (lf 26939175854089) (lf 107756703195156) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451705688218) (lf 84665750994964) (lf 137451705688218) (lf 137451705688218)) (node (lf 62129453998121) (lf 111058056986662) (lf 62129453998121) (lf 62129453998121)) (lf 756694357259911184)) (node (node (lf 8043492070650799079562) (lf 82465788182536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1468220762757857351) (lf 693636808537489430) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69827109511255) (lf 111058056986674) (lf 69827109511255) (lf 69827109511255)) (lf 810740302842593320)) (node (node (lf 15570698409) (lf 1108013059601661960) (lf 15570698409) (lf 15570698409)) (node (lf 113813011087502) (lf 84665751076890) (lf 113813011087502) (lf 113813011087502)) (lf 3424537) (lf 102265521111098))) (node (node (node (lf 13355835527) (lf 7600878297068635340824) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508503) (lf 882783596853886990) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626072694859) (lf 1098986069003108388) (lf 67626072694859) (lf 67626072694859)) (lf 3473761)) (node (node (lf 5704458261) (lf 107762944606244) (lf 5704458261) (lf 5704458261)) (node (lf 1548461) (lf 135247849357332) (lf 1548461) (lf 1548461)) (node (lf 7449960523) (lf 107756703334442) (lf 7449960523) (lf 7449960523)) (lf 878294296514854936)) (node (node (lf 17044242358287) (lf 2818867208) (lf 17044242358287) (lf 17044242358287)) (node (lf 40136939708425) (lf 82466190966806) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528440295481) (lf 891820485741428804) (lf 66528440295481) (lf 66528440295481)) (lf 900814494413422636)) (node (node (lf 59926403964941) (lf 1098955282677137420) (lf 59926403964941) (lf 59926403964941)) (node (lf 185823505596499) (lf 1125984577425555482) (lf 185823505596499) (lf 185823505596499)) (lf 3178789) (lf 963883580894396494))) (node (node (node (lf 1155085) (lf 963853891194765336) (lf 1155085) (lf 1155085)) (node (lf 3825655849) (lf 909805195020812302) (lf 3825655849) (lf 3825655849)) (node (lf 6241820749) (lf 1108013059601661988) (lf 6241820749) (lf 6241820749)) (lf 3285391)) (node (node (lf 118209782210711) (lf 76968229961736) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 127550328487956) (lf 12819292335) (lf 12819292335)) (node (lf 132507057627309) (lf 1126008766681628714) (lf 132507057627309) (lf 132507057627309)) (lf 89620399194136)) (node (node (lf 270367) (lf 115454224154632) (lf 270367) (lf 270367)) (node (lf 113813212455051) (lf 945838390623158294) (lf 113813212455051) (lf 113813212455051)) (node (lf 69827243729007) (lf 9076897071433748742214) (lf 69827243729007) (lf 69827243729007)) (lf 963865988708352046)) (node (node (lf 91277957943850287122169870) (lf 1044912086343516172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530437) (lf 1098962979258777626) (lf 119311307530437) (lf 119311307530437)) (lf 3195187) (lf 10939777144))) (node (node (node (lf 1171471) (lf 954865384040333370) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 1044913186258354190) (lf 1531963) (lf 1531963)) (node (lf 2900074) (lf 127550328553510) (lf 2900074) (lf 2900074)) (lf 3506553)) (node (node (lf 1269787) (lf 78072707661832) (lf 1269787) (lf 1269787)) (node (lf 1515681) (lf 107759522054164) (lf 1515681) (lf 1515681)) (node (lf 16175169768) (lf 1126035154961088554) (lf 16175169768) (lf 16175169768)) (lf 774708756708950046)) (node (node (lf 161631833538599) (lf 7382384648) (lf 161631833538599) (lf 161631833538599)) (node (lf 130305886871693) (lf 9076680872263355498518) (lf 130305886871693) (lf 130305886871693)) (node (lf 3449251) (lf 1126034055449444462) (lf 3449251) (lf 3449251)) (lf 900819991971561526)) (node (node (lf 11879702701) (lf 1125976880844193804) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 107756703236132) (lf 119311441748167) (lf 119311441748167)) (lf 3473729) (lf 7895918115857467949080)))) (node (node (node (node (lf 873787397950750854) (lf 7527055291976643887128) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 64324987297813) (lf 675618016813301774) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 108856349179940) (lf 5973286937) (lf 5973286937)) (lf 3277139)) (node (node (lf 82209907429036952849055752) (lf 127550328414228) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 1125984577425457172) (lf 4094124061) (lf 4094124061)) (node (lf 1621357445551554600) (lf 1108000964973576230) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 819744752043212816)) (node (node (lf 1286173) (lf 1044917583901540360) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 9224065673668950442006) (lf 118211393167559) (lf 118211393167559)) (node (lf 1684415537923154006) (lf 1098993765584617522) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 918826693899681832)) (node (node (lf 58827026571307) (lf 639588114242846732) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465229) (lf 945840589646364698) (lf 5436465229) (lf 5436465229)) (lf 3293467) (lf 927851485340483656))) (node (node (node (lf 2751602697) (lf 819738703118647320) (lf 2751602697) (lf 2751602697)) (node (lf 65424633258007) (lf 1125977980355772430) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 1062958370958917668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162467)) (node (node (lf 5704687637) (lf 127550328438817) (lf 5704687637) (lf 5704687637)) (node (lf 4228341807) (lf 107756703236116) (lf 4228341807) (lf 4228341807)) (node (lf 7181262891) (lf 129749620244522) (lf 7181262891) (lf 7181262891)) (lf 878297595049787416)) (node (node (lf 86441664369572614550798358) (lf 111055640756232) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99135754527527676485877768) (lf 909809593067290646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2056315) (lf 1062957271581818948) (lf 2056315) (lf 2056315)) (lf 963864889196724268)) (node (node (lf 103365905588364) (lf 693631310845132812) (lf 103365905588364) (lf 103365905588364)) (node (lf 8929188018558074372242) (lf 909811792090578970) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3309863) (lf 113260637438030))) (node (node (node (lf 42334217707533) (lf 7379481342685233922078) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 1125977980355821582) (lf 3825639449) (lf 3825639449)) (node (lf 6376087631) (lf 1126029657402867748) (lf 6376087631) (lf 6376087631)) (lf 3506545)) (node (node (lf 7896026205551422750854) (lf 882782497342062600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 135247849406484) (lf 516157) (lf 516157)) (node (lf 69826572574767) (lf 111058056986666) (lf 69826572574767) (lf 69826572574767)) (lf 783715955829489692)) (node (node (lf 1319071) (lf 135247849373704) (lf 1319071) (lf 1319071)) (node (lf 8634004080183119200394) (lf 1107967979624415254) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 115457138711704186634616894) (lf 1107996566927294538) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 95668451393582)) (node (node (lf 104465417232526) (lf 1107962482066227212) (lf 104465417232526) (lf 104465417232526)) (node (lf 134154915848402) (lf 7748524308352129875994) (lf 134154915848402) (lf 134154915848402)) (lf 3375413) (lf 7379400274593406222360))) (node (node (node (lf 43433863667727) (lf 8657453064) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638576115755) (lf 82465788182548) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892515) (lf 945863679390810150) (lf 1892515) (lf 1892515)) (lf 3244411)) (node (node (lf 50031738740763) (lf 2550300680) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630403) (lf 1098987168514752532) (lf 1630403) (lf 1630403)) (node (lf 16577896691) (lf 1044942872669356082) (lf 16577896691) (lf 16577896691)) (lf 837759151492251678)) (node (node (lf 22542605918217) (lf 1044942872669356040) (lf 22542605918217) (lf 22542605918217)) (node (lf 129756131049612) (lf 909809595483504662) (lf 129756131049612) (lf 129756131049612)) (lf 3211535) (lf 963870386754863158)) (node (node (lf 11879686313) (lf 9076680866765797359628) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 127550328455204) (lf 119311441649815) (lf 119311441649815)) (lf 3211591) (lf 6420223625954293252120)))) (node (node (node (node (lf 565257) (lf 8043564126041450856472) (lf 565257) (lf 565257)) (node (lf 12617973941) (lf 693632410759413774) (lf 12617973941) (lf 12617973941)) (node (lf 14564384921) (lf 129749620244516) (lf 14564384921) (lf 14564384921)) (lf 3424597)) (node (node (lf 96767761850510) (lf 1107967979624341526) (lf 96767761850510) (lf 96767761850510)) (node (lf 12685107381) (lf 107756703219732) (lf 12685107381) (lf 12685107381)) (node (lf 131957033582760) (lf 129749754937382) (lf 131957033582760) (lf 131957033582760)) (lf 927831143100301328)) (node (node (lf 85837127663781805736280084) (lf 84665214124040) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 882787994900398102) (lf 118211393151111) (lf 118211393151111)) (node (lf 135805928259798) (lf 1108013059601662002) (lf 135805928259798) (lf 135805928259798)) (lf 981877088682983464)) (node (node (lf 1342130966965370923) (lf 693631310173995020) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 5436448785) (lf 84665751093274) (lf 5436448785) (lf 5436448785)) (lf 3473693) (lf 109962102505544))) (node (node (node (lf 40134926016521) (lf 7600959361861928157208) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633159703) (lf 909805195020779534) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407790235) (lf 945866977925742628) (lf 138003407790235) (lf 138003407790235)) (lf 3309923)) (node (node (lf 47832447000599) (lf 135247849472033) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 127550328455188) (lf 4228309023) (lf 4228309023)) (node (lf 1941613) (lf 891820483057057834) (lf 1941613) (lf 1941613)) (lf 878304192119652376)) (node (node (lf 105014032031895) (lf 7382269960) (lf 105014032031895) (lf 105014032031895)) (node (lf 128107668906181) (lf 82470754369558) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846119099) (lf 7748542346939895201862) (lf 16846119099) (lf 16846119099)) (lf 94568939765804)) (node (node (lf 1433647) (lf 9224065668171392303116) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 84669777657882) (lf 48933972369477) (lf 48933972369477)) (lf 3195179) (lf 116559172272212))) (node (node (node (lf 112710479126669) (lf 7822320299542938452008) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639513) (lf 78072707956750) (lf 8120639513) (lf 8120639513)) (node (lf 8523604055) (lf 1126034055449444388) (lf 8523604055) (lf 8523604055)) (lf 3211639)) (node (node (lf 84628054252200188107210760) (lf 1107962482066030600) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 115454224252948) (lf 1564861) (lf 1564861)) (node (lf 13503584177088541573166) (lf 127550731649066) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 900809546141335580)) (node (node (lf 29140078370853) (lf 108856349114376) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928820162635) (lf 1044917583901769750) (lf 59928820162635) (lf 59928820162635)) (node (lf 1056889) (lf 9003056058540317540434) (lf 1056889) (lf 1056889)) (lf 918833290969448500)) (node (node (lf 3288719401) (lf 1062926485121449996) (lf 3288719401) (lf 3288719401)) (node (lf 65426915254355) (lf 9224281848650087874586) (lf 65426915254355) (lf 65426915254355)) (lf 3359035) (lf 6420178589958019465240))) (node (node (node (lf 113810124972175) (lf 693632416597884942) (lf 113810124972175) (lf 113810124972175)) (node (lf 67623924883483) (lf 882787994900283412) (lf 67623924883483) (lf 67623924883483)) (node (lf 1597603) (lf 1107993268392067110) (lf 1597603) (lf 1597603)) (lf 3359103)) (node (node (lf 87421711769739) (lf 108856348934152) (lf 87421711769739) (lf 87421711769739)) (node (lf 46734412161093) (lf 127550731649044) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846315731) (lf 1107993268392067122) (lf 16846315731) (lf 16846315731)) (lf 954852741804097566)) (node (node (lf 31338833174537) (lf 108859033698312) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 9076743922658138800150) (lf 61028197556295) (lf 61028197556295)) (lf 3440913) (lf 100066497904694)) (node (node (lf 16174686377) (lf 9076861010750892507148) (lf 16174686377) (lf 16174686377)) (node (lf 1108004270019068054) (lf 135247849373732) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3375433) (lf 7379454317788934766616)))) (node (node (node (node (lf 303125) (lf 7600869289869380583448) (lf 303125) (lf 303125)) (node (lf 1499191) (lf 9224065669270903930894) (lf 1499191) (lf 1499191)) (node (lf 977398781112287384) (lf 891820483057057828) (lf 977398781112287384) (lf 977398781112287384)) (lf 3318163)) (node (node (lf 14161240211) (lf 8657354788) (lf 14161240211) (lf 14161240211)) (node (lf 12685058221) (lf 127550328438804) (lf 12685058221) (lf 12685058221)) (node (lf 8255283307) (lf 137447141654566) (lf 8255283307) (lf 8255283307)) (lf 89619862372368)) (node (node (lf 103364831715482) (lf 1044919782924828680) (lf 103364831715482) (lf 103364831715482)) (node (lf 8486466154191170060422) (lf 82470754353174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805122822326) (lf 1108019656671526962) (lf 135805122822326) (lf 135805122822326)) (lf 783720904101576748)) (node (node (lf 33538124898341) (lf 76969169551372) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 945840589646381082) (lf 1728595) (lf 1728595)) (lf 3440927) (lf 963882481382768716))) (node (node (node (lf 13624254603) (lf 900803496411463704) (lf 13624254603) (lf 13624254603)) (node (lf 135252279746710) (lf 1107963581577871374) (lf 135252279746710) (lf 135252279746710)) (node (lf 137453651968154) (lf 1098993765584617508) (lf 137453651968154) (lf 137453651968154)) (lf 3178861)) (node (node (lf 1252047979033116695) (lf 1044943972181000225) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341855) (lf 137447141064724) (lf 8523341855) (lf 8523341855)) (node (lf 13429734148749316948012) (lf 1098986069003108394) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 954852741401444376)) (node (node (lf 720663361889681550) (lf 3355754504) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1486246156383649867) (lf 82466727870486) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16846266557) (lf 9224317901636362715206) (lf 16846266557) (lf 16846266557)) (lf 900815593925050414)) (node (node (lf 61026049810471) (lf 882782497342259212) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 891797393312727066) (lf 64327135043605) (lf 64327135043605)) (lf 3326251) (lf 117658683899990))) (node (node (node (lf 918820095555379338) (lf 6862999537914772619308) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622761) (lf 882783599672721422) (lf 12416622761) (lf 12416622761)) (node (lf 8523603999) (lf 7382319142) (lf 8523603999) (lf 8523603999)) (lf 3408249)) (node (node (lf 118757994471574) (lf 78068144259080) (lf 118757994471574) (lf 118757994471574)) (node (lf 1548473) (lf 134148203626516) (lf 1548473) (lf 1548473)) (node (lf 62129856946281) (lf 1108015258624950314) (lf 62129856946281) (lf 62129856946281)) (lf 963859940924637212)) (node (node (lf 30239724216359) (lf 137447141097480) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344237589254090412032012) (lf 7305793441184017317910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 3252619) (lf 1099005860212752488) (lf 3252619) (lf 3252619)) (lf 1080962877555081268)) (node (node (lf 7583703085) (lf 882782497342308364) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003799) (lf 1107970178648227866) (lf 65426781003799) (lf 65426781003799)) (lf 3350935) (lf 7379409281792660979736))) (node (node (node (lf 7600770206283894702214) (lf 2416189460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138001528610971) (lf 1098960780235292692) (lf 138001528610971) (lf 138001528610971)) (node (lf 16577781959) (lf 108859033698342) (lf 16577781959) (lf 16577781959)) (lf 3539327)) (node (node (lf 120407060603019) (lf 7382138888) (lf 120407060603019) (lf 120407060603019)) (node (lf 116561655931074) (lf 135247849963540) (lf 116561655931074) (lf 116561655931074)) (node (lf 204517015191604) (lf 108859033698354) (lf 204517015191604) (lf 204517015191604)) (lf 89620801896478)) (node (node (lf 57728185999369) (lf 1108000964973576200) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197523471) (lf 9076897045045469675542) (lf 61028197523471) (lf 61028197523471)) (lf 3211543) (lf 954865386523361338)) (node (node (lf 168229171789875) (lf 78068681179150) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973401685) (lf 111055640805412) (lf 5973401685) (lf 5973401685)) (lf 3244363) (lf 7895963151853741735960))))) (node (node (node (node (node (lf 1335435) (lf 6715398552731947221016) (lf 1335435) (lf 1335435)) (node (lf 29140480991253) (lf 675618011981463566) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 135247849406500) (lf 8120901717) (lf 8120901717)) (lf 3359055)) (node (node (lf 44531361898505) (lf 107762944606228) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 909811792090447892) (lf 1548349) (lf 1548349)) (node (lf 66527500509225) (lf 1107996566926999590) (lf 66527500509225) (lf 66527500509225)) (lf 774708755769425936)) (node (node (lf 8043618172539944263818) (lf 82465922400264) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 179225630408775) (lf 693636808805924886) (lf 179225630408775) (lf 179225630408775)) (node (lf 69827109511223) (lf 1107996566926999602) (lf 69827109511223) (lf 69827109511223)) (lf 819747502097350696)) (node (node (lf 15570763945) (lf 1126027458379579400) (lf 15570763945) (lf 15570763945)) (node (lf 13893189774) (lf 882790193923653658) (lf 13893189774) (lf 13893189774)) (lf 3473689) (lf 102265521160250))) (node (node (node (lf 13355901063) (lf 7822239225953552613400) (lf 13355901063) (lf 13355901063)) (node (lf 34638307680295) (lf 891790796242845710) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 1107993268392067108) (lf 50033349713947) (lf 50033349713947)) (lf 3490145)) (node (node (lf 46732801155093) (lf 107760797122596) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548445) (lf 137447141048340) (lf 1548445) (lf 1548445)) (node (lf 7449960491) (lf 108856349179946) (lf 7449960491) (lf 7449960491)) (lf 774708756306296856)) (node (node (lf 34636696838159) (lf 3355738120) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259986953) (lf 82466727837718) (lf 57729259986953) (lf 57729259986953)) (node (lf 113643749955258445950812216) (lf 9076689904751377694788) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 918828892922937388)) (node (node (lf 33538124849165) (lf 1107962482066096140) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953392339) (lf 84665751126042) (lf 120410953392339) (lf 120410953392339)) (lf 3211559) (lf 981897979403911246))) (node (node (node (lf 1946296333) (lf 7379454319987958022172) (lf 1946296333) (lf 1946296333)) (node (lf 3825655833) (lf 1044913185855193102) (lf 3825655833) (lf 3825655833)) (node (lf 6241820701) (lf 1126027458379579428) (lf 6241820701) (lf 6241820701)) (lf 3441009)) (node (node (lf 6715326495144419672198) (lf 76968364179464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 129749620178964) (lf 12819292319) (lf 12819292319)) (node (lf 15906480301) (lf 945866977925742634) (lf 15906480301) (lf 15906480301)) (lf 89620399243288)) (node (node (lf 270365) (lf 127550328455176) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 1044917583901704214) (lf 129207314800843) (lf 129207314800843)) (node (lf 69827243728991) (lf 9224480031222948347974) (lf 69827243728991) (lf 69827243728991)) (lf 981880387217866798)) (node (node (lf 104465417232526) (lf 1062926485121433612) (lf 104465417232526) (lf 104465417232526)) (node (lf 134704738771155) (lf 1107970178647736346) (lf 134704738771155) (lf 134704738771155)) (lf 3277107) (lf 5829873772398985314328))) (node (node (node (lf 25840603766799) (lf 76974471086088) (lf 25840603766799) (lf 25840603766799)) (node (lf 33539064487979) (lf 1098956382189502478) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 129749620244518) (lf 1925351) (lf 1925351)) (lf 3539321)) (node (node (lf 32437673631771) (lf 82464848642056) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450145) (lf 1098986069003108372) (lf 1450145) (lf 1450145)) (node (lf 16175169712) (lf 891820483057057842) (lf 16175169712) (lf 16175169712)) (lf 783715955963707422)) (node (node (lf 1384489) (lf 134148203626504) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 8560181045397803286550) (lf 130305886822541) (lf 130305886822541)) (node (lf 3482023) (lf 1126035154961088622) (lf 3482023) (lf 3482023)) (lf 918834390481076278)) (node (node (lf 11879702697) (lf 1098955282677383180) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415315) (lf 108856349081636) (lf 135804250415315) (lf 135804250415315)) (lf 3506497) (lf 8043492068447412797464)))) (node (node (node (node (lf 106505) (lf 7600842268271616311320) (lf 106505) (lf 106505)) (node (lf 93089501971846011145191444) (lf 9076473702282449567758) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8120901657) (lf 111055640870948) (lf 8120901657) (lf 8120901657)) (lf 3293523)) (node (node (lf 97316511015053) (lf 134148203487252) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 2550431764) (lf 4094074925) (lf 4094074925)) (node (lf 1621361843598065704) (lf 1126015363751493670) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 837759150552727568)) (node (node (lf 15944730714125) (lf 1107967979624251400) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 82465922514966) (lf 127007486189767) (lf 127007486189767)) (node (lf 1684415537923153974) (lf 1108000964973576242) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 927833893154439208)) (node (node (lf 1342104577880981547) (lf 639588115316588556) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5436465225) (lf 1044919782924910618) (lf 5436465225) (lf 5436465225)) (lf 3375389) (lf 954873083104755784))) (node (node (node (lf 4899086345) (lf 7379535382582227583000) (lf 4899086345) (lf 4899086345)) (node (lf 34638307581975) (lf 78068681326606) (lf 34638307581975) (lf 34638307581975)) (node (lf 138003407855819) (lf 108859033698340) (lf 138003407855819) (lf 138003407855819)) (lf 3195235)) (node (node (lf 1237015) (lf 7382269985) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 108856349081620) (lf 4228341791) (lf 4228341791)) (node (lf 16846266603) (lf 7382384682) (lf 16846266603) (lf 16846266603)) (lf 810737553325326360)) (node (node (lf 86441664369572614550798350) (lf 115454224138248) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 119310502125765) (lf 945838390623125526) (lf 119310502125765) (lf 119310502125765)) (node (lf 69827243499579) (lf 1098986069003452484) (lf 69827243499579) (lf 69827243499579)) (lf 981879287706239020)) (node (node (lf 129754989985965) (lf 693631311247785996) (lf 129754989985965) (lf 129754989985965)) (node (lf 8929206032956583854226) (lf 945840589646413850) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3326247) (lf 963886879429279828))) (node (node (node (lf 42334217805837) (lf 6715425577628246376478) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639541) (lf 891790796242960398) (lf 8120639541) (lf 8120639541)) (node (lf 8523604059) (lf 134148204118052) (lf 8523604059) (lf 8523604059)) (lf 3539313)) (node (node (lf 1253401) (lf 1044912086343319560) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 107756703334420) (lf 516145) (lf 516145)) (node (lf 62129856700463) (lf 1126010965704917034) (lf 62129856700463) (lf 62129856700463)) (lf 810737553593761820)) (node (node (lf 1319069) (lf 137447141064712) (lf 1319069) (lf 1319069)) (node (lf 8634058123378647646346) (lf 1125982378402332694) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 115457138711704186097745982) (lf 1126010965705211978) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 819754099167117364)) (node (node (lf 12752117902) (lf 1125976880844144652) (lf 12752117902) (lf 12752117902)) (node (lf 134154714497220) (lf 9076689881661633511450) (lf 134154714497220) (lf 134154714497220)) (lf 3391797) (lf 7600761203478323494936))) (node (node (node (lf 1216014783430656015) (lf 88520081440780) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 32439015923739) (lf 82465922400276) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 1044942872669356070) (lf 1990891) (lf 1990891)) (lf 3277179)) (node (node (lf 1270064576834273307) (lf 2818736136) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1663171) (lf 1107994367903711252) (lf 1663171) (lf 1663171)) (node (lf 16443662547) (lf 1062957271447273522) (lf 16443662547) (lf 16443662547)) (lf 878304192522305566)) (node (node (lf 57727112241189) (lf 1062957271447273480) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756131000460) (lf 9076707893861119770646) (lf 129756131000460) (lf 129756131000460)) (lf 3244303) (lf 981884785264377910)) (node (node (lf 11879686289) (lf 9224254819355742208012) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 129749620146212) (lf 135804250415255) (lf 135804250415255)) (lf 3227975) (lf 6641584554839210524696)))) (node (node (node (node (lf 172045) (lf 783709906099617816) (lf 172045) (lf 172045)) (node (lf 134153036562613) (lf 693632411296284686) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564368585) (lf 7382384676) (lf 14564368585) (lf 14564368585)) (lf 3424599)) (node (node (lf 96767761850508) (lf 84669777584154) (lf 96767761850508) (lf 96767761850508)) (node (lf 12685107373) (lf 108856349065236) (lf 12685107373) (lf 12685107373)) (node (lf 1080992019110232232) (lf 1108015258624950310) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 954852740864573456)) (node (node (lf 85837127663781805736280076) (lf 84665750994952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489772093634) (lf 891795194289356822) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 135805928259766) (lf 1126029657402867762) (lf 135805928259766) (lf 135805928259766)) (lf 1080956280485314600)) (node (node (lf 1417261) (lf 76968230027276) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 882790193923670042) (lf 7583965257) (lf 7583965257)) (lf 3490077) (lf 109962102554696))) (node (node (node (lf 40134926082057) (lf 7822320290746845429784) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407757334) (lf 1044913185855160334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 137453652033738) (lf 111058056986660) (lf 137453652033738) (lf 137453652033738)) (lf 3342691)) (node (node (lf 47832447049751) (lf 945863679390810145) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 7382286356) (lf 8523341879) (lf 8523341879)) (node (lf 62129722466349) (lf 945863679390810154) (lf 62129722466349) (lf 62129722466349)) (lf 900809545872900120)) (node (node (lf 105014032031887) (lf 134148203511816) (lf 105014032031887) (lf 105014032031887)) (node (lf 127556839325892) (lf 1098960780235423766) (lf 127556839325892) (lf 127556839325892)) (node (lf 1130536563082215610) (lf 9224281872839343685702) (lf 1130536563082215610) (lf 1130536563082215610)) (lf 810743601377476654)) (node (node (lf 26941189349415) (lf 76968364376076) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 1107970178647670810) (lf 64327135158341) (lf 64327135158341)) (lf 3244331) (lf 116559172321364))) (node (node (node (lf 112711552868493) (lf 7896107275837910876200) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 1098956382189010958) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 1126035154961088548) (lf 6376054815) (lf 6376054815)) (lf 3252619)) (node (node (lf 84628054252200188107194376) (lf 78066667864072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564857) (lf 127550328553492) (lf 1564857) (lf 1564857)) (node (lf 13503521126143666798638) (lf 1108013059601661994) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 918823944650850332)) (node (node (lf 3020234789) (lf 127550328487944) (lf 3020234789) (lf 3020234789)) (node (lf 59928551710789) (lf 82470754467862) (lf 59928551710789) (lf 59928551710789)) (node (lf 1056881) (lf 1108000964973805650) (lf 1056881) (lf 1056881)) (lf 927840490224205876)) (node (node (lf 3288719377) (lf 76973196230668) (lf 3288719377) (lf 3288719377)) (node (lf 65427317907539) (lf 1044919783328120858) (lf 65427317907539) (lf 65427317907539)) (lf 3391803) (lf 6641539518842936737816))) (node (node (node (lf 113811198713999) (lf 78073982910478) (lf 113811198713999) (lf 113811198713999)) (node (lf 94905178124558541550665754) (lf 891795194289242132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1089999768120737954) (lf 909835981346619430) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3383707)) (node (node (lf 102815008792731) (lf 111055640625160) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747322053) (lf 1099005860212703252) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007157) (lf 909835981346619442) (lf 2007157) (lf 2007157)) (lf 963859941058854942)) (node (node (lf 57727112241161) (lf 1107994367903711240) (lf 57727112241161) (lf 57727112241161)) (node (lf 43435743043599) (lf 9076843001849941131286) (lf 43435743043599) (lf 43435743043599)) (lf 3457297) (lf 900822190994817082)) (node (node (lf 16174686353) (lf 1107962482066833420) (lf 16174686353) (lf 16174686353)) (node (lf 1108004270018969750) (lf 137447141064740) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3457353) (lf 7527028270378879615000)))) (node (node (node (node (lf 565269) (lf 7896017195049270280216) (lf 565269) (lf 565269)) (node (lf 31339772796967) (lf 78067876003854) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 945863679390810148) (lf 1794139) (lf 1794139)) (lf 3375457)) (node (node (lf 29139004497941) (lf 3355738145) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 129749620129812) (lf 12685058205) (lf 12685058205)) (node (lf 7315742795) (lf 1108019656671526950) (lf 7315742795) (lf 7315742795)) (lf 734172511369134104)) (node (node (lf 846764701413228684) (lf 84669777526792) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8486466157489704943750) (lf 1098960780235407382) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1112522164304265398) (lf 1126035154961088562) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 810742501865848876)) (node (node (lf 24741897609229) (lf 882782497342128140) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618231379) (lf 84669777625114) (lf 50033618231379) (lf 50033618231379)) (lf 3473695) (lf 112161125761100))) (node (node (node (lf 10403045515) (lf 900803496814116888) (lf 10403045515) (lf 10403045515)) (node (lf 135252682399894) (lf 1125977980355788814) (lf 135252682399894) (lf 135252682399894)) (node (lf 1126020317460381850) (lf 1108000964973576228) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244397)) (node (node (lf 100615985504407) (lf 1044950569250865185) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325111) (lf 3355787284) (lf 12819325111) (lf 12819325111)) (node (lf 1639370194860736556) (lf 1107993268392067114) (lf 1639370194860736556) (lf 1639370194860736556)) (lf 963859940656201752)) (node (node (lf 855771900802187414) (lf 107756703236104) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1486246157188956235) (lf 882787994900447254) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16779215036) (lf 8707908146763358076998) (lf 16779215036) (lf 16779215036)) (lf 918829992434565166)) (node (node (lf 61027123585067) (lf 891789696731217932) (lf 61027123585067) (lf 61027123585067)) (node (lf 102762089264516544363790356) (lf 1044919782925025306) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3391789) (lf 117658683949142))) (node (node (node (lf 918828891648401546) (lf 7896026217641687826484) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622745) (lf 9076680867865308987406) (lf 12416622745) (lf 12416622745)) (node (lf 1056861) (lf 107756703334438) (lf 1056861) (lf 1056861)) (lf 3424633)) (node (node (lf 972878685320454294) (lf 78068681129992) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548465) (lf 135247849472020) (lf 1548465) (lf 1548465)) (node (lf 62129856946257) (lf 1126029657402867754) (lf 62129856946257) (lf 62129856946257)) (lf 89620667629596)) (node (node (lf 1324087980348211239) (lf 108856349179912) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 100344827939109294114897932) (lf 7748515298953851863062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 3285391) (lf 1108013059601711208) (lf 3285391) (lf 3285391)) (lf 98966986227764)) (node (node (lf 3288670225) (lf 891789696731267084) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907479) (lf 1125984577426145306) (lf 65427317907479) (lf 65427317907479)) (lf 3375425) (lf 7526983234382605828120))) (node (node (node (lf 7600842263877932630150) (lf 10804822036) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 104466222637210) (lf 1107967979624251412) (lf 104466222637210) (lf 104466222637210)) (node (lf 1908841) (lf 1107994367903711270) (lf 1908841) (lf 1908841)) (lf 734170311808974864)) (node (node (lf 120409073885339) (lf 134148203380744) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561924366530) (lf 1108019656671526932) (lf 116561924366530) (lf 116561924366530)) (node (lf 16443416757) (lf 1098987168514752562) (lf 16443416757) (lf 16443416757)) (lf 774711505823563816)) (node (node (lf 89464347826477860678582280) (lf 1062977062656868360) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100949364644900102929432590) (lf 9224480004834669281302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3277079) (lf 963872585778118714)) (node (node (lf 168229171806259) (lf 945833992576466958) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973401673) (lf 115454224187428) (lf 5973401673) (lf 5973401673)) (lf 3260747) (lf 8043537104443686584344))))))
set_option maxRecDepth 524288 in
private def p22236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f246f58013001e00540088dbd005600bc42687e11bd216fe0f68011002a003c2df899f10de0ba414b8311820e0c4428c45bf83da01742df81070c7b0d0c1c345bf86a6065c008801504ca0a5c31e85bf05d2221c1b18888909b01ac034884c8cbb062432e4d77857e2674313822913310c46188865f882e118a32ec7c901e6004400780130cbe020c081865d052e07b443f82e8901f063c1a1838490130b0416288088fc31f84033880e8bc31784169480788ca35dc0c847cb85820b143e5480389ba135a3f9c0b710491f360f381cc8f9303ac00880131501146628c84628c4f1f6403388068ac70eac1d684f5087908ce1a1836c827b0bac17e40f3815e01940a6862701e504466fe82d281eb0b8c16b81c681e708cc0a680af005e00ac01680651c160b2408885630fea1a8c3f6806b0ff204f407980f5031e0e222b1ce0b03130b640c041119c160b1c16182a9046603ac015802d010a052c008800f03121f2440187f30fe2154c14681110b22158c2f082d3049220020c4ce0b05aa08540c447cb8f9a20fc41788210aa60a3408885910ac6178416982491079062670582c9058e0b0c16c8233029a00bc015808502960194008800f00261f2c40481891037104c2314809903620fa0c4c12303111466197838486230bbc1a1805d05fe267a0c7c2ed062200320c4c1890a32063c1988388831f00ac0168011002a2ab40c78ae88f97052c6f988090f9637c46cec2431b39382e0a680af00ca050a28ec29f0429146628c84690a3938261148aba9beb00ec02d4de589e214526dec0050cb9216e2b5862a9037154c410881b041e20ba32fc03b132d197602d89968467053405780650466189e16b81428b9f154c2aa885a8acb36f42be43bf8aca197a089c11305cb11842c886730c4108ce0a680da8277110411940eb815e00bc015802d00ca039409280eb1bea0b5c16e82e50276379408e87c68467112c1df420f8556083a109c5550426173c2b185e10cba0b4c119852680b3053c02c811e877f0ff41cf8461077e184e31086730c2515a62b4862708c11fae16087db05520b143ec87eb0aa6083a703cc3307b630fa702c311005137d601580e5024a03ac6f58df50f8e380e1538e01829e04726ffc2430a160b4c1348dfd8bbe37ee33b86749bf30d0c21c4df78cd615f26fac0e5015e01946f7c14d027930e662084271871083e144824303f20b4c6f7820e9be7201c03588249be32014035881c8f971f2c03587ce9bdf173c33985e087bf15541e186130ac6188432e846107be149a6f6c2731949379617280af1bc9036e05780da9bd702bc6cb4d9d852236726f4c2d905aa379e0d783671529174610985930cc217426f2c26119dd377e14e82169b3b07e41558ddf041d03ae075801100262a3a6cbc15101b504ee0a6813a895f12bc23b4809906201ac4044cef9096220e20d80dc9093212413087da909b213407087d48c1318242be48818c8a16e231ec88105d116fe256833d1b3a064a070c151083603822d9c15101c115fe17584768adf17f4305455f80e216a432b856e8abb19dc2ea418f846a063a2acc56f0aba16a40b0431785da0c5a2a8c55308b21542134c5530aa1088633985908357155c27082d30c92192c2f240eb81d60494015802d035608a40c741ab80222afa0c7c0b90afe157c2d5816282bf195c33640eb805a06ec0d580eb04d2063a086c6690c7903ae016802b024a06ec0af82290022003c4ce855901d606ac016802b024a06ec0af822f044208a4042810c88bf06ec6cb8190821b0044007814b021a04642c885630bc2220c169410d821a020c00a80130892117c2d98c0f095a06446ce833e8b6700f402e836306ca33ba2acc1ab005a06ec0c7cd97031d117e25081910b66156431e84be835700b401581250376057c1178221045202140a58011001e0a4c0d581190b22158c2f082d30022220a0d5c125005600b40dd815f044208bc1498013001e052c042845f05a617842b185bf035612846f1cdc502c1378631784649bbf173c2e885630aca17842c982d308be04620afc15f017237762d586450afd17c630e85f08b7b06ec0ca45618ac216f26edc4ad068236740ca4dd98ac216ba6ebc5af061617ce2b085f28adb19ac2b6455b8ab605926eac5ed0615374e18583a50bdb17b4304c66b0c1117f632b85fc9ba3129c6bf4dcf85de0d8c17f4dcd83fa37041d14dcb8c3a183a6e4c465074618cc306c6450c19371e1378da49b8b11942d3866b0c5d370e1d281ff1b83183c30e85c89b7f070c0b24dbd8cd617126ddc16f02c536e61158da588ca36940ff455b8b4e156c2e281fe9b6f35bc2e24db5845607fa6d9c63308c936c66d68daf9b4a11926d6c20903f936ae6ba85fc9b53082c6d3c46503fa36963198da38c8a171a6d0c3531b31365601c8d949b2336441a04d9f88ca0dd431a8d9b068136762dd8d9b8c3a18026cccd91067d365e2da855b0b4e05826cac025001935ce0de8d731ad5364e2538d689b2335ec2fe4d8f861636366c085fa87e30fc428a4d8b84de07fa6c4c0230019361e01c800c9b0b11941858d838c5e360633585ec9aff11946bb81949afb195c2db4d7b8aba35e631884649ad335a42328d778b6e35d632b86309ae705946b8c5b51adf19ac2d34d6d86ea0c2a6b5c1bd094e06526b4c1bd0329) (ReplayFast.packedGroup 6 0x192458e47df962e2e24319c099026603820acc4650c5e18cc33586450b4e171c0b1815903f5192601f86488c8711946ba8642839f070c0e08c5a8397072c16c81ce8fbb128c1be8d848fb70f6c6c247d99b1a0d022b8c61d0ae11f5629085108fa710c41a846598c8a1962337c6450cdd1f461858d810b691f3e2528d9e8f9b126c6d945ef8bde1f2e32b86428f9314cc336cd7b0cd9136625185450cae190c26c47c78132362235ccdc502c51a96236800c8ceb08a46d24649804604cc04046418cd6190231ecdd702c918de31b84648c4f09d46bf446b88d60bea30cc1bb100d17e62328d83060d162e2a985810b1619dc2f586750c3218ac2a7842d06e611822ccc03303b601242d744e38aae078424284e28b1f07dc04a4573854e1502168c12f0b3219dc2b9858f01120b4408b44e18aae13822fbc4ff0a7d04860a7812081bf0d242c040c38186096c06f435f85ea0e4c1af4567828a0e3403684610ace04c208cc1470526012408c45f384120834568451d88c21474069434b807a0d2a06fc41501bd021e043816287e311f427983f08af715ec2f585f88077027401d431f8142111c18f45798c5215e22d1c14904aa103c06985890a55165e31485968ad715ac2d1413b828e04ea2f1c407028e0954050813b81ae04ec08a431f82920c7a2e9c099007700ec00645b185a603542f185858cc21612015c02b05a516be0a480d7011a161433085748b2319dc2e942e585ca045a2c4c6650aef18a42c445678692187a28ec5850cc2188a1efc5670aed0d2633b8598863f035c09d8118862b19ac32a431184e63692186c3a11b8207ea16dcd8308c9084e3168464841f11946d5833c8277164433985828253159c32441138cc603f632585f681f715ac2d840f380860032075c1e30736138a070c03f0215036e6e28164810f16bc2f98308810b08a42ad408387e600a202cc09d007e0032028c1ed030100be200855504920acc284802d85a614a4015c3bf0bc500a6176831e801700bc015802d010a021c0a580650022005400980eb01e6002c0a780290482020c02c87d10fea1a8c03487f905b604a43fd87c707f6104c3fe8801016e04ec3f887ff04ae1fbc27c83df088a01443fb405980ca03d412c808300ca038431387e100b2019c05b880b061a204a02cc08304b2189c12e82dd0482052c3ee87d70fd21554107884902521f8c20384f904260a3c3e987c708261f9409d83df0fce111407f80588107053c057826104b6036c0418853016e215c20a80dc81b709840a780af19dd020e0a781128053002c079802f005600b4043814b0106019400880150052036c3e887f500ce01a43f687f906220a7c35286a3029e02bc16d81290ff61f1c20987fd016e04ec3f887ff058a03ec17481e5062a03f4702800c862b053c2b1811f06920d0c02f43118fde1fd416d83110ff61f1c1fd84130ffa200409d824f09f21ffc1ef84450c7a1fda188c7f50253105c3e341278076017a014c00b029e03cc057802f00560214043814b00ca004400980db06221ae43ee86b700ce049c0948069101620d40f3851d053e0ba43e382c1058a0fec41f882f104202dc41c8411106e20f4283811d107603ec30980fd001a0c540144613853e380228ec8090f990c46005851d06210f0e2308613078504762a984410a5e118408e854c8b7f1184134811d9bf6187a07dc29f029e03ec08e4311802600540088087010a00ac01780f30016036c075814b00ca1f2403483110f8e0fec20984170f9e1f543e581e7029e1f6441488451086090c2aa84f9041e084c41982870b7d1f6605b882d104e155412784f902760f7c41584450c7a208a3eac8410f961fca3e7c81f016e20643e5c2c50f990c46033814f015e052c03283110d5620143e383fb0826105c40988171022155412784f902760f7c40a8445101a01461a1851906d6014440780fb170d0c3618683888f93004c00a8011010e0214015802f01e6002c06d814b00ca1f5c3e487eb0f991f263eb86a1029e02bc0a5806506221f1c1fd8413082e1f943f487e30aaa093c27c813b054e0f7c3f3811d088a03ec07e880f0fbd016602c87de8f8f053c23140db829e036a2b1c56308710b6e2aa8800822702bc441400b801603ac0088015001e004c5408997010600ec6fa805d05c60b746f340e180d601a43ea400b81e603ac057802f005600b4043814b0022003c00580e10fea212c42385b302520fec20c885510b2111c2aa811281c3002c07980eb015e00ac016808300ca0044007801301c21f4403387ed05b6265a2dfc2c105d10b6e0098011015e03843e88a810b7e0b6c16287f1016e118c20987fc8b7f37d40e6c1e50399002e07980eb005e00ac042814b00ca00440078deb00161f74033812710161f2c3e6400b801616fc32fc2d50429197620b83cc862321343f0410785d614642318343082e0bfa005c7c91bd603cc01580850296020c0328011002a003c009865d000a002c18885bf05b60b0416281070f8e01a43e7863d00ba267c32f82fe8b7f0c44009800f0022020c32e8dbd00ca16fa3e7c7cf103a20c46ce88248f8f1f1c3ec87db1b3a1f5a2dfc1ed03990c46009800f002a00440418deb0f9219746de800501e602bc017802b00ca21343f085bf05b621bc4cf8d77062121be041865d000a017403280af01e6)) (q (ReplayFast.packedGroup 6 0x6846bc8d7d032206f40dd8193004a004c472419388ca366c1ce8193037f11ec198831b06e2159419e4193834235e46be8191037a056e25a83390a5a056a07ec0fd03262fc440881bf17ce0b6c6b641bf804a009c50f8b0f12460dec0e08de10ada002c03741938342064c6f08d791b0235f40c881bf0ace187a0dfc3d907ba31f40e78b2b004628ca0c9c0250c0a35e40098d7d11b607040c840fd83262fc407e8be707b20dd46f084651b02366c30a830481fb064c5f8835506020bcc23280fd17da11ec32840fd97e211946cd84231b9635e42ed8de10c82175444e889909ba06fc1ac84bb02fa066c0d1833d067e0dcc21080fc8847108c1bc834086b3148c244840507410d56180889d11320bcc1e983d507ba0f5c587832b17da37842328d790baa19046cd8d7d0bb605f4108432b88f61ffa0bec4dd097606fc0cd81a302f9084619e833f06e20dec20f8427143e18845c0417d86b205f20dfc1bf0a9213520bec35501fb0844230852501fa1224245817d0655159e6b6860e860b0dd418241938326159a328c33106360dc43284567834235e46be81910bb611946cd861f0ace195e19e84cf0979159e2328dcb0cad064e0d082eb07b20f541ee83d7032611b42328d790b1a366c6be8191104231f459581cf1466185c2b38c60904335e42ed861f08f6068400989470977137425d419387b2183c1ee83d3034200a430f837108ca35e46cd8d7d0682064c0c8841f084e09940e08821104618cc00989069047004c48948218026236a40ec025004e281240bc421100a059231fc0270c7d20560dd8813846a0592408c3d907ba2f9c0138b0e8fc308ac3f0480f914e228c3f4480988ca366c1a08427101120362d082d290170efc33c48099bc211942b68d6f1b3601c40b28341056a08ac11a842304ee04b42ecc5a10bb105d61ac8355100a05940b181b902ea0842402c23104460842400c01311c11ffe198831c8ffb0b6c18447f986760e92107c357041d1fde09e87f58822118a3f9c2650c6519466cd8dcb067a0d4c32882f88fe31f4c3f6c923002a2f923e9c0210f8f004c49f4677841207ea339c23b04b60322335c321076604f2334c01f150119861a983b305fd195e1a9865105fd13ee29084fa8c3b1874232465586ee363c19e46538bda0e82328c3b3074109f613d827c8c97082c0fd427d84fa0ba2324c5cd0b8519165508011126918fe4828015162918e66058635803e2a4a318c3b707762a52317cc2507722a8a316cc1d003e2a5a315c42706360c741b883d3068215bc3034629884e181c2b783b08c4b0a942a146238776082c186458b8a42378418a851081af162c06b4567973222cc213826f067e0d04078819506b20ae42b346218c9218cc0da82650329187e3028bf08c3b372c1d0461b9b1a0cf230bc03f0f8d185619e83210acb0d4c17d40ad815a02940fd85650175174e17685d28c1f00745574607884e0e922e9c0270ba5181600e8ab68b1711642c542d1828e0b42301c2b71bfd0476158811c8b330e642cc431f88120c7a2f1c4470bc5180602187d28b4715542d1435f888a0d7a2eec259047114ae2aa852a8a5315542944117828e045a08ac147022915362a9854c8a9f154c2a7454b8aa6152a293c5550a4d02360a5808c8113052c04440d78292035a069c14901a503560a480d48b4318a42d045cb8bba172a2c6c61d0b1917d632586048b83192c2e045eb8cc2185a2f4c6610c29179e339861a8bcb19cc30145d78ce6175a2efc6450ca5176e32b863e8bab19ac31c45cd8cd21942232c63508c9118631284608b6f188c23045a78c4211822d2c61f08c10b4e2f382d28b1f1794169457d85d6361a096c145025904be0a2812e82570514095408b8296022a098c1450261138e1cb84e286970bbc1a540eb8aae03aa041c0270105025e0a980968123054c048409582a6025217dc2eb05f5024e0a980928237053c08d411f829e047a1a6c2ef0699050e0a68142827f053409f42ff85d60bfa1d6c2f107590eae17883aa87530bc41d443b1895a0cfa17cc2eb05f10c76176831c86330bb418c431b85da0c6a1d7c2f1075d0d4617883b082a30bbc1a840e382a2038a06ec15101b90d3e177834e828305340a0437f82a6163a061c15101850846169846110b617a20adc15b0422303c00e8ad284231f9c61b415b8afa056c60a801d15b1056e0ad8c11003a2b520adc15b042206844034211913e228423286350c62187432b86010c1e16dc0c881950336068c06d823104460b4c2ef85e90cee17ac2ea862b04ee109c1d283a3067e0f5c1ea844506aa11820adc1b90376305c0d084650c5e18d4318862d0cd6187432b86690b4e18e432a86010c1e16dc2d281930fda088c0ae815b004200740098ad705120dfc1d28423084e09dc2ed85d50bd619dc33e85cd04221484245850d0aae153a1bfc3d707b20f54284848f09160e5c19585f50cee181c2ea837f04ee1fbe21383408fdb36ec0b1816d12c51fae19083068fd3177c16947e7845605623f2c2d30bd617a23f0c1ff032a171e44085c68afb08ac0ac8c3b08ca18bc33585a7045636e42be818b02c915f66dc826f04ca08ac23286310cae16dc31a861d0c1e1804317866b0afa05640c881b5037628ac5c887e1083e18cc58e83dd01760e840528aa08fc30e941a083dd06e2) (q (ReplayFast.packedGroup 6 0x148e0f584e6897b0cbc09e410d89ba043425e41cf86f607040e7451189ea10cc04e83ae89bf0c8424b41cf9af235f42fe87cb039d135616284bf84b608ea25dc1e9012d0cf61ba833c8973007c537448d84de1f82245c1bd1bc5073e0e7819088d711ac6784489858609fa235c01f15b50f5656d801112c90ec6219809d03710de611681fe80770bc401d405985e201621b9c13f01010d6e49e801518bd0d6611581fa86ab0edc55c4341883216ca18ac1f109cd0b9e32c85aa84272e5c00f8a82837f0f6418441118222153a0bec8e500222802052c1f700fd018e03180010a22084c0528d7908ca37846be85fd0f9617c46b7817d06820b9c0c881cf06f606fc513802317ce204c58b41bf837e204c40e42e7837a07045f381bf804a287a0becbeb037a1522031c1bf042635e42fe80630a2205f419e83750c5905f610981bf08ca17c46bc85fd00c61574288835702fa0d0460e41cf867a12dc26b41bf842636cc6d18de11ade35e43e585fd1afa018c2ae8511037e06440ca81a504ca073c19e83b106ea0dec20f8a27137e2f9c173809d0136137c1b942e78afa11c429241cf896e135c1ba8be702ca08ac60641bf842611942f88d790bfa018c2ae8511037a2f9c173834082fb027404d84ba80c7157428882131af237842fe85db1ade0c54031817d067a0ec420f81bf0972132c3f6835903720f4c1f98513046a08ac58941bf837a1fb20bec063042637846b78d790f9635f42ae82f10a220d5c5f288a506aa06f40c884b709ae0dc41bc837b02fa308423d848d10262c520bec3571146229c1ad8de10baa0c040be852309120c8418d846d097d018e1098de11ade35e42fe85110aca018c19e81cf06e206fc5f681650456304a031c2131af235f42b28191034a1f2c25b84d709aa0dc41bc855300c60f521acc09d0136204c1b94063837e0d4c28884b500c6271428884b506a6018c43982f3042637842ea830102fa148c1ac848a80c711ac0318567865e118a235c46b06350f561098d790f9615946be8191096e135c1bd855d0a22287c17383d48acb084c6bc85fd0aba13d428881bd0382287c44d82e707aa0ec420f8565075d0f5644d835b136e15f41ea8565878a118a1dacd7908ca17f41da455d8a2202945f58511014a084c0de8de11ade15260b2822b1821149627a853686830dd41a0841f03720f4c6b64511842635e40d08d7d032206f4111450d9af217f41ba8465076b17c41da448d87e6123226fcb89181a08b46c544bf937a361c51244bb970e2c541708c0a891b0c7419984628847108c00a80111529108e494801f11d5108627a83ad07ca118a1ebc5370536150a1eac4f5001208fe09e881b075908f611f82d704790ed630a8306874b09bc6da439d802a24ba1aac09d01362e1c58a835518150dce5818b130456371a1acc17711890d5611a8dc685cf027404d82e717010cae1168da485cf2c3c5f182e1845a371a109c2130c890b6e49b8011154508c64918011151d089611589088447004c00e88ec8427004c00e88fc8423007453d414f803a235a031c2e705c2053c0a981af00c504360868212841f0f2417f41b989ea0d420d1c01511b1066e047805a83272a5c008892a82eb0d042b783a282e31374246415b8042007457140fd8ae216ea06bc22d0ced02960ad80a501ae03f42968175037a073c0b886291bc211946bc83151b3635f42ed833d032206540cd81a30972155c2658513045608c411182770aba203c3f4801f10f905c61ee83d3037a11946bc82db1b3635f431f833f067a065420f842706e20dec132802908f606e20adc0d7014a03f40ba815b06ae228c45381bd07aa0f5c0b8892882eb308c00f8aa081fb06846bc85db097e068406b8d791afa06440de8013014a0d5c4b840d7814a035c5f88899113a2f941ab820f1bc211946bc837906e60c546cd8dcb1afa176c108833f161e10841ee83a1076a0edc2db83bf0972137426585130a1a089429540d7814a068406b84651af2366c6be85db0322195c1ab87c681af008463840a581fa064c05280d702ea056c16d431783d2072216dc1bd1bc211946b78d9b067a0dd440982da82eb035c0de83d907ba05d416dc4651af2366c6be833d067e06541bd841f084e09943ef8a26839f13746bc85db097105d61ec88ab11520f5c1ea81bd125605c66f08d791bc635bc6be81710322068c0ba417d9bc235e42ea86410bb605f206bc0d7037a37842328d79062a366c6e58d7d0bb6181c0ca826502b60cf419f837106f6107c25c84dd0996144c11a881d037206fe23d8331063506e65c78b1b0c6628a20adc1bd1af235f40c884651b96378432084b70ff2135a06bc52d07ba0f4c0de8de108ca35e46b786411b3635f40c881950336068c06b847b06620cac18b881d06e2202206bc3d707aa035c2ab84dd09be12dc4568817067d035e26a850b02c902960c9852d02b630bc1ec84651b960e941ec8de11b020c2c1bb8a2b08ca372c3038b9106e20c246bc8d7d062a35bc6fb88af083e10843108b1d046a02ec0b285130a22058c1d08409014a00dc0dc825301ad056e0c9839d1bc235bc0ad8025004e28ac40a8b1c82b711946cd81bf02b5064e0d08de11af236046be85db032206f40c98013039e25d418483210aca12fa0e7c1a10026064c6bc8d7d032206f41ec89748327) (ReplayFast.packedGroup 6 0x14ca531c27114c532261388dda96e3109c6444b6d96e212a42518b6c96e32dc42528b7a99b7129c2568b6c913307bc44c4cb98056149a5cbc22d172d317e139837898b70c6c0a68028984b0a8410a46599bc235bc0de88128a2736cc32c8512982b09c449d4be7896605425d1cb2301322e4a2b5c56b0cf905360a6881a867f10ac19f4b9984e22e925cbcb0b04522e8a5c8c26f04e630222e6c26f045235ca2e1c20b186113ee2e185cd09f52e3e11a8ade9633129c6a5432d824a09bc0e084a700e1044e294811306592c5610585aa832306840c84b03877a2b0a513c49f144d172621a884883ff17240ff4ae385b206ba56cc4a5095a336a569c435069d2b461378d6a944f12845134acb9b8a2abe1148dbe950b06ec2ad4a7b84e63312531c1bd0ab5295e161813e94a3007453a4a4f949e027404d8b02949f2e3404c8b18948b2c5404c8b8690a312b44284a2789363332512c1870b1203522f4c3bf030d0f062f483c09407008433649ff803626b22f6c0190bd920a64de801913fd17b600e899e86130c242f6882893ff005c54a49b99372005c548466d8036007c4cb464f877219b20bfc207134903ee0bf80fb0c9d27f61048207159519b61db8aca82c719b46db816291cf239c5c345c981e216342e4484f8416213a4bac021182102160dd808492cb10d40a8492f8042246600e8ace91f30f1c1d448f791ee32e42538d2c91ef126c2508cba82c705bc0b148e780262462472ca95002623ca46bca6d01322a020b1c22902c50c7e146831e91670c8c49848b1963a02645c848af982605dc5f1449d893a126c2518c4c893b312424e8c52915b09cc24e8db08ce3172c33848ab803a004c47b48a9802229b2453c01d11f12296008892e9147004c010801d11e5228600988e6913f0f6c6ea8828913b0b2409f480187761872184c3db0611068e0d188011449226e1f9831c91330a740d743d188220f42444c295042d221e6e083a09107129c31b485f85323802428c26f1b61207e40f8a61094e2912427c26f03f9207e25284ad1491206642f884f016620623ebc7d710a202c440f47d7816e02d43eb42a380ba0a8c02f488183d20252439c8731406081c52b487d8ad6199a439c209041a27f2324c64909f91826213826f1b9902ee30480ba907f09d46b547d5804e0ccc1f6831c85cf05bc11a816305ce1f52418c83f1062298a41fc3b7107d06e621781b88cdb0824336486f884a12a46e4485382ba17f241fc3bd13fd068e01081a290630edc1dc8a028c37052430d4305894a0c12321c49b0c85180e2a986028b6305242d8402d829200b20b8c49b02e10b9622482e4823b113c08e458f8556163a083c03d020d0bf617582fc8bc30a242f041cf893e073a2ccc40d0b31061e2078852830b061c1718184902b103c418460189662052178c2f10c01177616285dc8ca70b1c41f414d808205320dfc1bf07b2194a42dc37d038618f242cc2d905c608e242ac40b090214a22c7c2890486163a2c8c2e30b030b7c10a423781aa08dc2c8858090a7095429445b1881e09542d8484d84de08ac3b1484b807a0d3a2b2c4a70ac9144e2a28512909312c401e8365069d16562ca808c908f10946cc461f87b2187a016c255081e00b22eac45d0ba920ae1ef858e8c3702c4123880d026112360de848c820f0d8c314834f1056041c17d430586ea04f417f832106a6186c1824631905a118a0d9c1b314d918be318862e908b106407148438382129c26b4841916a0824458483f818a04fa41ec1ef012d0f2e1e5846290770a7410a43d789660f5a0dcc4f503721fd41d7457f88f215fa41cc2af04f2176409747eb8fd60bea41bc1c900f5043624d810c8c470f6c114862282a70f6c1148dc2829b054c0a68025070201f241ac20703f920ce22e82bd025d045e08b85950111021e1928086836727e40928a80836306c416f81b2867b129419e483184aa149a417c429074520b620b8411063917de15085f6905701041c0834c90530f6c1d04827904e20a41bd837d19ed20a6682837719f9209e52a8a4f06ea2942412c1e900ee024a17ec4630826104417e4175884a05d2411ccfb064a33b2410c42f037120760f6829705d1205e0f584e88bfb12ac2fe4815885e0d3a408c2a31c01178615582430bc114961b08524901f0a9426385408c2b07dc04b448f82ee123c30a81629013104c20d80ca900f0cd424c47ff88da12523fcc36705f50a16030805d03de0252141c27104ea2a1210dc28305aa0a1210cc21b05ba08623f6c2711b4d1f861c081508fbf0eec6e445d5857a153a0b8cde10baa05c2031c49f00c51f2e1d384388cc70394700459587be1652270c255081e14a4094c4e10252198a3e3c17702c119de13a8194810f0f8411a80868cdb08a40fd46438c86200a32bc66d0a6119461388d7e8af715ec196463f877e16da31dcdc51b7d03f60218431069d01c60ca80fd00e118b601e800c8c5300f41b1834c8c4300cc2d742e5828e0a4c02782e48c3f08ac31e46159bb218ea185c653061517e619184ab0bf1183e38b871b099a1c02303c74d09961d22302c1bd02c117f61388da48bb706f40b2450f8a1e19646d945ab9b5e07ea2b8c343086d15be1798021084515b603d83868acb06f4403455d896200f41b2834c8917129c2454549894e0642292c4b10699)))) (q (q (ReplayFast.packedGroup 6 0x1aaa18fc6af063e1d426fec71d00a61b3242ec28d05260a4442e456b84da11741378271025a15ac2a64df58aae07843f44df388ae11743df4df189f2093c2934deb81920afc25f4de987b6355a6f3cc19002625a26f1c1bd1a3505860b0816d12d130d6004800704360b0461a4ddd84521ce26dfcdbf164109a62b582689b9b11cc0048dcc9bb3000c236831d19070fb42314acd92b6301c6598acd040e2f8411e8b4d045203443a78c830d611ab62c886ad0391375e20883e90a2204fa6eac76d06061d926e6c41708260eb26e3c36705fd3706603801d159913560048003019213540664dbf80422d92248c491030936f605580a70d3d36ee12f8c249b6f15bc54a4d89830a11b420d82611b1136d65478a9511d62a7419481770e1536be19b8da71b5e24a449583231b5536be6d3817717ca0ca46d5c79509061e4a6d3c7170e3212043854d9f854a06ba2f3c5e70281367614d8280997b1e1c269873a987b2a7c0d28996917322e465e462f8c5e307c61e83bd153532f660d8b9117252a3600e8a8c996f10ac13a8780996332c41068abe96072c0c65b83bb1581193e3278cbc81df16ec2c680ee9b3307b414bc2970359365e130800700a20182262c4c50361344e6cb8207041a344a6cbcaf704122b5a6c1c2610301130e15284c303e206ba580cae104122c0267dc1c90e6d334e00480071b0527ae0f281c8910707f42e5888293c333ec66949dd975a10945d749c18012001c14a8d82937b16dc4f5826f136916de13a827113610d5e2db81a113ba0d5c4f045b7937a0d5c4e0459785a6165c08a444b8092012c39343c188960e7c1fe83c10b6d34f60f881ac991f01d41c3444d889a0cee1c6833a9133001c02e889900c12ae653e8ab904522b722c0c5810826323a2c0c46d000620b423980090e5a0c7420d8733030a1a9c37f8aa30b02202428d87210a1202d469ac90f00262c822c0c00308da0c7420d86a70e66095401483fb0012095c66580af01920b1c11d85030b021a1c01880d50aee199440a84f71ae5160603a85810129332e2398cef04792a8e0c286ff0d4e1ccc39584730e3e140427c80a711fe2a8c0bc8af6991f10541f683eb0e4a1ccc353823d0e42061437f8487006e322e4a389850456258a0f1c1e30115320e12f8d968abf04942af4c73878a118a071c0c9019a10640714c39804604cc064489b804e226a61ac105179b0a6414040bd845205946ee80bc92cf128c31d48ff91fe249c49b820b11d523fe47f8967041a23c247fc209040e23fa4c1c983126208244b14bcb887a0d42569c3c910d30bf41d6478b9bae05823c4c7890f1611da11fc869047d1fd643487f48c6321a431841b990d206e21e5c8690795041e434810685fb21a417e481d90d220722b3c8690acd1fde43487f6884321a4210427d90d209f240dc86910351466434851888c721a423142e990d20ba2513c1f109d121fe02b883c81c7096c071430f861e0bea435ca2715a5037e06f812a8bdf126c2f747ef894a1fba434c87f10d20074435487f8026004443f455986c20bea037c55900dd2e360c084989467067c103871e9183105420c83ac917f07cc04b48bd946a28e41ba8a32917309d445bc27117091ab616b865e8bcf0b1c0658dee8b4f0a8429f457b827e050401180ca8887102c01a84870af6022a216c42d1796332c69a442d885a34f42158bcc885b109c2128bd081e70bbc079433b8676110c2d385e708591aa635a86a9001a1a9c0c586aa8d531aa40c586ac8d6b1acc35a800c911f07bc0d646ef8dda1bbc006488b80aa047a442c885116e222c1de88c0910b223c44283bb1171223e1db83b9111d224e45e889307b622fa40cc2b9025d1f5e3eb8818971730d45c98b8d084a2e2a61acc39085610a461a4b9d9c0e2c82318c63107112e6e64e8b9f085632125b8cb71191e2e742158c8296e32dc4214842517352dc65b88ba498db0d0c21e4ab3973e049459a4315898a0c521aac35518da31cc1dd8aac86ab322c1aa8ab299170ef41dc8c8a87eb0fe41fa84130635365609f807a84970a2412587e89b1f01d46f744ef83ee024a11fc4ef000208fa6c6c2a50a7d362e24c8d89892607d40c04d87858e08ea6c1c21b05020b0c0824d7b852a08526bcc259030135de236825d093135d63a9875706061d6a5f0cbe1003a2aa26b9c2a1042d32be1b182fa98b332ec0e18c5896070edc5814b198376070c657492184e2248256cc01f1185186e15a861a8c0711543014ad39632127c56c4677895619da021c04315a5259602189648fab11ec3ea46a585de009402086a481b706f425380da9ad7097c10b4d51847a1ce262dc2ed1b291a9635284de9007109c6a844df8702009462d44d789ae137a2f7c8030bde0c1a26fcd811ade0c1c26f81609a9709bc6c94b89837a2a82569c4b315a525962598964910f0f644438db4962f2e2404c8b169a6f104428d40b9828a052405c4d2d893207d42734d05803e2afa337c01f159114c6337853099f7109c6674ccb885234da64cc01f14e119c625384ab16f514ce338853289bf059c26f465984b208ea289c4a70cb1136e251851289af136c26b4a8584de2a12246c4a709192a161158a8496332c646654c959932128c64a4cf7999e128c6664cdf84e6337a678c1c10329298e1148a6299df11f428a4ced89a6) (q (ReplayFast.packedGroup 6 0x93e004800700061bbc11e86eb16b607e437484ff043107ee1fe86fd0aa61bdc22a8e5b08e60024001800708e214b405784d5019a0324373821d04b60aec6b685370dde107c37d85050802330c33c867d077e17ac1f181fb18d6378c65941fb874618442e581fb049e0a24293884104121f945fa81b7180d0ff637e86f71cb611cc004800308e20ecc1d683fd0a6e1be41cf85351bd608f229ac6f70012000c06686eb0a16343c646822916e90ff6004847307660eb437b83fd0dfa396c00180070a5a14d437782b10df614146618679077e161420386e91b760324350823d1c1a205412a8b750776034a72dc46d1bc910161fe84050f21390e22384450dad25c63278e4906aa06f44b847c3863a0e22303ce430c0e134c26787c2880b10141ff87ae8aaf155c2aa87c09c5336ec280496d960625b45f2c17902da31ba4b6cdad12d911de23b81ad0e1a1c3c388870b0e3601145f24dad9c4622ca6b8c15d099e28e2447c057111d35b615f823a95eb233c087891c94ef2bd453b8e2896e7019c5324b6382460f4c70680b70d6102960f580a496bf0f7411a876c96530084693493f806e1f66494896d02de24fa0c3c187081e16262c480d28a670dd43ec8d6c86f314cc1bc464984de08243248dac8ab30d842ac841705fd05fe0bf820b0412265a0b8c32102e112e612f834088df12e459440fd886203f42378b1f875e18163fa83508a9318146b88548956b14e41b64a798662392a44ec07d113a01fa53bc16d02f22ad2431ca7710c629fa1dbc3b714fa2d8c1dc8b72876f0edc53c83bd16bd29d60bc8d1290cb2c7c589820b14d90ede1dd83b714e9174603a814285230934148809f0ba20452431c3d914f1218643082ab0562218a430c865056e218272cc4551ab91f8e0a28149110a1f8a6bec0331af938ee0bb89249c43081c1068b589c3f00644ca4d9b9c9223fa6aec5530b7d354e260836899a3387c57a4c2b813e02843ac4c219c2629ca5f2c38f0aa611641af4b03925222cc1948325185524a64948c2102ee2f9257ac8fb1c4223aa579c2df02411fee2b7896c8beb2314467816f118d0f0e1c98445078504462a9811088c3101420687fa86bf111420284610bea0d7a56ec16d02de255a567c9e71c7625224f3c16d02de26024c4cd5d15ea0eec6a9497192e223f41de89888c9f2c0c3278cd093972b5456e83b7159d1fae689817911fd17c654d8af304122b520bfc9cb02fe279a19ec3750be2366c19e83530fd525561e58dce85e72554179892517c2255c0c2833702de395e191870a9cab070c3214e5391de249228ec1db0a39204602e881100bd394663985109c9f11a428044ed89da146c726c3ef08c523be00e88ee9c971fdc18e457d8832118a011c0230af9066e013846d063a202423140398072066a679c4ad1b49280e5018cf311e6003c4cf4cf3802e00444664cc7885210ac663423f847e00a23f0c0410fc1178641684628baf081c68683b919e509de14481f90bc2175c13b4e4986aa05b4317481d8836106409e836a89f7091c05a80d289e70b0440e4359841613ec1ac43ab85aa0b7c0e3431389e60eb41f3846285ef042c0828299024103ce2188e4901e6392c17b83130755392e639813c9c9311cc1a885670fed220603b88809c8f0d942ac82ff1c8b105c2314549837a1522720c25704760b5410b42cd820a0b340844e0985be0b8c10b4cc388aa330a4efc45513bd16561a4812c8a3b0464024859481f7052422380a10a3900d62718035090a03ea6f8c44f056e141c2a6880b0a5126d60198247081a03524d7ce131c1229ba2dbc9af0b6e26d25c1c29b05d122de5c988b7170516be1cc840d0066093404f85ae9afb012c04f88c28787101417a83c2866b0cd409e42af855e04ba676c4c109cd330e282854c93e302c412380d4880f101c6f842cf82420b7c04b42cd8586050a08bc2cf059a045a4efc50b0a99078e1cd81e28c1727c43058cc30352277a4f8cc2d137e06945fd460b8342067c4f84425838606f4526423f8fea373a0bac3c9047d057e21284ad04e205d41d1860b1afa057c67681949c57387c715867e9c1308b470442259c62385a0f0ce41044a243a0ecc1e103b21cc2721c7410f5213343d646a98012000c00386a89c8338c411a89689bff37fc3584e3f839201fa71eca1f1b6228ea71dcc9102f22fc24a5c93d129608244914e3984562d4e5a883d916a538de5ad8b2104122df271ac6851c6700cc38544b78e1a1c5c342800708e2017c37f84c9009a12dc4684e31845a08a44a64e2f9c5e2432716ce2d191638be482816f120d38b64578e2d161e2cc60bc8b309c5b05b40bb822b188922be457816d02f23192715c0350d6d38a654781771539389e0b7892c9c4b00cc3424e2382de24fc19189409c4305bc47648b3925622cc4944e179c2e249a4aec27304de257270fc031006e1a4270cce191046385a70ec409081a1e3a18fc7050ea61b3c3ac8037063d386e5f08271129d208e41183270652339a70cc927181a0c9c6094e17927a05bc4b14c15924a30544934e158e02055438e4e13845208ac53f4e118e0e00dc3b24e0f8e0e02d43894e0d9c1a1db405886f69c1b02cc05a86ea96cf2d745b383291215382e36a86dd06061b6236dc0a7013e1b6a702c2d703912cbe5958b3907b22cba6ffc6a302ba) (ReplayFast.packedGroup 6 0x16c36c86950f1a1eac3d48729009212044f94d3980f2072a686c7970f26133439e48958e6a1cc4266871c897f0b1c25f4841912a21043de4d099a3631446a18afd1987081c6ba4c91990e11b424984730a2a1c6c38c87131b4e14146af431785920c5a643cacf190d32360048003019611b424984730a2a1c643518da7112a383c5bb4c879b5e310a0c4c2d70311225644a87bf0a0e1db2506c2c914191f0664387c1090a1e52643c483090e1e4a4f3c7ff08da11cc28a871b0e321a1438986a31b4e1c2c28280331309061e12a818692f338ac4a4897906ea25044b9816f125525e64bc8e271285252649a89e7129130f624981848daf1b2c38f809f0d4d112e349844b0d951a4e36b80490d251b5e340804d0dad268661e819f0342268263cc68d03f21a3a61fc32502da31ea608cd3f064a25fa349c44b0d2527564ea89c702da2342225c44b009e1a1a5d7c68700661a9a5bec97f0342255a0f5c1eb03912d8e05a8b30825304a429548938012000c06586990d1a1a1433f80b50cc509de15582769057121c64947fd844e20aa136c16918fe321c64984ad090e1ff20b4c229183205bc68a402b815e2cbc5b18dc11c0e2dd411487730ec61c1c2aa840104a609b40b781690a52224c0154b759a020f6c6874b63815e2d7c1f08b53185234e40b7870696b31b4c36786d11c1607e46804a0d83ce0722503ca09140e06f4506468383e60602035cb590dce01ac3414b5980da01a4344417997ea05e46494b29969a2ce40dd8a0e83d307a40e343b988da11cc28d80091182000c18e8419027a2ca45ad8b2116ea0ee45b24863864a1c2a1dcc8631b760ee410387589653106409e8b59165230ca5acc419027a11cc00488c107b630fc0108d28965f2cbc5ac8c7f07b632325acc3dd07c231e25a9c22b046a2d4a598cb2f1c7234d258ccb5904562df2517c003000e07240e581e900f91fae6e684628cc738bc3f58662916b2d8c70686a090cb11cc28083b70eb21ed43d988650906344a3f5c16d16611f1637380b30d55198e7178b0f02ee2c6a194cdbb027a36242808499077a1c6438287110e1623fc31784f91a26175c1948ae6877b11cc280813d077a18bc581878e877b29dc2398501027a0ef43f58752877b11cc2808e1912da081c3ac875f077a0ee42438d548c232b744928177180117662ec817702f2287a2f5c1bb038232422ecca2902da28da29ac5d90a6a28ba2ecc1bb038231a22a7c54f17c116860e587448a9f2c645204535837a295227dcbe104562d3226acb0504562c2a1fec3410f5d09e65f0847308da087411482350a3632ca125cb131c4229ca0dbce5b07fa092c3df853504f206dc12587bf057a17ac6f98e5b0012000c29680af09aa0334064874504b635b43bf826f031604b439685a1098619ec3dd84cd0a9d09e60db824b0f7e0af41fe85eb1be6396c00480030a5a2f84115876d047a02bc064825b1ada08ec3bf82d509f61d6c144827901ca039c70086dc89f7096c32f823a84970ff40db8e5b0012000c296824b0c2208f4064825b1ada08ec15482d50f8a000c00480c909f602bc6f98ad5116a085473182890cc609e609685d904f122d656a8009000e040c45a80e70dc2141436f4ad58f0e14143c248b597560f645d747c59cb6184472e823c8c2322d41fe459587b20f745a0424b87fa396c66183fd1cb6002400184d5019a032412d8d6d04760b5416c824b0a7206bc6f585950a0a1e1c0c5874c8b2b1e140c5874a8497396c0048003019a032412d823b05b20aa46b684d5015e17ac1fe81b71be605147208e63030216542a985050f0a1d2c38c826f049516560a287870e9a1f1438d826f0aaa092e0ea85950495170e2e1820704122bb22e1c5c3152d17ae1fe8e5b0012000c2f5861107b2378c0668d091c8239846088d0d15aa0834731c7610a0a1d7a730c3fd0bd618446f18e5d88e6000c0048e5c9a13396c1fe85eb0c22378c00180090192033412d823b05aa0b641ec8539035e37ac6848e5f97f2007455f4d09800600242398e5f1cba342272fc003001211cc0d08c111cbb038c1d64deb8e6a14143994de387c233f6589801d14e518462f583fd1cb61844661c23d116b210444ac5050a121dd2420c7c50a161dca308c5eb07fa396c004800309aa032427d86110df31d34282874a8c23329c63081bd19f917ae3df83fd1cb611cc004800308c614d406488c10832106c6dd87af027a36243ad85011b361c4a29ac23d0eda141c3de45279832008400c8cf5195e27a227dc00308da13ea1fece5b07f913ee18e84b98836118a1fec24f07c72a940088938849f004c00e890083f72f845fa826f0c92327c29c8c97035e068439141b79cb614b437b86fd07fa1bd40fd823d0dd60adc28589df0cf2161412783e3036e1a847068403048e13ec06a8b39164205b410386e30dd209746bd41b79cb61bf41fe86f503f6093c1f186f70a5a08f437582b713be19f4285855309721ba4293823d0dd6090c44a8b391642080c3f28b4d036e06640b486e70dca1b8c13084f28a4f1bdc11e86eb0a1608a45fa8207135d0f8e37b823d0dd6142c5ad8e0d0afa1a82127c6f70a5a1bf472d81fb047a1bac15b89df0cfa142c1fe86f50aa6002400180070dde093c70686a109721ba4144824303f222d46358c190fca07440b48d830dc5))) (q (ReplayFast.packedGroup 6 0x118c06c8d87066a050c15482d505b20b2419d865d0e2a13fc10b471588c6105c1d88d6d09ce14e426082fb079d197623982150af714044f344bf883a118a19dc3fb083610641dc87910f5e1b743df87a50e8a051c223838f08b2134c6ae433588da000c01484730012032c4048419027a36246dd84990a020ef438987050e161c3c3648711060602ac2e189ca84bf06dc06c85031b0e21020e3c503097e210206cc1c709720cd41d881c701b20984236849900060c7412f846308320ef206cc1c708c60984389825b0e0e1c6428480d907710cd60e382d7036e118c06c813e838f0b7417182d7036e002419a81c7091215ec12b82590a720cec32e87f9012e113434bce2b0d0a38cc351465d838e06dc16b800905ba12242bd825908da0cec24c8003063a0cd412b85391c0211341e086490d461c1438586c90b86027c1938d131b69192653b848f0d6e1d4c04f86d4891f00dc5818a750d5d1136236849911fe1d7c38287530ea2385c243895704de24721e0c823115e1c2a19dc335038e06dc16b800905ba12242bd82570a7209640a0846305c611cc23887eb082e380429b833b08720f046fc84c10392120c418860713ea1b6c5648aa115b6192454443c1882e001c238834d00ea01e424188310d2e23fa19dc41705fe131c43241c7866a14e410c89490cba0ec4072833505c60b5c0db8463082e071c432833b0e3e1d644fb864f01ee1d440c58cfa86770cd452d85c90cba25240db826308c6071c432841707f608741d880e5000e14b455180f90782017c647833b0d7a1ed43cd87a30f620524226433b87f622146cd87190e261c54386833b0e1d0f0620b832100aa13042ab87ff0f5223fc34b88850c5e0d546cd8d13091e1a8c38a86850e2e13e4053844107360f0234bc6bd0e2200c434b4aa394b619740db8263038e001c236805b14fa04cc6f2823c94fb0b8c04a4a5b866a19744a481b704c6118c0e38865082e0ec407282dd05c611cc236812113ee1b6c514836b0a2a08f40998093089605fc4ce4a298762105c36d85f1086a28a43898711073e1c52514c4170db6366c39581551b6d27de3af86af0e0a1c7c3ac86cf1c920a4c2f14865882e0b74171846d100e0bfc5518367012e04842f786af0e0a1b3c6158a768bdf1b6c53b87190e221a1436484f9009226920e3c94908c6105c19a82dd05c606b46e382e312921974231841707620b5c0e381c9090620c435e871109861ffc2f7886493eb2bec68c8971840e313a418c64f06aa366c35187190e02029c27c81bd15f5120e20b87050e6e25c43ac41c7929206dc32e8463082e0ec417182d70266071c26187ff0f661d7c382875d0e6e1d64241864f06aa06ec4188a5a8f671ffc43987110f6a1d0c3d984831a262fb460081bb145121ce317864f06aa344c439816f03761c023d4c7ff0f7a1c4c35f87af0eb61ea427c80a715ed252619a8009000627d406582570a7206dc171865d026611b424c831d09d2252219dc4530aaa0cea4a4c2e3012a0b5c0e3846d0932260c71583890c0e25224c1c46d09321a8c382870b1b4e1a14019898293eb1974236833508e6145429c823d0432098a32ec3b1066a06dc236825904ba27cc420853913ce19741e782fb098230f24f3c0090006032c23684730a3623344f386c50d5e1af435884f90db62ae24f3c9e70ee61d3c3b584f9014e2bfa4f3c0b51672308471b8c2b0d9d2336004800301961ef43b687af0eb613e46de8ab887c32d8c3b9874f0ed613e40538aed14fa0f8457f48958012000c065846d08e6146c35f86c50d5e1af43588b2f09f214246a28d5907b62c62226c55508990cd619a82dd13ea06da3d4c7bd09061eea2e8c7ff1c561fec3ff8daf1c4636aa19ac2dd05c606bc0db8473000e11b419a85d104ae1ea423185430a020f2c20b8499112a13ac02d89e71c560dbc2258ad91199225603a80948f53174412b833508e61ea428084630796105c171846d093213ac001802905ae07243038c908f530b742a146db9b7a1b6c35e45ef91fe034453b45d18012000c06582d7036e050c2f780730ba211b4239851b05c62104273878d8c0e314400e8afc8bdf06dc16b80090ba2000c065814305c6001c71f45d1866a098c10c80030012032c16b81b7028601d400382dd05c606bc02d807906e2118c23684730a3613fc420841d159a0c842e8836f089627644d589a711aa03446ff45d185ba0b8c0d7846d100e12f427585d10f1a2fd46198c51189606f42f7478d8f1a22540d087a88f1b00644fb45d18f1a357a19ac2d7036e00240018259019635542e882dd05c606bc00381b7001235546f1806104b20b5c231857b12ca0da40c283350796150a6f1c2e3012d35b62368003063a11cc28d88410c0e34226aac00904ba000c12c80cb08da11cc28d82dd05c606bc003805b1aaa35b42258841139a00744d34d6d88e608cc1b7836d07ae0f2c2804d55800e0b7417181af00b60b5c0db8d5506da259409f4d5588da001c16e82e3035e016c239851b089621042a189cd0a020f2c01089ec9a7f38ac2fa4cdd959e25245f881771885335e4f98e0295c707b415282e88d270b54571444b8d26112c3934c979342266a4face0113e711cc23880f901ee14da3d4cc4b192e27d466e816f0a911e366498cd7188a26144f9816d0a93067c2a446d9800e) (q (ReplayFast.packedGroup 6 0x6962368493030a06c40d2870b0d461bfc3428da70d9200cc02488ce834b06c423684931c56076470b85f5079e1f044a3895712fe069439987250e621c841cb822b09c206942b241c788da124c0c2804305f60aa40d881c7089634fc3858e25096d0aa62368493030a00ac2388539099214f40d68e09130629dc3fa823284db206c01541c783621a9c35186bb038e19fa119c6db05521b3a0e3c04d06ae27520dbc02b103600ac062823d058e08e412d825704b2118c0cdc46d093211cc20883eb07ce054e28083bd01561c1208cc5c319fe17cc606410f84aa162440a40d98f6a1b7c34d8733088e0462052c46d030206140fa8492805714b40db80d908c600ac72d80a48157061410c813d11fe0f042e180ab0f1e123c38840ab8c5e392468983270e1502962398009000611b46c380cb1012066c46084191b76071c6c48499077a1c4438c87070e261c1438d8407056e202c4ef402b805606dc239800908da04fc16382c90a3e02940558821021e21040a98d0f18d632cc6808b5b037a0f6c3a24153836e00ac52b847108e604fc16a82d9058e14dc05280090156208420f81531b1e37e4420810f08da147c66b800700ba06b422589b31356278c2e689d8821f00240558821014a11c423981b70056295c29b841f08da04fc163851f021d054e2368473027e0b1c28f82c905b2001c238834d19da181c087c10f10822f7464d8d4316f233846ab826f02a5043e68d8b571a162d7c63440ab814a11b40db802b08e604fc163851f08e2295c29b82c905b20b5423183fb01b211d4004800708720e0c2b18dcd078e0f141d982170a8638044208d6d1a122d6426184c100c202ac0a3810f03f730640108cf4821f043c0fd41478ed21ce42698774821f26bc087871481572c2c5e38b970f5102962388473036e00ac52b85371bde118c23a8009000611b441684df0ac500ae0db89f30156118c0a3841708e60364052883b0a0200ac1d88389070e0ccc1978043030a0c5419d40ab88c6051c20b847301b20294055883b0a0206dc09b8133047221044f341478156029401580d9036e000c236831d028e09b472d82331b0e01d402883830986010c2638c8d0c4a0f2c2e8426d805606dc0e6c1330711051e25f80ab814a036441d800308da118c20d831d014a0ec40db826d083211cc280841b027a11b409a8133039a362424c83bd0e2221cc38240a5836e0294099802b071206dc0528133028e00ac1d880e508c60364239800308da0c7441687d5065e106c0c283e10a0227dc5148386814b051c1d880e508c60364239800308da029418e882d06660cbc20d818519960f8428080ab13ee279c36d85f114ee0f741db8710814b051c23180d9014a106c20b838d07c3086429d8214871b03640db8233026e08e41d884730a020f82052ce5b028e00ac0db823300ea029218bc6d10e421d943b5868d0732028422380330a3908ce0158009000e0e1421a82cc814b06dc06c8d8710820c5c231841d0766051c01583710762001c02d8acd04660854052838d16422d6c5198a7e871b003c1c643cf8d3e1a9c024867e871b25f444f8976814b02944d588d501a2269a119c009000e09ec29d853d02120f3c11982fa862f051c136ce5b04d909e62368d8909320ee43de876d0f221c4c716848702d2324a136c463083236ec06c81b71b0e02ac0e383b8815711cc28087bd0eda1b743d7875b0156097e27c8ab8828f27cc0db40a58d7e1ac4027c79b165d00e60a581490cfd00ae0db825f026e0364099823912ca0ec4072846307f614b401580a513e614ec17480390a722ad402787bd0dba1efc3d2872d0f461e72052c46d08e606dc12f813701b204cc11c851b1082130c4f5878c805711b423981b704be04dc06c81330472146c4b2800300520ec423183fb0a5a21040158ae31bbe029426189eb0c0e350c6f48b78814b11b4239851b1082000c01487bd0eda1efc3d287130eb6092415b84591c6e153413c867904da0efc23f8528805706dc12f813701b204cc11c884113e6118c1fd852d00561ef43b686dd0f7e1e9439685550492051c15b84590526153433c867d077e1f9429481d103ba11fc1c684e50f7500ae0db825f026e0364001800708e200ac1c68317014a132218bc25f036e27cc06c813700560e3401c8e09026608e4420846d08e6146c4b280030052118c40e89e7082e342426086070926283418b898312f21b621c6c53d05d100ae0db89f308da11cc12f813701b204cc11c851b12ca000c01483b101ca118c003852d009e0da41b6803900b609f4174818100e60a1c403802b09fd013e2368003005211cc28d8b2f10820fec00380610f521c542258073071a1ccc36f804f0f3d0e36003806108da000c0148b2f0e2a0fec2aa82490c161ca4365871d0e4e1cd422c81470566134c1c684490b7d182e23680030052182c3cc8e0b08362d8c34f4799828e0a4c02787990e7e1e8422c82b309a6074c08847a98ee61da43ba86d10e421d9c3d1c55508b20e34172479b96a61c564d5822913d119760e985968b2b08a45ba44ff88da11cc28d8003005213fc3b187390e42062c5a68595168913fe2368003005211cc28d8b3087c311b4239851b112a0f844664483838607045f0433b882e072c3d9848284bf11b46f2825e85531b6c61586ae84bf097c0db89f30762) (ReplayFast.packedGroup 6 0xac23980090006001c23684630822105420987f703ca06d403d80910932124c04f81ed00a20c54273850105ba096402e8e01018e1724288838700d6281c0be829d035e0da40de82290c9e1daa1b4c015146106be46e81bd11b502460018007036a01ec0c28a2701220c5c24181ae863f255c0dd88e283cb00ac2318413082a1fdc23681e5030a130c24941e588da126434b87fb08da126416681e509d20c5e3e08da6859b1cf43a584870e010b0e51081bd143d0aa652581bd14750a7629a854e852f17542a586fb0a0e1baa0d7ca3714ca06f452340ab800e000c03e81cb19ba06bc2ec80ab11b205bc46d42778056105413b41b7836e0242149c389050b0fac23141b780061ffc003807b035e06dc3808717099e1c3a0dbc7c1015506c60d884c7036d09de29c81f188da124c0c289830d2e1f042fa8019126106de26181b680d701ac379869500ce1d020dbc1b1054a20f40158463082a104c09082a8835f01ac2418740830f299c5308a4910a228aa055c5d911c50246236849701221f045678c42812311b424b8003000e01ec37186850e02369c5b94035806a061c04884630156061c003827701f20a14236800308e600ac0db81af015609dc21981f10a2e0fd20f8c035030e09dc09a81e90056104c208813d035e259405580f908da000c18d841503e109de0c3803502820b6404a41af830e00ac23181af1bde08861f68388835f061c0558435070d02ae0c38035005611cc004800708da06bc072881b08c61fdc2088415075e024411082cd07da02541bf828510fe07cc2c884930a0202ac4fb422193e606ba0f8c02b08220f4c1a98d5306d214e43038219046628045788ac915d607662568654835f061c239847102820b0c29b40d99bfe03620d2caa10032268a0c3c03500ea01cc015846308261fdc0db800701d607dc30a8cd7098633b403040eb88e611b428b80030636124c3038185190e1c1c38c8da70e36141c6af40d98d522f8205ec46d09261f04608896c806b00ac01a80c10056105406e409f88da35dc6c54035806a27cc7018035813e001c01a805b00ba011413681b70056130c15284c7035e07440f687f508da125c1198a770d461c1c38b870b0d0a118412383970c41027e003803500b6017426385911b3d00d601a8219006a09b40e381b708da14e40d28499008f16442754035808e09b40db8035013e08cc05e8539192e268456381a9152102f62368493017a0614131409f8fea00aa01ac02b0fea11cc2808035008e065c0db826d062e091c119848f01d6027c16a82d7058606042a184c1089605fc18f409f813e04fc0578047032e00d40db826d062e08cc23680d902ce126466840d98466091c70e80d30b0608840cb80d9091e04f40ec818508fe061c0f1ca8f00422ab20ecc46d093217bc38240eb813e09b4015847308da0b6409f80eb03ea376423184111bae12640a940eb85c609b40db81a5005614e43fa8233017b11b4052849914ee260a023c09f04da00ac2368047036203ac05e82d903da07c409f84971bb2118c2088dd70a720ef44c14047813e09b439286870d962ebc0ec81c70dfe1c94236804709321ccc2438af483b31b2c36b8047808e230a05ec035013e09b40d880eb035a0a5c16e81810a7211347158e34806b027c13681b70d621adc33f80bd0d4e06c425a80eb0d5e090c01a853d035900d60e881ed03ca07c43518dff006a1b0a075c29d0b2206b205ec6b70cfe0e6434f8039009202f40e386a31c56091407541c784ba16440c040bd8cfe1a7c02481db032e1adc1cc80390d5e02f471586a3038e060416b82dd0282122436280650d66155404483df0b1d071e16f81e709121aa435981f913b503ae43381d8817b0e3446282071185027e13681b7017a03ac0f180a5030a07d416e825d08fe06b414981c70f2a1adc3b286d50d221d4c024809f091e061c4cc41c7836e09b405e80eb03c6029412e818508fe07d416e81ad052609dc362869b0dbe071c3af81db0b5d09de0db826d0a5a039405e80eb03c60294120825d030a11fc0fa82dd035a0a4c1ee80390aaa102c1e784b70cfe1abc0ed82770d6604043608df10d8d12de01986810d16027c247818717c226640cf8a8e891f2674549819f157d061e114822b030d0f76358868d0da21d3c04f8598879f0f3c1c6840b0aaa00e419d867f0d3e0e640ec43cf97c2248c0cf88c6871b249c4a8819f11950cee114822b14490a4e39087330e4a1b5c38f86a7175e23ac47688f1041208a42d141e380721c64383870b0d461a14364855504aa00cc1cc81d909861bfa0ecc29303b6012404688c70ffa232a075c0bd04da11cc238846d02ce38ac24c85f501d6071c24386d50d22012c0248789098a1c920e3c69b0dbe012c024879f098a1cca0b5c773090e1d92075c26d08da059c24c8e2b0bea02f40db89571262067c075868d0da21c8402584c50ecd03ae136846d02ce126471581b708e6145c64540bd84da06dc015812307a611b424981c7034a12d40758e2b0f82385c2fa894712ae24c40b5819f03b2078c27180bd0c8e1b1435883bf045621520f1c4c70e4902f620684e3017a19343468577045203520ecc4c70e6102f620684e30c9a15e42bb81e301aa06ec05e40eb88da124c0c287070e161a8c3428da70e2e00cc075894712c6193411485771369))))) (q (q (q (ReplayFast.packedGroup 6 0x11c440b81c909920b542a140e788c60fac1c140898006001c2b6405b8056012440d80350012001c3fb805b0112046c1b5834305ed022602d8003001200d4015804908c61054063881b08da015404483e1014a1a5c24c819b11fe1ba43a787050d5e02c47164089806a000c00382d705c620dc03e405b8056206c2318003001200d420a80c700ba016c015881b0432118c20a88bf014a07c41718cec80b700ac40d8053000e11b402d81f3030a33b4249407d88e60e1c1a1836507ad01762088415043208cc1e9846d0932066c53b870700ba2ae2024c053006a00ac23980090006001c238846d0092072c517807d05aa0b5c16c82c1042e14dc40d84630fee1fd420a81b108663804119808919da124c05280d994ee36d418b8d130e0902260038061012d012602980350006001c04080e701ca05740c680d90e3a1b9c3a087390d12051415a845b0722076c097859f06920f7c04480490d9a06641208737051e090c3f4887b10f2082443b41998e721b9c0048003018e1aac0f780b1033e282206cc15d01ce259401a80530a5a036413280070006020410f81b881b3001c0018081037207640cc829d01ca002408181dd038a0a7c10b825d048203640638a0703fa08a40588be103161b920e2c7510eae1ba40e2871e84830a7c6b5418d82ba039c4b280e5000e00d4001808100a600ac004846d0a5a0634085841f10360c6c02b82410e7209b439d424188da000c40d831b103e077412088bd1b2228d2120c009000608a450380c703cb10542314091812229720eec6eb0e421da43b181c588b60a2c0c58838831b001c01a80030102039c4b2815d01ca0024132827b031a09040f281c51ad6031c0f781dd043f06640fec0070006020414e881f1b61077600380350006020400480c703de014c38e86e70e821ce40ee874b0d56116c2aa80b10c36067450441ef943e288c0dc8ddd140907961328007006a000c04080e712ca057440f81e5144206e46bf41e5831a057400380350006020402981d90e3a1b9c3a0873903ba1d2c70a828f08b61554130861b0d55076614e82090331071600380350006020402987370eae1ba43a7871f0ebe06e40a282b508b6074c2aa88190b3e0d242e087e9033a07142698760831b057407380e5000e00d4001808100a6222413e81f303ee061c0c68199037208243ae87570e9e35c438241b9858628aa0ccc2a914cd063638e86e70e821ce439b87010e92051415a845b04860a3c6fa8349025d061e511829d1c2a1cda0aec0e712ca001c01a8003010200ac236815d0372015a0aec035032e05740fc81d882bb00d40cb806b01ce001c001808100a6057437387410e760ad40cc81dd031a061c1208243111207920eec0530e3a07741bf874883331d044b2802b000611b41be837b10360c6c6e88cc0831b1c7414781d8830f00d4373845b028a14b4088874c82bb00d40cb80e712ca014c015800308da120c1598187031a1bcc37281d303321b8c0ae8c8506ee31f40dcc81b0635066602980350dca01ac29681f304fa0904130825d0df61a840f2855502920a3c3f48dfb052e1bf20c6c035032e01ac00380030102014c0368729012a120c03581f31c121c3c0f2815d02aa2fc20c3c1870dd9039e0038035000602040dc80e706fe01aa0c3c06d0ef5039e0c38007006a000c0408053005600240738a23053a285c520871d0dce1cec07681a1033e1d1c52989910aba015c3e584210871039e0c38007006a000c0408053031a07bc0fe871d0dce1d0439c845b03f21cdc0cc8a1501ce184c3664199856a0514145826f1426284443a812f043e066440641fd83fa09bc0de8a1283fb288400e89fa83df1cec3bd84d11c7a06f45258db1144106e60c38007006a000c04081b903dd063650c8a491456299c137820903fa1c8c39d8da3031a36ca136c1f904321cda0f7c47308da181c28b8a1914aa292451c884d14d106e6236802b030e00d440d8053092606142368493032e0c5c0dc81d9843207920dcc1b9090617ac66a41b98e7638540fc8c12830f061c0dc8007006a000c040802b08e6002423684630822105420980c70636015c0a3851703de09fc16b88891c0207620f7c2950532076611989ae837300d401584730012000c23681b8830f00d4001802b08e600242368187037306e423181b1882a145c06383f4830f06c41a9826d006a00ac1e9800700060204236831b00ae061c03581d90536150c13f82d705b222240f281ef0ff2024a0eccc03185e076461b41ef8412008469741e58e6e1d5c03686e8830f061c50c41b18006001c01a808100a611c414d85430992217c03084ef00d6112c4c940538056206c02941af845608b459a41978dd61da4036873880bb26bc56f8ad7152629cc1738aaa80af209c14e874080a7065c029805102fa0b5c0f5405388da12640d8805d032e220423680030636015c17d805303de00d4015847508e60024003847109d227ac16a82d70d260b0425a85390206377c3fa831708c6113420a82330c92223423b4197836201740298057005611b42318411082a065c0f28499035e29dc11982190a7222620d7c2fb0d921c44351870b0e1a028417a81ae83cb130c0be41af955a2b940de8ac0832f015c17d81971bfa1cfc39e87430d560bd405088e482fb11b461e4091837a290a02ec1b1006a) (q (ReplayFast.packedGroup 6 0xdce1068bc486d70864015821b05ee04643a8436983de00ac10d8b8517f232dc60741ef805607bc60d435988e6002400188c107d20d562f380c886970d2c1aa8cdf17650d56138826f17b10d2e6568d1704ea2f021a3cac3003a2ffa01ec03d10210cbe2588d8d09910be623183c5065e0be218ac3151c9d0cce2a2837885ef0bdc6538a7b17550bde19982f704ea340a199cbbd04e22f4218ac2a10a810c3e4bb80d115dd0bde139826f198909ee1f28462820f041c13d42e78342117a0a6c4b3004a01043f08381029a10d431482e705d10bce23d833103390ba644e809709760b641b942e7804e0e046418318855311ec154831c85a31f645f28928859f005c00c800f11d50b2e165827504e22eea165cded175102161388084858724040098aa4857b2a2c00f8bc88573254446f81bb12790aa6199846282f70d842ac82ff07960f32094c481081604a209dc25501a9045620781150276164c0bd85e8853f10ac3e442998942378214bc4ab0c390a561be87d1017907760e181dc851f0b045c1427f8e061c04006412f88b604ba13ec40d0806215a13dc2ef0c5909de1bd81c11bb508fe290850e820f00041b18dcf020e0d2c18785e0820f00040838467068e08fa136c0111189087e10f8a9684c7373c7228cae84bf2a3c121c017136d09060088926846f0cbc1f2831c844b0044496421f802e26fa10bc011127507f6008891083e3007447841ef803a2b820f3c01d156107762af8aae83b32b442e3884e839308a406d41c5803a2ba20dcc01d158106766968492812306740488a30833b31640dd81c118e106664de85b713b609cc4f241958996154207dc40901f50646123823680af0e2c02b4169846a05a208fc11f09a903f623c84ec813b027407e4187894a14ca0c1c3bb06b105fe254884682630e64221411f815e2e5a08bc4a1032103ce04e80f280bf0af402f40ef8766101205ec4a719e1023e04c8c3881130adc4ef4053822e0b4201ac099019100b623d8a78805711cc015802d08c6104428086ad005a11cc0158463082214ec28080530a72104c20a80350e3a085439e86ab04ba35dc38082cd006e02f201ac02d08e600ac23184110a76140401a825d0429011e12382550ee500d601a802b08c6105402d841307f600b427b805308da126404783eb07da160411e81d3008e155c18b80890dc61c6435187070572095429580b10cce2d1c58d819d0fc9022601684630a7202f40158413082a00d466e8049006e022205ecb7d1261012611e86a100921ac2055c0490de1011e231802b082611b424c8473005a10442808539008d023e0158463082611b424c8415005a014c29c83fb09ee139418b808f0dfe1c2c38c86a30e2e074c12a83970c1e04a2047c4630056104c2368499005a014c29c84e5082a1fdc643808f0e4a047c353408f8056118c209831708da126401685390fee022405e896d160601f40d082f2811300ac23184130f2613343cb407d92da30fc581406184de03bc0ca405d842a140202dc14502921a82024c663044a02c445786c50d6e08b4114882a805b016c17182d7005a096c12c82dd00560124029847108da150c030805d039200d40158003000e01f4040809480fb206c231809706ca066c1c18dd90479018602d82dd0a860b8c16b81c9005a0964015804900a600d4001800700f6018426087ff0112206c03e827708c50226001800700f601ac30380ab030e28ac53382090e09018602d82e3005a0964015805308e211b402ec4c909d2206c24c405b805600b402e82d900b6216202ec05d08e211cc01682e9057e150c29b82c5009200ac029803508da02247008121086a023c03084c881b3082c4b8408f8006001c236881b09820154249807b03060e1c0db4089818611b43fa82330112206c260813d0926060c06c408988e21324236806188c613a42098b8c80bf1174098405d805a00ac16a823900b7393411d404984ae35ca016c053000e012402d805d00c200b41c380431c0500b6029800700b6017403082a700ba014c003805b00be023c04482e9043200b208fc56f127d00b60248053000e016c02e805f1102000c00480350056118c20a80c70822018440d82fb07a6098c70081850086144423f80e70fc605fc47f819904ca00b4317811f034b08342eb411f85f60d5431789cb0be2047c70982090dd61d946e1889108a20f0a016c72b0e861bd43b586bd0f6a1edc14781d3056a00b20ccc1990e561d0c3b586bd0f6a1edc430828f03a600b6283855500590666009862e82ff000c00480c70dd21d3c3ac86af01620eda044c05d0092014c003805b00be023c440803500c20b5c700827d0595017601580530092016c044805d104a206c17d821902fe0f440f2823282ff086422582fb133626744d289a3133e129c0bf8db30ea61d542ef82f509f9047e10c87550ece097c3cf405d811200ac40d8035023e118c0048003082a031c02e418d8342159208fc08900b600ac0248053006a000c003846d117e112c03d811f1b06060412e846307120e1c31883eb008608cc4d381a51332266c4ce848d1329047e015881b05c60292044c05b0056012440d80350006001c04488bf02ba01ec05282dd023e010c1c3415d83ce38140c0408980560b3c40d846d09322bcc0ae82a700b6012401a811f008602220aec05b00a6) (ReplayFast.packedGroup 6 0x18c423184bd19de08f44208161036e1ad439d8e0d165106de0e581b3018208640f78483036d06ce060800900060d54059822108c5067e35a877700661a3a0a8c0ed04e206ec50e40ed807a00ac5cc8be0818302cc001846d08c6105420d87c281670544060803d005602cc076826f04e6333c0cf8a4c81db02cc0a880c101da28545d6819f86f607ba076c19f018102ce0158151087a02cc3d380c101da2ee450e8ba50376072c3a040ed8a5e1eb2059c7a702a20304059803d04de03b40d982cb0de507de0fb8a4c82a311c40038151050602ca060c0b3000e11c40608151050700ac23980090876230423140c186e600ac10d8009000e000c06086ef03960a0a060cdef0056086c1b9878101660b2c0d987870ef611cc001846d018202fc014877f0a3e1d8c216850b06260c0c4018d5a8627286c1bb8bd2860732dc2148d48859711cc0048def01820d42059c02b043602cc0e582cb0ef61cec65e83730f022e6c1818ce3199a10ac5da43038056086c0dd8a1914c232dc53542cb816607bc01e802b06062f841898273199e293421282ca86272eb450a848305950c0e01e802b04de09c45ea8ba5143a06f4165c37b0e8107be01e802b03de09bc1388bde850700ac10d877b0e7632f40368a1914c229ac65b8a48843300f4015821904de09cc5a74219807a00ac5838271161907de1398a1483df00f40158bb504e6338a0dbc7c50e8906ce01581b313ba2ee20d9ccc7005627820cfc03d005609bc1388a8d11710666015843f007a086c5b88be10f0209bc5cc40b38056001c2388151016610ea0b0c56f14bd02ce059846281eb29dc47d88f51cae23ca059c471000e0d646f78dcd069a00ac23980b3078e14042c882a10a8208542ae84c104ba03d404981b6816711b40018dcd063600ac1ac807f05ee00f42398219016635d40fc80eb0237145411e40eb9baa1da2059c21908e2001c0a883591bde37341a683a707ce1fdc11e80b30466046c700836505be0eac27380ea816708f410c802b007a26bc375874f03662c042fe89fc80ff11b40018dcd063611c40038151007a00ac10d80090eee1ad43bd807f04320dac3a883030efe0e9c1f3877d047a029c4d7876280ff00f4015821b00120f1c189877d047a1d8c70189af00970284369403d82c20a740cf802b08e6002421d8463118201fc0cf802b08760da40f78463001211cc1d683c704323914636821b0006001c0598075007a046c02587790eee1ad434787511afa1b4a025c07f033e00ac21d836903de118c636803d0236002423983ad078e086414181990eaa1b3c025868a816701fc0cf802b0876118c0048473075a0f1c10c846d0a2a086c00180c9047a02cc42082830fae2d6a0f7c07f001211cc0cf802b08760eb41b484710d4a086c003834d069639143bb877b0efe118c18183c706d501fe0b081b5033e0da40158003000e10ec1d381ef068607dc040807f08c607941f4813f05aa0b5c4458215059507de14e816083df0da40cf8161005610ec0038471069a206c23681ef036a118c1f483e5071207dc274849908e6002446083a7013e060416e8e01059708cc55f8aab037a2b6a0fbc003000e0b640fb8d9483df067c015843b074e0024189881b08da124c0f78185062d07be0f7802b04360e1c68a8d110a8a1e1a125c46d0926061418b869712c50586125802b04361e14231819f02c20da440d802b0876086c12583e707d208f43c387630a0e149a0b0c02b0436092c3bf81ef08e611b428a8ad5178e32cc33b85b51ade31ac0b08c1884970da4003847104960b2c1a5834c8597092c165824b0e8a07bc239846d0a2a1be45e3827519650b2e0f7802b033e31b4004847308760eb472282fb0596000c23685e105ee118c1e3837904320a0c1c383230ea50e462838c6a86f311b40ae8498833b11b424984c10339092e015819f049607bc239843b00120e9c4348378871b141c5ad438b8e7e1d0c17a873c86f30084165434b8056067c21d800908e60eb41b483431c8a118c015800308da002423983ad0bc20bdc1e38219050635d20cfc36903de00ac10d838b07220de41c6819f0f021ee41a5827519520f64659836788e611b428a434b8056086c0cf878104960da42388007069e2e9c1a5880f0e5d067e015821b03de0da41c58471000e0d3c1cb83b7078606d44078723078a2e140cf81a1004226c45e0836717750f16255862687870edc1c5839703de00ac10d873b078610a463181bd1a150f0e1db802b04361cec1c58397172a06f45e143b786d20e2c1cb8471000e0d3c0f7824b0a5e0d2c015880f0e690d2e015819f03420664424834a872f07bc5d3842919510de6004837887230da40f7802b043600241c8838d06f31a941bc439188e2001c1b4815110361fdc1e9838b06e207bc015821b07222e9c2558d8487230e443c082751ba632a21c8c42912ea33aa1c6c38b03de00ac10d8bbd05ee33e42148780871711cc0048b1e86f30a740e5874d0e8e14bc39d436986e60de40108368870f07bc6558275177d0de61c381ef0056086c5dd8ce906f232921c3c38700560e2c21f801306d10e2e239800910d218141b9c02b08790a0e12581ef196209d41b98282849700ac45c8bf8816708640048003000e1d44377877f0d6a02cc125438783de00ac10d891712a225841bcc43d196d))) (q (ReplayFast.packedGroup 6 0x78202fc05f083e01dc01e83d306e200c40158be103ca012c34b893d1c36376c4a184311ba62512025c379030900f601e804b00be02cc00486a500ee07944a0815d0d2d02ce20f8be106e200ac21b827b18c232046448c7680bf01e4018800900be0382025c03d0e7a012c39c81e50d5602cc142874b0e9a141c55d8b3901a22532059cb2b128202c401986e700ea1a2202ac02b016500f6025802b0012118c20a80c900aa1a941f2803d086e017c39e86ab0e72078401b80330e021a240f9818101670b5c16e828080bf00ac03c8c3480ab118c208841500960154059873b0ec601dc02f40b388c6104406484150fee012c059818501d201dc16080ce81d31cf4355873916ce08d418740b388e602ca064c04b012f11cc2368516809700ac11e828500960afc14082dd04710156132803d0192012e42c823d0186118c1fd841107ce015404b804b058a0de4067c69703d6033a04bc23d0a0600c400180070e7a1d2c355807b0d12095409b8399006608e4089825905990156032803101ca00ac004800700ee01d404b873d0e9a1b9c3a180e10206011402a8833086e1cfc1c5859b06720e4c22285e506b90326132803d08e611b406484150a2e0fda064c46304ca00f405f841101921ce43b286b100ee0de43468817030a00cc067c31712e5032602f807700ea1aac05886e6817f00ac5a88b4104e22daa02fc47300be1a5c0c280b3813e0de439b85010231017e4af8229121500f6018802b00121a9423183e5050a10dc20a823d01c201e403a873d0d561ce4344803303c100c602f8013006200f4015807f972222da02fc031007a00ac4ae89211229012e239846d0a2a145c1f785dc806302cc015821b0012000c003846d00961dfc02f80310ef600a40748787017e01fc0408763019a142c5908b7916d2132c1ba80210f062dbc5b285250a4502fe015821b00961dfc56a812301d200ac018821b0ef602cc01e80bf027203245ee8d6718a23384255802108ca36c4698858d1ac603b407884291aad03263c38cbd099607ac3c140bf81d200ac10d80310ef6017c5bc813f059232f2018c04b08e611b428a802b043600c43b180bf056e1e1a05fc02b043600c43c280bf0d66012c3bf87630a12092420080b3007a002400180c9019a01e403a873b0d1e052c08f81d7019e36ec3a8411f97ea31440de8c06819f1554104820319710326015821b00961dfc01887630a12017c01e84fb16722de43388d68817f00ac10d804b0efe1d8c284840100be00f40048003019e032c08f8b2109f62ce45bc8b7f107e19c42dc8db11b4620d4087403180be00ac10d804b0efe02cc01e80090006001c064807900ea0b1c060873b0d1e02fc0eb87870d6a154c15d80e90476196412b87090f0a2b543a880310b62080c49c40e980960d9a064c04b08e611b4064851501cf0024001867304790326015821b009600240038003016611cc23682d7058a01ec1b3823d01920a0c34183510e12118c20c841b063a12646dd83bc80bf00ac10d804b007a11cc23680af00be08a408d876281830d9c11e407f8006001c04082c5145d017e025800908e602bc02f807f0056086c3bf8003000e11b423188c10d6a145405a823d0ec501fe059804b0056086c3bf80090d4a11cc2368515165d017e015804b08e600245e581988097118c015821b00961cec3c3803d0012000c00383fb082a104c35a87850eee095402f8763056e054403f88811a720de434786ef102e00cc0c280b1062e0cec483407f800600ac10d80070012105435a878700be1d8c15b815108e611b428b841107ea0ebc03f843c80bf00ac10d804b0e760b140c8404b81660194015821b0012000c0038471036a03043298787010201ec377846310360fec20a84110d6a1df43c2825503220b54073823d015e37641f4805f070610ec2ce834f0b0a222c02580d281cf03040598003036a001c329808108c6064416b82d50056086c00484150d6a1e1412a84110efa1bbc0a287870576154c03d847107ce039c21d834f0f02222c44784410da61c8c10a80e90142217432e4191882a206c0c8823d0472095c12c819a8323104440d802b043611b46ec83ef07d208ec32c82570e1212641de40c18056086c06081e50d650306015821b0ec60acc060878708c60546057803d0056086c1fd83ed07de0fa4209843b05fa1e143bb87810a0e05440d98191179234cc2148d2883672f3c6a384291a750646123832506460cea0a8c19118ea0c9463f40c18056086c3b1803d018208a4116815108c60f9c17e816198ea00845fa4151816611cc004846d03321a9428b83f8818300f40608be1166a220c587803d040e29ba060c03d005603040de8b4f1622128c6d88b4b02a203b40108b3e82a300ac5a78b0704362d14214843b0f0103b6239800915a503061088b1c816700ac10d80090006001c06081b31bde03b435a86ef01661d8c05881cb0e76281c2418221156502ce0d9823d01660a4c0b040ed82c20f4c0d980b306e200f4015821903de09bc0a880ed045218f417b8285039635420f7c1b3043205841e9803d00562f8411481f7039607bc0e1885b0e720bdc142823c83ef00f401581f6844306ec5a44151807a00ac137815082c302cc0b08388836f383445a86be82c3000c00480c10bce06cc059802b043611cc003846d0396) (q (ReplayFast.packedGroup 6 0xee43c886990f7e1ef43d7875b0f720e640a58553080e1104227863e80a3012c017803304c21a0c2368003007a0c74018800708e2365c09380f701fe13cc03d834f0709012e017803304c21a0c0158473000e014402582a3042a0d040674051807200bc01982610d0600f401584730012118c1fd88c1083221042b8813d1b760ee43dc85010f221a643df877f0f5e22141cc811c809711cc01e846d0072147c017803304c21a0c001831d00120bec0258055076603bc1d68b2f012e111404480510d221a341c982f50a160adc45d80a681132cbc3ba879716a60bd467a822916c90146239846d0a3e000c18e800907660eb459780ef00a21d8c3bb82b7015501460a580ef072a11142a984550ad219ec239846d0a3e000c18e800907660eb459782b101561d94285808900a209c41148b4c81570e540a5844508e611b428f82f51082029e67a855308aa15a433d8e590a9a2d945318cbe812f00f401c802f0ece1e8428583b908c50156017803304c201541a087b680ab00e4017803304c20154045c3410ed50156025803d007200bc01982610a160ee42d940518a1633d400d89e8809711cc01e846d0072147c017803304c21a0c3b687bf0efe0ff434c879107321e7417d80ef088a0bd4025872d03da0a940d6404b8aa6052c015804d03b60a2c4f689d313de151c402403988da00f4239811a806700f401780dd08e6002423688c10832126428a813d047a21041dc87130f7a1e443d78dbb090e14043ad8c45034a2be2017c02f01161a0c017808b08da00f4239818110b2147c017808b03020b6401582df050221640fa81d1030a11fc028804b014e00f40198591018500ce0018009000e00cc07880ab033e03c401c81f9051201545d7818b17c232a46598b5f167901563cb87910f261334301403380721ce43b286b10ec61dd43468771073209341568289099a06aa017c08b007a00ac239846d05ae096402a825d0a36210406081eb012e061423f80c3005e03c44b4898b0ec609c44ad402f815600bc3b286b100661a32017c03901a61afc33f86c50d66075c01740d388da11cc28d80d30066075c3c887950eee00be144802e81a71a6463c80b516b5030e3a787530d5e1a2c01980f0812f022c01e82590056015423684730a36210412e82e3012a01d456681b714fe2d6c5bf8b21040e025a060c17d0115029e004803d08e60d44018843108da000c18e8382812f09c43a8408b807a0304053806508da00f401880e508e6022c03a81b7012e198c35187070dc609f4059851b007a1c4c385846d00060c7406185090e31030e5bb832716d1025e2368498811711b424c8697014e0194001803d006211cc003846d1126025c03d81370a3e1a5c01c802b01e21c1c39c87650eea1ac470b81d504a20e642a982bb011615e4169828705021d8c60a826715ba032204bc0a7007a11cc2368079102e147c0db80f1012e2432053c46d00061f0c01ec02b08e600f42318411014e025416f8591019d029e01e80c308c6105423684990fee1a5c06a881701a60b3472980a70376236401088e081a700ac471894701a6258a06ac69708da1264015824b062e238c4a380d3930e255c042890c8187118c052841104ba0352055c73d0d5600cc344403d807a21646bc803d047a030c231819b04ae197c11c40a78fa6248a04bc7650e0e12143b8403d812e00f202fce170056251c4c3885312ad012623684990d6e1b146ff86a3090e31bc1928c7a807b017c01e806508da118c1fd84150822029424c80e901c203b407a82b3014e012435140a7814a03d423684990062039402380ab0e221b8c058812b0b3a161406980a71af61c12055c037015503d670886b081db11b424c802b01e21c1c0b58e17130e17f44ab40e980be118c0528415007a01943fb80750d2e03a418080f10e0e075407640f183c203c449e40ed8eca1dcc38381310d1903a623680a50932104420a803108e600241fc83af01f203d4612823281c300c400480e101d209ec218838281d300ac00483f90d4a10da02fc09703ca017c36286b100aa1acc01e81b508e61b1c231850708221af4074825d0d5e14040fc84f91a3903a623684991bfe1a8c0bc894c80bf015423680e90932025c02f8a770e121c1c06f80c880bf03a404b81e50fee017c236849900aa00ac07680f10ec61c1c60a802105a103c60f08e31120d03b6236849900aa1a5c70880d100ea198c27d86e30e121c6438d85070ad5017e236849908e6017c28b80f1115e3844076871881e3078470b870681db017c0f0871b01a20e32074c2dd005611cc12e84630822033a06fce13171e308206ac2dd005611cc067c5010a7d032602f8be10056386c1388b3b01a22af202fcb27127a0344555403d88e611b402f873d007a079435580cf0e72032406a825d00aa1d2c39b873b03f21d3428b839081ab00ac0c082d905be07cc14086890e7600cc70d893c819f21646bc80c98e7a0024001800708da09fc24c82cd006e251a059c2b50162037c4f8403d87a60dc401e878b02ce18f402f873d08da079435580b300ea1b9c05884990cc502ce01b840d0292091403280310056000c003807b0d1204dc1cc81df011615d42bc858501aa08a4117896b12a221b4169828704d60a0439d405f807a0f4c1b8847308da01dc02f863d0f1608740f28e2b0a2e) (ReplayFast.packedGroup 6 0x14602d802b000e0024018804d02060a9c29f84f70ae600bc07287690d621dcc3b187750dd61dac3b28459008e15541c78051055e16741a483bf0b4a14ac222848100a90146375802f0ed20194034819703d21a32025c0030012031c239846d0a2e00ac0038031009a040c153853f00b600bc27b85730096107c0b080510ed21ac43b987630eea1dac3b284590aaa2054158838f0cb619942b48dfb088a065402ac76709821dc2028c46d000600bc18d804f1a02341c0c38d1a809f00ac1148b7f169a12ac1388656806713dc017803101ca00ac23980090006001c236851501ce03344208033036e2dfc5a68b5b167209c43c286b30efe1d8c377877b102a114c113887d025901360158d9c809700c40158009000e04145e6810a806b00d423140458e9a1d2c2838738806b012c022802b05aa14fc2a082d905ae00bc01884730012000c003846d009a20b420b84110bee0f1c01a804f0aba10dc085828f057e020402b8d37036e21045908b69198629fa027c045009600c4001804d082200d416a82d905ae00bc2398009000e11b40908103051e0afc0408d37036e2104049806b141d013601582d50a7e0b5c239805c809700ac16a803108c60b1c09a8137008a14fc16c82d7012a0604239846d0a2e012c20b805c80971a5c076404580560b54022853e806711cc019404588e6118c019c4191c5100be001846d0066118c0178415063a0152017c045009e118c019802f00620024001837f00ea376404780c708220fa4025804d00ed012e12c80a4808b118c019802f006200240018071082a0fb4022805101490116017846300e20fbc01583e9009e00cc20a83ed08221fdc1e983fb015e0dc423684990d2e205c03b82a1008a0b44025805f00f224ac2fc893a80bf251c4b98c8b00be18f203cce17009600ac6d6816f0f2a1e5c4a7894d0a0e17f2022c69708da126438587190d461a14380871b0b9e22cc09d839903ae0aec2c385b107be023402281a71a7a1bfa03bc46d093211cc0a94071806600bc018800308da0c7402a808f0711019e236849908e61454001831d0056019c4a3898712c625cc4c2895712f609c44434067859a0ae403388d9124606ec492406788da1264001831d0056019c6d6816f1c361dda033c7130e321a8c382871b003a0824282810e80ab118c0198473001211b446084190651013e231803308e60024001846d0926015418b8071063a013c46084191b7604f428083bd0e221c14689862e809f01c40338033005e0dc40188003011e00d4091804e80e300cc02a8067062e11b42498463005e00ac20a83ef04961a5c4c38957191617f2033c463005e11cc236806707de1452033c03300aa0c5c236849308c600bc018802b0012000c033807500ee3764038808f018e0f4c3fb821d00f2183c686807d130e136c4c2407999ba260469588631a8101c618b846d092611cc00488c1083236ec1de85010e22183c4c4406788c600cc001846d00ce10543e14067800600bc2318a7d0012025416c823b07120fb4065405588da00cc61e405184b20734063404f88da124c015824b030a0c5c34b8947130e255c471831f095609c4038403388c600bc0018009101200cc026c257184900ce20b84730a0200bc018881b0006106c01a8009101200ac23685151b0e0b7429f402f88e611b4017881b023600ca025c61117c100ce017881b08e611b428d802f103621040258033005e206c001804d08c63734027803d055205a40bc80f0809b012c3b982530aaa00cc017881b00620394015804d0d62052423184171b9a1dac02788b50eea01443b182b100a61dbc2b880f91c861b44050828d022a165a029c52f073e356a028c031005611cc08080f7138215ea027cb39164205b4487404d897200ba025c463005e206c0258707108234d43ba80330ee6106c0c486b1116a050c03a80790d1a1ce40eb8185092211fc3b884cd07361382025c033005e206c23188411a6a373420d8003016a1a8c01e82a9030900f62ca8b2e806700bc40d87bf005e206c420802f103600cc01e84b9007100f6018802b0012001c084829b19a500e63dc847308da147c3b6802b00721dfc2978d1f194608a45bf40398f72113c239846d0a3e1db415b803101ca00ac07b81b7186a1bdc5a68b39025a1d140de8268806711cc017881b08da147c3b684631082106c20b86bf0f5e00cc36e80a115be384c55d403388e611b428f803101fe03e43bf81b70dee2d342b58b5a805f00c4072803d005e00cc13086830072012c0288d9900aa0bec02787910d321efc3ce872d072a013403d810101fe1bdc36e8df30892014c03280670b4101ee13086830d321e740268553072a052c0038471069e1ee41ab844f06be0ff2027cd9908e611b428f82610d06000c18e800900f61dd43d087970d3a1cd41c983ff009a02241a8804e811300c4072810101fe1bf43708457016e21c4172407b9b3211cc236851f04c21a0c001831d00620224285807b01fe112c38a89d880f7059c239800906a201ea044c4550aa60bec01880e5000e11c43b2868d0ece1c841ff83930296013417286d1011603fc1af834f06ad0156019802f04c2015203dcb2f0a161c542ca8b4d164215245bc4051805e00cc130805100ab16cc01c802f00660984341803d005611cc00483fb1182106442085711b76)))) (q (q (ReplayFast.packedGroup 6 0x23dc3ed8a508057010c1b185c9004206e400988e1005625ba00dc009001e010c1b185c912ca0bbc00d838100a215bc6928d2319ce2d7424d82291bc235bc2ed8cb480370024007804306c6172400d802f0042024447b89191bc218dc6b7856102ca08a4035402f8012003c00d804306c617240108a43194a025447b8dc480370024007804306c6172400d8021009e01a200dc04306c6056c3ea8462801f0024049800f0036098c5c3401b812619a4007c00904c6024c025400985de017c00d802f014a00244b2837100a2020402a800f002e24141ed8229171218f202ac9c900ee26a2017c01b00be024c25980a1014a00bc4c789ad03762594021837106c226ec4e3861f139a13c402a89c50c862722017c02f003625941808388805f017c049802e814b017c4dc401b80be02ac00d806d043d006e055805f014a25941c089bf00363072055c05f014200244b2804306e20d84167898f137e27244e38e5505e62712004c05f01260022050c05f0141029e2b78a44814b024c02f89ff170d01de0de822907b618f202fc09300ee017c02183610032004c46488d1031a234a04acb3f155e32ea049c07b0846098c04a807b012609bc6c98096814319b4414409f891a2c8204ac07b013e02541318c0a813f01ec0404097859e272204ac07b0c69024e03d89b8811f0b3c4e1408d82ee122a045c98f002e27e2044c07b010f0b3c136899681030b3c4dd407d85ae0502035cb6100d6282a03dc07104c6228a03cc019003a263203bc0210bd901d61be8e54800f0d84217800680e7055c2b240718026007400c88c280db0e04012814d0ace0c62035c1bb022d01a665a8a591a42348c0b784a105cd00ae0d0802a80cf11a4217846307ca23e2032c375094a0ed202fc01d1c3d01761ba830b07660c12016c02d1b91016e0088a82805b0ecc6d082fe8047009401640038006008a02cc003020d015e0018c5a80ab000c2bf403b800600ea029c00300b101460018616809f000c2e9404d8006063a006c0030019012e01088e68093190426b403d807a00e2023c17f0cc221ba01ec013003a23a201cc1fd150100de00182eb095d00d626c85a8800311f40008e4a806705d411b84628063246c0088a86805f005c540402b89421862004ca81002e26b2003c4f506de0db41e483d6800700d4026802f006200ac239800308da00cc01b85170096001c1e982fd08c6104c20a831b001202bc09981cb007200f467a8a5f197e349c6998d3104e20a5201ec47308da00dc28b80070066118c20a8031006a012c20980090266072c17e804d015e00e401e80458042314201ec47308da00dc28b800707a600cc02582fd000600bc2318413063600c401a8415001204cc0e5804d015e00e401e8607008a0e2c0de8dc0808b001c231841309820674272403d8056328c63f8a3d0fba326a01cc02b008a0a74048803900ae08ac5f08271193a120c51f4039805e00ac3b486b10ee61dd43b58765028e0e3c023855508b203ec17a86d10ece0a9c2b984c7098214fc390877109ee074c094400988da000c017831b05fa11cc28b804d006200241fa8143075e107c07c8039007a01241508215038e35dc07680f504560f02024c46d000600bc18d84730a2e00c4072802b0a0208cc29f80df050e0a943b486b10ee61dd43b587650e9e1b44390838f008e155422c84f90232111c07d82910bc605540438ae6807b00f40e3823303c500f62368003005e0c6c239851701da03d434b805700e60324024403982c200e40158c19180e315c02782710ec500e66df803900422ba201cc2330542085412e80ed01a205b4351400780a200dc420804b001211cc1d6802f000611b40148517006600d402680310056118c02a841d00b6140400380f91a6a00e401e87630eea1dac029876e807300e43df400780560a842a0802f00620024003847108da042421b8215069a05ec12e84c1092a0cda02dc02b0a7e169c15389e680ab2104239846d0a2e106c13c40518096002423983ad006e00bc01580030196118c6dd83350a020a9c29f404b806e002400187f5009615f4065404b806e1fd4420846d08e6145c69a80370fea2104017800308da00a401585f708e6145c01a804d08c6015420b804b00a235d402d8c6b17ea082464f405b81be08a468e820d18310156017800308da00a41d9802b0012118c20b83c70832032c02580511aea01545ad8d0f1a3e32cc5ba829680ab00bc001846d005226bc0fc8207173a1dfa028cb6918fe08a4680404b805e000c23680290e9e03ac5778d01040e30ca01bc033006a0134018802b08e611b402582dd04b2096c12b80370a7e0ecc3fa8515047a02bc09981cb08c60f2c1fd8417078e29f434b8066809711cc236823b0472031428a4037805611cc16e8257019d00ce01a804d006200ac2398009000e040c153853f08c600cc3fa8501006e095c11d83ef047100de0158007001200c40268103054e14fc239850100660bf420a841307a60fec27b802f000611c423681b1018e0bc4025805100ae015401b87ab0a0e1eb201bc03700ca01b40e5804480ab1bec28386fc806f0aac02a803101ca04bc43e803680af1e14283878680ab1e542838796806f11b4001802f063600c407280550d8a02cc01b809f030a1c6202ac03101ca141c124852b0d8e02c40598327017d) (q (ReplayFast.packedGroup 6 0xdc6648cd9176209cc0394037805208ac19586b902de01fa019c02d002a006c01d8c07000a01b4115803316862d2c25280368067006c002806d17fa1294019403b800a01b429c886b1b82006c01d8ac50022255a01dc22b1c761ae2016c005004a014c00a802d193631745cf81af04de021c002806d19e63212016c015005a2c145928b3904de129c02d8b3700ce2cb401d8b3b085614c410785ff06a601f202dc26f1b622c3a01dc53900c62cca016cbe10076129c170805b1225005600a8cfd002a11ac03c802d002a144c0fd4079802a3414652402d86b600560028025002a00b45a48b3516f2014c035c22b161217f41378b7b1b7201ec66d402d800a0094029802c806f2c54538402d802a00b45858b391a962d32016c46f0456036c0354015800a009403c8053005a00545ee8c9b04de08a46d285fd095a359c03d8d4c802b00dc01681af010617f400a8d651ac2058c629401580f60052021c4ad0085020e041807b010f17f464e4037800a0094029803700ce00b40d780150105007e2fe8db904de2f7a00ac01b1846005400f891f04de36e42568af081072e7c642826f19e501ee0028041070210bc5f34079800a0094041805300f5019e033807880f701ec0b085cd057901ee28984a705c2084a033c005004a01041c0806708c60f1c174855d062901e626f800480e32edc6728229062100662568018809b00a45a18b3d169a2d3c1398545053d00ce11686370b56172c4fe8a910c963012014c4a5003100860028057140500660388cf7094e353a002c035000a008417c836300f1001601a80050032008417c802907e2001c1b18361093a00cc5908c5115963062019c00700662c4c5918087163900ce003849d046a18ec04b4021804200ac00cc01b000b001401a801905f20d8c12f4019800a00845f44005806a001401982f906c60fc400c89d8806700840f34005806a024c03d827b05f20d4c1b18361000a00a404782f300660132047c01913ad01360268da3011e31944e88c6703520432047c08f16762c1459988ad166d01363e68c951b6500a617c827b013600a42348c73075900a6013809b0052226c1a2804c806700cc1e48314811f140c06b808f17410016002882081270084455408b89561942044c2750179021e115896680e312ac67b40458452259a01bc0451a6100b63378cba80430fc4010801d803a23c40098a92803b00741204021804200dc0168071003a00444824071914229b2017c071010d00b60108035010a394401e802f005a0b0a017c085007a00bc016c01d002224d40168922805f0224542802e81132adc554837b065900861f88020810715bc04440359146108a010c035067202640d1803501360ce404180351406013c01e87f1014200840448a850145022604489528043008400a8939150a249201ac035010b02140a788d8810b004c00889f880f301e4045406b99322cfa025c93d00222aaa01dc94d00222aea01ac03519fa00ec025806991522412025c33916da00743f38a7e807701ac5874035807601a40258c17183630641bd81c3006a204a025c04b00d301a404980851596314a042c229010a02540088924812b259c5504069812a01a201dc03b17c600ec02540a1925e18e201dc2310fe200ec009801d120500ee00e80190026230c12784a9045a028401e803b02ea252c2d540a1824a09cc05040a3838a309a050c42b03fd02761388d928133026c041c08308d231cc4344095895a12942548ce2812712942548c528107020c28c889a81230f94154403787e6026c1d88036811f327c62f8ca081130044560408186c20cba03ec4a9067d01ee079809c80e710ac1994043845616ac6d2858b047e1ae41028201056211540b981108003006c0038001186e2ff4046892c8057089454c400180e6006c021856f00562a5455084a500022a94115847f14ee1ae2000caa108fe00240008a7702e22a7a015c01b0056108a02ec37b1ca900ae008807300ba006c0158427007a026400d8925126a0724482402b8056020202ec01b0093229454d4043803601ec02e8043152e235c0248aa08087006c03d807300ba010c2b780a7183a0124611404380862c5c03288b08087109c015807d0112010c1ba85fb0bfe360430683070cd60e8a044cc490a72313c06c83bb0c12300a040c011126a24cc25285390fbe24da03ecc2f185a129429c87df1861017603d856f00e6006c03e8a97152a2a841ed805c80fb08a400d807d07b630bc00d80db17f501f6056830d0742028c05d407b80e6006c54d8c29003e307c03d8a4f18760cf42dd8ad1068d01ee00d8a9b003e307c6148073045230ec19e85ad02ca06f41a3407784822a4a039c01b1526006c120406b803a2282034c22902b1017e01f800c8037006c009801d00be23f2006c2ed004a003202ac47b00a9017e039848a80ab0cc4315404b802607c2024c4270f9d010e1ba87ee806f13d401383f3075a0d54071807d108900be564802d86f60772015c49f0059006e00988ee801f0df40e18048801313c423e8036800f0024044807b096610bc015884a800b13d421780050c02001c1d4881b02790026007807b0012006c1318c1e8037002403d839c801f002403d808e8013006c004800f008600ae1b1842280370024007804306c625941b885c905de006c01580510042) (ReplayFast.packedGroup 5 0xb4007802300be007e008823100022a72007c003001e00160028192801f00740078021007a2e2c0198b91005600660148014801f0124019802d004200c401c800f000600445488019004e007a007c92511d6003c46c4033806a00b40098031005a00cc023802a80670094001801e801f10a425180890382003a016c003032500860018021003a00d40188193002600540af83b3006500a613b80848043000c0158021003a0214018802f0462064c027804500d100861778051003a00c41188069003e298c0128bfa803f00d401780590325005e49188d9125a24cc02e8930801f16ec0308dcb015220ba001c0350c8a000c007806517f9003e00b800e803329b42e68a8e802f129c286400f8056000e00a800f00322fc460b8007003e001c62982711b6618dc33a860d0ac22c742de8a2b1542005c4e483631b9e000c10783b3116220bc61d401980322a3c00c800f12aa090a00cc019000e00c200cc015001e006400e8271037a00bc1b18caf1b9e083c19083b3005a00a42ad821d01f9006600a80070042311c0038018804301dc04e8014801f00540078bf1006e305a007c231002a008400e800f1c8e00ba007c007094e0b6c04e8aa7189a076410582990b56005c114822b139e2c8c5d18c57000611e40078a2c804301dc00a802117e200de55080d9000e007c3f68c5280430084723825f000e020427482df0a7d008601b84a700ee00ec5478beb17e62fbc5f68da9053220043ef84dd04ca09bc32083db083e2e040108b0f0c66287a01dc037094e01dc003803b00822a9c6238c41189a07643ef80750c4636a45c9841f145a1fcc5914041808229dc245404184e2129c6d4403b837a022c62a4037894e01dc01b8a8f17e636a4138826f17ee39445c04037800e027400c8c468063085c553402d80920c240344029809206fc1f1402186fa210a00fc01f18a6129c604401f8956128c6014019811a24ea00ac92500222a42009c0050092004c4538005803e001400a809b0031007e00a809b00410066001802e802b0fc400a8005004a02442314015802a0f5400a8019094e012c0de801f16aa37846b787c71211007e00a80190096144c6f340199cbe0056002802500a600b400a803b005200dc0188019003e2de46b382290bf9007e0d7801e806300540168029006e006c0208c51007606bc035852d009a00c444b8bd700862f6a026c01b0a5a0e942e28df7017230dc6278043188500de564801112b100a60168029003600da020c3c9006500de01e85cd013d00ce25e84628053005401d802d006600a4020803700e101060268b068077001401280410702016417440378052))) (q (ReplayFast.packedGroup 2 0x8c40278a7706f60704034800b00dd003600a8331001a23640e789330ff200ba006c331005e004404287f9039e2a7a003c00f0462001c0154001803a005401a84a7000200b4012800f00da00f4009802b00aa09bc0068d9312450036017801f00ad000601a803f005a003c0108923004624c4000800c8043) (q (ReplayFast.packedGroup 1 0x1400e8035000e0004016800f002a00340098009001600f4137842700310026009833911d6005c4918931001224e40c18539126d002e0178011010a) (ReplayFast.packedGroup 0 0x82230461000600d86450006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22236 : (runProg 6 (evenMask 217) (s22236,get4 s22236 0) p22236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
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
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h74 h82 h83 h85 h89 h104 h110 h111 h114 h119 h124 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have good : Claims4 f s22236 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4949 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1311,(R (R Z7049 u74 74) u119 119),Z1311,Z1311⟩,⟨(R u48 Z2248 48),(R (R Z7506 u82 82) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3668⟩,⟨⟨Z352,(R (R Z6186 u74 74) u85 85),Z352,Z352⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7188 u74 74) u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2645,(R Z7604 u83 83),Z2645,Z2645⟩,Z3978⟩,⟨⟨Z660,(R (R Z6762 u68 68) u74 74),Z660,Z660⟩,⟨Z1765,(R Z7291 u74 74),Z1765,Z1765⟩,⟨(R (R Z2996 u114 114) u124 124),(R Z7703 u89 89),(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩,Z4258⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R Z6870 u68 68) u119 119),(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z2016,(R (R Z7398 u82 82) u83 83),Z2016,Z2016⟩,Z3432,Z4534⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4992,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1368,(R (R Z7083 u82 82) u85 85),Z1368,Z1368⟩,⟨Z2300,(R Z7525 u82 82),Z2300,Z2300⟩,Z3759⟩,⟨⟨Z472,(R (R Z6359 u82 82) u89 89),Z472,Z472⟩,⟨(R u126 (R u96 Z1558 96) 126),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨(R u49 Z2688 49),(R Z7631 u83 83),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4054⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z6792 u68 68),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1818,(R Z7318 u82 82),Z1818,Z1818⟩,⟨Z3054,Z7735,Z3054,Z3054⟩,Z4322⟩,⟨⟨Z1102,(R Z6912 u74 74),Z1102,Z1102⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7420 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3465,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,(R (R Z7107 u85 85) u89 89),Z1413,Z1413⟩,⟨(R u48 Z2349 48),(R Z7551 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3820⟩,⟨⟨Z545,Z6641,Z545,Z545⟩,⟨(R u96 Z1600 96),(R (R Z7228 u74 74) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u126 Z2774 126),(R Z7652 u85 85),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z4102⟩,⟨⟨(R Z774 u111 111),(R (R Z6809 u68 68) u83 83),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7334 u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),(R Z7783 u119 119),(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩,Z4390⟩,⟨⟨Z1164,(R Z6951 u82 82),Z1164,Z1164⟩,⟨Z2159,(R Z7439 u89 89),Z2159,Z2159⟩,Z3540,(R Z4710 u124 124)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5656,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1456 96),(R Z7148 u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2471 48),(R (R Z7579 u83 83) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3861⟩,⟨⟨(R Z616 u68 68),(R Z6738 u68 68),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1650 96),(R (R Z7247 u74 74) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2865,(R (R Z7683 u85 85) u119 119),Z2865,Z2865⟩,(R Z4186 u127 127)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6831 u68 68) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1956,Z7357,Z1956,Z1956⟩,⟨Z3328,(R Z7839 u119 119),Z3328,Z3328⟩,(R Z4466 u127 127)⟩,⟨⟨(R u32 Z1219 32),(R Z6974 u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2209,(R (R (R Z7489 u82 82) u83 83) u85 85),Z2209,Z2209⟩,Z3615,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4968,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1316,(R Z7056 u85 85),Z1316,Z1316⟩,⟨(R u48 Z2255 48),(R (R Z7511 u82 82) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3699⟩,⟨⟨Z377,(R Z6202 u74 74),Z377,Z377⟩,⟨(R u32 Z1520 32),(R (R Z7198 u74 74) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7611 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3994⟩,⟨⟨Z669,(R (R Z6768 u68 68) u89 89),Z669,Z669⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7303 u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z3009,(R Z7713 u89 89),Z3009,Z3009⟩,Z4270⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R (R Z6878 u68 68) u119 119),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R Z7402 u82 82),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,Z3437,Z4554⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4996,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1374,(R Z7089 u82 82),Z1374,Z1374⟩,⟨Z2314,(R Z7532 u82 82),Z2314,Z2314⟩,Z3763⟩,⟨⟨(R u2 Z477 2),(R Z6365 u82 82),(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1572,(R (R (R Z7215 u74 74) u83 83) u85 85),Z1572,Z1572⟩,⟨(R u49 Z2698 49),(R (R Z7636 u85 85) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z4064⟩,⟨⟨Z742,(R (R Z6796 u68 68) u82 82),Z742,Z742⟩,⟨Z1834,(R Z7322 u83 83),Z1834,Z1834⟩,⟨Z3077,Z7752,Z3077,Z3077⟩,Z4338⟩,⟨⟨Z1114,(R Z6918 u82 82),Z1114,Z1114⟩,⟨Z2130,(R Z7424 u85 85),Z2130,Z2130⟩,Z3501,Z4634⟩⟩,⟨⟨⟨Z261,Z5197,Z261,Z261⟩,⟨(R u32 Z1420 32),(R (R Z7114 u85 85) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2363 48),(R (R Z7557 u82 82) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3829⟩,⟨⟨Z560,(R (R Z6719 u68 68) u85 85),Z560,Z560⟩,⟨(R u96 Z1606 96),(R (R (R Z7234 u74 74) u85 85) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2783 u114 114),(R Z7661 u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4126⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6814 u68 68) u83 83) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1912,(R (R Z7339 u85 85) u119 119),Z1912,Z1912⟩,⟨Z3229,Z7801,Z3229,Z3229⟩,Z4406⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z6955 u82 82) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2170,Z7451,Z2170,Z2170⟩,Z3560,Z4905⟩⟩,⟨⟨⟨Z309,(R (R Z5962 u68 68) u74 74),Z309,Z309⟩,⟨Z1474,(R Z7168 u119 119),Z1474,Z1474⟩,⟨(R u113 Z2512 113),(R (R (R Z7584 u83 83) u89 89) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3866⟩,⟨⟨Z622,(R (R Z6749 u68 68) u74 74),Z622,Z622⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7255 u74 74),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),(R Z7689 u89 89),(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩,Z4202⟩,⟨⟨Z990,(R (R Z6837 u68 68) u89 89),Z990,Z990⟩,⟨(R (R Z1971 u104 104) u110 110),Z7368,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3337,Z4482⟩,⟨⟨(R u96 Z1235 96),(R Z6990 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2219,(R (R Z7493 u82 82) u83 83),Z2219,Z2219⟩,Z3619,(R Z4934 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4972,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1330,(R Z7068 u82 82),Z1330,Z1330⟩,⟨(R u112 Z2269 112),(R (R Z7515 u82 82) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3706⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z6223 u74 74),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u32 Z1531 32),(R (R (R Z7203 u74 74) u82 82) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2673,(R (R Z7619 u83 83) u119 119),Z2673,Z2673⟩,Z4010⟩,⟨⟨Z692,(R (R Z6779 u68 68) u82 82),Z692,Z692⟩,⟨Z1798,(R (R Z7308 u82 82) u85 85),Z1798,Z1798⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7719 u89 89) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4286⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6890 u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2039 48),(R (R Z7407 u82 82) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3452,Z4566⟩⟩,⟨⟨⟨Z158,Z5004,Z158,Z158⟩,⟨Z1378,(R Z7097 u83 83),Z1378,Z1378⟩,⟨Z2339,(R Z7536 u82 82),Z2339,Z2339⟩,Z3769⟩,⟨⟨Z518,(R Z6393 u82 82),Z518,Z518⟩,⟨(R u32 Z1576 32),(R (R Z7219 u74 74) u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2713 113),(R (R Z7640 u85 85) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4074⟩,⟨⟨Z749,(R (R Z6800 u68 68) u82 82),Z749,Z749⟩,⟨Z1847,(R Z7326 u83 83),Z1847,Z1847⟩,⟨(R (R Z3130 u57 57) u62 62),(R Z7764 u119 119),(R (R Z3130 u57 57) u62 62),(R (R Z3130 u57 57) u62 62)⟩,Z4354⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z6935 u89 89),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2135,(R Z7428 u85 85),Z2135,Z2135⟩,Z3515,Z4654⟩⟩,⟨⟨⟨Z282,Z5241,Z282,Z282⟩,⟨(R u32 Z1430 32),(R Z7120 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2405 48),(R (R Z7562 u82 82) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3842⟩,⟨⟨Z567,(R Z6726 u68 68),Z567,Z567⟩,⟨(R u32 Z1633 32),(R (R Z7239 u74 74) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2803,(R Z7670 u85 85),Z2803,Z2803⟩,Z4142⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6818 u68 68) u85 85) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1923,(R Z7344 u89 89),Z1923,Z1923⟩,⟨Z3236,Z7817,Z3236,Z3236⟩,Z4426⟩,⟨⟨Z1201,(R (R Z6960 u83 83) u89 89),Z1201,Z1201⟩,⟨(R (R Z2188 u74 74) u110 110),Z7460,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3566,Z4921⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6039,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1484,(R (R Z7176 u74 74) u85 85),Z1484,Z1484⟩,⟨(R u113 Z2517 113),(R (R Z7593 u83 83) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3872⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z6753 u68 68) u74 74) u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7268 u74 74) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2930 113),(R (R Z7693 u89 89) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4214⟩,⟨⟨Z995,(R (R Z6844 u68 68) u119 119),Z995,Z995⟩,⟨Z1977,Z7376,Z1977,Z1977⟩,Z3388,Z4498⟩,⟨⟨(R u96 Z1242 96),Z7004,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2229,(R (R (R Z7497 u82 82) u83 83) u119 119),Z2229,Z2229⟩,Z3649,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4979,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z7078 u119 119),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z7520 u82 82) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3733⟩,⟨⟨(R u65 Z443 65),(R (R Z6349 u82 82) u83 83),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1548 96),(R (R Z7207 u74 74) u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2678 u114 114) u124 124),(R Z7626 u83 83),(R (R Z2678 u114 114) u124 124),(R (R Z2678 u114 114) u124 124)⟩,Z4026⟩,⟨⟨Z697,(R Z6783 u68 68),Z697,Z697⟩,⟨Z1813,(R Z7313 u82 82),Z1813,Z1813⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7727 u89 89) u119 119),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R Z4302 u124 124)⟩,⟨⟨Z1096,(R (R Z6904 u74 74) u83 83),Z1096,Z1096⟩,⟨(R u48 Z2048 48),(R Z7414 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3460,Z4590⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5015,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7103 u83 83) u119 119),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7545 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3794⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6557,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z7224 u74 74) u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2755 u50 50) u62 62),(R Z7647 u85 85),(R (R Z2755 u50 50) u62 62),(R (R Z2755 u50 50) u62 62)⟩,Z4084⟩,⟨⟨Z767,(R (R Z6804 u68 68) u82 82),Z767,Z767⟩,⟨Z1871,(R Z7330 u83 83),Z1871,Z1871⟩,⟨(R u126 Z3189 126),Z7776,(R u126 Z3189 126),(R u126 Z3189 126)⟩,Z4374⟩,⟨⟨Z1159,(R (R Z6947 u82 82) u85 85),Z1159,Z1159⟩,⟨Z2145,(R Z7433 u85 85),Z2145,Z2145⟩,Z3522,Z4674⟩⟩,⟨⟨⟨Z293,(R Z5379 u124 124),Z293,Z293⟩,⟨(R u96 Z1444 96),Z7128,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2409 48),(R (R Z7568 u83 83) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3855⟩,⟨⟨Z601,(R (R Z6734 u68 68) u82 82),Z601,Z601⟩,⟨(R u96 Z1645 96),(R (R Z7243 u74 74) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2813 u51 51),(R Z7677 u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z4158⟩,⟨⟨(R u2 Z897 2),(R (R (R Z6825 u68 68) u85 85) u119 119),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1932,(R Z7350 u89 89),Z1932,Z1932⟩,⟨Z3318,Z7830,Z3318,Z3318⟩,Z4442⟩,⟨⟨(R u32 Z1212 32),(R Z6969 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2203,Z7482,Z2203,Z2203⟩,Z3595,Z4925⟩⟩,⟨⟨⟨Z346,(R Z6127 u89 89),Z346,Z346⟩,⟨Z1490,(R Z7181 u74 74),Z1490,Z1490⟩,⟨(R u113 Z2603 113),(R Z7598 u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3883⟩,⟨⟨Z648,(R (R Z6757 u68 68) u74 74),Z648,Z648⟩,⟨(R Z1759 u114 114),(R Z7281 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2962,(R Z7698 u89 89),Z2962,Z2962⟩,Z4234⟩,⟨⟨Z1005,(R Z6857 u68 68),Z1005,Z1005⟩,⟨Z1991,(R Z7393 u119 119),Z1991,Z1991⟩,Z3397,Z4518⟩,⟨⟨Z1255,(R (R Z7039 u74 74) u82 82),Z1255,Z1255⟩,⟨(R Z2241 u111 111),(R (R (R Z7501 u82 82) u85 85) u89 89),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3660,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4951 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1312,(R Z7050 u74 74),Z1312,Z1312⟩,⟨(R u48 Z2249 48),(R (R (R Z7508 u82 82) u85 85) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3672⟩,⟨⟨Z353,(R (R Z6191 u74 74) u89 89),Z353,Z353⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7189 u74 74) u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2646,(R Z7605 u83 83),Z2646,Z2646⟩,Z3982⟩,⟨⟨Z665,(R (R Z6763 u68 68) u74 74),Z665,Z665⟩,⟨Z1770,(R Z7293 u82 82),Z1770,Z1770⟩,⟨Z2999,(R Z7704 u89 89),Z2999,Z2999⟩,Z4260⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z6871 u68 68),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R Z7399 u82 82) u85 85),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,Z3433,Z4538⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4993,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1369,(R (R Z7084 u82 82) u89 89),Z1369,Z1369⟩,⟨Z2306,(R (R Z7527 u82 82) u119 119),Z2306,Z2306⟩,Z3760⟩,⟨⟨(R u2 Z473 2),(R Z6361 u82 82),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1559 96),(R (R Z7212 u74 74) u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u49 Z2692 49),(R Z7632 u83 83),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z4058⟩,⟨⟨Z724,(R (R (R Z6793 u68 68) u82 82) u83 83),Z724,Z724⟩,⟨Z1821,(R Z7319 u82 82),Z1821,Z1821⟩,⟨Z3060,Z7736,Z3060,Z3060⟩,Z4326⟩,⟨⟨Z1104,(R (R Z6913 u74 74) u119 119),Z1104,Z1104⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7421 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3467,Z4622⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5036,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1414 32),(R Z7108 u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2350 48),(R (R Z7553 u82 82) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3821⟩,⟨⟨Z548,(R (R Z6714 u68 68) u74 74),Z548,Z548⟩,⟨(R u96 Z1601 96),(R (R Z7231 u74 74) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u126 Z2775 126),(R Z7655 u85 85),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z4106⟩,⟨⟨(R Z775 u111 111),(R (R Z6810 u68 68) u83 83),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1899,(R Z7335 u85 85),Z1899,Z1899⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7792 u119 119),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,Z4394⟩,⟨⟨Z1167,(R Z6952 u82 82),Z1167,Z1167⟩,⟨Z2162,(R (R Z7440 u89 89) u119 119),Z2162,Z2162⟩,Z3553,(R Z4718 u127 127)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z5692 u127 127),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1463 u124 124),Z7155,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112) u128 128),(R (R Z7581 u83 83) u89 89),(R (R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112) u128 128),(R (R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112) u128 128)⟩,Z3862⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z6742 u68 68),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1652 96),(R Z7248 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2866,(R (R Z7684 u85 85) u119 119),Z2866,Z2866⟩,Z4190⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6833 u68 68) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1957,Z7359,Z1957,Z1957⟩,⟨Z3331,(R Z7849 u119 119),Z3331,Z3331⟩,Z4470⟩,⟨⟨(R u32 Z1221 32),(R Z6980 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2212,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2212,Z2212⟩,Z3616,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4969,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1317,Z7058,Z1317,Z1317⟩,⟨(R u48 Z2259 48),(R (R Z7512 u82 82) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3701⟩,⟨⟨Z378,(R Z6205 u74 74),Z378,Z378⟩,⟨(R u32 Z1521 32),(R Z7200 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7615 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3998⟩,⟨⟨Z670,(R Z6770 u68 68),Z670,Z670⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7305,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z3018,(R (R Z7714 u89 89) u119 119),Z3018,Z3018⟩,Z4274⟩,⟨⟨Z1044,(R Z6883 u68 68),Z1044,Z1044⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7403 u82 82),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3439,Z4556⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4997,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1375,(R (R Z7091 u82 82) u119 119),Z1375,Z1375⟩,⟨Z2315,(R Z7533 u82 82),Z2315,Z2315⟩,Z3764⟩,⟨⟨Z478,(R Z6367 u82 82),Z478,Z478⟩,⟨(R u32 Z1573 32),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u49 Z2699 49),(R (R Z7637 u85 85) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z4066⟩,⟨⟨Z745,(R (R Z6797 u68 68) u82 82),Z745,Z745⟩,⟨Z1840,(R Z7323 u83 83),Z1840,Z1840⟩,⟨Z3078,(R Z7755 u119 119),Z3078,Z3078⟩,Z4342⟩,⟨⟨Z1121,Z6930,Z1121,Z1121⟩,⟨Z2131,(R Z7425 u85 85),Z2131,Z2131⟩,Z3503,(R Z4638 u124 124)⟩⟩,⟨⟨⟨Z262,Z5198,Z262,Z262⟩,⟨(R u32 Z1424 32),(R Z7115 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2402 48),(R Z7559 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3830⟩,⟨⟨Z562,(R (R Z6720 u68 68) u89 89),Z562,Z562⟩,⟨(R Z1624 u127 127),(R (R Z7235 u74 74) u85 85),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2795,(R Z7662 u85 85),Z2795,Z2795⟩,Z4130⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6815 u68 68) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1919,(R Z7340 u85 85),Z1919,Z1919⟩,⟨Z3233,(R Z7808 u119 119),Z3233,Z3233⟩,(R Z4410 u124 124)⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z6956 u82 82),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2176,Z7453,Z2176,Z2176⟩,Z3561,Z4907⟩⟩,⟨⟨⟨Z310,(R (R Z5974 u68 68) u82 82),Z310,Z310⟩,⟨Z1475,(R Z7169 u119 119),Z1475,Z1475⟩,⟨(R u113 Z2513 113),(R (R Z7586 u83 83) u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3868⟩,⟨⟨Z628,(R (R (R Z6750 u68 68) u74 74) u82 82),Z628,Z628⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7261 u74 74) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7690 u89 89),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z4206⟩,⟨⟨Z991,(R (R Z6838 u68 68) u89 89),Z991,Z991⟩,⟨(R (R Z1972 u104 104) u110 110),Z7369,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3339,Z4486⟩,⟨⟨(R u96 Z1236 96),(R Z6991 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2223,(R (R Z7494 u82 82) u83 83),Z2223,Z2223⟩,Z3620,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4973,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1333,(R Z7069 u83 83),Z1333,Z1333⟩,⟨(R u112 Z2273 112),(R (R Z7516 u82 82) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3708⟩,⟨⟨(R Z403 u104 104),Z6269,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u32 Z1533 32),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2675 u114 114) u124 124),(R Z7621 u83 83),(R (R Z2675 u114 114) u124 124),(R (R Z2675 u114 114) u124 124)⟩,Z4014⟩,⟨⟨Z693,(R (R Z6780 u68 68) u83 83),Z693,Z693⟩,⟨Z1800,(R (R Z7309 u82 82) u89 89),Z1800,Z1800⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7720 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4290⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6897 u119 119),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2041 48),(R Z7410 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3454,Z4574⟩⟩,⟨⟨⟨Z159,Z5006,Z159,Z159⟩,⟨Z1379,(R Z7098 u83 83),Z1379,Z1379⟩,⟨Z2340,(R Z7537 u82 82),Z2340,Z2340⟩,Z3771⟩,⟨⟨Z519,(R Z6415 u83 83),Z519,Z519⟩,⟨(R u32 Z1577 32),(R (R Z7220 u74 74) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2724 113),(R (R Z7641 u85 85) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4078⟩,⟨⟨Z761,(R (R Z6801 u68 68) u82 82),Z761,Z761⟩,⟨Z1852,(R Z7327 u83 83),Z1852,Z1852⟩,⟨(R Z3131 u57 57),Z7768,(R Z3131 u57 57),(R Z3131 u57 57)⟩,(R Z4358 u124 124)⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z6944,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2136,(R Z7429 u85 85),Z2136,Z2136⟩,Z3517,Z4658⟩⟩,⟨⟨⟨Z287,Z5353,Z287,Z287⟩,⟨(R u32 Z1431 32),(R Z7123 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2406 48),(R (R Z7563 u82 82) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3847⟩,⟨⟨Z588,(R (R Z6727 u68 68) u119 119),Z588,Z588⟩,⟨(R u32 Z1642 32),(R (R Z7240 u74 74) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2807,(R Z7672 u85 85),Z2807,Z2807⟩,Z4146⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6819 u68 68) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,(R Z7346 u89 89),Z1924,Z1924⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7819 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4430⟩,⟨⟨(R u32 Z1203 32),(R Z6961 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2189,Z7466,Z2189,Z2189⟩,Z3572,Z4922⟩⟩,⟨⟨⟨Z334,(R Z6045 u82 82),Z334,Z334⟩,⟨Z1485,(R (R Z7177 u74 74) u89 89),Z1485,Z1485⟩,⟨(R u113 Z2519 113),(R Z7594 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3875⟩,⟨⟨Z645,(R (R Z6754 u68 68) u74 74),Z645,Z645⟩,⟨Z1712,(R Z7275 u74 74),Z1712,Z1712⟩,⟨(R u113 Z2933 113),(R Z7694 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4222⟩,⟨⟨Z996,(R Z6850 u68 68),Z996,Z996⟩,⟨Z1980,Z7380,Z1980,Z1980⟩,Z3392,(R Z4502 u124 124)⟩,⟨⟨(R u96 Z1244 96),Z7025,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2230,(R (R Z7498 u82 82) u83 83),Z2230,Z2230⟩,Z3651,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4981,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z7080,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z7521 u82 82) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3735⟩,⟨⟨(R u65 Z447 65),(R (R Z6350 u82 82) u83 83),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u126 (R u96 Z1549 96) 126),(R (R Z7208 u74 74) u82 82),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨(R u49 Z2682 49),(R (R Z7628 u83 83) u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4038 u124 124)⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z6785 u68 68),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1814,(R Z7314 u82 82),Z1814,Z1814⟩,⟨(R Z3049 u124 124),(R (R Z7728 u89 89) u119 119),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4310 u127 127)⟩,⟨⟨Z1099,(R (R Z6905 u74 74) u85 85),Z1099,Z1099⟩,⟨(R u48 Z2050 48),(R Z7415 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3462,Z4594⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5016,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7104 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7548 u82 82) u119 119),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3800⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6561,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R (R Z7225 u74 74) u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2756 u50 50) u62 62),(R (R Z7648 u85 85) u119 119),(R (R Z2756 u50 50) u62 62),(R (R Z2756 u50 50) u62 62)⟩,Z4086⟩,⟨⟨Z771,(R (R Z6805 u68 68) u82 82),Z771,Z771⟩,⟨Z1873,(R Z7331 u83 83),Z1873,Z1873⟩,⟨(R u126 Z3191 126),Z7780,(R u126 Z3191 126),(R u126 Z3191 126)⟩,Z4378⟩,⟨⟨Z1160,(R (R Z6948 u82 82) u89 89),Z1160,Z1160⟩,⟨Z2146,(R Z7434 u89 89),Z2146,Z2146⟩,Z3524,Z4678⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z5416 u124 124) u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1445 96),Z7131,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2410 48),(R (R Z7569 u83 83) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3858⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z6735 u68 68) u83 83),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1646 96),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2840,(R (R Z7678 u85 85) u119 119),Z2840,Z2840⟩,Z4162⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6827 u68 68) u85 85),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1934,(R Z7351 u89 89),Z1934,Z1934⟩,⟨Z3320,Z7832,Z3320,Z3320⟩,Z4446⟩,⟨⟨(R u32 Z1215 32),(R (R Z6971 u85 85) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2204,(R Z7483 u119 119),Z2204,Z2204⟩,Z3596,Z4926⟩⟩,⟨⟨⟨Z347,Z6159,Z347,Z347⟩,⟨Z1502,(R (R Z7184 u74 74) u119 119),Z1502,Z1502⟩,⟨(R u113 Z2604 113),(R Z7599 u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3885⟩,⟨⟨Z651,(R (R Z6758 u68 68) u74 74),Z651,Z651⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7287 u74 74) u119 119),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7699 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,(R Z4242 u124 124)⟩,⟨⟨Z1008,(R Z6863 u68 68),Z1008,Z1008⟩,⟨Z1993,(R Z7394 u119 119),Z1993,Z1993⟩,Z3399,Z4522⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7041 u74 74) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2242,(R (R Z7503 u82 82) u85 85),Z2242,Z2242⟩,Z3663,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4966,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1314,(R Z7054 u82 82),Z1314,Z1314⟩,⟨(R u48 Z2253 48),(R (R Z7509 u82 82) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3675⟩,⟨⟨Z359,(R Z6193 u74 74),Z359,Z359⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7191 u74 74) u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2647,(R (R Z7608 u83 83) u119 119),Z2647,Z2647⟩,Z3986⟩,⟨⟨Z666,(R (R Z6765 u68 68) u82 82),Z666,Z666⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7294 u83 83),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z3005,(R (R Z7708 u89 89) u119 119),Z3005,Z3005⟩,Z4262⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),(R Z6872 u68 68),(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7400 u82 82) u89 89),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3434,(R Z4542 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4994,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1370,(R Z7085 u82 82),Z1370,Z1370⟩,⟨Z2312,(R Z7528 u82 82),Z2312,Z2312⟩,Z3761⟩,⟨⟨(R u2 Z474 2),(R Z6362 u82 82),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u126 (R u96 Z1560 96) 126),(R (R Z7213 u74 74) u82 82),(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨(R u49 Z2693 49),(R (R Z7633 u85 85) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z4060⟩,⟨⟨Z735,(R (R (R Z6794 u68 68) u82 82) u85 85),Z735,Z735⟩,⟨Z1822,(R (R Z7320 u83 83) u85 85),Z1822,Z1822⟩,⟨Z3061,(R Z7737 u119 119),Z3061,Z3061⟩,Z4330⟩,⟨⟨Z1105,(R Z6914 u74 74),Z1105,Z1105⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7422 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3488,Z4626⟩⟩,⟨⟨⟨Z247,(R Z5044 u124 124),Z247,Z247⟩,⟨(R u32 Z1418 32),(R Z7110 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2359 48),(R Z7555 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3823⟩,⟨⟨Z557,(R (R Z6717 u68 68) u82 82),Z557,Z557⟩,⟨(R u96 Z1603 96),(R (R Z7232 u74 74) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2776,(R Z7659 u85 85),Z2776,Z2776⟩,(R Z4110 u124 124)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6811 u68 68) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1901,(R Z7336 u85 85),Z1901,Z1901⟩,⟨Z3222,Z7794,Z3222,Z3222⟩,Z4398⟩,⟨⟨Z1172,(R Z6953 u82 82),Z1172,Z1172⟩,⟨Z2164,(R Z7441 u89 89),Z2164,Z2164⟩,Z3555,(R (R Z4726 u124 124) u127 127)⟩⟩,⟨⟨⟨Z300,(R Z5737 u127 127),Z300,Z300⟩,⟨Z1466,(R Z7159 u119 119),Z1466,Z1466⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7582 u83 83) u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3863⟩,⟨⟨Z618,(R (R Z6744 u68 68) u119 119),Z618,Z618⟩,⟨(R u96 Z1653 96),(R (R Z7253 u74 74) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),(R Z7687 u85 85),(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩,Z4194⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z6835 u68 68) u89 89) u119 119),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1960,Z7360,Z1960,Z1960⟩,⟨Z3333,(R Z7850 u119 119),Z3333,Z3333⟩,Z4474⟩,⟨⟨(R u96 Z1229 96),(R Z6981 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2217,(R (R Z7491 u82 82) u83 83),Z2217,Z2217⟩,Z3617,Z4931⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4970,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1327,(R Z7064 u119 119),Z1327,Z1327⟩,⟨(R u48 Z2260 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3703⟩,⟨⟨Z379,(R Z6209 u74 74),Z379,Z379⟩,⟨(R u32 Z1522 32),(R Z7201 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7616 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4002⟩,⟨⟨Z671,(R Z6773 u68 68),Z671,Z671⟩,⟨Z1796,Z7306,Z1796,Z1796⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7715 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4278⟩,⟨⟨Z1046,(R Z6884 u74 74),Z1046,Z1046⟩,⟨(R u48 Z2032 48),(R Z7404 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3447,Z4558⟩⟩,⟨⟨⟨(R u2 Z153 2),(R Z4999 u124 124),(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1376,(R Z7094 u82 82),Z1376,Z1376⟩,⟨Z2319,(R Z7534 u82 82),Z2319,Z2319⟩,Z3765⟩,⟨⟨(R u2 Z479 2),(R Z6377 u82 82),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1574 32),(R (R Z7217 u74 74) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u49 Z2700 49),(R (R Z7638 u85 85) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z4068⟩,⟨⟨Z747,(R (R Z6798 u68 68) u82 82),Z747,Z747⟩,⟨Z1843,(R Z7324 u83 83),Z1843,Z1843⟩,⟨Z3105,(R Z7759 u119 119),Z3105,Z3105⟩,Z4346⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6932 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2133,(R Z7426 u85 85),Z2133,Z2133⟩,Z3505,(R Z4646 u127 127)⟩⟩,⟨⟨⟨Z263,Z5225,Z263,Z263⟩,⟨(R u32 Z1425 32),(R Z7117 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2403 48),(R Z7560 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3831⟩,⟨⟨Z564,(R Z6721 u68 68),Z564,Z564⟩,⟨(R u32 Z1627 32),(R (R Z7236 u74 74) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2796,(R (R Z7663 u85 85) u119 119),Z2796,Z2796⟩,Z4134⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6816 u68 68) u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1920,(R Z7341 u85 85),Z1920,Z1920⟩,⟨Z3234,(R Z7813 u119 119),Z3234,Z3234⟩,(R Z4418 u127 127)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6957 u82 82),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2185 u74 74) u110 110),Z7454,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3563,Z4911⟩⟩,⟨⟨⟨Z320,(R (R Z5987 u68 68) u89 89),Z320,Z320⟩,⟨Z1477,(R (R Z7174 u74 74) u82 82),Z1477,Z1477⟩,⟨(R u113 Z2514 113),(R Z7590 u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3869⟩,⟨⟨Z634,(R (R (R Z6751 u68 68) u74 74) u83 83),Z634,Z634⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7262 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2921 113),(R Z7691 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4210⟩,⟨⟨Z992,(R Z6842 u68 68),Z992,Z992⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7373 u119 119),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3384,Z4490⟩,⟨⟨(R u96 Z1238 96),Z6999,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2224,(R (R Z7495 u82 82) u83 83),Z2224,Z2224⟩,Z3644,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4974,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7070 u85 85),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z7517 u82 82) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3710⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z6285,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R u96 Z1546 96),(R (R Z7205 u74 74) u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2676 u114 114) u124 124),(R (R Z7623 u83 83) u119 119),(R (R Z2676 u114 114) u124 124),(R (R Z2676 u114 114) u124 124)⟩,Z4018⟩,⟨⟨Z694,(R (R Z6781 u68 68) u85 85),Z694,Z694⟩,⟨Z1809,(R Z7310 u82 82),Z1809,Z1809⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7721 u89 89),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,Z4294⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6902 u74 74),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2045 48),(R (R Z7412 u83 83) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3455,(R Z4578 u124 124)⟩⟩,⟨⟨⟨Z160,Z5013,Z160,Z160⟩,⟨Z1380,(R Z7099 u83 83),Z1380,Z1380⟩,⟨Z2341,(R Z7539 u82 82),Z2341,Z2341⟩,Z3773⟩,⟨⟨Z522,(R Z6525 u89 89),Z522,Z522⟩,⟨(R u32 Z1578 32),(R (R Z7221 u74 74) u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2734,(R Z7643 u85 85),Z2734,Z2734⟩,Z4080⟩,⟨⟨Z762,(R (R (R Z6802 u68 68) u82 82) u119 119),Z762,Z762⟩,⟨Z1858,(R (R Z7328 u83 83) u119 119),Z1858,Z1858⟩,⟨(R u126 Z3141 126),Z7769,(R u126 Z3141 126),(R u126 Z3141 126)⟩,(R Z4366 u127 127)⟩,⟨⟨Z1148,Z6945,Z1148,Z1148⟩,⟨Z2138,(R (R Z7430 u85 85) u119 119),Z2138,Z2138⟩,Z3519,(R Z4662 u124 124)⟩⟩,⟨⟨⟨Z288,Z5375,Z288,Z288⟩,⟨(R u32 Z1432 32),(R (R Z7124 u89 89) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2407 48),(R Z7565 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3852⟩,⟨⟨Z590,(R Z6729 u68 68),Z590,Z590⟩,⟨(R u96 Z1643 96),(R (R Z7241 u74 74) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2809 u51 51),(R (R Z7674 u85 85) u119 119),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z4150⟩,⟨⟨Z894,(R (R Z6820 u68 68) u85 85),Z894,Z894⟩,⟨Z1927,(R Z7347 u89 89),Z1927,Z1927⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7820,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4434⟩,⟨⟨(R u32 Z1206 32),(R Z6966 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2192,Z7467,Z2192,Z2192⟩,Z3589,Z4923⟩⟩,⟨⟨⟨Z335,Z6111,Z335,Z335⟩,⟨Z1486,(R Z7178 u74 74),Z1486,Z1486⟩,⟨(R u113 Z2520 113),(R Z7595 u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3880⟩,⟨⟨Z646,(R (R Z6755 u68 68) u74 74),Z646,Z646⟩,⟨Z1723,(R (R Z7279 u74 74) u119 119),Z1723,Z1723⟩,⟨(R u113 Z2936 113),(R Z7695 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4226⟩,⟨⟨Z997,(R (R Z6852 u68 68) u119 119),Z997,Z997⟩,⟨Z1989,Z7381,Z1989,Z1989⟩,Z3394,(R Z4510 u127 127)⟩,⟨⟨(R u96 Z1245 96),Z7029,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2238 u111 111),(R (R Z7499 u82 82) u83 83),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3652,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4983,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1360,Z7081,Z1360,Z1360⟩,⟨(R Z2292 u124 124),(R Z7522 u82 82),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3756⟩,⟨⟨(R u65 Z450 65),(R (R Z6351 u82 82) u83 83),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1556 96),(R (R Z7209 u74 74) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 Z2686 49),(R (R Z7629 u83 83) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,(R Z4046 u127 127)⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z6787 u68 68),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1815,(R (R Z7316 u82 82) u119 119),Z1815,Z1815⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7730 u89 89),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,Z4314⟩,⟨⟨Z1100,(R (R Z6906 u74 74) u89 89),Z1100,Z1100⟩,⟨Z2083,(R Z7416 u83 83),Z2083,Z2083⟩,Z3463,Z4598⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5018 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7105 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7549 u82 82),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3810⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6577,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z7226 u74 74) u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2757 u50 50),(R Z7649 u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z4094⟩,⟨⟨(R Z772 u111 111),(R (R (R Z6807 u68 68) u83 83) u89 89),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7332 u85 85) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u126 Z3193 126),Z7781,(R u126 Z3193 126),(R u126 Z3193 126)⟩,Z4382⟩,⟨⟨Z1161,(R Z6949 u82 82),Z1161,Z1161⟩,⟨Z2156,(R Z7435 u89 89),Z2156,Z2156⟩,Z3525,(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5432,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1450 96),(R Z7133 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7574 u83 83) u85 85) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3859⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R (R Z6736 u68 68) u85 85),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1648 96),(R (R Z7245 u74 74) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2841,(R Z7680 u85 85),Z2841,Z2841⟩,Z4166⟩,⟨⟨Z941,(R (R Z6828 u68 68) u85 85),Z941,Z941⟩,⟨Z1946,Z7353,Z1946,Z1946⟩,⟨Z3322,(R Z7837 u119 119),Z3322,Z3322⟩,Z4454⟩,⟨⟨(R u32 Z1216 32),(R Z6972 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2205,(R Z7484 u119 119),Z2205,Z2205⟩,Z3613,Z4927⟩⟩,⟨⟨⟨Z348,(R (R Z6177 u74 74) u82 82),Z348,Z348⟩,⟨Z1508,(R Z7185 u74 74),Z1508,Z1508⟩,⟨(R u113 Z2615 113),(R (R Z7601 u83 83) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3886⟩,⟨⟨Z653,(R (R (R Z6760 u68 68) u74 74) u119 119),Z653,Z653⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7288 u74 74) u119 119),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u62 62),(R (R Z7701 u89 89) u119 119),(R (R (R Z2971 u50 50) u57 57) u62 62),(R (R (R Z2971 u50 50) u57 57) u62 62)⟩,(R Z4250 u127 127)⟩,⟨⟨Z1009,(R Z6867 u68 68),Z1009,Z1009⟩,⟨Z1996,Z7395,Z1996,Z1996⟩,Z3424,Z4526⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7042 u74 74) u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2243 48),(R (R Z7504 u82 82) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3665,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4967,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1315,(R Z7055 u83 83),Z1315,Z1315⟩,⟨(R u48 Z2254 48),(R (R Z7510 u82 82) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3680⟩,⟨⟨Z360,(R Z6194 u74 74),Z360,Z360⟩,⟨Z1519,(R Z7194 u74 74),Z1519,Z1519⟩,⟨Z2648,(R Z7610 u83 83),Z2648,Z2648⟩,Z3990⟩,⟨⟨Z668,(R (R Z6766 u68 68) u83 83),Z668,Z668⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7295 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z3006,(R Z7710 u89 89),Z3006,Z3006⟩,Z4266⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),(R Z6873 u68 68),(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z7401 u82 82),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,Z3436,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4995,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1371,(R Z7086 u82 82),Z1371,Z1371⟩,⟨Z2313,(R Z7529 u82 82),Z2313,Z2313⟩,Z3762⟩,⟨⟨Z475,(R Z6363 u82 82),Z475,Z475⟩,⟨(R u126 (R u96 Z1561 96) 126),(R (R Z7214 u74 74) u82 82),(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨(R u49 Z2694 49),(R (R Z7634 u85 85) u89 89),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4062⟩,⟨⟨Z741,(R (R (R Z6795 u68 68) u82 82) u89 89),Z741,Z741⟩,⟨Z1828,(R (R Z7321 u83 83) u89 89),Z1828,Z1828⟩,⟨Z3075,Z7739,Z3075,Z3075⟩,Z4334⟩,⟨⟨Z1112,(R Z6915 u74 74),Z1112,Z1112⟩,⟨Z2110,(R (R Z7423 u85 85) u89 89),Z2110,Z2110⟩,Z3500,Z4630⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5078,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u32 Z1419 32),(R Z7112 u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2361 48),(R Z7556 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3828⟩,⟨⟨Z559,(R (R Z6718 u68 68) u83 83),Z559,Z559⟩,⟨(R u96 Z1604 96),(R (R Z7233 u74 74) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u126 Z2780 126),(R Z7660 u85 85),(R u126 Z2780 126),(R u126 Z2780 126)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6812 u68 68) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1911,(R Z7337 u85 85),Z1911,Z1911⟩,⟨Z3223,Z7796,Z3223,Z3223⟩,Z4402⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6954 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2165,(R Z7442 u89 89),Z2165,Z2165⟩,Z3559,Z4904⟩⟩,⟨⟨⟨Z308,(R Z5955 u68 68),Z308,Z308⟩,⟨Z1471,(R Z7167 u119 119),Z1471,Z1471⟩,⟨(R u113 Z2511 113),(R (R Z7583 u83 83) u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3864⟩,⟨⟨Z621,(R (R Z6748 u68 68) u74 74),Z621,Z621⟩,⟨(R u96 Z1655 96),(R Z7254 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R Z7688 u89 89),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z4198⟩,⟨⟨Z989,(R (R Z6836 u68 68) u89 89),Z989,Z989⟩,⟨Z1969,Z7364,Z1969,Z1969⟩,⟨Z3335,(R Z7851 u119 119),Z3335,Z3335⟩,Z4478⟩,⟨⟨(R u96 Z1232 96),(R Z6989 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2218,(R (R Z7492 u82 82) u83 83),Z2218,Z2218⟩,Z3618,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4971,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1328,Z7066,Z1328,Z1328⟩,⟨(R u48 Z2261 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3704⟩,⟨⟨Z382,(R Z6221 u74 74),Z382,Z382⟩,⟨(R u32 Z1530 32),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7617 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4006⟩,⟨⟨Z676,(R Z6777 u68 68),Z676,Z676⟩,⟨Z1797,(R (R Z7307 u82 82) u83 83),Z1797,Z1797⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7716 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4282⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6887 u82 82),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u48 Z2035 48),(R Z7405 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3451,Z4562⟩⟩,⟨⟨⟨(R u2 Z154 2),Z5002,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1377,(R (R Z7096 u83 83) u89 89),Z1377,Z1377⟩,⟨Z2338,(R (R Z7535 u82 82) u119 119),Z2338,Z2338⟩,Z3767⟩,⟨⟨Z512,(R (R Z6385 u82 82) u119 119),Z512,Z512⟩,⟨(R u32 Z1575 32),(R (R Z7218 u74 74) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2712 113),(R (R (R Z7639 u85 85) u89 89) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4070⟩,⟨⟨Z748,(R (R Z6799 u68 68) u82 82),Z748,Z748⟩,⟨Z1846,(R Z7325 u83 83),Z1846,Z1846⟩,⟨Z3121,(R Z7763 u119 119),Z3121,Z3121⟩,Z4350⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6934 u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2134,(R Z7427 u85 85),Z2134,Z2134⟩,Z3506,Z4650⟩⟩,⟨⟨⟨Z267,Z5235,Z267,Z267⟩,⟨(R u32 Z1426 32),(R Z7119 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2404 48),(R (R Z7561 u82 82) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3832⟩,⟨⟨Z565,(R Z6725 u68 68),Z565,Z565⟩,⟨(R u32 Z1629 32),(R (R Z7238 u74 74) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2797,(R Z7666 u85 85),Z2797,Z2797⟩,Z4138⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6817 u68 68) u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1922,(R Z7342 u85 85),Z1922,Z1922⟩,⟨Z3235,(R Z7814 u119 119),Z3235,Z3235⟩,Z4422⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z6958 u82 82),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7459,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3564,Z4913⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z6034 u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1483,(R (R Z7175 u74 74) u83 83),Z1483,Z1483⟩,⟨(R u113 Z2515 113),(R Z7591 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3870⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R Z6752 u68 68) u74 74) u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7263 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2927 113),(R Z7692 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4212⟩,⟨⟨Z993,(R Z6843 u68 68),Z993,Z993⟩,⟨(R (R Z1976 u104 104) u110 110),Z7375,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3385,Z4494⟩,⟨⟨(R u96 Z1241 96),Z7000,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2225,(R (R Z7496 u82 82) u83 83),Z2225,Z2225⟩,Z3645,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z4976 u124 124),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z7071 u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2279 112),(R (R (R Z7518 u82 82) u89 89) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3719⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z6333 u119 119),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u96 Z1547 96),(R (R Z7206 u74 74) u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2677 u114 114),(R Z7625 u83 83),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z4022⟩,⟨⟨Z695,(R (R Z6782 u68 68) u89 89),Z695,Z695⟩,⟨Z1812,(R Z7311 u82 82),Z1812,Z1812⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7726 u89 89),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,Z4298⟩,⟨⟨Z1095,(R (R Z6903 u74 74) u82 82),Z1095,Z1095⟩,⟨(R u48 Z2047 48),(R Z7413 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3456,(R Z4586 u127 127)⟩⟩,⟨⟨⟨Z161,Z5014,Z161,Z161⟩,⟨Z1385,(R Z7101 u83 83),Z1385,Z1385⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7542 u82 82) u119 119),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3774⟩,⟨⟨Z531,Z6541,Z531,Z531⟩,⟨(R u32 Z1579 32),(R (R (R Z7223 u74 74) u83 83) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2750,(R Z7645 u85 85),Z2750,Z2750⟩,Z4082⟩,⟨⟨Z764,(R (R Z6803 u68 68) u82 82),Z764,Z764⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z7329 u83 83),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z3157 u127 127),Z7775,(R Z3157 u127 127),(R Z3157 u127 127)⟩,Z4370⟩,⟨⟨Z1149,(R (R Z6946 u82 82) u83 83),Z1149,Z1149⟩,⟨Z2144,(R Z7432 u85 85),Z2144,Z2144⟩,Z3521,(R Z4670 u127 127)⟩⟩,⟨⟨⟨Z289,Z5376,Z289,Z289⟩,⟨(R u96 Z1440 96),(R Z7125 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2408 48),(R Z7566 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3854⟩,⟨⟨Z591,(R (R Z6731 u68 68) u74 74),Z591,Z591⟩,⟨(R u96 Z1644 96),(R (R Z7242 u74 74) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2810 u51 51),(R Z7676 u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z4154⟩,⟨⟨(R u2 Z895 2),(R (R Z6823 u68 68) u85 85),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1930,(R (R Z7349 u89 89) u119 119),Z1930,Z1930⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7828 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4438⟩,⟨⟨(R u32 Z1209 32),(R (R Z6967 u83 83) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2201,(R Z7475 u119 119),Z2201,Z2201⟩,Z3591,Z4924⟩⟩,⟨⟨⟨Z336,(R Z6115 u82 82),Z336,Z336⟩,⟨Z1489,(R Z7179 u74 74),Z1489,Z1489⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z7597 u83 83),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3881⟩,⟨⟨Z647,(R (R Z6756 u68 68) u74 74),Z647,Z647⟩,⟨Z1749,(R Z7280 u74 74),Z1749,Z1749⟩,⟨Z2946,(R Z7697 u89 89),Z2946,Z2946⟩,Z4230⟩,⟨⟨Z999,(R Z6854 u68 68),Z999,Z999⟩,⟨Z1990,Z7386,Z1990,Z1990⟩,Z3395,Z4514⟩,⟨⟨(R u96 Z1247 96),(R Z7032 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2240 u111 111),(R (R Z7500 u82 82) u83 83),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3656,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4985,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1362,(R (R Z7082 u82 82) u83 83),Z1362,Z1362⟩,⟨Z2295,(R Z7524 u82 82),Z2295,Z2295⟩,Z3758⟩,⟨⟨Z471,(R (R Z6357 u82 82) u89 89),Z471,Z471⟩,⟨(R u96 Z1557 96),(R (R Z7210 u74 74) u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u49 Z2687 49),(R Z7630 u83 83),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z4050⟩,⟨⟨(R Z721 u110 110),(R (R Z6789 u68 68) u119 119),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1817,(R Z7317 u82 82),Z1817,Z1817⟩,⟨(R Z3051 u127 127),(R Z7732 u89 89),(R Z3051 u127 127),(R Z3051 u127 127)⟩,Z4318⟩,⟨⟨Z1101,(R Z6907 u74 74),Z1101,Z1101⟩,⟨Z2084,(R (R Z7419 u83 83) u119 119),Z2084,Z2084⟩,Z3464,(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5020 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z7106 u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2347 u111 111),(R Z7550 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3813⟩,⟨⟨Z544,Z6629,Z544,Z544⟩,⟨(R u96 Z1599 96),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2759 u50 50) u62 62),(R Z7650 u85 85),(R (R Z2759 u50 50) u62 62),(R (R Z2759 u50 50) u62 62)⟩,Z4098⟩,⟨⟨(R Z773 u111 111),(R (R Z6808 u68 68) u83 83),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7333 u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),Z7782,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩,Z4386⟩,⟨⟨Z1163,(R Z6950 u82 82),Z1163,Z1163⟩,⟨Z2158,(R Z7438 u89 89),Z2158,Z2158⟩,Z3528,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5592,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1451 96),Z7135,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2463 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3860⟩,⟨⟨(R Z614 u74 74),(R (R Z6737 u68 68) u89 89),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1649 96),(R (R Z7246 u74 74) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2843,(R Z7681 u85 85),Z2843,Z2843⟩,(R Z4178 u124 124)⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6830 u68 68) u89 89),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1950,Z7355,Z1950,Z1950⟩,⟨Z3324,(R Z7838 u119 119),Z3324,Z3324⟩,(R Z4458 u124 124)⟩,⟨⟨(R u32 Z1218 32),(R Z6973 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2208,(R Z7485 u119 119),Z2208,Z2208⟩,Z3614,Z4928⟩⟩,⟨⟨⟨Z349,(R (R Z6178 u74 74) u82 82),Z349,Z349⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7186 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2628,(R Z7603 u83 83),Z2628,Z2628⟩,Z3974⟩,⟨⟨Z654,(R (R Z6761 u68 68) u74 74),Z654,Z654⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7290 u74 74),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u126 Z2991 126),(R Z7702 u89 89),(R u126 Z2991 126),(R u126 Z2991 126)⟩,Z4254⟩,⟨⟨Z1014,(R Z6869 u68 68),Z1014,Z1014⟩,⟨Z2002,Z7397,Z2002,Z2002⟩,Z3427,Z4530⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7046 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2247 48),(R (R Z7505 u82 82) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3666,Z4947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22236 ok22236)
