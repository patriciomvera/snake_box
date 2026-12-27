import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38582 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3539297) (lf 1071941381092163610) (lf 2113540)) (node (lf 127555698294953) (lf 1135017068199903304) (lf 127555698294953) (lf 127555698294953)) (node (lf 120410416455883) (lf 9298077857433082495048) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438094895) (lf 891787497708077064) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113261375783055) (lf 927848735286345744) (lf 107759387836466) (lf 113261375783055)) (node (lf 16174686377) (lf 7379409277394614468624) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 891801246435426318) (lf 7583965263) (lf 7583965263)) (node (lf 16712016089) (lf 76971317280780) (lf 16712016089) (lf 16712016089))) (node (node (lf 118209782161559) (lf 837759151492251678) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107771) (lf 9150296715071022415900) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 17247862820) (lf 14564368585) (lf 14564368585)) (node (lf 3293455) (lf 78070828908558) (lf 3293455) (lf 3293455))) (node (node (lf 121508719730829) (lf 900827139535339566) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 9371729702649489375262) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 17247862866) (lf 14966972575) (lf 14966972575)) (node (lf 3506487) (lf 1071938082557280276) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666164741) (lf 3375473) (lf 909834881834975268) (lf 22541666164741)) (node (lf 7315234829) (lf 981897979403911246) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082885) (lf 630578723279699976) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788145326) (lf 909801897023062024) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 97316510998665) (lf 878297595049787416) (lf 130849266565170) (lf 97316510998665)) (node (lf 12416622741) (lf 6715398548333900709904) (lf 12416622741) (lf 12416622741)) (node (lf 14027399313) (lf 1044916484390002708) (lf 14027399313) (lf 14027399313)) (node (lf 14020102025498287898684) (lf 1044912086343893004) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 119307280507029) (lf 1116982328389730334) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091037) (lf 8043600157037493141532) (lf 16980091037) (lf 16980091037)) (node (lf 12765570287955624935450) (lf 17247862822) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3424537) (lf 909805197302775822) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614550765582) (lf 918841538447507508) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 9297996769550045495326) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 5534662808028219293704) (lf 1826977) (lf 1826977)) (node (lf 3162439) (lf 82468875321366) (lf 3162439) (lf 3162439)))) (node (node (node (lf 15944059559941) (lf 3219847) (lf 127550597431332) (lf 15944059559941)) (node (lf 7449600047) (lf 1080983768276009050) (lf 7449600047) (lf 7449600047)) (node (lf 52232104534087) (lf 725162012774154252) (lf 52232104534087) (lf 52232104534087)) (node (lf 1153054011731607728) (lf 8781289767206029213708) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 29138736029701) (lf 1134996726496591896) (lf 909835983628353606) (lf 29138736029701)) (node (lf 3825655833) (lf 8855139800492854706200) (lf 3825655833) (lf 3825655833)) (node (lf 14832804037) (lf 88521021112346) (lf 14832804037) (lf 14832804037)) (node (lf 1056889) (lf 675618011981463566) (lf 1056889) (lf 1056889))) (node (node (lf 1270064576834289691) (lf 954870334661230632) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325179) (lf 8855419025868775440412) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 130852689133618) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 81369363677204) (lf 3522847) (lf 3522847))) (node (node (lf 270361) (lf 954863187500105782) (lf 270361) (lf 270361)) (node (lf 57730333745223) (lf 9372026940224896368670) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 8559955857719852957704) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375437) (lf 909809593604456470) (lf 3375437) (lf 3375437)))) (node (node (node (lf 918828892453732493) (lf 878285499884830736) (lf 909835981346619430) (lf 918828892453732493)) (node (lf 3288719377) (lf 6862873421732043227152) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 141296640294924) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114521783) (lf 76969169682444) (lf 17114521783) (lf 17114521783))) (node (node (lf 954862087250813074) (lf 963859940924637212) (lf 1071984262045859944) (lf 954862087250813074)) (node (lf 16711622825) (lf 7600842268271616311320) (lf 16711622825) (lf 16711622825)) (node (lf 14430036119) (lf 17247289380) (lf 14430036119) (lf 14430036119)) (node (lf 3350935) (lf 909805195020763150) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069845) (lf 918841537910636588) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 7527046288075924013086) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 141300532609094) (lf 6376087631) (lf 6376087631)) (node (lf 3522857) (lf 7305793440084505690132) (lf 3522857) (lf 3522857))) (node (node (lf 161631833538599) (lf 1080971125435793466) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455598217) (lf 7600878309163263246382) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621220008) (lf 74769341120520) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539285) (lf 891797393312727066) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 872488965) (lf 3342697) (lf 111055640772644) (lf 872488965)) (node (lf 1044936280432255112) (lf 927853686511222860) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1053962173398212802) (lf 9298113888429124780108) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13503584177088541343790) (lf 74774038855688) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 9346855575561) (lf 1080953530431176720) (lf 1044943972181000242) (lf 9346855575561)) (node (lf 3691421747) (lf 8043492064049366286352) (lf 3691421747) (lf 3691421747)) (node (lf 5436448785) (lf 1044913185855119374) (lf 5436448785) (lf 5436448785)) (node (lf 17114833083) (lf 7453367388276404027404) (lf 17114833083) (lf 17114833083))) (node (node (lf 819742003801809042) (lf 918823944785068062) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094009373) (lf 6862963500321660567580) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 8657453094) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 7305793436785970806798) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939724) (lf 954858789453594670) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336097181701) (lf 7896017198347805163550) (lf 42336097181701) (lf 42336097181701)) (node (lf 778321) (lf 130852689133676) (lf 778321) (lf 778321)) (node (lf 3375425) (lf 693636811490279446) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 1071964470836232228) (lf 40134926082057)) (node (lf 12617908397) (lf 1144027565989544014) (lf 12617908397) (lf 12617908397)) (node (lf 114912724033677) (lf 74769341095944) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946257) (lf 74774039117832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6493974569610265067656) (lf 878304192119652376) (lf 8781541999571487998020) (lf 6493974569610265067656)) (node (lf 31339772796967) (lf 7600977371862391160848) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 882787994900373526) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 8781695091172493295628) (lf 2089087) (lf 2089087))) (node (node (lf 6789122479188201341064) (lf 783718705078321192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341807) (lf 8043618171436002656284) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 107762944606258) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 1071934784022396942) (lf 3277083) (lf 3277083))) (node (node (lf 105014032031887) (lf 954870335466537012) (lf 105014032031887) (lf 105014032031887)) (node (lf 179226167279687) (lf 8043699237328807100446) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 7305550239107557474312) (lf 1810593) (lf 1810593)) (node (lf 3293511) (lf 891795194289471510) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42333143932933) (lf 3441021) (lf 108856349179942) (lf 42333143932933)) (node (lf 91277957943850287122137102) (lf 1117024659922944112) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61029271330887) (lf 88520081571852) (lf 61029271330887) (lf 61029271330887)) (node (lf 16980582613) (lf 7231790286609372577804) (lf 16980582613) (lf 16980582613))) (node (node (lf 10182981059645553156100) (lf 878288799225069596) (lf 1071965570347974726) (lf 10182981059645553156100)) (node (lf 8120639541) (lf 6420178589958019465240) (lf 8120639541) (lf 8120639541)) (node (lf 990910679573102740) (lf 882794047985975322) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105593) (lf 675618014934253582) (lf 2105593) (lf 2105593))) (node (node (lf 102814874558611) (lf 1080971124227833896) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819226783) (lf 9372026939125384740892) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 107757643005985) (lf 14832853197) (lf 14832853197)) (node (lf 3260709) (lf 81367216209940) (lf 3260709) (lf 3260709))) (node (node (lf 1319065) (lf 1116992774085738550) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 8043699242826365239336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098120) (lf 675614713446580232) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359055) (lf 1071939182068908054) (lf 3359055) (lf 3359055)))) (node (node (node (lf 43433863553039) (lf 756694357259911184) (lf 111056177938470) (lf 43433863553039)) (node (lf 7583703085) (lf 5829873768000938803216) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 693632410155433998) (lf 122609439662223) (lf 122609439662223)) (node (lf 16644751542) (lf 76971317166092) (lf 16644751542) (lf 16644751542))) (node (node (lf 30238650343447) (lf 1116982328255512604) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124083) (lf 6198817663272125448220) (lf 4094124083) (lf 4094124083)) (node (lf 5973401673) (lf 17247387684) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 1071934784022020110) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280084) (lf 954870334929666092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 9297933719155262193694) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 111061479604298) (lf 8523604055) (lf 8523604055)) (node (lf 3309867) (lf 882786898073387028) (lf 3309867) (lf 3309867))) (node (node (lf 22542605918217) (lf 918844286085726280) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 9150666020136072118318) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 909801896485879816) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490135) (lf 84669643505690) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1409392645) (lf 3309933) (lf 107756703334436) (lf 1409392645)) (node (lf 19998916654) (lf 981896882039767116) (lf 19998916654) (lf 19998916654)) (node (lf 59928551710789) (lf 9150666037728258162766) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735759) (lf 882780299258789896) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82209907429036952849072136) (lf 734172511369134104) (lf 1044946171204288562) (lf 82209907429036952849072136)) (node (lf 1482805) (lf 6420241635954756255760) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 1071945231530573838) (lf 14027448525) (lf 14027448525)) (node (lf 139654890078394) (lf 7453376395475658784780) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 963870386419851410) (lf 954852741804097566) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107373) (lf 8855211860285916020764) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278219) (lf 108862456250406) (lf 51133398278219) (lf 51133398278219)) (node (lf 3277077) (lf 8781532962685419290638) (lf 3277077) (lf 3277077))) (node (node (lf 34636696870935) (lf 1116988376039227438) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459208065542299652) (lf 8043600158137004769310) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1056857) (lf 630578717172793352) (lf 1056857) (lf 1056857)) (node (lf 3506497) (lf 882787994900398102) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 108858899480612) (lf 110512261177481)) (node (lf 103365905588364) (lf 1117009266760155220) (lf 103365905588364) (lf 103365905588364)) (node (lf 936861435992506508) (lf 88519813513224) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111225898279995991998988336) (lf 1071931485487726600) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7674638256168252833928) (lf 927831143637172248) (lf 1044942872669470788) (lf 7674638256168252833928)) (node (lf 11437260579666835947542) (lf 6198808653873847435288) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1744981) (lf 88520753037334) (lf 1744981) (lf 1744981)) (node (lf 14093889002892771967038) (lf 7305577264003856629774) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1269787) (lf 837761900606865448) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 9371783744745506291740) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 141300800766002) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 675621311321653268) (lf 3473693) (lf 3473693))) (node (node (lf 7010483411371519295630) (lf 1116991674574110772) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 113263121064130) (lf 9298086841542593069086) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105553) (lf 8781289765007005958152) (lf 2105553) (lf 2105553)) (node (lf 3490121) (lf 82470620250134) (lf 3490121) (lf 3490121)))) (node (node (node (lf 95118293082253) (lf 3359103) (lf 7248166950) (lf 95118293082253)) (node (lf 130854635831471) (lf 1135043456478969976) (lf 130854635831471) (lf 130854635831471)) (node (lf 100949364644900102929432590) (lf 891789696731193356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16913465556) (lf 8559955859918876213260) (lf 16913465556) (lf 16913465556))) (node (node (lf 99516339626131) (lf 810737553593761820) (lf 1044946171204354122) (lf 99516339626131)) (node (lf 12416639157) (lf 7600770210677578252312) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 909815645750247450) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 7305604285601620901902) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 1144021519011135528) (lf 120409073901723) (lf 120409073901723)) (node (lf 516129) (lf 7379454321087469649950) (lf 516129) (lf 516129)) (node (lf 16980353237) (lf 1157555959272161348) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 1071938082556919828) (lf 3211559) (lf 3211559))) (node (node (lf 29140078338053) (lf 900827140340645946) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147973) (lf 7527055302971760164908) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 7453160220494521352200) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539279) (lf 891797393312612378) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1216014783430656015) (lf 819744752043212816) (lf 130849266352166) (lf 1216014783430656015)) (node (lf 11879702701) (lf 7600761199080276983824) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 88520215805966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1693423836756377656) (lf 76969169698828) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1252030385236410391) (lf 878294296917508126) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 11584834534455804051482) (lf 6862900449926877265948) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973385241) (lf 111061479538724) (lf 5973385241) (lf 5973385241)) (node (lf 3326217) (lf 909805195020779534) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 1116987276527599660) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515697) (lf 6862972508620426952734) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 111057922768929) (lf 8523603999) (lf 8523603999)) (node (lf 3195187) (lf 8560181044298291658772) (lf 3195187) (lf 3195187))) (node (node (lf 57728185999397) (lf 954873083104755784) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 8043618185729653817398) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639378441600868428) (lf 74770146443272) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3539291) (lf 882790196608270362) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 4630683653) (lf 3244399) (lf 127550328553508) (lf 4630683653)) (node (lf 4094009381) (lf 1144026466477916236) (lf 4094009381) (lf 4094009381)) (node (lf 59928551661581) (lf 88520216551438) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773255855) (lf 891787498513547272) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114908697059469) (lf 756694357796782104) (lf 7248429106) (lf 114908697059469)) (node (lf 33538661720085) (lf 7600833256674315042832) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 88520618557460) (lf 14027432137) (lf 14027432137)) (node (lf 2072701) (lf 8781541968785162420236) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210760) (lf 981874339568369694) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 8043564128240474112028) (lf 12685058205) (lf 12685058205)) (node (lf 52232909840411) (lf 10805198886) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 891790798793261070) (lf 3277079) (lf 3277079))) (node (node (lf 52231030431771) (lf 837768497676632116) (lf 52231030431771) (lf 52231030431771)) (node (lf 954875284611965122) (lf 7896044219945569435678) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827037) (lf 630578720125583368) (lf 1827037) (lf 1827037)) (node (lf 3195205) (lf 1071939182068531222) (lf 3195205) (lf 3195205)))) (node (node (node (lf 109962438246537) (lf 3473785) (lf 1071967769371164708) (lf 109962438246537)) (node (lf 61026184060967) (lf 1080981569252753494) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 639588115115261964) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 7231763265011608305676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84672462880915) (lf 981874339165716504) (lf 8781695121958818873412) (lf 84672462880915)) (node (lf 104465954168982) (lf 7526974227183351070744) (lf 104465954168982) (lf 104465954168982)) (node (lf 12544200349672429617172) (lf 88520753250326) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114718399) (lf 666610817424326670) (lf 17114718399) (lf 17114718399))) (node (node (lf 50031738740763) (lf 918841537642201128) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 8043699236229295472668) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 127550328553505) (lf 6241869853) (lf 6241869853)) (node (lf 3408159) (lf 693635711978651668) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627843072142) (lf 900819991971561526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453701) (lf 9150566932148176764958) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 666607514997129224) (lf 1925283) (lf 1925283)) (node (lf 3244363) (lf 882787995840184342) (lf 3244363) (lf 3244363)))) (node (node (node (lf 94568470151309) (lf 3473791) (lf 107757643005990) (lf 94568470151309)) (node (lf 130854635823246) (lf 5829855753602429288464) (lf 130854635823246) (lf 130854635823246)) (node (lf 131405666967751) (lf 88520081948684) (lf 131405666967751) (lf 131405666967751)) (node (lf 16913170612) (lf 8781325796003048243212) (lf 16913170612) (lf 16913170612))) (node (node (lf 117110136316053) (lf 900809546141335580) (lf 1071967769371443274) (lf 117110136316053)) (node (lf 12416622761) (lf 6346436649659320827928) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 88521021685786) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 78067876003854) (lf 3260675) (lf 3260675))) (node (node (lf 981886983818403986) (lf 837764099630121004) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 466977) (lf 6420241643651337650206) (lf 466977) (lf 466977)) (node (lf 16980353181) (lf 108862456348742) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 81369363791892) (lf 3326247) (lf 3326247))) (node (node (lf 1315079681447600132) (lf 963872585778118714) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128107668906183) (lf 7600977387255553949740) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355549880520) (lf 693629112761401352) (lf 136355549880520) (lf 136355549880520)) (node (lf 3293523) (lf 1071941381091786778) (lf 3293523) (lf 3293523)))) (node (node (node (lf 113811198713999) (lf 900827137522073616) (lf 891820483057057842) (lf 113811198713999)) (node (lf 11879686313) (lf 6346391609265000529936) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 78073983025166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2040025) (lf 1071933684510408716) (lf 2040025) (lf 2040025))) (node (node (lf 100615582834835) (lf 878297595452440606) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548349) (lf 7822131141761518780444) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 127550328438817) (lf 14564384981) (lf 14564384981)) (node (lf 3326221) (lf 1071934784022036494) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730843) (lf 810743601377476654) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105521) (lf 8043564129339985739806) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 127554154201170) (lf 14967038159) (lf 14967038159)) (node (lf 3391797) (lf 909808495837659156) (lf 3391797) (lf 3391797))) (node (node (lf 89464347826477860678565896) (lf 981894680869027912) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50033081294923) (lf 9150566947541339553850) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 74772293926920) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 909811794372542490) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1335443) (lf 3178857) (lf 3355754532) (lf 1335443)) (node (lf 127555161366664) (lf 1144024267454660680) (lf 127555161366664) (lf 127555161366664)) (node (lf 981897982156300482) (lf 9371864833728054919240) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1648386740367253582) (lf 909801896485994504) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 927837191354318991) (lf 954852740864573456) (lf 1071964470836232242) (lf 927837191354318991)) (node (lf 16174686353) (lf 7526983229984559317008) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 1157533965415399438) (lf 5436465169) (lf 5436465169)) (node (lf 16711884985) (lf 1044912086343630860) (lf 16711884985) (lf 16711884985))) (node (node (lf 100615985488019) (lf 878304192522305566) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 9297870667660967264284) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 130849265975329) (lf 16711885013) (lf 16711885013)) (node (lf 3375377) (lf 1044913185855258638) (lf 3375377) (lf 3375377))) (node (node (lf 6936696433977169445004) (lf 918829992434565166) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 6862999530218191224862) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 130852689133650) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 8781695095570539806740) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 107757643005988) (lf 22541666230281)) (node (lf 59926403915789) (lf 1080977171206242382) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 666607520298729480) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696787118) (lf 8560199052099731406856) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 114908697043081) (lf 810737553325326360) (lf 7453376426261984362564) (lf 114908697043081)) (node (lf 12685058197) (lf 7527055287578597376016) (lf 12685058197) (lf 12685058197)) (node (lf 16174948497) (lf 141297177165844) (lf 16174948497) (lf 16174948497)) (node (lf 14020102025498287898684) (lf 76973062373388) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 119307280507017) (lf 1134996726899245086) (lf 119307280507017) (lf 119307280507017)) (node (lf 9298010295745849426076) (lf 7379535384781250838556) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853195) (lf 130849265991713) (lf 14832853195) (lf 14832853195)) (node (lf 3490073) (lf 8781559984283183562766) (lf 3490073) (lf 3490073))) (node (node (lf 87421577519247) (lf 927840490224205876) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 9371783745845017919518) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 639585916293333000) (lf 1810649) (lf 1810649)) (node (lf 3211591) (lf 1044917583901671446) (lf 3211591) (lf 3211591)))) (node (node (node (lf 24740957921293) (lf 3375485) (lf 1071984262045827108) (lf 24740957921293)) (node (lf 7449468943) (lf 1117012565295038554) (lf 7449468943) (lf 7449468943)) (node (lf 61028197556295) (lf 693631310643806220) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445818464106941382832) (lf 666609713080860684) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46732801155093) (lf 1135014318682636312) (lf 8781560015069509140550) (lf 46732801155093)) (node (lf 8120639543) (lf 9371648634557661675544) (lf 8120639543) (lf 8120639543)) (node (lf 121510330671253) (lf 84665751052314) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056881) (lf 675618012786769934) (lf 1056881) (lf 1056881))) (node (node (lf 87421711769747) (lf 963862690173468712) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292335) (lf 9150566931048665137180) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 891820483057057825) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 1044916484390027284) (lf 3178789) (lf 3178789))) (node (node (lf 270353) (lf 963870386754863158) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 8043618178033072422952) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 666607518889443336) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391821) (lf 8560199059796312801302) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1171471) (lf 734172510832263184) (lf 108857154650150) (lf 1171471)) (node (lf 7583703087) (lf 7526956208386795044880) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 1071933684510367756) (lf 131406606491851) (lf 131406606491851)) (node (lf 17047683286) (lf 882782497342259212) (lf 17047683286) (lf 17047683286))) (node (node (lf 954862087519248530) (lf 981874339434151964) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622809) (lf 8043618169236979400728) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962077846) (lf 3355738145) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3416479) (lf 78070828793870) (lf 3416479) (lf 3416479))) (node (node (lf 51129237069837) (lf 927836092177694764) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 7822194193255813709854) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 1071965573770756166) (lf 8523604059) (lf 8523604059)) (node (lf 3162411) (lf 7453367392674450538516) (lf 3162411) (lf 3162411))) (node (node (lf 1384489) (lf 1116994973108994106) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 8855364992568851546158) (lf 128107668906181) (lf 128107668906181)) (node (lf 1958123) (lf 74770146426888) (lf 1958123) (lf 1958123)) (node (lf 3359063) (lf 909811792090644506) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1409359877) (lf 3178861) (lf 5503238180) (lf 1409359877)) (node (lf 3959808045) (lf 954875282128011340) (lf 3959808045) (lf 3959808045)) (node (lf 1679437) (lf 9372026965513663807564) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 1071931485487251464) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82208726765350394861289480) (lf 1116982327450206224) (lf 108858899480626) (lf 82208726765350394861289480)) (node (lf 3959857203) (lf 8855148803294062952464) (lf 3959857203) (lf 3959857203)) (node (lf 7583965257) (lf 1157552657113350158) (lf 7583965257) (lf 7583965257)) (node (lf 16980336827) (lf 882782498282045452) (lf 16980336827) (lf 16980336827))) (node (node (lf 963857191877664914) (lf 918841536971112478) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107757) (lf 7527046286976412385308) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 107756703236129) (lf 16711884953) (lf 16711884953)) (node (lf 3490065) (lf 7453367389375915655182) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615890572) (lf 963865988708352046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734143692805) (lf 8043591150937750011934) (lf 46734143692805) (lf 46734143692805)) (node (lf 778273) (lf 141303216980076) (lf 778273) (lf 778273)) (node (lf 3408193) (lf 693636813235109910) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152083657170948) (lf 3506545) (lf 909835981346619428) (lf 9740205152083657170948)) (node (lf 11812577420) (lf 963886879429279828) (lf 11812577420) (lf 11812577420)) (node (lf 121509793800333) (lf 88519813152776) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946225) (lf 1071931485487513608) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7674566190327676371080) (lf 900809545872900120) (lf 909834882371895364) (lf 7674566190327676371080)) (node (lf 31339772698647) (lf 7896125277042280857616) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 891795194289332246) (lf 6107603027) (lf 6107603027)) (node (lf 1720445434923434078) (lf 1071933684510982156) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 7969822190145161576596) (lf 810740302842593320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341791) (lf 8855274910680699322396) (lf 4228341791) (lf 4228341791)) (node (lf 14967070875) (lf 108856349179937) (lf 14967070875) (lf 14967070875)) (node (lf 3326235) (lf 1044913186124136462) (lf 3326235) (lf 3326235))) (node (node (lf 122606218076303) (lf 963869287243235380) (lf 122606218076303) (lf 122606218076303)) (node (lf 179226167328839) (lf 7896134291938117009438) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 639585919380340744) (lf 1777873) (lf 1777873)) (node (lf 3342663) (lf 909809593067388950) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42334217805837) (lf 3473789) (lf 111055640870950) (lf 42334217805837)) (node (lf 131403519221903) (lf 1135039058432458864) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197523471) (lf 88520081588236) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980582581) (lf 7305577262904345001996) (lf 16980582581) (lf 16980582581))) (node (node (lf 86321931657363) (lf 756694358065217564) (lf 1044943972449714246) (lf 86321931657363)) (node (lf 3825541145) (lf 6641539518842936737816) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 891797393312587802) (lf 1761367) (lf 1761367)) (node (lf 2105585) (lf 8559964868217642598414) (lf 2105585) (lf 2105585))) (node (node (lf 120407060603027) (lf 1116985077504344104) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 6346436652957855711262) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 107762944720964) (lf 16980353243) (lf 16980353243)) (node (lf 3309861) (lf 882786895388786708) (lf 3309861) (lf 3309861))) (node (node (lf 1319057) (lf 1135007172595253302) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485861384) (lf 9371864816135868874792) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361844068098088) (lf 675614714251886600) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408207) (lf 8781695096670051434518) (lf 3408207) (lf 3408207)))) (node (node (node (lf 43433863667727) (lf 774708755769425936) (lf 1071967769371164710) (lf 43433863667727)) (node (lf 3288670225) (lf 6346382602065745772560) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 725164211931660302) (lf 131405532684431) (lf 131405532684431)) (node (lf 17047404726) (lf 1044912086343516172) (lf 17047404726) (lf 17047404726))) (node (node (lf 47830836387863) (lf 1134996726765027356) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124059) (lf 6346391615862070296604) (lf 4094124059) (lf 4094124059)) (node (lf 8120901719) (lf 107756703219745) (lf 8120901719) (lf 8120901719)) (node (lf 3547567) (lf 78068681326606) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 963864889196724268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 9371720695450234617886) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 141300800831562) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 8781532965983954173972) (lf 3326251) (lf 3326251))) (node (node (lf 57727112241189) (lf 918844288233209928) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 9372062977818008420398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930605) (lf 74772293910536) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 1071941381091901466) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 2483134469) (lf 3342701) (lf 108856349179940) (lf 2483134469)) (node (lf 1417261) (lf 1080976071694614604) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9372062995410194464846) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 8560172030501967134728) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907429036952849055752) (lf 878287699444989976) (lf 111057922768946) (lf 82209907429036952849055752)) (node (lf 31339638579237) (lf 6641602564839673528336) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 1071934785297694734) (lf 14027448521) (lf 14027448521)) (node (lf 139654889947322) (lf 891789697536802828) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1253401) (lf 954870333990141982) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 9297933718055750565916) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278171) (lf 141300532297766) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293461) (lf 7453376396575170412558) (lf 3293461) (lf 3293461))) (node (node (lf 52228882915351) (lf 1135002774548742190) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463588810756) (lf 7379535385880762466334) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 729121) (lf 630578717978099720) (lf 729121) (lf 729121)) (node (lf 3522881) (lf 891795194289356822) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 111056177938468) (lf 110512261243017)) (node (lf 1433647) (lf 1135023665269669972) (lf 1433647) (lf 1433647)) (node (lf 990906280989769868) (lf 1044909887320236040) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 111225898279995991730552880) (lf 639588115316588556) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10134659219) (lf 927848735823216664) (lf 107759387951172) (lf 10134659219)) (node (lf 11437260579666835849238) (lf 6346382606463792283672) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 51132995625029) (lf 82472029798422) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089199) (lf 7453151216593801478158) (lf 2089199) (lf 2089199))) (node (node (lf 32437673631771) (lf 900812295390167080) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 8043681221830785957916) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 5503336481) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 675621313469136916) (lf 3490077) (lf 3490077))) (node (node (lf 8191075032088930599054) (lf 1135006073083625524) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117661167575234) (lf 8043735266125826129950) (lf 117661167575234) (lf 117661167575234)) (node (lf 1712289) (lf 5682263782215928414216) (lf 1712289) (lf 1712289)) (node (lf 3539273) (lf 1071939182068645910) (lf 3539273) (lf 3539273)))) (node (node (node (lf 112710479126669) (lf 3383707) (lf 130849266090022) (lf 112710479126669)) (node (lf 130853696299150) (lf 1144050655733727352) (lf 130853696299150) (lf 130853696299150)) (node (lf 114912858300615) (lf 891801246301208588) (lf 114912858300615) (lf 114912858300615)) (node (lf 16913465524) (lf 666609717912698892) (lf 16913465524) (lf 16913465524))) (node (node (lf 117108525670547) (lf 819744752848519196) (lf 111057922834506) (lf 117108525670547)) (node (lf 12416639145) (lf 7822131139562495524888) (lf 12416639145) (lf 12416639145)) (node (lf 12617996333166656897046) (lf 88521021472794) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3219847) (lf 7453178238191565750286) (lf 3219847) (lf 3219847))) (node (node (lf 837756402579759250) (lf 783720904101576748) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1056831) (lf 7600815249972386922526) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 909835981346619425) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 882786895388885012) (lf 3227943) (lf 3227943))) (node (node (lf 1315079681447624741) (lf 918836589504331834) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 110514274869385) (lf 8043618180232095678508) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 675614716399370248) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195219) (lf 84667898560538) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1216014783430770703) (lf 837759150552727568) (lf 127550597431334) (lf 1216014783430770703)) (node (lf 11879702697) (lf 7895909104260166680592) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 141296773939214) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13872528070709319761976) (lf 76971317182476) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1252047977422454807) (lf 774708756708950046) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107355) (lf 7379409283991684235292) (lf 12685107355) (lf 12685107355)) (node (lf 8120901705) (lf 5503221793) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 78070828810254) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 1135001675037114412) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515681) (lf 7379481342685233922078) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 111061479817290) (lf 14967070935) (lf 14967070935)) (node (lf 3277107) (lf 891794097328144404) (lf 3277107) (lf 3277107))) (node (node (lf 57727112224777) (lf 954873085252239432) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 8043699252721969889338) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441600868396) (lf 882780298319020040) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3318163) (lf 891797394118197274) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 7248166948) (lf 4630814725)) (node (lf 3020201997) (lf 954876381639639118) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947140) (lf 88520619204628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144046262788374734) (lf 8560181037701221892104) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 97316511015049) (lf 774708756306296856) (lf 130849266352178) (lf 97316511015049)) (node (lf 93089501971846011145191444) (lf 7822194185559232315408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948557) (lf 909808493555621908) (lf 16174948557) (lf 16174948557)) (node (lf 1711438235534458972) (lf 909804096046317580) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 84628054252200188107194376) (lf 981891931754414110) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 6862999529118679597084) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 127550328455201) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 8781541969884674048014) (lf 3293463) (lf 3293463))) (node (node (lf 86441664234464075638292494) (lf 900818892459933748) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 112163609419970) (lf 8043618172535514284062) (lf 112163609419970) (lf 112163609419970)) (node (lf 1827033) (lf 8559919828922833928200) (lf 1827033) (lf 1827033)) (node (lf 3227973) (lf 82466727837718) (lf 3227973) (lf 3227973)))) (node (node (node (lf 109962438312073) (lf 3506553) (lf 127550328815652) (lf 109962438312073)) (node (lf 4228243495) (lf 1117010366271782998) (lf 4228243495) (lf 4228243495)) (node (lf 44535523139655) (lf 725157614727577612) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789224625) (lf 7305550241306580729868) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 981891931351760920) (lf 1071964470836559940) (lf 1220629)) (node (lf 1515577) (lf 7600761203478323494936) (lf 1515577) (lf 1515577)) (node (lf 14564368581) (lf 1071945232067444758) (lf 14564368581) (lf 14564368581)) (node (lf 2105473) (lf 8781316789903305113614) (lf 2105473) (lf 2105473))) (node (node (lf 1270046982769180699) (lf 927833893154439208) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325111) (lf 9298077833243826683932) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 141302814277682) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 81366410887188) (lf 3440927) (lf 3440927))) (node (node (lf 1318945) (lf 918834390481076278) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 9298140884738121613342) (lf 48933166964805) (lf 48933166964805)) (node (lf 1597603) (lf 7231790284410349322248) (lf 1597603) (lf 1597603)) (node (lf 3260747) (lf 8781532967083465801750) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112160656195725) (lf 3506559) (lf 1044942872669356070) (lf 112160656195725)) (node (lf 1450033) (lf 6198790635077291409424) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 141296640081932) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114800343) (lf 693631310845132812) (lf 17114800343) (lf 17114800343))) (node (node (lf 117110136348821) (lf 918823944650850332) (lf 127550597431378) (lf 117110136348821)) (node (lf 12416622745) (lf 6420223625954293252120) (lf 12416622745) (lf 12416622745)) (node (lf 14564384919) (lf 1071945232335880218) (lf 14564384919) (lf 14564384919)) (node (lf 3293443) (lf 78068681310222) (lf 3293443) (lf 3293443))) (node (node (lf 981886983952621714) (lf 900814494413422636) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 401441) (lf 6641602572536254922782) (lf 401441) (lf 401441)) (node (lf 9298154428528259072156) (lf 108860308865094) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375401) (lf 1044916484390141972) (lf 3375401) (lf 3375401))) (node (node (lf 30239724216359) (lf 981886984287633466) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 9371864818334892130348) (lf 119310502125705) (lf 119310502125705)) (node (lf 136355549880488) (lf 7305604282303086018568) (lf 136355549880488) (lf 136355549880488)) (node (lf 3342675) (lf 84665751093274) (lf 3342675) (lf 3342675)))) (node (node (node (lf 113811198828687) (lf 918823943845543952) (lf 909834881834975282) (lf 113811198828687)) (node (lf 11879686289) (lf 6420178585559972954128) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 882783596853862414) (lf 1712209) (lf 1712209)) (node (lf 2039993) (lf 882782497342373900) (lf 2039993) (lf 2039993))) (node (node (lf 118207768879251) (lf 810737553727979550) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124085) (lf 7895918118056491204636) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 127554154201124) (lf 14564384969) (lf 14564384969)) (node (lf 3211535) (lf 882783596854001678) (lf 3211535) (lf 3211535))) (node (node (lf 103914386137229) (lf 819750800632234030) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105505) (lf 8855220868584682405918) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 141302814277714) (lf 17114587351) (lf 17114587351)) (node (lf 3424565) (lf 8781559987581718446100) (lf 3424565) (lf 3424565))) (node (node (lf 128104984289417) (lf 1080973872671359048) (lf 128104984289417) (lf 128104984289417)) (node (lf 181424653697099) (lf 9298140900131284402234) (lf 181424653697099) (lf 181424653697099)) (node (lf 69826572574799) (lf 1044909887320277000) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473761) (lf 8781559990880253329434) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1597587) (lf 3211625) (lf 107756703236132) (lf 1597587)) (node (lf 127555698237576) (lf 1144024269602144328) (lf 127555698237576) (lf 127555698237576)) (node (lf 1053955576194228418) (lf 8855365006862502707272) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1648379043718479918) (lf 74772294025224) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113261375897743) (lf 963859940119330832) (lf 909835981346619442) (lf 113261375897743)) (node (lf 8855234388183685070992) (lf 7822131135164449013776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448841) (lf 909815644944941070) (lf 5436448841) (lf 5436448841)) (node (lf 17114833131) (lf 76973062111244) (lf 17114833131) (lf 17114833131))) (node (node (lf 118209782145171) (lf 900809546275553310) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 9371657643955939688476) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 3355754529) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 78072573739022) (lf 3408145) (lf 3408145))) (node (node (lf 8117288054694580748428) (lf 927837191689322542) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 7379508364282998194206) (lf 1613893) (lf 1613893)) (node (lf 9371950412022486253726) (lf 141302814310504) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391803) (lf 1071938082557493268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 1044942872669356068) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 1117005968225271886) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 74769206878216) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 909801898767892488) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559501) (lf 819744752580083736) (lf 891820483862380612) (lf 114910844559501)) (node (lf 103366442524820) (lf 8043618164838932889616) (lf 103366442524820) (lf 103366442524820)) (node (lf 8855378520966094717072) (lf 82465788272662) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2072797) (lf 1071933684510769164) (lf 2072797) (lf 2072797))) (node (node (lf 101715094446217) (lf 1144003926154002462) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 7527109337371195686940) (lf 1564735) (lf 1564735)) (node (lf 14832853147) (lf 141303216980006) (lf 14832853147) (lf 14832853147)) (node (lf 3522841) (lf 1044913185855520782) (lf 3522841) (lf 3522841))) (node (node (lf 105014032031895) (lf 927848737702264884) (lf 105014032031895) (lf 105014032031895)) (node (lf 1468220762757857351) (lf 8043681222930297585694) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 639585916427550728) (lf 1810641) (lf 1810641)) (node (lf 3227975) (lf 1071939182068547606) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42333143965709) (lf 3391869) (lf 130849266565156) (lf 42333143965709)) (node (lf 61027123585063) (lf 1135026963804553306) (lf 61027123585063) (lf 61027123585063)) (node (lf 43435743043599) (lf 725164211797442572) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011328954544) (lf 666609713215078412) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 46732801187861) (lf 1144003925751349272) (lf 1044943972181098566) (lf 46732801187861)) (node (lf 3825639465) (lf 6198817661073102192664) (lf 3825639465) (lf 3825639465)) (node (lf 14832803989) (lf 88521021210650) (lf 14832803989) (lf 14832803989)) (node (lf 2105599) (lf 7305586271203111387150) (lf 2105599) (lf 2105599))) (node (node (lf 102815008792731) (lf 981877088682983464) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 9298140883638609985564) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 891820487016497220) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 81371108507668) (lf 3195173) (lf 3195173))) (node (node (lf 1319071) (lf 981884785264377910) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 7600959370658021179432) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8781316786604770230280) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457357) (lf 1044917583902031894) (lf 3457357) (lf 3457357)))) (node (node (node (lf 25840603766799) (lf 734173610343907344) (lf 1044943972181000230) (lf 25840603766799)) (node (lf 3288703017) (lf 7600743184681767469072) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 675618011645919246) (lf 131405532717199) (lf 131405532717199)) (node (lf 17047683254) (lf 891789696731217932) (lf 17047683254) (lf 17047683254))) (node (node (lf 954862087519273109) (lf 981891931620196380) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9150418326558640242840) (lf 9372026936926361485336) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 10804936740) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 1044913185855143950) (lf 3449251) (lf 3449251))) (node (node (lf 85835946946058649289785356) (lf 927848737165393964) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564833) (lf 7895981169550786134046) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 1157555959406379078) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 882786896328556564) (lf 3195179) (lf 3195179))) (node (node (lf 26940786663461) (lf 1135009371618508858) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 9150512897748741242926) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 882780298319003656) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 84667898675226) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 2483101701) (lf 3195245) (lf 127550328455204) (lf 2483101701)) (node (lf 19998818348) (lf 963882481382768716) (lf 19998818348) (lf 19998818348)) (node (lf 44535388921925) (lf 9372062994310682837068) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 7305793433487435923464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 82209907356971112272592904) (lf 1134996725959720976) (lf 1071965570347876402) (lf 82209907356971112272592904)) (node (lf 3959873587) (lf 9297870661063897497616) (lf 3959873587) (lf 3959873587)) (node (lf 5436416017) (lf 88520216379406) (lf 5436416017) (lf 5436416017)) (node (lf 17114554555) (lf 882782500026875916) (lf 17114554555) (lf 17114554555))) (node (node (lf 963870386017198226) (lf 927831144039825438) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107741) (lf 7600833263271384809500) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 141300398063654) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3522833) (lf 882783597793673230) (lf 3522833) (lf 3522833))) (node (node (lf 1302559) (lf 981880387217866798) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 6863008537417445982238) (lf 46734412128261) (lf 46734412128261)) (node (lf 761945) (lf 5460866824533992112136) (lf 761945) (lf 761945)) (node (lf 3440961) (lf 82465922514966) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001391241) (lf 3539313) (lf 108857154650148) (lf 92919001391241)) (node (lf 103365905588364) (lf 981901280086278228) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989769924) (lf 88519813251080) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 111225898279995991999184976) (lf 1044909887589253128) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7674638256168252850316) (lf 918823944382414872) (lf 909834884116725828) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 9371864802941729341456) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107619411) (lf 909809593067249686) (lf 6107619411) (lf 6107619411)) (node (lf 1720445434923434046) (lf 666610812726706190) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 7969822190145161576584) (lf 878300894658461736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341883) (lf 9150422815860589019164) (lf 8523341883) (lf 8523341883)) (node (lf 14698504347) (lf 108862456250418) (lf 14698504347) (lf 14698504347)) (node (lf 3375389) (lf 8781695092272004923406) (lf 3375389) (lf 3375389))) (node (node (lf 105014031999119) (lf 981883685752750132) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393167559) (lf 8043708244528061857822) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 8559928836122088685576) (lf 2105561) (lf 2105561)) (node (lf 3424585) (lf 82468875419670) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9887797121270329483268) (lf 3506557) (lf 5503336486) (lf 9887797121270329483268)) (node (lf 131404458745999) (lf 1144046257687216240) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 88520081686540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16711852213) (lf 7453151215494289850380) (lf 16711852213) (lf 16711852213))) (node (node (lf 99516071190675) (lf 774708756574732316) (lf 8781695123058330501190) (lf 99516071190675)) (node (lf 8120639529) (lf 6862900447727854010392) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587207) (lf 891801247240732698) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 8781325797102559870990) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 1134999476013858856) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 6420223629252828135454) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 107759387836449) (lf 14832853149) (lf 14832853149)) (node (lf 3326245) (lf 81369363693588) (lf 3326245) (lf 3326245))) (node (node (lf 29140078370853) (lf 1144014371850010678) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 8043735271623384268840) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551554600) (lf 7231799291609604079624) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440975) (lf 1071939182069121046) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1215997190170869775) (lf 783715955024183312) (lf 127550328815654) (lf 1215997190170869775)) (node (lf 7583703081) (lf 6420169578360718196752) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 78067741761550) (lf 131406606491791) (lf 131406606491791)) (node (lf 2039929) (lf 76973061996556) (lf 2039929) (lf 2039929))) (node (node (lf 47832447000599) (lf 1144003926019784732) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341787) (lf 6420178592157042720796) (lf 4228341787) (lf 4228341787)) (node (lf 5973401625) (lf 108856349065249) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 882783596853903374) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736230924) (lf 981879287706239020) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 6641611579735509680158) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 1044946175029739594) (lf 8523604047) (lf 8523604047)) (node (lf 3506477) (lf 7453376399873705295892) (lf 3506477) (lf 3506477))) (node (node (lf 57727112241161) (lf 927851485340483656) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 8043618184630142189620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 1044909887320260616) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391835) (lf 7453367395972985421850) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 4630618117) (lf 3162479) (lf 111055640870948) (lf 4630618117)) (node (lf 3288703013) (lf 1117004868713644108) (lf 3288703013) (lf 3288703013)) (node (lf 59928551710733) (lf 9372063014101892137072) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507191861423) (lf 8781532959386884407304) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 79724190736521) (lf 734173610880778264) (lf 1071967769371164722) (lf 79724190736521)) (node (lf 33538661834789) (lf 6862963493724590800912) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948559) (lf 1157555955648282638) (lf 16174948559) (lf 16174948559)) (node (lf 138554170359994) (lf 8560181039900245147660) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 13745439023113) (lf 963859941058854942) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 7527055294175667142684) (lf 16980091067) (lf 16980091067)) (node (lf 51133398212635) (lf 111055640772641) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 891790797048430606) (lf 3211543) (lf 3211543))) (node (node (lf 34636696870927) (lf 1144009973803499566) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857246212) (lf 7527109338470707314718) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 663585) (lf 7231754255613330292744) (lf 663585) (lf 663585)) (node (lf 3547567) (lf 82468875304982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92369178460297) (lf 3424633) (lf 1044946171204288548) (lf 92369178460297)) (node (lf 3288719399) (lf 1144030864524427348) (lf 3288719399) (lf 3288719399)) (node (lf 990904631520952460) (lf 1044923633363648520) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111225898279994892218925104) (lf 639588115450806284) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10403094675) (lf 954852741401444376) (lf 1071964470836346948) (lf 10403094675)) (node (lf 12416639127) (lf 6420169582758764707864) (lf 12416639127) (lf 12416639127)) (node (lf 46734814781461) (lf 1044923634303172630) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089183) (lf 666610815679496206) (lf 2089183) (lf 2089183))) (node (node (lf 50029859676187) (lf 900827139132686376) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 7600977378459460927516) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 10805198898) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 8781325800401094754324) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627843104918) (lf 1144013272338382900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661570228418) (lf 8043744273325080887326) (lf 117661570228418) (lf 117661570228418)) (node (lf 9445732885817342951584) (lf 666607514057605128) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162443) (lf 7305793441184017317910) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112711552868493) (lf 3408255) (lf 891820483057057830) (lf 112711552868493)) (node (lf 1071961176731410574) (lf 1144052854756982908) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967755) (lf 909815644810723340) (lf 131405666967755) (lf 131405666967755)) (node (lf 138555109834932) (lf 8781316788803793485836) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 99516339658901) (lf 837759151358033948) (lf 1071967769371230282) (lf 99516339658901)) (node (lf 12416639129) (lf 8043492068447412797464) (lf 12416639129) (lf 12416639129)) (node (lf 12617996333166656798742) (lf 141297579606042) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3227907) (lf 8559982882616152113166) (lf 3227907) (lf 3227907))) (node (node (lf 981871590655615122) (lf 810742501865848876) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 499769) (lf 7895963155152276619294) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 1157536168196784198) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 891794094777843732) (lf 3260711) (lf 3260711))) (node (node (lf 1315075283132653572) (lf 927843788759089210) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128107132035271) (lf 7527172396562072010796) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 8559964864919107715080) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227987) (lf 1044919782924910618) (lf 3227987) (lf 3227987)))) (node (node (node (lf 96217938927759) (lf 878304191582781456) (lf 1071984262045827110) (lf 96217938927759)) (node (lf 11879702673) (lf 8043483056850111528976) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 78068681285646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872528070709319761976) (lf 1044912086343532556) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10256777044239291973655) (lf 878296495940796446) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12819325083) (lf 7526983236581629083676) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 10805198884) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 1044913185855160334) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1144008874291871788) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105529) (lf 7527055295275178770462) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 1071967769371164705) (lf 14967070927) (lf 14967070927)) (node (lf 3309875) (lf 8781541973183208931348) (lf 3309875) (lf 3309875))) (node (node (lf 89462576903014139050622984) (lf 963880282359513160) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8560262142083443753096) (lf 8043735281518988918842) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639371844329504812) (lf 891787497707978760) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3375457) (lf 8560181047596826542106) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1122313) (lf 3309935) (lf 130849266090020) (lf 1122313)) (node (lf 7315234853) (lf 954876383787122766) (lf 7315234853) (lf 7315234853)) (node (lf 100344237589254090412032012) (lf 88521021857818) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788374702) (lf 891787500258377736) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 114908697059465) (lf 878296495538143256) (lf 127550597431346) (lf 114908697059465)) (node (lf 11363464596172608782356) (lf 7895981161854204739600) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027432081) (lf 909815645347594260) (lf 14027432081) (lf 14027432081)) (node (lf 1711438235534458940) (lf 909804097791148044) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 84122774184073) (lf 1080953531370700830) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 8043591149838238384156) (lf 12684992669) (lf 12684992669)) (node (lf 12765570287955625001034) (lf 127554154201126) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3375385) (lf 909805195557945358) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614550798358) (lf 900827139937992756) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561655931074) (lf 8855274911780210950174) (lf 116561655931074) (lf 116561655931074)) (node (lf 1827025) (lf 630578721870413832) (lf 1827025) (lf 1827025)) (node (lf 3293509) (lf 891795194289373206) (lf 3293509) (lf 3293509)))) (node (node (node (lf 900812294652559497) (lf 3539321) (lf 7248429092) (lf 900812294652559497)) (node (lf 3154436111) (lf 1135024764781297750) (lf 3154436111) (lf 3154436111)) (node (lf 44535523139599) (lf 725160913262510092) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153054011731804368) (lf 639588118403596300) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 29139004497941) (lf 1080953530968047640) (lf 909835981883523142) (lf 29139004497941)) (node (lf 3825655861) (lf 7895909108658213191704) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 84664811528218) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056895) (lf 5682272792713718054926) (lf 1056895) (lf 1056895))) (node (node (lf 1270064574955225115) (lf 927848736896958504) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325103) (lf 8043735265026314502172) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 10805411890) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 81367216193556) (lf 3473695) (lf 3473695))) (node (node (lf 270367) (lf 927841589735833654) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 9371927861033094037534) (lf 57729259987013) (lf 57729259987013)) (node (lf 15705063586) (lf 7305577260705321746440) (lf 15705063586) (lf 15705063586)) (node (lf 3293515) (lf 891795195094941718) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112161729937549) (lf 3539327) (lf 107759387836454) (lf 112161729937549)) (node (lf 3288719405) (lf 6346364587667236257808) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967695) (lf 76973061971980) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114800311) (lf 693631315676971020) (lf 17114800311) (lf 17114800311))) (node (node (lf 810733705035423890) (lf 927831143905607708) (lf 1071984262045827154) (lf 810733705035423890)) (node (lf 16711622837) (lf 7822176175558769311768) (lf 16711622837) (lf 16711622837)) (node (lf 14967038151) (lf 2550431777) (lf 14967038151) (lf 14967038151)) (node (lf 3318163) (lf 882783596853886990) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 900827139401121836) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 6862963501421172195358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 1157552660871446598) (lf 1826911) (lf 1826911)) (node (lf 3424553) (lf 81371108622356) (lf 3424553) (lf 3424553))) (node (node (lf 161631296618535) (lf 981891933633462330) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147913) (lf 9372026947921477763116) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033337000) (lf 693629114908885000) (lf 131957033337000) (lf 131957033337000)) (node (lf 3391829) (lf 84667898576922) (lf 3391829) (lf 3391829)))) (node (node (node (lf 95668115996815) (lf 918841536031588368) (lf 107757643006002) (lf 95668115996815)) (node (lf 16174686381) (lf 6641539514444890226704) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 882783600947789838) (lf 5436465229) (lf 5436465229)) (node (lf 16712016057) (lf 891789696731332620) (lf 16712016057) (lf 16712016057))) (node (node (lf 100615985504407) (lf 878300893987373086) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124077) (lf 8043492070646436053020) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 141302814277668) (lf 16711885015) (lf 16711885015)) (node (lf 3244303) (lf 891790796242960398) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 837765199141748782) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445588753034933305504) (lf 9150368773764572102686) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 7248429089) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 1044916484390404116) (lf 3359031) (lf 3359031))) (node (node (lf 128105521160329) (lf 1080973874818842696) (lf 128105521160329) (lf 128105521160329)) (node (lf 181425459003467) (lf 9371927876426256826426) (lf 181425459003467) (lf 181425459003467)) (node (lf 69826572574767) (lf 1071931485487153160) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490145) (lf 1044919782925287450) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 13020446866) (lf 3309929) (lf 108856349081636) (lf 13020446866)) (node (lf 1044936280432255112) (lf 927853684363739212) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1053962173263995074) (lf 8043735291414593568844) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13503584177088541343790) (lf 1044909887320375304) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1187857) (lf 981874338628845584) (lf 108857154650162) (lf 1187857)) (node (lf 32439284441139) (lf 7895918111459421437968) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 88520216166414) (lf 7583965261) (lf 7583965261)) (node (lf 17114833115) (lf 1071933684510507020) (lf 17114833115) (lf 17114833115))) (node (node (lf 118209782210711) (lf 900827138461597726) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 8043537106642709839900) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 10804936742) (lf 16711885001) (lf 16711885001)) (node (lf 3440913) (lf 1071934784022134798) (lf 3440913) (lf 3440913))) (node (node (lf 8117414157133615939732) (lf 927848737299611694) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 7600869293167915466782) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 1157555961688080488) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 693636809342795798) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 107759387836452) (lf 40134926016521)) (node (lf 103365905588364) (lf 1135020366734786638) (lf 103365905588364) (lf 103365905588364)) (node (lf 121509793849485) (lf 88519813136392) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856946281) (lf 1044909887320637448) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844559497) (lf 837759151089598488) (lf 891820485607211076) (lf 114910844559497)) (node (lf 1499191) (lf 7822320286348798918672) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 88520752775190) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072765) (lf 1044912086612508684) (lf 2072765) (lf 2072765))) (node (node (lf 119307280490633) (lf 774711505823563816) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341815) (lf 7822257242551085383708) (lf 4228341815) (lf 4228341815)) (node (lf 14967070923) (lf 107756703334433) (lf 14967070923) (lf 14967070923)) (node (lf 3244315) (lf 78072574001166) (lf 3244315) (lf 3244315))) (node (node (lf 122606218076311) (lf 954862087988478004) (lf 122606218076311) (lf 122606218076311)) (node (lf 179225630408775) (lf 7600977379558972555294) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 639585917232857096) (lf 2105565) (lf 2105565)) (node (lf 3260743) (lf 882787994900512790) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42334217707533) (lf 3416479) (lf 107756703334438) (lf 42334217707533)) (node (lf 61026049777679) (lf 1144034163059310682) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 76968230133772) (lf 61028197556239) (lf 61028197556239)) (node (lf 679987) (lf 666609714020384780) (lf 679987) (lf 679987))) (node (node (lf 10182981059645284720644) (lf 734173611149213724) (lf 108858899578950) (lf 10182981059645284720644)) (node (lf 3825639449) (lf 6346391613663047041048) (lf 3825639449) (lf 3825639449)) (node (lf 14295802005) (lf 84671052791834) (lf 14295802005) (lf 14295802005)) (node (lf 2105597) (lf 7453160223793056235534) (lf 2105597) (lf 2105597))) (node (node (lf 120407194837147) (lf 1080956280485314600) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325175) (lf 9371927859933582409756) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 1157533969039278148) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 1071938082556903444) (lf 3227941) (lf 3227941))) (node (node (lf 1319069) (lf 1080963977066709046) (lf 1319069) (lf 1319069)) (node (lf 99135164195684672269221896) (lf 7822338313941447966760) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 675614713312362504) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490125) (lf 82470620512278) (lf 3490125) (lf 3490125)))) (node (node (node (lf 43432789811215) (lf 878288798419763216) (lf 1071965570347876390) (lf 43432789811215)) (node (lf 3288702993) (lf 8043465042451602014224) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 725162012908371982) (lf 131406606491847) (lf 131406606491847)) (node (lf 139654621479094) (lf 909804095509135372) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 1237015) (lf 1080953531236483100) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9372062965723380514840) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 8657453092) (lf 5973401685) (lf 5973401685)) (node (lf 3482023) (lf 78072573624334) (lf 3482023) (lf 3482023))) (node (node (lf 85837127537679366701088780) (lf 954857689941966892) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105535) (lf 8043555122140730982430) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 111056177938465) (lf 6376054863) (lf 6376054863)) (node (lf 3244331) (lf 8560172037099036901396) (lf 3244331) (lf 3244331))) (node (node (lf 31338833174565) (lf 1144016570873266234) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 9298086850338686091310) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925323) (lf 891787497707962376) (lf 1925323) (lf 1925323)) (node (lf 3424599) (lf 1044919782925025306) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 4630585349) (lf 3244397) (lf 130849265991716) (lf 4630585349)) (node (lf 19998916652) (lf 981896879892283468) (lf 19998916652) (lf 19998916652)) (node (lf 51132458688581) (lf 9372081008709192351820) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507192090799) (lf 7453367386077380771848) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82209907429036952849072140) (lf 1144003925214478352) (lf 111056177938482) (lf 82209907429036952849072140)) (node (lf 1378133375436881971) (lf 9371657637358869921808) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965201) (lf 1071934784021995534) (lf 7583965201) (lf 7583965201)) (node (lf 139654890078426) (lf 8781532961585907662860) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 963870386419859607) (lf 927848736225869854) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 8043555121041219354652) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 108856349081633) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 882783599538503694) (lf 3178773) (lf 3178773))) (node (node (lf 17044242358287) (lf 1080959579020197934) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 7600878300367170224158) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761889) (lf 630578717038575624) (lf 761889) (lf 761889)) (node (lf 3473729) (lf 82466727821334) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 1044943972181000228) (lf 110511187435657)) (node (lf 12617883788) (lf 1080980469741125716) (lf 12617883788) (lf 12617883788)) (node (lf 8117504253868195217548) (lf 891787501667663880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225898279995991999184944) (lf 8781695088973470040072) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7674638256168252850312) (lf 918841536568459288) (lf 8781560013969997512772) (lf 7674638256168252850312)) (node (lf 30239992635415) (lf 5829873772398985314328) (lf 30239992635415) (lf 30239992635415)) (node (lf 1522266157846528083) (lf 82468875280406) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1720445434923302974) (lf 666610813532012558) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 7969822190145161560200) (lf 819747502097350696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309039) (lf 9297996768450533867548) (lf 4228309039) (lf 4228309039)) (node (lf 999920078253801626) (lf 111061479538738) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391773) (lf 1071934784022609934) (lf 3391773) (lf 3391773))) (node (node (lf 122606218043535) (lf 1080962877555081268) (lf 122606218043535) (lf 122606218043535)) (node (lf 963883583378350274) (lf 8855364983772758523934) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1777825) (lf 639585921125171208) (lf 1777825) (lf 1777825)) (node (lf 3457353) (lf 1044917583901769750) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9887797121271134789636) (lf 3539325) (lf 127550328553510) (lf 9887797121271134789636)) (node (lf 104465417232526) (lf 1144046259834699888) (lf 104465417232526) (lf 104465417232526)) (node (lf 100949364644900102929465358) (lf 882782497342234636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980287669) (lf 666609716167868428) (lf 16980287669) (lf 16980287669))) (node (node (lf 117108257235091) (lf 783715955829489692) (lf 1071965570348187718) (lf 117108257235091)) (node (lf 8120639513) (lf 7526983234382605828120) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 891797397272313882) (lf 48934106587159) (lf 48934106587159)) (node (lf 3187075) (lf 693632411296284686) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776339) (lf 1144006675268616232) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 6862945487022662680606) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 141300398391364) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 1044916484390043668) (lf 3162407) (lf 3162407))) (node (node (lf 24741763391493) (lf 900822190994817082) (lf 24741763391493) (lf 24741763391493)) (node (lf 119310502125765) (lf 7379481350381815316524) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361843598065704) (lf 7305586267904576503816) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457359) (lf 84665751076890) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1216014782356914191) (lf 810737552788455440) (lf 7248429094) (lf 1216014782356914191)) (node (lf 7583703057) (lf 6862891436130552741904) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 78073982910478) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693423836756508760) (lf 1071933684510392332) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 47832447049751) (lf 756694358199435294) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840795) (lf 6641539521041959993372) (lf 3959840795) (lf 3959840795)) (node (lf 5973385289) (lf 141300532297764) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 891790796242862094) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 1080958479508570156) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105533) (lf 6715398556030482104350) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 1157552661139882058) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 891794095583313940) (lf 3457327) (lf 3457327))) (node (node (lf 57727649128485) (lf 927851487487967304) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560226109437932765320) (lf 9371864822732938641460) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 1071931485487136776) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440987) (lf 882790194863439898) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 5503336484) (lf 2483200005)) (node (lf 7315267629) (lf 1135019267223158860) (lf 7315267629) (lf 7315267629)) (node (lf 59929625468997) (lf 9372081028500401651824) (lf 59929625468997) (lf 59929625468997)) (node (lf 131407411798191) (lf 7453376393276635529224) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 97316511015053) (lf 878288798956634136) (lf 127550328815666) (lf 97316511015053)) (node (lf 29140480991253) (lf 7527046280379342618640) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 725164212334313492) (lf 14027448465) (lf 14027448465)) (node (lf 139653681987770) (lf 891789699281633292) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 84628054252200188107210772) (lf 963877533244899358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 7600842270470639566876) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 111059332055078) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 8560181040999756775438) (lf 3227927) (lf 3227927))) (node (node (lf 52228882915343) (lf 819754099167117364) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 7822257243650597011486) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194915959185433296928) (lf 7453115184498247565320) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178821) (lf 1044917583901655062) (lf 3178821) (lf 3178821)))) (node (node (node (lf 109961364504713) (lf 3449251) (lf 111057922768932) (lf 109961364504713)) (node (lf 3288719375) (lf 981902377450422358) (lf 3288719375) (lf 3288719375)) (node (lf 990906280989720716) (lf 1157555955245629448) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507192074449) (lf 639588116256112652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403111059) (lf 963859940656201752) (lf 1044942872938086468) (lf 10403111059)) (node (lf 12819292311) (lf 6862891440528599253016) (lf 12819292311) (lf 12819292311)) (node (lf 12544200349672429731860) (lf 1157552657650221078) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2089151) (lf 8559955861018387841038) (lf 2089151) (lf 2089151))) (node (node (lf 50031738724379) (lf 918826693899681832) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 7822338307344378200092) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 8657715250) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 693635709831168020) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140627843104910) (lf 1144021519816441908) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 8855419026968287068190) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 666607514191822856) (lf 1925315) (lf 1925315)) (node (lf 3195211) (lf 7453367393773962166294) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112711552966797) (lf 3441023) (lf 909834881834975270) (lf 112711552966797)) (node (lf 1071961176731410574) (lf 5756068777307456864272) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300559) (lf 909804099200434188) (lf 114912858300559) (lf 114912858300559)) (node (lf 16644735156) (lf 675616917167456268) (lf 16644735156) (lf 16644735156))) (node (node (lf 117108525703317) (lf 878304192388087836) (lf 8781695125257353756746) (lf 117108525703317)) (node (lf 16711622839) (lf 9297870665461944008728) (lf 16711622839) (lf 16711622839)) (node (lf 14564384967) (lf 1044923634571608090) (lf 14564384967) (lf 14564384967)) (node (lf 3252619) (lf 8781343811501069385742) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952629915) (lf 819749701120606252) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499745) (lf 8043537107742221467678) (lf 499745) (lf 499745)) (node (lf 14832738461) (lf 108857154650145) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 909808493555761172) (lf 3309863) (lf 3309863))) (node (node (lf 1315079681179164676) (lf 954865386523361338) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 114912455614601) (lf 9298059827641410191404) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 8781325793804024987656) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277139) (lf 84669643391002) (lf 3277139) (lf 3277139)))) (node (node (node (lf 113810124972175) (lf 900809545336029200) (lf 130849266565158) (lf 113810124972175)) (node (lf 16174686383) (lf 6198817656675055681552) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 88520215904270) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2040041) (lf 76973062012940) (lf 2040041) (lf 2040041))) (node (node (lf 1252047979033116695) (lf 783715955963707422) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 104466222637210) (lf 7600770212876601507868) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901657) (lf 17247649828) (lf 8120901657) (lf 8120901657)) (node (lf 3293453) (lf 78072573640718) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 1144021519279570988) (lf 121506572230797) (lf 121506572230797)) (node (lf 1450145) (lf 7822203200455068467230) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 1157555959674814538) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 909808494092828692) (lf 3375413) (lf 3375413))) (node (node (lf 89464347826477860678582280) (lf 963880284506996808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1663051) (lf 8855419042361449857082) (lf 1663051) (lf 1663051)) (node (lf 1639378441399271468) (lf 909801896485896200) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3408225) (lf 909811792627712026) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 13745036271621) (lf 3342703) (lf 891820483057057828) (lf 13745036271621)) (node (lf 7315365933) (lf 963883580894396494) (lf 7315365933) (lf 7315365933)) (node (lf 100344827939109294114897932) (lf 17247862817) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080995317913600174) (lf 8781541966586139164680) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 114910844559503) (lf 783715955561054232) (lf 1071984262045827122) (lf 114910844559503)) (node (lf 11363464596172608667668) (lf 8043555114444149587984) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948553) (lf 88520618819604) (lf 16174948553) (lf 16174948553)) (node (lf 1711438235534327868) (lf 8781559983183671934988) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 101715094462613) (lf 1080971123556745246) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 6863008536317934354460) (lf 16980091053) (lf 16980091053)) (node (lf 12765570287955625000986) (lf 141302814277670) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3408153) (lf 8560199055398266290190) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614550798350) (lf 918833290969448500) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561924366530) (lf 9150422816960100646942) (lf 116561924366530) (lf 116561924366530)) (node (lf 2105567) (lf 8781280757807751200776) (lf 2105567) (lf 2105567)) (node (lf 3342661) (lf 909809593067290646) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155085) (lf 3187075) (lf 130849266352164) (lf 1155085)) (node (lf 7449468967) (lf 1144031964036055126) (lf 7449468967) (lf 7449468967)) (node (lf 61028331806791) (lf 666609719321985036) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731804336) (lf 639588120148426764) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 46731190542357) (lf 1116982327987077144) (lf 8560199086184591867974) (lf 46731190542357)) (node (lf 3825655849) (lf 8043483061248158040088) (lf 3825655849) (lf 3825655849)) (node (lf 14564368533) (lf 88521021095962) (lf 14564368533) (lf 14564368533)) (node (lf 1056893) (lf 675618011847245838) (lf 1056893) (lf 1056893))) (node (node (lf 1270064576834273307) (lf 954855490918711336) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325087) (lf 9298113862040845713436) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 17247862834) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 882786895388770324) (lf 3490079) (lf 3490079))) (node (node (lf 270365) (lf 927848737836482614) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 9298239963929923944478) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 666607517144612872) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 8560181045397803286550) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112161730035853) (lf 734170311808974864) (lf 1071964470836232230) (lf 112161730035853)) (node (lf 3288719401) (lf 6420151563962208682000) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 88520082161676) (lf 131405532717255) (lf 131405532717255)) (node (lf 16711868599) (lf 8781343810401557757964) (lf 16711868599) (lf 16711868599))) (node (node (lf 954848893111279762) (lf 954852741669879836) (lf 130849266565202) (lf 954848893111279762)) (node (lf 12416524441) (lf 7527046284777389129752) (lf 12416524441) (lf 12416524441)) (node (lf 14967038103) (lf 10804838436) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 891790796242845710) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 918828892922937388) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 7379472335485979164702) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 108862456561734) (lf 6376087639) (lf 6376087639)) (node (lf 3506473) (lf 1071938082557018132) (lf 3506473) (lf 3506473))) (node (node (lf 161631833489447) (lf 1080966176089964602) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035269) (lf 9372080991117006307372) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355079848104) (lf 8559982879317617229832) (lf 136355079848104) (lf 136355079848104)) (node (lf 3424597) (lf 882790193923768346) (lf 3424597) (lf 3424597)))) (node (node (node (lf 113260302041231) (lf 927831143100301328) (lf 1044942872669356082) (lf 113260302041231)) (node (lf 11879653521) (lf 6862900443329807499280) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 891790796242821134) (lf 5436465225) (lf 5436465225)) (node (lf 16711884985) (lf 909804095509250060) (lf 16711884985) (lf 16711884985))) (node (node (lf 118208171548823) (lf 819744752982736926) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124061) (lf 8855148809891132719132) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 7248052257) (lf 14564384921) (lf 14564384921)) (node (lf 3260687) (lf 909805195020877838) (lf 3260687) (lf 3260687))) (node (node (lf 121508719730837) (lf 900815593925050414) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 9297942726354516951070) (lf 1614019) (lf 1614019)) (node (lf 17114587343) (lf 10805411922) (lf 17114587343) (lf 17114587343)) (node (lf 3424567) (lf 81371108884500) (lf 3424567) (lf 3424567))) (node (node (lf 101166882300040) (lf 1117002669690388552) (lf 101166882300040) (lf 101166882300040)) (node (lf 181425459019851) (lf 8855355999663247949896) (lf 181425459019851) (lf 181425459019851)) (node (lf 62129856700463) (lf 882780298319118344) (lf 62129856700463) (lf 62129856700463)) (node (lf 3514795) (lf 84669643767834) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p38582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8641b8720a1f70a9487d51f5816a001a527c78d06b9199e0e0811b012603ee39088370e0d03360668a4f0d8a1b2407d80f90ccd293e36586c5149a293c003477d848634921bdc8530ef9033636586c5149a293c003837b06ea16b409586c70d92033c0668654a1d7465c0b5472f8b62169c3978d01007e10da6c0c2cf0ce2046c6bdc83b0e471ffc3914d6f84c618d26aed0eb1a3d353e689823f1ac934fe6ae8d6f0886361a680c30d02d91c2639b87f48dcf1b9c3844ca38dd61fc2630c8210e6f214c39b439f86fe0e7a5eec6c90d8a138433142098412484c5ee4c1f823a02cc0864c0f8bb208025eecbdd17bf36043238d3e97bb1b2c36386c517ba2f7c60b4c0b81b619425f7c5970cea46c43fc4bdf8bda2f7a5eec6cb0d8a17a42f78bdc97b71b24363920b01b6194a104c6c50d96302c3638c0f041217ac9098bda84132fbc0f182090d961b242ed4befa416340436486c709622fbc6a7801b23f62f2a5f7cd3f1a021b146068bef052e131c6514c0d86ea0dbc26382a498070f941cd4bcb872a2ab68fa81d6906b1bac3864209a4261b143648c0d0d8e303c3658c0b06f20dd45ed85eb1b0a17042e18c031796082400e803118c21b2c3628c0b155a123c3638c0f17b617ac60f830b04d21aec01f80930e0a1b8c422869c8dcb0d743c686e5106a19c269dcd3b0c8e35ea90ac39123ea0752413c6e7104d484e1bc836f0451484641c87af90521eba907c7ad106e20923b0c6eb0ec1483605b8006a4171b243638650a4130ea4903c393240b1e5c3d040d981b2194a901c26f091e18d2900c3070d4547fe41991fd908e21128fdc2910ca547e63cf874d03b147de8a781dea3eb1d2c3cec7f30f3947ce3758724a3e31b243628664a3df45a44194c6198c2086c68051ed9b1608fc69047d780021f5c40d86d8a2871b2436286628ddf1d3c41f86ee8eb31d648a183a8a3d71b142bf85b4a3d309e40ff51e7a3ce0c0417e8b12a3cf2c241858b2ea3cb0d7433991b10f190ed61c083b4a38f12648e341498292001a112c2fd04491ff62cb87fd0971478e35e85330dd947862cb916d23521fd28efc0db0549470e0e3854d238547761a191db84e6093a8ecc5d70411475e0e3831306760df28eac3430571474e1b88361049d47461b891cf86d208a28e6c06900ce2b228e5c54f0859472618782f6a38f0e5c1f651c586be0a928e1c5750b6947062cf85a106f919163658644a37f100423851bd816a0372570cad100ca2b823c5c78b06b946ee3138604a37308f40ee51b789ba0fca8dac37f073946ae8d5835c95cf1af43608ae6a3671bac40051b18dca20d28cbc5970e5e211c3fb4165a32e059214dc327053521460e3855700ae06223fec7f70fbb211c3ee46e98dd21ff42cb46ed8b2e1fd437688510d5d1db6185876c844b14ec2f682248f8f166c238476d8a8217bc112c225083e1db43ff87c6a35f082c09d51ad86ba45b48d5c7892353214c4284779880214ba38ac8410e290a6e17d82bd050e0d7414d8779108e1e2a8d3c6e3106619c2393c82f0e4d469626380dea3470e5c2de85e70859468618b82288ef720dc3bd519f86be0d8c114519d84f208a28cdc31704f20df2094c1c9025106c60e281b0a33311141d351978e660d743748790a32b1ae43115193838a0724562519186760bda8c7c383231b179c2de518b8702001a8c4c37f000d461606e918501c5461e3db83fea30b1414096511b87f6446c107412d839204b28c1c44521491bee37d88410f6d4606039917fa2ee1e928bec7510f6d45ee03991798ea645de41786fca2eb0e9c369c7a30da61edc1fd51738d6619aa8b8c6b30c451e0e4298782a2df178c2de441d87f210721d7c381075d1ac635e856d0d6145b635e86b0a2d71afc2a2835d02da1e2c8b4c8470e5d459e361863322cb0d7441388290f1d458e35f86c30be51f8e42987e2a2c320843e4c8530f91202e41f880aa2bf446c1fe515d847a456e891876504191b3e10687630d9e202c2fb51598d9e202c2f8471990361c6289ed13d074d1ea63f987a8a2af44a41ff5155a29a084236ac6d50001454e11e8210a2a307740eb914fa25e1d3a3b5c18d02811b86370876aa29b1da436ec0010db71b7436d514b87fe452688d8210a28f1b843ac51458eb20eac8a1c6e10f55450642086faa27f1b2c36485d90bb60edc0f183a703ba44f63d487f30ead1ee641787b8a277006c0ec47678026076236bc76703aa1b5c3a3474d8dc21d323a1c6cf0e86076289cc1d9226f44bc3b151038002440c0ec470f907e1c3a3ecc7f30fb144d640d87d6a26708fc1065131848e0782064c15f002203223b8c7510ee144be41f8742a25b034400346f3907e1bca3b9c81b0ee544ae1fe912980021ee4893c82f0da9449604a8080a2471d440ee51218036075288fc7bd07fd4476208801b07fa44341c8511b8ed21ef63f987bca23310441fe5117888644561ff91138756444687c87b6a21f0ff41ca910d8f6a1e5e41f8796a21700641ca5109872e10b2883c1d7220b0004881c743107e1b32880c411072943fe0f090fda1e2084287dc6c90d8e194a87cc8410f4543de4178766a1eb08fc87690f383c243c63b2875190821d42877c443075543b611f8210a1d708fc6c350e988860ffa873c4cb095d4396245826d0b8a18ca871c3ad07d5) (ReplayFast.packedGroup 6 0x1274057529985ea0df294bc50b01c14a562ac832103154a4e4199291a3fa1a7a947c42b073d4a3600586dca51710440078390a51302240265281843a4a02943c3bf0751488691083b0a50b0a04322510b882212d4885528383c60752940c1f324ff00340ea527d88720ed2928c2330419490e3528694a4830b6c1be523186fe16f2911c335244548b608e80de8edf1a6431285f0849309243b786cca44b088420a85f6a44310e41fd520187f6478e1db91d588160e6a8e6c6d121f20ea28d3c0b502de05628cdc381241945ae20a83fa9b03188c28792509adf11141d54c17898e0e7a5a4c4f5234d1d060de8740968f09b45a44165837e0592112c26904492b8619691e290a7123492042098d7e0822423c1bf182d21063608d80907f0b4c8ea4837837e45aa417c1bf168d20a68e68ae0903713c4921480f8d8648c233ac6c10ce90f1e24283c6900b070491048038a7648923ffc6bf24591fce36092008fd31b0c6b7479585b2466a339c6c10ce519be360866e82d706fc0b54169837e05a20b3c1bf02cd05b60df816c8d5f1af435746ab8d7a1aaa356c6bd0d59022e0e1808a811b070c04646718d8219c234ec6bf0d39024e0e18092811f070c047462f8d8618ba316c6c30c5918d636186348237070408d41178382045a08cc1c102311a7e35f869e8d371afc34d46a18d7e1a82318c6c30c611cd63ca87348f631ffc3f447878ffe1ec239fc7ff0e7d1b7e3c386de8e571e1c39546f98f0e1be2378c7870de11c6e3f9871a8e271fcc38946f78fe61bda3e7c8290f9d1f1641487c48edf20a43b747e7906e1f9a3efc8370fbd1eb641b87ac8eff20dc3bf47ed908e1fb23e1c8470f851e1642387848fd7214c3f5472990361ca2388c81b0e212006417880e8deb20bc37a47fb908220123fcc83f1005165e40085968fef1fec2cb47f58ff2165a3c8c7f70b2d1e3e3fa859686bb1e441ae46cd8f1e0d72000c6cd00011b7e36f80008da31b44000419b837a066a0cec1bd0339067e0de819e8123070c04841a1837a068292fc5e724bd48fe245923ea46b15f491a51bf8aea46fa91ec1cb247948ce0e59232a437072490d46a3860e1a8a87dc1c321f5328e29c8ca2a4071b0c90151c78a02471a93dc2d923d102c60e580b08157072c05540a9839602a2057c1cb015d061e0e3818687370dfc1cd40ad839602b20c2c1c70309060e0e381828313071c0c44405870610120dcc1c5037106d60e281b48c871b2c32146418d96190231fc6cb0c7d18f6365863ca1cb1b0c872439986fe0e621d9c38107650ec61c083b088130e0c204412f839204ba095c1c90255100e1c18402880f0e0c20341b3838a06ca0dbc1c5036d0fc60e583f098070dfc601522b839248aa428c31d10a11e360fb835d0f1a1d7641b875ca3671a6434a479386ba165c8d987928f130d7417887830f1149e63c4835ca4ef0d743ca8792a4eb068c03f447988d60ed2239c09500b9096623c859d08e5094e129836304b149ce87c8744a4e344441ff46d98db20002937c1eb03a5481e90383a6a4db006c1c9526b8d8e1b14348525f8d8e1b1492f5269854e132c927517ba2f60782380c7f30e012f2e00d8bcaa4cf07b40ef526580360e5292fc52d0d1d35566aa925f1ac9498e36586c717c617ac5f3477d847a1df2930d0f90ec93556223844b1aa9497e2228d76a4bb0eac302925b90321e9289ed13d03c1206641788189827078436dc0010db61d5a608c01303a92f966098be50bfa304292cc4d124a9495e05b81a3022149561d587a380021e8c42086d0a4a7068c04248179082205a928c43907fd493e8a281e0a49b132c1d54d8b9b16110c6b0524b882a08848afd15f041d033630085ff01992a8e5518aa900d62a0a924c52f0d1d491e033806916f130066008bd50bd62ffa922c18f224f01cc37ec001224e1bf2921c1bf017e0b2c08d51a782360f24392d1a70e49490601282670086199a91fc6c304da171431a523d84f602b291dc7bd103948e609280e087e3128c14180ae87df0fbc2d583f0a37f12448df5237893215242da439d8b6e0e72319c6c30c6548d60e480ff037148ce25080aca463098c318418b838e062a917c27b045948b618686a0a457040416a921aa45313ec2bc84930b69489e2e885d3007148961c38485083d488e0de847d00d61c262cb870903410f1e2778387078d328e0df82ff026e05a23a0c19d0a3e328c3a0522189da03ac08b521f838601142a1816ca43b06fc184804302d91a8e35f853d0d45486e27f812aa43300b403e52178476459a909c75903bd482e16681f8a3f7109402d470d8e1a469e3ca87b2a2cb20ac385c7ff0e1543ee137848f011d34062648650883b14d420e439d898e0e7267ec21d19f9305e2a28d0116621a8a60ac37506de43ea606c38107a60e6a5fec2a723e119d60e082cf09ee045c6bd8674968f151418686a302d22cc642687338ffe1cca397c72f168e2cc409c8b048e5f1cbc5d1813517f92f6e1cb84368dd71bac3a04b498b860b34572d1650c6921161e980388e5f04dc0998bbc8dc71b2c362861a8d770f4c01b4209861a151434f91a71089033636386c90ca647ec05d86c50d961b2460a80cd15ca0b3c27b81c10d8e305c35d8209181a19c441986e317b62d242a2872e981b1b243638c0d0ca147ee1ba836f0549)) (q (ReplayFast.packedGroup 6 0x15142cfc59f02d91b2e0b590fb0d8f1b9c39845b1861a15140b5859f8e66213434f4379859e13dc1bac6730c660d9e4138838819b33840668d310d961b141b386e30bc6187411984390d961b241bc83751a76176c2ec913f03fe358467783e5043a351c20892ce86cf1b1c06685b10b3e0de41b3846f04a202043be8c0517f91df636586c906f20dd42ed85d9006207fa363cce11a6216c42cf84710dc6322c641837906ce093c36586c70efa44fc5f18be71ac217ac6394c839a62320c6aa8c9499170de41b3824f0b62167c23880cd1a62361469f8d5d24c6322a670c0cd19c2347a645cd871b0a0de41b38c8b04aa090c68946e38bc61b8a670cce11a613436221917499c3348436586c90bb20edc2ed81e306f20dd467081ff043a0f946a88d0c9a4b132c153921297fb2ff469880cd1a4a1b2c36486c70d8a16c42cf846f1a2635746a785d9076e0e9c3d290f70f72083c1ff82e70a1e1a4a689c6cb0d8e31cc5f34bfd819a34c436586c90d8a10e43108d3f0bb617640f183b717fa344c6a7915a97fb110c5fe4d258d961b146c28d611a4a10e43108d8a9a4b1b2c69086c5227e43ac8f64c73a59e17a45f1477d98e61df25fecd2522862ff4909535d898e46d296cd27f001a44125fdcbfb02662d12935c087108947c609a8b609aef04ac01b4d6b843a3546208914699fb1ef43a5470d8e1a0f2267bc01b072133a68d887f4986f1ba441d8670982b05bc02f4c0599fa36125ffd0f9074d2f7e0b780b501c52f5e00d914c97ab1c0403949fd831e16b610892d900e5169e012866686df090c9674105888a45d2066cbdf019a087467b864719d1033636486c70ca216fc2d885ad019a30541f540cd93fa1b1436480cd0cc634c41b786cb0b62169c4fd8105085a351c2088bfe93fb033469886cb0b62167c1b789fd0bf2110c2378c0493fb1b2c4fe89fb0b7a30dc5ff839b0822178c6a8436f819a1b1c1bc836f17aa08a45eb4bd586f20dbc2f48c3704522f5261bc6c90d8e19442d885a7085a30562638c14820b0dfc2d6859f09c647c49068d6a819b1b2c36280cd0bc6187430d823308724d7469840cda6d204142d8859f06f20d9c2378c3704a203326b2c5ef041930de2d893690b3e11bc1db85bf0b4e35949358d771aa20f0c61b839b081610cc36486c506f20d9c33184cb2226325412891248efb1df464a536b89c20eca9b2c3390d5d4a469488790a1d7178c30e4949861a011487541058d8a1b24331866526d216fc2e085c726d61b2c36385ad0b3e0de41ba84e3020a19446b59365040225229b2c5ad0b4e46248fa84c89ad71b1c36285a70b3e0dbc9b24d319ad6191c698536b8d960de41ba8201128d4da636286c90cc613849b3c66506ea0d9c15c53658a5e46443495363837e0c2402590eaa6c306743758596a6bb1b1c362935ca29345241fd535f83d607729aec68f0d22143c173914aa42b1e5c3b1514780364852404d14710114b3e96783faa4d7361c1de8d64a4bf0dbc1b3926b24be0bda9adc18f00e547e68fc8390a6b3078c890535783d6077a9aac24703b94d4e4a3894f0bfa24a29a8c9950bf6263a9a7d1fd0f21480e901916521f52f9688f8768819b033436586c90d8a2f929a6d1a922d94d2e36d81dea287132c8a14c83888e110c6414c73848608fc63946f18de21eaa930d26104192fae413885897d31f0c20f40cd819a1b2c36486c517d217ec5f55349a40a0e9a9a3c18503120c6407053458aa60c4c0c4534384ee19029a0c349036d4cfe01982df025d0f3e1e791b4a67b1e8c1d3533b876e1772963d2c704194ce622183faa66f110c92a4cb78afe11ba65accb7196a0df237cc6f90f7d4cd634f9333a3fa1e2a998d14d041d4cbe0af804f265b1bd436a532b867e0bda994c623092a1912993c2f70d2d4c9618b827106f9316e62d8c5906f9335666a8cd306f94c8e22891610c654c8677d8d29049a0df298fc64f0d294c768a6820ca637126c3225319882a104473d531780021e5c880531584fa1902989c1e3054e077a988c3bf1bbd4c3e24a83b0a61b1ee41fe530b8c3e0a0c040530980324ac4885530784420132967d2cf0f7d4c163368650a6070fec2f68604a6031b5497487b924414bfe88281d4a5f34be402d5201888a480297ec74721ee083a900d201074d4bee00c8f3ca5f30c74114443d887a1e423a0c5650e814bde25892f5a5620e52910c3b724414bce00b8f4aa5e30f441cd52efa25e49fa976d059047a3c32975c09700b14906150865685eb02d40b791a702aa037c07182f305ea071492052e9a5620e42973c49b0c814b9624a8640a5c709e402e52e18bc648c296fc6270b994b761908694a5b705540e381770b694b663808768a5af0f948da52d587220134969c6f90f3d4b4613a8250a59f1b8410652cd879a0ec2965c3d1076149fe0f4927ea593090c10643a588860e92963c3fb0bfe17d2962c00d0db94b0e39f835ca58346c442b52bf847a0782879d0f304194af63e787f6a5770f441d952b9881612c41cf52b7a36a0e6c27c854f0b694ad608e803aa567006c0068df2a5631e5c00052af8a1e0ff2956c21d03b14aae11e820ca5530f0c1d452a7878a376a952d2992539444e222911307f54a8e38c86d8a543002c36f529f834601f294cc2f325314a762f186970d2a1ae4353837ca537) (q (ReplayFast.packedGroup 6 0x2c1c17f8a4f0e42502405e8a750235007e05f811b243e12e400f92e8968b239417f8133038a502c5a0c69f17752cce2d983770baa191258ec025091a046c58cc15f01252c1e0e286c30d822edca038bb894eb071447281331232246c2d9837714ea1b0c6b08bb694eb23940e281332812072c5448025174a02f448c891b05fe06ec0e385b30b5249dc1ae87e10e66487c5d48a7523462eca53ac5b30b5214fc0b6803f086e0e1425c48e5a8120dcc0e581c50376071c1bb81c915fa29d41958b19168a23943258649163a039459e82fb058e030c2788c1b16862c1ca038b4104de293c390811b003a00948ec8b329687008c13593bf023523960e381c515fa0caca0485b306ee2d0c16784f711ca19145a0941f05fa2c3ca10c36d06ee08a2a0fc1c7039629d413784f7059e1b040dd9277107a4e4a472c1c716861b041b681c515fa0cac0e58a7511ca238c0dd85b306ee16fc8b786730c8220f45a0826f24ee0bf41148b0e96431a142de4b19838a071c57e832b28120c045908b43059e13dc58c541da4ee20f4a07c4f727252c6635f81c7039629d40e281bb0b66503c2df8673106220f48d4927704ce09841378b0f16322d0498a86130bf21ab4397540f8d7e071c0e58a75037616cc1bb8645281e2d02590c69916421a4aa0dc5e30d292c8618086bf038a071c57e832b039629d4a0481bb0b660ddc32e8b2101d20b043598641168209bc177927928330dec15854178fea50563f384d2a82706ec61b4b9f8396071453f826f17392cb60e281c7173e04d45964bdd838a071c5ee540d838a071c0e48ab7026a2b320c8c30d059e13dc137940d106a47cc93b81950322504687d815f022d503e13786e4a81b20f4338540b826615145dd5409838a071c0e48ad502662afa5f7c6c1059e13dc5f754078b660ddc2e98644a80b0244a01c6e70d994b0e07482c1258606825eecbdd174150066688c45082a3362369c0cf02550e9622191b5073e0edc20586d307494ffe2a49242a4c7153493153fd843607521fad3ed07e92bce0df81c3037a29a40178af29a3715cc2714c33838206f426880f29853346c61981eb1851346e0f481f31a354fee1218604a7f3154419080d70315107e009801b083d4fde2a68188a7eb041c2be81b4a7e700ec05753f1897613042da53ef876a4dd41d846fb888e091c37d53ed8766124c1da5139a272083a9f5c31705494fa60c780f0a7cf0c7c1388226a7cb101c2488408a7c7152421947fb8ff61d129f0c3d307654f7e25880e2a7bb08ac4af47498bca1022388c7110e914f6e2ba8406a7b3191c69753d78b6616a421693d49823088c608514fa29e07829eac1cb038e016a9e9c6471a594f460e281c909c2042a9e7c6b30c352eae0e281c915a203b45d553cd876e078c2ef53cb8396071403f53c9839607149e3c46100fd4f168a781d4a78719dc32953c1855e34428fcc01b23f14efe3908a4ea77b15c419c819ea7770c3434f53b98ce64ede8d88706a76b12c414880e4a76719dc2ef53b180ca30ea9c2c49727094ebe2a385730a5d4eb62a6818a845f0f741d8422b84560dac11753ab888a495296ac41325a94ea601d803509f612842da53a784e609dc2ed53a584de123c31953a387020e0c308849508dd03ee16784f7023203ec04853a186fe0e042d185a507d54e7e032833503414e761c08383092611c29cdc4890a761fd29ccc37f070216742cd83eaa72f0dfc1c193958aaa10b29c9c2cf0ce14e462c181b8a71f140427c83b2a71b1184202538b8bca11942024bd597aa20721fac3f507654e1e9c3938b088e112c842538ba12a11148465389869a160c0db53879e0e3bf42218efea70b09d403c80aca707186c311938184ee19129bfc39f080e0e6c28085750a8e124c2da53758ae64dd29a0c57d26814df62ab818a8e571cac3df537b893e190a9bcd089077e41fa21ac49108e910c621a85a508614dde08a802aa66b4cd42e7537589f6344a9b9c44707fd4dc61a2810726df15f40dc46fb87fe1bec039536d8b02160c311536984f20c441be5367875a11c2977c1e903ba4bbc3a7534b892a185413b8642a66b1ea44035325893e18f2990c57d03654b6e2bc85b4a56f1acc33152a588220fea94ec2af26954a6604a847300b6498e18e8186a4bf186c03c861ca46f179c20352298b1a16442c9832d266947c619382bd0f1547b68fe86a0a3af151402585ef02d62cc435051c381fa04aa8adc2c90ce1450e134863082cf01140b3513f8a160b8c0974d8b850602c26c3c4fb0a1204326c2c50b0255183e30786409ac345bc3204d5d82f603726aac05f00b609ec0574d5181c6037c16d812c9a9f17942138404819b03349924d47819a4c8217ac0cd05e934fe06692a49a77033494e4d31819a4ada690c0cd25b5347e06692989a27033491b4cef819a48a2670c0cd23851e560668794992b03348eb45b5819a16d21bec0cd06f9322e091877c819b03342f3925e8f031cfc3c04bdd826a2cba556c01b155a0e4a362c425180503363628bdd0199320e27083b498e725344a385eb124d1bb62b883390dd9301619c916c97e717ec2fe92ce97532ce45d4813317e52ff68f88b0a96bb2bac5b3813716b92f9e2dc868e97c7019c03292ce962316e434781510d211df604a80368d9317a458846c58d921b149b346e3861a) (ReplayFast.packedGroup 6 0x7c66c816119b6066458185e90bd61a542f38cd1046210e428bc447279631aa118c5a1039607140e385b315ee4b3c23a8209846601f20ccc1c5038e055c00f81cb14d2123c13788c903922abc57e8af1118e30740dd8b21160a0cb42b1819315de192c3278b0115f213dc570419385f60b1c145878882c3178c0e381c51192231c2de40e58d32506a00fc01f0b1a1acc00fc193038e058400f81390396071409b8a6901ca2bfc247826f0d86072455781bb03322c0c29b83010d3e213437484f109da13dc57c8afb1602193432d8aef0e5e0b1c91441998326071c0b0801f0272072c0e2813714d2039457f848f04de1b0c46481c9155e231c0dd81990c96193c5808af90b7a0b3c27b85330d0a1ba4397832d05d60d720ccc5a906da064c0e38161003e04e40e581c5026e29a40728aff04de1b0c0e48aaf037616cc1bb836515de0bec16381990e5e1a5c19685e706ba49dc385885d22da17f4576825500c643ec01f8433045a2bd40238b5c8333071c0e288c9118e2c820c9c161003e04e40e381c5026e232446385190a2e064a072c01f038a058409c8137038e23244638208803f072c0e285b306ee03944818a7f1202007c2478d611739007e0b0940d003e2cb427b82cf046207140e380e515e214e40dd8c3702c2039428c8517038a24044818193a31a35a200fc231038a03940b081c70332064c00f855f0ac62e6432d872e8463071407289011206071c35e86bf0e5e2c845d04193838a03940e38af102c2503427884ed09ea2e5c5cc8b930cb61cbc0c98b9f0462193432f864917062e345ee8307017a0b1c1998836846307140e58a7f038e2bc42d985a9007e01145ed8b94832716cc1bb8192833307140e58a7f0b660ddc247848d173a2e4c0c9c5d10c89007e0b081c5038e03945788539039629fca0681bb0b660ddc37487910b2e21348b487dd106a47cc00f8b9d0c8a501c2e88b4f172609ac1658b1c803f05840e281c701ca2bc429c81cb14fe503413781c5039629fc0e38af127762e84324864b172e2e0c1638305163a007a072c161281a072c0e281bb038e072409a856514de064c39786bd04622cac247860f0d2e179c0cc8b2d0c92192c5938b1b01ca14cc27880c30f2232743ee851b096d06662d481930d2e179c0e581c702c204d453782311656123c0e2872f0d7a1594a0685b3059e13dc46a88d70b822c8c40d81c702c204d411881991655235e0dd8d6d0ce6145467448d58cda072c0e38a6f1656123c0dd85b30b5216fc2ec867310761ba440dc5350a662c948848b268c1f064c349458d8bc61a5a118c1c702c204d446b88d5041316cc1bb8d60832f0b3c27b86728327071c0b0813511ae23542d983770326358459541938d66058409a81c7032e2cb40cc8537165e1a140c9419982c2503427b82cf0396071c09a8a6f091e1b0c2b29412832f0d940e38135281a0dcc0e2836d06ee072432e865b163e043c0748cb91976189c33b8cb48327071c46b88d50b79058610489dd13b616cc1bb81611ac22fda0c8c5711809058e949867282c307241048ae304622fe427b82cf0b1a071c59481cb154a07145cd81bb06da0ddc0c88bfb02c60584184822917a5058e4ed89dd038a2e6c0e3833916421cba0b0c193091e09bc3c9835d02c2058c385872321f6063c08b419384de06640cb819306ba1c2c39194108463163410481c915c6071c0e58aa5038a2e6c472823105960b041638bc317e22fb4a03865d17ee1cbc247857103922b8c0e38b29038a2e6c0dd864d0c962fd45fd853f09e24a422c6c20913b627740e28b9b038e1af435f872f16422fea118c209160e239411881c915c6071c59481cb154a07145cd81bb06ba1e2c39191fd0c1e2f0c011881b0b1a2fd2307c209160e239411881cb154a501c307848f17ed2c1e0e28b9b038e0ce4198872f0cba2fc2472c1c704122ca40e28b9b060a0c345f6864b17f5183e0e48ae3038e2ca40e28b9b03760d743c5872323fa16345fa853f09e202fc3c98193022d16363248bfb0a8a1a7a118c1cb154a09ac1378bc3280e2fda104c1cb038a06eca0488e502660bfc54482090b22163427884f509ee2ecc5d28bb90462183c583927704d609bc5ab8b33176d2c1e0e282c70c9a2e2a307c1c5109e19245a04231838a071c193832d172219743974209838a239409981cb15120bfca0481bb038e08245ab802304d60b2c307872f160e2edc361848f16320c9c5c8865d1772170c11893b9012508c60e281c706da0ddc01f804304622d7258cc2cb04d6008c1ae8b430e162c62583c1cb038a2a240dd85b306ee19043088a75175a020c5bc8483248e0ca460c94048c1f502416581cb038a04cc544826b00460bfc0dd85b306ee1af41968b4324ee0d740af885d0e16024c2c4848f22da2edc2fc864084130714472813303962a24a0481bb038e2c1c104834f05820b3c1638b9117722e2ca038bb7091e1974397865f176a15a4357885b0dd2192ca05420991ca04cc0e289191236071c3078327065a2e443978b211776071432e8209177129d62d983770c261902307c8e50266072c0e28a890b660ddc53a826104de2de45db860f0c82184c34b4a7591ca04cc0e28a75171650240e58a8903762c1c17f8a4f0e420d743858b1d0e6649dc3f0884f168a193c5d9853f003d29d60dd88e50266)))) (q (q (ReplayFast.packedGroup 6 0x5345bf4b99869619925c6c05f093a01625c5c33b06f92c9e2118b2697030f5c01b4b7f8626061a5bec40927ca4b6a5bdc6b30d1d2de67698ed708863b425b8cec305de3af25b5c05b063a01725b4c4431e412d761a481b896b709d40574b578d6619925a4c51b07f92d1e22f840927de10125a2c23f26bd2d0e1ec84d907652d062a3854f080d2cce1de83a8965f19b495b4b2d87ba0eca595c51b22552ca61d183fe955b07ac1de8aac964f109c2da4b25a6ea1022591c277049d2c86109805e963f102c1db92e8963b0704961439d83860e72118c1c1046106660e181988ddb06f43764b1b8a864d8a58cc1c116912c3e3608b46844b121c1124789864e1e22584c1c117dd2c1e0e1939a96070bec8f84af1a6fe1012577c01f1a75214e27a8852908f0c3442348418382210246bc49111ad20de13788368e3f098c38f4ae580264ff2571c0b3000d2b86004928882cf150c0b34aa58616475a417c6bf105d107623e841c81cb123c07246d38a8a4eea102c5050da5080e102837104052a7e2f193ce95370b548e14a97844208323ffc5450ffd2a561a293f4952715fc9d14a8f869a4e4253ac4a31b1529be1718d8494d7142499f49dd801e0f141c9491f85be04aa487c497015923961de8cf691af124c1cd48d586c60dc415c4837891e023c8b280e4903713cc2e08672902b09c412747f184c618ca3c4c2fb057a1b3238fc5ff0c651b3e1b8836b05491b1e210839b09261012307c2cf0ce5181e08d84b90fba1c7a301c01525e90e76137848f15c90dbe15c866a81cb09bc318401f838e03940e28157003e180c66c40e5a842181c01f839d003e07140e3815701ca072c0308a95153e29ac205832b0aca14e417f816b0e5a1cdc3f5819f0a420dbc66d858d8d661632303c39d003e07140e3815719b2072c1b685b30b520ddc622822d0442181c2199401152d181e0e281c702ae007c1ce837706da08b466c8c450442072c54a8a9f14d60bfc29c80e50aca072452e83f70bce14843f8873502d202f405f8a93263e2a6a1cec01f038a071c0ab8607073a33442059236873b102c0e581c706da0ddc1fb839c8c0f07140e38157003e3364301801f038a071c0ab80e50396181c6688be30c1d181e1bb836d0452181a315c6c70125181e0e281c702ae007c072872f188a18ac303820f16121da402086dc8c571cbc62281c7161e0104367862b26391b3e0e38b0f00821b3a397c1cb038e0162367cc6b00ca4c72303c0e50aca0cac1fb81c5038e055c00f8cd90c0e31ac0cf87390fda18a4367862b8396071410446298a6e1482303c01f038a071c0ab80e519b201941068763101617dc2f391b28a2f44a41fd419985962d0a0c9c6770bb1058633b85da81cb007c0e281c702ae064c0b080e507060db466c81c506ee2c8465f8229043a23ca072c19301ca07140e38157003e1acc3128cd919b6189c66b86770bb2145c0cc8603843a32fa28bc1cb038e145a1ced401045201820ccccdb19a216cc1b7860718d64f2c9eb83d1196d05860b0819905fe03940e281c702ae007c66c81cb2836336c34a85e719a20e7430185e906de183e63593cb087208249674607838a0db42d985a906ee10cc1168b6086df111c1b746038b42072c0e2836d0b660ddc5dd8a8d16d214e4116803f0d96018c223847517610e7617f81cb038a0ddc1b285eb041608845dd8a8d16fe14e4365806304a908c616784f723c906660c986b302c207145cd85391202072c53f8903032603940e38157003e33642d985a919b616f42f3868519a22e8418685e90bd62e5488d8433088e00fc365419381ca058400f81c5038e055c2c686970d26336c2f38193174617f41188b70832707140e38157003e03942c6836d0d2e179c349816103960ddc1b282ff033214e40c98a8f073a095403186cb007e010c1168b6a873b07141b683771702082c1148b6a832714e466c8cdb0c4e18ac3148c1d038a06ec0e4832d0ac617f41188ac903262db43258bef16f908c61bb836504aa4f2c1bb8cd919b6189c66b836d0c4a16840e285b308de08c41e885d9073a192c64b8cbf0452331414b821d16b508c66688cd9039607142d985a9199210b49eb8411150631140218bf28333336466d862719ae334431586990c4a30742d081c5037616cc0e48ad5177a0cb42fd8bad07fe064c23787b51716202c32592250bb231141e893d681cb05840e281c702ae007c66c80e504621aa40cc823314ea2ebc30c8cdb0c061a643038695103a207c2f387bd0dc233446b283fa833308c407281c50c1e178c0cc81c50c22243c486916e8c1f08c40728161003e07140e381570b42072c2d983770c822ebc30186990d2a179c03e84748c07336466d81c5039616cc1bb864115161aa40e38603102a202c2f885f3081601141098061188908c6072801f038a071c0ab86970d26179c34c8cd119b2072c0e382310a2f102c02d940084630fec8ac87b481cb007c0e281c702ae16cc1bb836508720394118858d0c82336c5e0860116f64f2c12a42318872072c0e285b306ee08c43208a75010631ac0e581c50a2e01a4432886722dd145e47c88f722dd08c60e28bbf0d0a07140ccc91f123a16f2072c439003e07140e381570d32039466d86950bce145c6684161838a071c2d98377118e23240b08d6115fd05860e281c702ae) (ReplayFast.packedGroup 6 0xec2a34c18f28d21b62914c2912451535e33b81930bbe0a0497254d5802a1b72a69cf5f016a3faaa68c71901ed533e33b8664a99b3d2405a8fdaa997191c825549d800a000c8b7864720a52ed65da949d2993191c80154c7a2da0684a62c6eb10b94e3633b8656964b4f242308b252719530e0bb8d54a98310e464154bf800a000c8b79094a77300549dc5147847e07725dad18d176a451ca55d4b12039451e323949c976b52fca4e9147297e52745da8647267f3f3c05a8f3c976b52743239015293a3e1c3df86e10f761ca43db875122822ed400a94ab0a3604c407380b91bc6398411f820d267e07741098edb03c651c604a9471006952fe8c6949d0c8e12d400c9317202952f6323901ca977191c80a54b9816a327aa5bcf8101663f22a5ad0f5207d52ce177949aa9630014001916ea9571044a5554af8cae52b632986a5099152ae0079300a95319dc33154a788d608ba910c411244152961a382b8a60b1a649824b478bca2d1aa51c005000616f2910d22107215276a4e918d800a000c8c6549da02e52740028003286250b47e9916f207e528680590f585de0abc87a549f847e304e1578c12a93b00645da9032a937453487654999f7a02cc7b754978c8e42f2a4ac51b0822443a950c4e108f1277625a89dd25421e7aa49c1eb28fd4b0e7e480b72001441688292c2a9230bbca47d14d22a517ce2fa85f3082e1a7aa46c24700e5522e00a8e6897ab063c2238bd4a91319cc908d2110791521e10e820ca8db41bca369070a90b4a948869100a6ef0f149bb47fb8ff64b7aa41c41128f91f862058cf68e6b1cd43f0446988d2116c2da548189ba11a41da547f8db64d5289cc28d227151f63ce87bd244233da395c3fd0e56050293ec51b0dbe1f5c3df927ca8f708f49af527d899649f41ff446789ba119c1da46a98a5a101a304c6a90c1151e63239084a8ef191c84552d38446006420c815f25a60e52a3ac6db26bd51ce78d86271e2d2f561238bd4a67f063c955823d267e04f2a38c0cb00b151aea358fe0a8db0874a36546f812a016aa36c24326392f565ea91baa8d702d47aa54698e520502a33c2ef21d951961a1824ea8c7090c1085461855e44c2a2fcfa701663d4aa2ec5a30b5610b494c511983da07727c3c51b22313cde7c38f36a8b714bc34b5459882a2caaa2bc3fd22222f4a37cc6f907f951567d580b31ead514e7d580b71fc53e1e05a80b31f0d514619f81b4a89f111461b52ff83d64bfaa26cfaf016e3f9a938d27117e944562229114a8973f8c05a8f56a8933f4c05b8f94a88f02dc7dc54459f7202cc7b254439f4202cc7a654419e9a02d47ee543f888a4912a1ecfc501663df2a1dcff7016e3f02a1cc1971af60462a1bcf7701663f02a1acf77016a3fdaa19c21d281150c67a080b31f2950be1de8bd29f8f3dfc0598fc6a85b02d47a0542b9efe02d47ff54298fbe12daa13c6df088a1efc1fd54258f7e4ce237bc6f70e95508e3239032a83f4fbc73153cf802a4f3aa0dc221009d504e110820e9eb33eb40598f58a5a74b4c02754119f8e02dc7ff540d8026086c881540b8026086ca04c6dd22061da4145820e9f133eb405b8fe49e733ce405a80b31f113ce679980b71e71501e2c081b4a49b10e49265405a36607ac3a7912f258550067ac80b51fc94ff612f878ca7eb07ac57253ef8026004479f53c583d64f149af53d784662a5a9e7c0191c854eee7f480b71f614ee620c92f497bb12d45ee5233806a48cc01d53a388324ba29cdc27d0c8920b687281f70ec220b20e9d12f03a54e4628085050ef946068c083a6a6ff087484c533fa67e01b29b1c0171ea54d26225824724894cfe043815d0426016297dc01b25f54c3600d80191e7527f6225824313f94b6e2968408a587005c14b81d6a53719e43315293a3ee075a944c21d248f0bbc99852298d322e925fdc00d17f54896177921f843a44e2904c0870071481600b91f3852e2ea28f8c21d23cb1b743b492aaa3b3112c92e51d7843a4aaa5fbc43917ed470e00b8297255947061688668a3670abc9ab51a3812a00d28acc09500b1451e323912b9e7a02cc7c751298c8e3f9a79bcf31016e3cda884c21d21f70bbc1074ed7896a4bd269dcd3b1f9d3b4e26d92b69da33fac05b8fb29d7b3ebc0598f5a9b173ecc0598f5e9b0b3d740598fb09adb0ef46b2c6471c0d35861de8dec9a7702dc7c74ce98cf2143266bd01903da400a664c6870cc532fe3238efc997700d41db81e3228d32e63238eda996b191c8094bdb877e12d45ed4c1b812a306a64bc3bf074d30de28d9156983b08a45de4c1b8efa247e48f8038983316642d2846e980b04a401a48e5877a4d244724bfba20a4a025fcc27506f92fde119912497eb13441d54bf38cf619925f8c23f26392fbe04a912500fe0d240da4bed8a36442c2088be3a61a1e6a3ebc51b0fae12ba3d1c7a317a52f7600c8bdb872648145e9c4d107512f0e25a84d1077a00649044129825204ac2848038978313e42644bbf8b32168c2714bbd80b201742ab818697770df48e085af09c52ee60f581e91b592ede0b780de976b10449804bb3892210b25d8c5a50a9e35525d7c27d050601725d6c0592536017a5d4c21d22052e3618c8317171a0dac18c8317015e01625d2c1d90bee20043a34ba3877a4cf25cfc3bf25d12e762088b2a9737)) (q (ReplayFast.packedGroup 6 0x382a83c0532a0d54c60e181bd03822964a97c27528c954b6a958ac4a3ff02548ff5489868a051c2bb951b036934e601a82d329dd33e61d19488994333e465082971a7147fe1a2951b03611fce3f991ff0ce554ae0e68cfeaa5312740298557086504f628d813caa4f0b5415c54ff894653faa92c1c3037a155c2a68a831512548e1c384a71a91548607c8006aa3f156432c551d86be0ae2a8dc103000d53be18e837d04f253baa8cc1452a2f0c4c8c854ef84f600d2951d2a329dd545600d86d0aa270f4c9ae55118632062a9bbc01b1745203e413823f101d499e19a819e97170b445c546efa4ce07b43779376aa1f037407085530311454600681e922a153ee5a094faaa1b0b6c084540780fa501c040550585f65412a85c4a30c8554262ac8188aa0f155c0c45505858a49e2a81c0d5030d54062c08077036553fe14180aca9fb0d0c13b837ca9f713e45be4b7b8bc62deaa7cc54709f253de2b985b4a9e7125c1d854eb8ca20c6c15254e5a52e195aa5fc41307f9528e0be855aa92b177c2ec828103fd477e32986510cd20c6416891dea8a705bc0aa54418af61a5a9f7c2d905ba177a9ddc99b13460e8c4d5533b847a090c8385337931e254c2f58992a5b7088c97f52d584364792958c18d00e52c761988b1ca44715bc911439d8d860e7292dc01525a91bb635e86eca31b511c7f748478d7e211a8b1c01527dd1c7e240871ea29f025401c50e982de054a619c0730a1e0b9c0c6815a97db0e048b74bdb84f20c7c1164b4786220bda3f0c3b70fc12c962f3845f0d662d1c311836506ee093a2f9c22f07ba535a230c461164917c61c1800681a317c42f986471e6e12d406894f3231a514c79b8019000a000c8b78ed1088652149dd4bc3a8822e722f8c6470be246345e18019096a5254a5f9015229e412a5e1c6470be62f6c8c686470be630cc8c685f10c8e17cc0688bc317da4212645c3e9191535de16c8656965346ec92d83a68be3191c2f985f11b0a35dc00c8b289aef001400194e50b792ca695884b50a360e4c36f87db0f7e2ca42574c33800a000ca2a851b0dbe45bc3df90e91b152f6e00d801922552f0e7d480b31ea92e7687c8751074e4cec0ee45f38c8e2e7400c85f3231a512c068946b09a20014001916f29a643bc3d287b926721044a4e4b9d8be6191c8c68b9d09a2528c2f18c33178617cc323918d173a1344a5185e3186612d45ed4c33a8964cdca694bdba31a191c2f98c3317b6424498b909c97b72e745ee83b717b602eca5185e309a2463432380e7070a35dc92a9309088642826bbce030cee064ca7585df0502190416c8d769867512c98b949c973b463432385f301a251ac84284b5262e422a3eac41325e91aa62f386a88f17179c96d45f3a946179c2f9801b0f16134432390150faa0e2c1c6878d97a644445a4478b8be6006c0688cb48be72e74a5185e30bce191c3c585f30f460edc1de9091212a40243688751047e536c0ee478b89a22cac3eb83870f4517ce3238b9d29461b7c36c80010daa1e8c4098719225e43dc1de83bf077230cca72821d1752083c106916322420bac176825f058a1e343c5823f23fa459c2f94b9da946179c06886470be22e7484245f18c8e034484545c98c4e17c42e447d58a3612bc3e987d521f21ee41d48389169153d611f81dd0b8a1812a79cfe1016e3ea2a78c4f90cd153be0de81c101e153b61db8bd2a9d719dc9c694dd0a0216ac0c994e98bbe539e1408640a9c3005436f54d98cee19426bbc5ab094635da980c443186d49f689a84aea4e3146c2219270a247111c61b510da2461b42068cb21176a443407394d9293a04c405c8bb520a253845da8003000a16f4a5890a1047e5274a72927d26021b4480d84b10816104c3a88e8526be03449c6909ca9c3006c80d54d9896a5362a6dc1e32765536600c8bb5164252c48509051047e0004368901b0f2e1d441c9935f076e536484e510d9642536c09894e1017602e4a7084b50032536c5da8005000616f4a728c8326d610e41db94e3221a0e4aa72c5e72125538e28d83fea9c32ed46c254db976a4eeaa5cc27f015d52767f480b51eb93f9e7ad80b51fcd4cee0f1933aa6ef00649bb51f78cb2194c5a091f6a93700ec01b827f040151063128604a8771b6c898542b8db64afaa08c52f003d3f1e10581d89643191c7e38b2100322ed4002800322de437ca4f906ea60b1d740fb52c789921962669d4b919a52c86590801b0c8e2ed481e4b2196420bbc3238bb5000a000c8b790df293641ba590c647176a50aa420c4f71081034614880d11642440a7e3d2c700322ed43238fc6a58f2ed432392c7000600148b790df296641ba963c647176a5042944c7e309a947de28184c8a29f08745f8510ba3ee07525ebc27b23412ed68c68bb5229e442ca6d8bd729be52fa5ebcbd71769453ea6d910b209517c698285f0a217442c5da801b2511442e8a794db176a442c00d821d000a000c8b78bf12129453e88592c7055e191c5da80050006536ca1a916f21aa470c11f914ea58f191ca6d943aa2175104825904d299a442c3cd88010f7243dc2088bb5293a08749635441976a191c83494412386520c3a554df847e521a910c79f0f7e4882a6ec677295a4e32767ceaf016a3b3aa6dc411176a006c98054d1831e534436c4b2587622c941da54d9a9ae) (q (ReplayFast.packedGroup 6 0xb540178127023a106c24e85b5075e056c19d82b8875f14a49ae8180830b0d0c5fc4181893a10ba094c181030a04a416a81bd0a0a154c095818b01f20c745d04129830a04a4017818102fe46d491581bd0eda062c18e88f311ea052c1d7849d086d1db691585570a9a05e491783af837a2d945af8b6116ce548c5b1418585aa061418c82a4830b04a4017802d030248ac0de877b06261db45c28b891706082c5b69385170e0ebc0c2477b8252060416a818b26fa168c2a9812b01f2106a3b6c3130c5206f43b6952b169d1db6314820b2a5606f45a88b4d16aa4e141d78b53030b0e8c628821b19d904a60c0922b05aa05fc0e181bd025229ec0c2832106321964282812b037a070c43388652419052e0a5800685af129c28f4185837a070c54381bb03164df49d694fd0aa615645418a8915162a1454685e91af904a60c0922b038606f416b8185150200cc09441858316154c9be83b70732061216bc31d062629e41058a7e830b06f40e18a870316154ca928a8482530b5409480f906ad06060bf82d5245606040c281c3037a0b5c4328867241a05240948a7f107e082c53d42d782fe0b549158181030a05d40dd81bd005e02840298c9506fa0d0c16b8903041623e216bc1bd14fa1db416a82d70ef6141409580f9241a240432ac20b11ed0b5e2588387073235243238d26830b070c0de8a7911e623d45b2802f00a648340038b5f16c2052c1028b6716c60e64a91418182fe48ac16a81c3037a015c0288a8310ca219c543920d025614242828a8107322a141c38ca91a9213441d98d4282ff070c0de818102fe0b5c25c8185012a01f453c823304e20c74636418582fe0b5c25c82d5037a060c0c2831d0b4623cc47a953c897306f40658ba106ae0c7413d8051044d0b5e0bf81810382070c0de8a59158e014404d822482ff06040e081c3037a084c0bf831905ae225444b8a59012a44b40c142d786320354a8181830aae11ca0bfc213030207040e181bd02fe02542398a5906ae155c16a80f9019608145378187064219520bfc2d705aa05fc0c28189023a54721abc1c3037a12e20bfc2d70aa6155c3e280cb02fe106c1ab47c58aae154c2d182d705aa070c0de812b01f2106c25cc86510ce001a20dc1bd005e0e64478841b09720e1c484890b000d12e64898911000d106e4828907000d0b5e0c081c1038606f452c8acb0136545c566820b15920d0c9c282d70972154c2ab8ad308362b3a25cc1bd0382545c566820b15922b2c44b8895030a2b8c41f95391589106e0de81c106422b5c44b88950b26163c2f786a31086212442587eb0fbe1f1420d8185000e02ec25b80d10971106e20581bd03822b442ca858f0b1605fc2a6840315aa0fe464d851d096a106a16bc1bb03120df42a9855905ae195253ecb9304162dca478cc4f043633aa3bdcb9704162dda3b6cb7504162e52314c21d0442311a14fc8490ef60a7a1abc5930b1e0d641ab81c3037a060c0c480bb01aa035c2ab855914fa2a145418a8d0bde1a8c424877b0fbe0a7c25c81cd070e29dc0198a80844b0c7411341818c5254bc112802d0302035406b80cb023a00bc0de82a717421db41bf891311e2241c47e81cd194a33ac1c592a28edb06f4314952f044a06040658ba1005a035408e82d5000e23ec47788d5039a325465e8ce305de24020c0d52f044a00bc016862905aa06f4577803f0142014c64a81810eda0d7c0c385a3025603e4480820b174323cc47a80069203240448180068edb0b5464a859506b606ec0de82a706fa0c8418c8d0b041624044818b9517262d3c5d0876d1705342e16a81bd11e623d400380f9040a29bc32a4181844a2bbc050952f18da0c641128aef2a5e02840c08c6d85aa06ec0de818706fa168c1a1812b11f223dca904181aa5e08945778053005e0c840c08c6c8edb001c0e6876d01f232941c492a298db19642828c4387361322577c183030a0dac2d280ac844b18a4a9782d5038606f453c82251886060c0c2835f06d60c4c2a68a7f041629ec5778254988708940e181bd0c5229e4a9782a7023a035406b8c4323ba29ec1058a7f0626062468585571505310e0de81c314fa29e40e081bf14ee073465e8c6d194a4fa438b91770e4e46bc0364225838606f443388652a5e310c0e181bd044a2a0c2ab862914f22ef45bf835f06d629fc105824f14f508960e181bd044a545c53f4d0b838606f4542840b00662a041cc838718f608f468542258c5200fc0e181bd14f254bc16a81bb054e082c53d91dd14ee496c08e80d501ae05ec53e8a8529fa07345458ca5044a0e34951525b837a070c53c820b14f6477453b82d52456496c18c953914f9496e0de81c3150e29e40dd94fd030e2a2c2a9854d0bda2a145448d7d894e35f2314d52f05aa070c0de8213063a2144a9a886510ce2a0c314925b0b4605f4a9ed5210255496e0e181bd10ce21940c38c438196001a314c1c3037a060c9fb81890176035406b8a890ab229f45428a8d0c52464453f46298b26163c1ac83570b16070c34f884310921fac3bd87df053a12e417783871886496c314552f8382070c0de8a592a5e54d618e80512a6a16940c4552f838606f40e08a59158e545c566820b2a5e2b22a9dc275049d54e60e68cbd05de338aa9bc31305ed54d6028923caa6307040de953104162b22a99c183268a) (ReplayFast.packedGroup 6 0x2ba4036809d01362bcc03185950b16007409d8aff02921f340dd85bf0362053c3218afb15ee17e40fbc3a308a106ee0a48857037a06fc081801d02522bcc0e18a69005a2ba457688c711920b542ca859306b60d641a8858b054e001c07c820515f206ec1e580d107164a8c65741bb81f20b543d9876103ee08fc8b694a5160905260de81bf02060074094806d15e6070c534809d005a2ba409d8aff0136164c1ac91b103762bdc0a48b050cba2c042e38672837706fc0de88c711920b5400380f9040a2be40dd814f918e23242df814e83771f7c3d691b1037e06f42ca85930b1e0d641e5867301a22c0453780bb096d05268d88103037e06f45768129038629a40168ae900da2bcc03185950b260d641a8858b0c0245b442c87cf08a20e8c57d81b10cbe19cc580413b837e06f457685950b260d6c1ac83510b1617140a481f7047e18cc4108825235246c411f813b0cba206c58041498b8a231c3af875d0f0e20941e4871f21ca0e8457b85f90bfa2c148c78cb680db04a4081859506b606fc0e181bd003a01b40a48a6915e600b4a7f8ae915fe17140dd8af7121e4e1413d8aed15d607e43ae882521ca18d41218221187107e61ad835903ee07e411e821b187106ee2e281c3037a06fc53485950b2606ec582834706ae1c7c8728aed0bf209d412a435790561e1c1e483a30cc22bea0ddc5c501e9060e13b946481eb16541ad83510b1617ec3198beb22d901b6094806d01ea0d1407e8581037103d60368129020606fc0e181bd14d2232457988c7005a028c0508ae901ea16fc2e28aff029f190c30685bc81eb06fc08181bd0252070c534802d15d20284051802f118e2bcc036801d029e5194576823d047e322464785dd0c1a03d49188c7a81eb06fc0de88c711920d6c1ac82a701ea1d740fc801b000e03e49518c6481eb323c0df81bd0b2a0d442c58857104a1fc407a414f837e06f457488c7119216542c9858f06b60d642c581f70eb61d7c3ae91a90fd61e1c41283cb07920e840a7825908ee0fdc2ba800715fa034428e414f837e06f457483510b1617e487280f595fe184409d406d8252040c0df81c3037a053c0c1802f0762053c03681bf037a040c09481c30306106c57b8afb09fe040491580a1014603d20d8c5c70cbe2c0209dd16d160903d60de81bf1192231c8fa8afb03820a9ca328aed036231a463280f50e2e1c9c09d82ef18e906c60dd8445089608f46918d151a9e53dc3a4406d8252106c036418394d24dc4539414f89960ed40948103037e06f40a48af315ee0e8c036cc7f0386040c0de81bf0306231c46482a700da1bfc38c8729029e48346658d2b05de04ea0a7c1c1037a03c46554149883604a20a1c34506ad04a608181c1037e070c0de8aaf14ae0d140949371157a05240dc8a8f0b3a15dc2c08abf1576053c0a18ab300aa2ae420183f9195a06c41da8d52836313446b341438382040c0df81bd155e04a41a2814903622a3c0dc859d0b02053c0e18a570142050c1278ab4828707040df8891037a2abc449820b02862ada0c1c23d1a1d053e0df81c115762b0c0e18a5729fe02b491e8ac104ea2acc2fd862118c6086c6814149820606fc0e081bd155e2244449951a825306fc0e081030386295c0948ab3012a12e20a1c14f000d04a60df81c10206070c52b80950455040e09483450292060c00180050206050ca4481b50b3214a20c1c129068a060c18c81bb05a20df43e2818504f654643bd88968f8b04a4a8c8345063206ec168837d0ef607040e194ef006a09cc41f41838ef605240948345114222a43e2818303460ae23e2c8a90ef607040e183130f8a218442f80068f8b1f143bd889d025122a63e2877b038222a41b5831328ca0eba454c12911421f143bd8149068a07040dd88a906fa052c0bf827504e600d2450c7c50ef60524094837106d20b4c91988a91141060ea87818291530514a9948a1806a227603a889783820ebe0a5817f82fe0ebc003483f94be29741058a608f8b1dec0a48129068a06ec18e94ef06e2089a3bdc12908370d1420d476d83ee18a63b0883c8a53160c0c4831306421a4a25cc62919fe086c62e414982520d140a4841b85aa0d5e07e82b8829304a41a281c10386052404a8861006a217c0038103028606d42c0883f224905260948345038206ec0a480510142014ca8c841b06fa05d419081b1036e040c2bb85810296100c25c91ff113651941ab44b9838222bc45d889d118622cc2f783f91ae1106e09481490142546402883450382106c0a1814b0972001c127817e8973474c1d7441b81420d140e081b1020651940a5817f23fe0ebe44d83578416227a0bfc89d041622820a5c8a71152001a0a4c129068a07040dd81c31a7200d452e91dd14be082ca8c8a608253070409481bd038629640a58051158e02540bf8897112a0524a988acc829706f40e08129112e22540bf8357044a2b1c314814b06260c645668acb04162b24a96920d107d052e0bf8129037a070444b8895029205fc09481bd03820d5c1128ac70386296444b889503762b341058ac9030a0b441698acb158a07340a5815b19e602d4068818b26fa23c42a9839e86af070c0de81c10252296413d8275158e2b241058acd02fe06f40e08129112e22540a44129875e04a40658356875f04a406b817f02e605bc06584b90376))))) (q (q (q (ReplayFast.packedGroup 6 0x244c1b6836505ee007c1bb8401045a1f1452b85288ef700f43bd4a5786ee0d94128890f039607140e3818f047a29ec576804316b11f161bb836504a200f41b982b9121e31ac6608cc5150e0abc3e2491386da0d9417b801f0a1e1984540477b8ef63242330c1c70396198445dd42100b122be26392d691431ef499c46618cc2004c38bcc4d0c8e3162030c061284216cc2d4872f086d12f60258a5c8973072c0e381c914c62acc0238a5680c301844898d2880c3018400d801527aa3122030c90f06da0ddc25c803f097a01840c782271205018603086a906ca0db41b9837714c112f603081cb038a0ddc1b284bd190e4e2c128807c897b01843238a85121e191c25e84d11a5912f603085e7080a10e492a93d289730184457890f06e60db41bb8365097230ec9e493cb18a610e492c8c5a89731aa401e92370a1e12f2030c1cb038e12e438b806111423112030c8bb0e2e0dcc0e581c706da0ddc1b2942100c2315461e8c5b2612317a45dc7170396071c0e480b52842018462a80df0962072c0e38061262e317a38bc717082610646b947178972072c0e287170dbe1b543df90f7117633441fd843919b24f5c04148bb838a071c53c80d10c8e22ec0aa4a79a79610e41fd8d689207240c53c4a63838e07245318ab89507327c3238c988e2f1c5ca1086d521ee00043798a831ae60884106930700ca29e2541d4210dbe1efc1fd83fd0872143c3e6801f04660b9c8aa4a6194c2331238bc7171909298e0e581c915be010c53147178dbe1efc1fe850f191a007c110871694d308846464903839607140e3890315ea010c5414903839607140e3804b008e29a225cc903284212e4a7087bf038a071c54c8413297e146c5fe821b19e92a660e381c91ae633c49dc93b5281912e6a1081c7097232746b9815f0832088458544b9a9c21efc098836d06ca52fc28784b89207072c0e389032842018462a86d521ee084411986df0f7e072c0e38061038a2a6461d808308724a9462f4a99921e51a428d8c5892070b9c481801e9523072c0e286df22aa1efc11983ff0872020a53cc1cb038a071c5b08aeb008a29e2546c06b22a92a2e0e581c715522f640218b349513086c97e8ae48e871d0c3da4a87847e336a542d3c918ed2a0601e84bd187529fe110924693fb0bbc4fe4a7d847a254a538c21b04191bf637e807094db07140e3852d02a9243e01e890f194d29863238cd49227191c6a5490f8c8e32c2485c6471ab11d663ac81e0920f102c59549038b4216a4098852e91f3111ca7147df839633946168d07047a23e228ec7df0a3a34723efc1e903da33ea01ec03d003e07140e3836d06ca1f7c17b48f98112086c54847818f020ac23e2c1cb038a1f1247aca73153a012c55547cd839607140e387cd154623d45e88043162923d60328069174d23c628783fd07fe10e43e6482580321b7a3afc82522a5075e00d81d6807b00f4296875e9193105469e475f8ebe00f405b88bb915e34bc626850f038a071c0a982e7249634f201ec03d115f5084397403d8ebe34d40e281c9189a22bc69480d1002a22ec696803d185a0efc8e684cb021500f63af8d2d002a34d406881cb038a072408584cb29aa4734672874b076e086c01e48bb8ebe22bc6948d3501a24f42457c75f189a22ec45748c38962439a45dc2211a7922be3af8c4d0e1a179c1c1836d038e0ddc0e48227115e02cc8d248af8ebe33140e38c9902be23342de4257990234442d081cb038a16cc1bb83651ac6095c23b82470f892286a108060912f005c92a475f8c8e225c618875f038a0724084810b054e132c2708d1911423562454c2a5295d22860e581c9006a00dc0f183b72425227626591cc912f225c3afc003231e1d7a44bc647038a071c0e4810902160a9c26584e10cbe34646ac889d112e469464f48978c8e002c44b489d9ab200742d785b307da352c1df921303c607b42ef8d78912f4954a1584392796321a364c6c91625185e2d081cb038a16cc238861700f91f360e581c50f9a225c44e804b14f201ac548489d839607140e38a6d00d629a244bc1c5038e011c033804515d51f3644980450f99224e0e581c71532012c53848618816457a41fc24324c120ae9558825a1e24afa3efc0b702a91f360e281c7162e019457b47c597c22a840338b6e8f0f321c3238c768e1b0d942d0836d0b521c323bdcc7118ee31ac87a8c668ec34f646b4475f8b420db42d48365016e1c323adc18f038a2eac5c7474997ca083238cc23d27891c5e17393308e1b0bdca08403da6b200f237fc2331825198667a864719c9183606f829109622f2a2cacc310c8e30b22c7d3d31ab114a668386471a3114760f981ed19bd130e0aa82f6897b31346208c4505de51a225cc2f7003d106e0e581c500f9100e11f8443259d0f2e09084bf01bd0f261c5928f079e16d21c5c4bd098616d21adc55903150d66281929686af13ec871435184fe02c214ecef11df2110c777425589f215442da420586c247120fcc345021a06ca0ddc56d0d7a09bc2fd91ac836304340da412b85b60354095414f857a0a1c14e414989e6009c2e3870d012104a62da846f0a164ada081c3f90a6a1e4407cc7ed0a4101b609482d5028604a408181bf037a2324463806d01f2001a09dc3a3079103e607c83432a4d01b60df8103037a04a40e18a69005a) (ReplayFast.packedGroup 6 0xc3425882910a62131432686a11ef225c442480c709e646c49c9475b8aa6058c466855112e6153c4af85b900be151c5a082910b4a000c2f4896f098a1b3c326875b0c821f348b18419082a3d8c810815f243e3fb417381588f9b1f344b985e912de25b42dc83f912c6184434747cd9d36191c73f47c584361e568138413206d058e2dc85470f2a1f1432684c50aa2154c29882a505b6058c47588e911220c2c35088492362503a0b1c4c5054a0b643e286cf0c9a15442a7855300be169429883090f9a1dec0258a1502c624dc2df85c30c8a284a3e6ca1700961dea3e2c4c50d9e19342a8854f0aa61694298878706121f1450b8a51009617b452586450b7e1f3418782a506c20aec16d82f7118204c427b816b23de19ca3e6c5470b72490a3e2c54f0aa2154c3c38309098a1b3c32685b90a8e169429885ef0bd6285450986450b7e058c3cac30f2485058e15282bb05b622b427b81628f0f23ac2f788da8ef73a8c3b0c6471d091d6e2d2859908360e7c2aa86508e2f328c0b4895902621c5619f91c887b7135c9c783b30a0e0f6c10189270cae19a41d985091136141c4b882cf07b60ed49c784e50b3616ac00182d10e2a039c08583450e2e21ac011872f82321c8c41d940e8e2f000c03b81b7015e02ac1b58bb705491c5615c83470cc51c362df806d185233740f68c248def0b342e186728daf09bc04846bb8346042a330c0b3023a042a30bc5590642061a2f2c49107be0e6a2d7c6d7041d0f761ee803882ff160403b84972a0206dc1b18345015e307c24b80af015a16bc24b80ad016602bc08e847708e217942d984bd01be136c670414b82fe052c33a89e282ff16d40bf820b0cea25c22d7c11d016616bc0be84c501bd16d644f8675132116ce2c7840700a6037a2d7c11d09b2055c1eb94f3170111862f384608b5345140ee45a18926127c54f418593d227ac2de401f803e06121c5c01f0715095600f82548b2b007ca7e43c9803e0f222c7c01f29f514a600f8b7c8253007c09444bd803e53e225cc01f171511e600f94ee88d3007c234445f803e2c9a20dc01f27e10eb600f93a886fb007c9ba4377803e4da21b6c01f15e1033600f80cc86cb007c69f4257803e34c2103c01f1a3d072e00f8d128393007c67741c7803e47aa0e2c01f0f29055e00f85b480c30df400fc1c7039622ec00f403d8dee2b8200fc03d003e16a42d98432803f095c03082e70a5a007a030c6610dba1da438b815700c2198448786df0f56095c3c5843917e9055ea098d7e80c300f42d985a90866198436e8769038a071c12b82070a1e055c17387170a52095c3c58717039607149e3845f0cc21b743b4820f14d2198436e876922aa083c12182211b1100f61b6878700c21984487803d18a6316426883652756315201ec06106da095c354803d0b5e16842d9942108e2240c1bb806709c6243c48181c901d6072c0e388f480c3095c33081c5038e0e84103850f02ae0b9c20d8479097245541b294211206198448786df0f7e1b743b4823300ca01ac3e681c901d6191c0e281c704ae0e84103850f02ae0b9c1078d2f00c2072c0e383fb009629cc1d6839a8973198436e8769038a071c12b83a1040e143c0ab82e722a6312a23cc479083507260e581c914c612f425c44798742081c28781c5038e095c0ab82e70cc2455411e8d1888371e1c1b6c1c5038e095c1b681cb00fa08cc0ab82e70cc245521b6c3650cc2143c103836d05ce1b7c3df870d0cc22a446b44377838e2a2c4498047008a2c321b9c2b922e50db61d0825700c216840e581c5038e16cc0a9800300fe11bc30b923086cb1aa412b42078b1e081c696858f1216081e265890f0e2a03ac39782070b4216cc1bb836504a2106c23a83b4840f072403081cb0d7619841b981c5038e0ddc1b284792842093c3ad820700b20db453b8b4d15d22d2c36f80430f7e30ec03485948e5f243c07680eb04ae00f41b981c506ca0ae42968b908e2b132c38a875b28420ddc1b2824f0e5d1d6e95d80608e5f072403081cb0d760dcc0e38377040e01641b68ab114b62b6456d919300864ec238ac1cb038a01fc21c93c90cc21b7c3df872e8b2b0ffc62a458f8b1e095c38a80610396243c0e486bb0ec21dec2ca875b022a29b405a8a828ef701840e381cb23f631323add3c90ec231dc04481cb03921d6c12b476180c2071c0e591fb2792072435d82570262243c3238a6d0b2a321c62c8cd3011204543adc52d14cd1c5633081cb038a1c5436f87bf00fe10e4397c72f0c8e0ffc6b4472f87fe34ba38ac7151506018412b80b50392071c8d247158b1e1e1c0e4806103961aeca10871505ce1cbc3ad47158cc2243c36887150b2a045407987610dbe1efc54683fe8eb7198436f87bf28420ddc1b2801f0e1a35a462c824f11e11c363238d2f189a23241fe4529a826357a28ec44507f50db628e8c35184e07ac61542578e1a00f41b983650572243c2d785a10b660ddc1b6825104ae0e84271841b0ef611dc3e2875b0896360c3238d4086db00f41b9836d06ee0d948b98bbb27922c9212bc70d121e095c9e48d2d1ac6344487a8ccc84af0ddc1b2825106da243c03081c703961c348fd86610392244c3bd852904ae1aec11389030fbe063c6608a871825095e01e837306ca0ae44878d2d2782095a294c77b00c2071c0e5870d23f6)) (q (ReplayFast.packedGroup 6 0x213c4139277047625e412885f90c2618bc4d7444f809223441b1836b05bb0bdc09882dc808b211c21385470a9e05cc298855b03ca079c0f581cd14ce25cc466895f12da1afc18381bf17ce0d04227836b05ee04c4350884d109e1ccc93b816b047601144a9827510d5113e18386bf0b4a14c41a08a6d0bf229cc4b786130c22254c4b1823d0476158423e83f924ee1f442274a738bf20c1c3178823a3da208a536c64104a225bc4a98487047e485a533c3110456016c52ec27b0451156e2dc894d11960c1c2ad8a5d14ce0c4434786a10682213417b8733026205aa533c05f1d09297601f821b14b708ac4934847884e151c47a455b852e156a3b0c47d07f2113a396c27104a1156e4a688cb14c6211c09882ef007e086c498892706220bdc1b1822685bb01244cf89b3061a14c455287ff12aa21341158733007e05aa0b9c17305ba156c14b90508ab7012429889b311a20c34350884d0e6605ac01f821b04562552291c3110d29109e024865885bb05cc024813120a20a5c17788d11332057c32c85b90a9e151c347834105ee0c4402f8e7682e705cc7a486471e9905ce0248003098a038a024ca5b0ab6087439681730a4615242dc93ff061e1a9434783410092194416e8061084e29743b0842702e6148c2dc93ff061e1a94024865105ba1524347834100c21cb452d855b043a297417b8131054a02ec1738059012e09fc0508a63039e299c534c64720a1299e0f4948f1b5d298e4a6882f119529768378ea300b2025c13a827f01423c9c714823d03d224a252dc72d0a4616e49ff830f0d4a012432882dd0a921a3c1a0806102e6109c4788a5d1cd2016404b903d050609d452d8ee294bb191c478872d0a4616e49ff830f0d4a012432882dd0a921a3c1a0806102e6109c7308059012e406c14182751db6296e11e93368e5b156c110821b0e5923c6a64900a8e5b406c38bc6472079156e21386a512e605cc466830d0a4615244b680490ca20b7429880030b724ffc34786d3061e0d0442682a505ee1ccc05d871702a9148e0b986a5084e01241cf855b0e5a23c44af895914b6148c2928a5d14c20bbc7f884131ff1298684084132125297620c841520f60bbc7f64a5b884e1a94478897302e62334186872d12b201244b3895f0b72017c32882dd0b4a168c29886910da6212442687ad0e6605ac0b6813313d602ec05f88f30bd21b3c44d896f0c8a1904537812f01fe1744308801d12d6256c4b1890f87460f1a478c72d084e1a940b9805f0092156c1cf890f11d6285c4f2804b11e2148c52bc21d1227398c2088e6691e327ac29288f0921f1cb448989d302e6236c29880490d4a109c02f855b121e0c2c2d285250da621343998a5b0bd6284c110816d01761b3c320861314ad296e478813312124e244f586e310f601d452bc20b130527ae1778e849227109c352817300be01242ad839f0bde148c3e2877a921f16e434847878bde20ba396c30f084e1a9402481730ab61694346852505ee0d8c19f833d0e5a25cc466897511e6254c3698843235206442fc85fd0c8225ba396c30f0d4a01240b9855b0a4a0bdc19e8363064a464429180030ca20b7415280df084e017c1cf85a50e5a08843e288db142e26ec4c181bf06121ffc37186bf04ba213c43d927701620afc01689368e5b0c3c352804902e6156c29282f7067e0d8c192868d0ca20b7415280bb084e017c2d285310ef61e1c184816d0e5a1ccc8d4884d121e1b4c50b490f8bda17bc5258a55124619042b885f922d905ce35280490ca20b742dc83190a9a0a940b988f505ee0d0434748f58b721a52478c8bb1fad232646f838711b522ee10d821d1cb9224e01981fe8fbf104472447cd92ce012c5054795941602fc45646e3808601144af4427884e15542ac87cc884f0c5c024865105ba0a94449850f084e528c1154427a34223240df88bb00920c5c32882dd054a000c2ab80df0816224c05d87df04260a442d285a30b3214c42dc827b04e209e4115928f084e23d448988f1007204b49b586e31466292c48786c3091e11bc3ad87950c39244e371888c91e301243ef83170ca20b7415280bb112622ec464827b04e209e411588f5037e102c10986e300924a3c14885a50a6228cc52586c3091e1d6c51e88f1121f264c52585b90c3e289c04080690bfe3ba4788890b80362e9247ad28f037e14c42dc88471466292c44689930d86123c3ad8a3d120623d430f8a27010201a42ff8f2e920725344468a4b140200e42ee80270b8a38b247ac5a511e305841ab48c98aae22ec47388eb0d7e012446f83170ca20b7415288930a1e02ec298822b00aa218c0e1848f0eb623842dc865b0d1d22ee13e91a09127224c45d85570a92238a45dc3170092194416e82a5045605f43894893862e012432882dd054a02ec0ae8893148a15243e648938dc61f7e01f822a8f2b196c51e475b8abe129c27394290fe901260b1875b007e08ac024475b8f2a154c2a7875b0f9b1c4c115479d8ac211f408147958aa6153c3bd871380b62f5c02f41638b4a166420d404982c6154c466854f12be0114435875b0a8e25b402f80030092104c1fc905d12c64e144a9823d1e1e01dc4798155026a3fc2024c5b91682153c3ad816312be1e542a988cd009212c414890ad03b21d2c389879d072616e42a88b410eb6154c0b188cd12e6) (q (ReplayFast.packedGroup 6 0x6d25a8c473063a016a5a7c4870c6107de2b381f68daf123c36b4b4b969640c41108e649697087410d8e968fa30b1c3e840c381862d0624682c70b4d0e6620585ef070e0e647464b35a6763bca3fdc1f30ff64a02598c42506d92c9e221823f22952c966f186471bd52c5e283849302ad2c560ed8978959b2ae4566885e8d63231444d88950d7a0ccc358830304ca06f48d54b1384da09944b74b0d930a288c2fe8a28961716e42048a21158e4e1a1d7c003075d2c1600181090afa0432580c9bd03b62612546ca8d11492bfe26e83b495fb216c39f93bc95f7184c1284af998c2068257bc035094200ea57ac029157225fc25185ff13f52bce458802913d92bc644f802310d92bbe83a81f3201d2bb6034829c95d716e431b861a95d321a401a893b113224bc001810911de01fc07480671b412b8624b849315bf21a456dc02512652b6649b894710d2017449380470bda367256bc2971bd92b566ea8dc703d63722569c1f31f452b464f684a110fd2b3e66b81e903e6413a566c02711552b2e79d81ed1e852b262058213039a011c2f7805d1cd92b1e4e289ad050e276a562c1eb1bd12b0e6ff83bd1c012b060f58df3077a37d255fc1eb1b6d2af66f38d611bc92aee5578de29573008c0148876956f15ec3474ab195622acc5574ab5956637fc70083bd1c0d2ace9bc83c3078a41e2558cde320260f0c80c4aaf9be207ac7034aab925207344a94aa992c60e8c4b54aa19542270c07489149547000c08483b10736229445588ad116a22dc4588895070e0e8c0778fb4954303ac07688fe953b3ed47df83c51b9d2a6646c88e107462372548c0c3017a237a546c89903b6227a545c95300a2233a543c19d150b53143574a838d8609b493c4a818ad615c451f40d581aa0a9253dc21d259d29e6367820504a11cae28d82ef0e5529d60f4800d221929ce10d8013263929b62eb820294bb12242a0808f0d4247f438249b3808a016c0b7852e91eb080c022802d05be048c100815704f2211e248805c9047080c495480fa92e42123f4c0c5018622423efc5b90846101424b805a85bb0b744aa477b85b653aa38bc00313b604d4480462d8932126c2ec459f9e763cfc6da8f43078a07b4499455987de151c2ac8de51bce0ef42a845598a8e07b480283c50aa327fc2e189fa8a8f251c4a585c1126514c601b88bf115622642e38ded004e217a291d1a10452130618f865283f328941d189fe82c707e40db40458a621fa402284c10a46058c80d45238fd214c426080450e2e058e0b185230b721fa45a0854f008a08844af8419082a4082298c7e90a9e058c291855300be011473086471cd1148e3f485530a9e299a0b1c5b90fd215443bd40499e8a088472140458a46058c02280490b7215542a58551108e267c203839f045625541118a568a47058c02485230c5a267a291c04902c6151a213cb3102d1058e024880f02c6211c2dc852302c6211c2134163808a08740b18297009208ac9ee855912e617a44b785310cb24f742dc8b410b3e0e143ef459f8456154c46685b916824f742d2859f0dc621ac1418a750c8a300c3efc4c51045167e74484c71c9914c6022822b043a4f740b182970ab225cc14a80490a62298432c85530b3e23322acc0450092000c2dc854b0aa21564203839f01c6208c53087de9047393420c8f6282c7011402480030b72297441181630aaa152c2a88559108e101c071822b1eae087416e48239046011402488f5108e08ac10e895491eb01244cf8547808a26cc2f485ef135e255413e8229062223d42a3865894bb01144118a5d043a4f7498c84c1073d2986111841527b9297641185b9108e109c291c5470aa6017c02d827b0a4608a2423c55900be016c18f8a5c90470124407c5550c590b764b380c51199058e024862d009216e40b182dd00b6017c13d8229062219643bdc5470d290b7602485530cb1058e0b180bb008a01242d285990b72196420d91f720f639fc10e841927b9058e02486590b722d040b184c51ead058e0b185470962011426285b91ea6087416e455b8036440216ec69500360b9c10792152201011602480450aa6547a022c049008a1a9432c40458ab61a9402480450a9e151c47a82dd12aa017c10d877a85bb16e4188868f06820b723f4c6a5084d011600180490fd2037435280450b4a16642dc86591682153c2a3841b101e017c13c82290622490a407c62f052e208a3f4c6a5008a01242d285990b721fa432c84c508362d042a7880f10473da47bc8e530436104c9ee480f85be017c02d82790fe700b40ff47e9808a0b7c2d180bb052e04bc01686a5009216942cc85b90cb2106c5a0854f00b618be742821b14c24f722adc045009214c4468855b0d4a23ac3f485bf0ba6175447488d909e618ba3f4c0450ab61a94024828104020b8432947d18186046a317c2c90fe518b62a786588ab7012446886a511d60c1c47380450a6219642a788db0ab6121c1af836b06d208042df88230c5a1fa42fc8251119d156e47388db090e012446886a511d60c1c02285310b72196432986a10a8e0b8442586950d1e0d041bb806100be2334139821b119e203c73b40458d4a0112227c31f02e709f41144045809205cc213854f0a8e211c02289b311a224ac18681bf03ca079c0f5844f009226cc35f85310b721a3c35083411096) (ReplayFast.packedGroup 6 0x19ec0018359008a055c32480e30d6a157407080bb0b7218f423383f307d6244c4d389b5133623ec35e81bd0ffa267c216846327050fce022815708ce16e41cf91b526360fcc9c18363023a07241b94913808a055c23386b50c9215741f58c9b269615e42ba8463085a19ac2fc83210cf61d7422785b90c8a1a5c1b1828311aa2ebc17b803901ce04c45c98c9d0f86327c644896d141e221c48989f8993f27c45428966993b215439c86ab124a26549cf888e991314cc3e187ed0a3e129c4b58a0d13ea2214489c1cd008e244c4014b93929e24fc4a18bc7128a23bc4948337094e1d02582c9b5134623ec574897895572aac0e688f312ea258c574c335172507d663881f5008a2b7e33c86b502ad2a160e68bce83eb31c40fa8679150a19ac0898045000616e40ab864504ee327c46a4a9b95722afa542c04509fa055c2bc8c9a8f6302f405f89a68d63044c56f8ae883eb31c402286b10a1629bc0ab84df03e91ac6638867b0eba113c451889b11320734358827705061ec401a8899008a19ac54686791bc2055c8db8acc8d6331c4451867b0eba2264162844f008a190c2fc8a85153619ac452867902ae15e42be86b111612a6e462865f193a15a445b4a8598e21ec4527c045160a217633c81568f63197c0fa475d850208020fac66b089e19ec02286790c92055c2ae8c9d01ce1914141827703ea21bc4d589a7136a228c4bc84e715360cdc47d939f17261cec4d187e70aea134c25389ac83eb191413b82810506096c073804502ae157422781f512ea253c4ca888f118a0c0c0e682c503862a6c03e8925066a4e7c032873718de49e20fac6bd0c8a0a04141825b01ce01140ab855d054e113c42e8aab12a6262c494898910da227c18184e7058a070c54d812f11ee007401c8339076e0d745278a850f621d740d084d503ea019c89e485d8d7a1914141825b01ce01140ab855d089e0cdc6518a9b025e00740368ca5058a2a146538303039a322493b875d10ba07d411f916c994f23cc9cf886a994b0a04141836b04b6249c652886911de1cf403286e70122022c244803f008624dc9be88ca994b0a0c1408869273e23ba651c003008a055c2dc8c9f82164db431e4c9d8cf629bc15c88d51146231444d832506860d1432182010d7a0c0c44f88950bf2226412e81bd22da0b148d54c9b8b724e0c31e4bcf99322af41e283bf205d1f46132825f179d13c627887d09933379481281ed20092afe6e08abf1b6932461c3853b0c0d32366c78d9b03d636423fec4850a761ff2644c6bd066e293a643c6bd23592b7627784f515b9321635e83370ad21e4a640c039025d0a6624284ef0a761ff414c879298ff0ef46e64c7b98ee2bbc6fe4c7783d207ac7174bc5a70e2acc5678bc498eb4044323902298e345bc31e4bcd9d3a08747334bc98d7a0cb49a69504978f2f1c29a853b17992f1e5e48533178d31b60e6829a96e71af45b94c6b851244e2634c4050a4e2c5a633c59d0b56138a598c5e71661319633b949498c705bc06e462b84ce18aa630c05b24c6017262fc6cf0971181e278860698bb0f340ab4c5b8926128403f4c59a36a064c24d841a98ab115c20245e587660ec42f28c3096bb160403d8b5c98a7078c8864c51823a0422627c3b726b904f60df81bd02792dd62a7815696b7125c5ad41838bc62a7c0c186228c53171c2798b750c52482a626c2af05de43fa625c0b31ba531262258b28988f494c9269256988b311400c8015001e3632622cc451b7600247244c458022002c6ca47c78b561f1a620c7a90f7a480261ec18d09960442581c2fb050e2c0c3c282f098770994181835c9873142428285ab0b4646d42174c3584ce151431544b9861e12e24a4c6bf08fa2522351c575053f12440ab40c58d46031414f4c318af2095a616cb2d25ae303411784f90a9e15e42f281569857140ca784c2786be0dac1274c2587062b8a341c683097e49021c5d2bb25960f442bc838a96b701e45ad4c0784fe02a25fec38317fa124421685250aaa2dea5fec6b30bc62a7c9c1863926351bc633d82b50cd10e2e1cd91b509220e2a015c6f100552fe65fc83bd26212fe69538ff497d704745f3c03b006a12841f54be58832088c5d24be182aa2d7c0ac4105882204125ecd34701bd2f5e27f80de97a3460c7864b53869a2d4a349c617030e15343494bcb8ad21aba402c805065615ac075871d0e6e06725ddc0fd03712eae14082d300c118ae90e80430c552e9e35990ea974347f436942b3857e076c1594b97891a2cf20fbc47f03ed2e5603b8a8e8edb170c3b686f6972715c40358601298d2be638f806b066a2be25c8c4812645114624085ff0e3e458422845638ac60ccc35792c10ce505ae2a2830d02d52e3e198856f03412e2e19d83769713123427a8025058e02f43334b87a74a459436b4b858bba176413982e100c1121e35e85fd090e47825c1c1bf0a8a4d3c3ff47fd89de0e1c3fe4b7d8642541a5bbc5c12422206a5bac2c90ce52dce2b491e096df1a040ab4b6d8656067a5b3c3a309a922ee45d8e5b04423f5a59ec06504c2024259ccb67167a2cdc2998b38967b14d429d8b3c96cf14fc2a18539180d2d9607482c102312d8e253855f282d2c6e099856b16352d86171850b02592c1e58387ad078d2d7e19f81b896b33ac478484b51e292d5607e8b538b06)))) (q (q (ReplayFast.packedGroup 6 0x248c5a5804b0bde0ef475344b3890a06f454086ed12ea29542f7879089130edc1d983bb09d22d2c4b5444d8a82150c47543599212286449b899f12be06f45408339058a0994643412b8cc6000c335867b0b721a4419d82b90216142c1db839b0d1e01141b582f702621aa4295814d02ae11ec31c8ba714ce09d4139805d007244fc05d812b10f624dc0138cda82570edc01c812b0286240c642882f1502218c47085410d7e32bc34d41438832295c646802710d504ae4a689270bde298a072c4170d660d6495b86790cf604ac1d9839f0d4e192c2598143174e09cc01c844d0d16122466a80e51416242443d8a19141e13bc24685330dd9122649b893f14ee2f1c4a1894f090a14f2226d2b702862e9c139825b0d660e7c244844d19aa121449f8a771286253c29d853d89de2dca259c6b30b7201841a19329174d122635992b704b6050c5d380e504e611320a1c639028511364848a0d1432274c49b899f037a15ac5e4441782560ecc1cf8003008a122420b86b50d6e197432b865105a23324353868905720a9408586610176048406a8157167211ec22689f110ee27d44ff89f903861b043ad444d8006056c5fc88c90e2e04dc0998918882f0ecc1ac8417096628ac4888a0b10ce28d4274856b26ca039437688590c7a125420787cf089a286a259c38709de12cc4848a0d10f628640de8878882f43741de90c881cb12141c38a2b110624445178a3509d2070c2b5936516e6216420b882701c9122685a83998c8e420a1acc9e913e221dc48289f5140614ec0e184890ad6139c1ac412b87660e7c0018045022245cc33586690d6a1adc33c815708f60e6409589e913e221dc4dc890513ea27ec29d81c301de15ac27386c31f763f347e58fa51f321c2400d85ed0e310e6633d800302221d7424a803916c22a8a095c47b0cf60e7c25288cf025608ac02d831d00c209e401c8e151c3e35b4715412b8cf60e7c001805d073214f401b80390256080432c836b0d0e1a240ad9508919f00741018b61159a2b8444c4399873e0e6405d8a6f006e14f61018abd18f62b621ccc67b0a7a2d841cc803904b6080229ec003006e037c6e2439980ba19ec0018a6f16c2038c01c864b0546080429e827300fa096435482f7119e21ac441888d10f6218c0258398919f336c66e88cd23ce233c47388eb118e17ac023806514b9337631586e312b223cc0998e5e99b7285c4af8c3511b5336644485c11115335e36186c1149133565e78cd503e607a482d4cd599a2384a669c5b908ee4f6c12c4aa38072000c0888aa30d622a8465644638696118a668cac11579296652c8ef2999b15dc19f8151036d332e2ff8069170e331677c81e91dd133062ff80691d7511461d1845094ef06f40e18a76997b00a42e28cb79aca389a658cd9b02be377a657d1fd11f932b65668ad495973c2c0688f1c957f36946fe844b1be924b655f892d159532ae4738a9911b2233c46e85ff0b8a4332654c0651e59329e4e289c1194b14cc3ad4ca3831a132c55080ef1149322647688cf15d22372642c923105e231a638c6471fbd30262b887fc8f231afc24285410f2247f434d48fd838613a447e4b938a9215cc0ab4a658a0e0faa52fc969054929663238eea905320a45328a5900d6297a59fc6471f4d2cee843902d218a3dbca0290628ef315242ba8778966f00a4553cc991c2607ac6f94197832e13dc08bcd7b022d1dbea6c876f03252a7671982211dcd28463429230940b126c98a49f7877e110c99e49f38c8e3e824e8cfa10c8e3e6a4dbd30d25e64012416c5c5105926a604a94068ddf0abc37749a184e60d0c128499d84fa05824c0c677295225dea52866892d305bc02c495d89c219a24a8d1470d4b43c489944338d4a10ca2f2c3d10bc90e563798797009e0e540ae93de92830d249b7492d83d207cc7a7491390ae1f9c26a410f821e043405b81b691fb12343c8444d874611fc226487d87462a7243cc48d16e514f643c887d0a7a14fc59d487d90f22cdc2a28c0890f314ec2a08543167d219e2428489154d0bce17986908d570e041c1807708e1119e03a934088c70cf434843c58cf2050e233855d02860dfc324928507020fac1e28383272a192c9cd85b70d6a1a2c9c086450c7a4e0c9b6825b050617e42bc803911fa1aac23189f28d5700e42db89130d5625740c28935130221e450289f706060b140e1848909ce3212355c4ef10ce1aac242848d10f9244e29d85331421219e1bf838112a22a144bb46ab8d7a1aac376885b10ce1ba60e186e891fb26744d489a1136e23f427784850a761bb21e2c679078a119e3528156878b050c1bf8679250a0e041f583c508ce00e21e2c14307060dfc9ca864912d24a14489864b070227445c9892d078a2af2496c55d06fe24b449cc6471c2124b61bf838103e60f0c4a0892d1272350c6a282970ff92e4e32390b092d319e4942891302860e041bf83eb0c964e6c5c989690c8a0a0c01c8bce92d32e4c4b481cd13520e1c4d0496992d20e1c4b04b9392820e1c49c43c586fe0e041e183c5203d2ad600d943e93a30dfc1c08ab49227050c1c0837f0cf20fac4e8864504fa09dc4ae820b1301119e141864488c70dfc1c08969150a25021f9cc7b179d0d6635e91e08287192c638867b008a000c0fa83590c92055c07086b507e615f40a1866a87e7) (q (ReplayFast.packedGroup 6 0x2d8406b803f003a28d4045888f005e2df4501890f143119561458c78825706f435e936510b646a439f812b05fe01ac30081831dd23be4783899912620a540f28543852649e217fc979125219541368265131e113c4a9418380d618045b682ef1e0d04ae4ea89a31276261412f950481eb031434586630c9619ec33582b901ce04ac07a81bd15020bfc2a186bd06724d9442d91a90e7e0684031818304a63224582832100c2096c32a8ae913aa541449d465592fa5414494454393ce26d4476894f06560bec19082c50b0e113c2ca85428b0f28a40de8a9f149a2a0c39b81a100c601ac129899485ff03d406286630cf60bfc4f388ed0642018413c82730a8725d4105899485ff2a04335867b0572039c244833926ca04c442d873f0342018c8ee8c890c2e19840e5c677040503d633180c50c9619ec33580031202245449288c7121a23ec196856906421abc03091a901ea23bc13c82730caa23ca07ac25b0d7a0cb4a8281c30e1a03d44328283123904ae001866b0cc619ec15c810b01ce0314345864b02ba04ac0e585870ad20bfc2a18901065a1abc42c86e70d361e1632480e28a870ce49b2813310b6275439f8ae9034225f4031818304a50bfe07385870ad204ac001810b076a198c335848912020bfc19686af10aa21648b486e70d3602ec33081690a8614fc48491c712211a6e486913f14d6007401788ef10ca01fc241826b0306094c048806911ed072e0628663147e24940e5858989ce15b63248a3483971a2c4f3813306560bfc33586630cf60ae40738a3f0ad6067439c878505e21cec3f3864709a504ae0958a3f124a279c5148a030ad60cac09983a309d2067426a87e70e7504ae2b685870256273c0e589048b0f24544ec81cb82661222095c00309d204ac480890d065a0e8c48986ae825713a424493650266215c4ea87e716cd0316331867b0cd6011400185b90d221a3c19d82b901ce042c285812b0d460ed4062814d039615b42c38589140228f44918a2709d20e8c48993648b0f231c470856d153223649b284e9122505360a695368adb161c2b64589818a01142dc868f0cc6000c335867b0d220cec15c810b0a1604ac35183b502ba15140e588790adb16242b4856d0d3627d243cc6630b721a44347866b0676000c33d82b90216142c09580450d460ed40ae81cb0a8a06fc06286bd01ce21e49b28ba110a921e648a890d0f1e24120e5c0450d4612640e5852b0a4e0bdc5a3836b061e21e453283970cb121e624c80450ba22a7c12893e3085a02141cb92d71759031602285b90d1e198c001866b0cf61a4419d82b90216142c09586a3076a039c51f892514aa28a42b581bd0d7e21e417b8b4706d60be4187831312ea26d447685450f1e280c24c8893129e0b140e68903018a28d41cb94a914c9240e2f58a4d0ba24c6a3c7c4e9074611fc3c748798d7e01143518a290a5605340e5815711da280c23d854509d20e8c3c7d2890f1d04ae33586630cf616e4348833b0572039c347853d02560dac17b8131029a219c43c848912ea23b45528a5490cf242450c848995020ce4543412b825617e42dc86630cf61a44347866b067614f400182b90216142c02284b904a2219c38c857502ae2c5c9f684970cee1222259c5ed0bde292a244c39b040200e446484890bfa286425989b4891312244c148c9928e27ec4b78a85135d1c6658693510c0217fc526469b943e243451484e90dd912ce4a7897514aa2b244474489925225e44a9886d1592264a1facf2f1c82106478843f390ca223c5748ad086b3021c24b84a115a224145018ae912fd04ae33185b90d2219ac19d867b0572039c347853d02561224001810b0a160d64a5483f507e60bdc1b587190c8a1254251807f03050fce02281310a5605340ab85a127da0e6c1f98c4287eb000c19d82b902160e7c32c830f18be035417b866102620fd41f9435986b20e7c1cd86630b721a44335833b0cf60ae4073868f0a7a1224001810b0a160114a5484c7264a44fc5cd83e1005e11340ab855d0aea14ac03f82f704a60be464e91fd0d3e23ac4b98a4b111a289c4c9804b0bda01a441b43598cc616e4348866b067619ec15c80e70d1e14f409584890006042c285804529520d6417b81310a5605340ab93ed07e6317c96343f3817619841f7895b14021e1c46c4359808a0c3c189865900be132433083f507de256c50088d9009617bc755412b8cc6000c335867b0b721a4419d82b90216142c073868f025652a41ac83f309132424540869a87e714f41f982f70262053402f844d091212cc43cc8f312462a9446343f3876e0ecc1cd804506d60c3c18982010cb2017c2268c43091212cc33083f311dd219e02285b9040e1904972859d105f1014297412b8cc60d6433b812a8f2313bc2748a2a8e3301145d38a9f049e15d438bc45d02ad0d66331867b0b721a44347866b067614f400182b90216039ca5483588a7b2d1c0a68a6686b30edc1d9839b0b721a3c348835915021a6c29e84e9147a25ac2f790a7078242da34dca19142e0ce40c8885510b647f439f86d3033a236c09895368a7b0114259853b0a82113451980d717350d661db839b11e6248c48a8925121217bc27485691a9a1e42095c6630cd619ec2dc869106760edc1d9812b00c2080464a84b905f20c4402f8359089a122425988f3118e) (ReplayFast.packedGroup 6 0x19ec33444178cf60b0e16a866885531a1c32941a18342245406283410d1a28dc1aa85650d1228f429b82a9147619ec15c89c315420cc445b82b113560c1c15e82368563000c18780d509850aa60d08915018a0d043468a3706aa15943448a3d0a6e0aa44e18aa106620b0c45b82b1046e0be4183830d1356035447042378d7e06f434f8843109e1cdc93b819f04b6018c11b841685631afc0de82db05be26ac4a183070d3e210c427873724ee067c12f826500c6262c40a896a85531a2451e86bf068206f446a82b905a61acc25c825105760b544a189ab131622dc183833504be50720d0c915018a0d043468a3706aa1a2451e82a9138606841584355826204d417b831311c10ac619885650a6e067439c873b23fa1dfc34f835505610aa634488d50cba12e432941a18d1a28dc1a086890662191c7d082a90aca28f429b81a113560c3c17b81310c8e1d020d0ca3d0d7e06f414883070ca61a7c33d8843109e1cdc93b81a104b608d4031841780c2309c4c543598006042c196c12105ff141428582938ef6195a099c4a30c3504ae1498295190d03d619e8c2705ed0396227861c818b000c33586630cf6031407a80e5122a24942b486bd0256244427381330d16240419686af10b619e42ba80450d46055c484847b092e14ec37488648267139c49285690b721a5c48c831506760bdc29984a7057204c428f80e7282a1fba095c0c50c92198a072c0f5018a198c33d866b008a000c07283430572039c085850b05fe04cc1ac857502ae04ac3248a350a5e04c424443598cd6198c33d80c501ea039400183430572042c28582ff0266039c2dc8697062a0bdc09884890ad90bfe1a182b901ce01142dc847b02ae15d434b831505ee007c2ca813109122934247888e826719ac331867b01ca0d0c15c80e7037a03142dc81330d2e0c5417b85950262122451f8a47149a139c29986c316c504ce00186630cd619ec07283430572042c28580e7150206f407a80c5008a1a2c2ba86a302ae1254095852f026212244338a3f13ce293429d84e706561b0c9b0412b88aa115c12940e5818a1a9c54080f5018a198c33d866b000604ac07281330d160cec17b82b900c204c40aa80e70216096c1ac8489148e26544a78335175609fc0ce8a4d00fa223c39c873d04b2019424787ed0dce0fdc0478521007e14cc9fc8a348267039433180c501ea04ac02285b90d2e15d458b83b30cf2055c3518495092e01f412c852d0c92105c33b80f50b721a5c2ba804502ae125423d86a30cc62c5c062867b0cd6000c17f80e702160adc030827911ea54240998a3f13ce29344ba8a19146a23b427386c3163504ce244848713ae04cc46f4487890e1bb429fc4e70f2227d2243c53f0a76236a20bca81037a24c44a78943125224cc49f8947126e0cac274853b090d0bfe24b84950cf623544678201045200e456c40e581ea0314331867b0cd601142dc80e501ce0ae419d86970aea0bfc24a8b6f07890bfe07a8663008a16e4335867b01ca039c15c833b0d2e15d458b83b3064a23540f180c502562a040de864b0bba161424884970c920e6c01c84170a8608a435e9365119246a42fe82fe8b0b198c02285b90d2e15d442e40e58cc6031407a812b0c9619ec33580450b720d64072806300fa125ca548679078a055c2c285750d2d161654081bd06760bdc030813104f612240cd89b5132a29344ba873f058a0cd43618c3a825704ac5d34359950203d406286630cd601142dc83a107662c5c2ba869706760bdc0988489147e265419a819d0e761f9c2c484d481cb198c06280f50256078c54081bd0c9601142dc825906b2101c669868b18d2125c2ee80390c92150c35e833926ca039442d91a90e7e0bfc9cf85fd1111150e1cd8a19140628d4228c38719a90d6654081bd01ea198c062864b0cd6000c2dc84010d2e0cec17b813102aa12244da8995149a0b1419a86c3033a1cfc61d8975066f015c115412b892a19dc1e240f58cc60314325867b0cd6011400185b9076a03d434b858508120c5419d82f7057204c4073810b0a16055c1ac8623010a04ac58281bd150212245148995270e0cd4035819d0e6e1cfc19b894f058a11442278975155631bc61d4451858a28a44ca806b066a16e431187190b0e0a5477443378b72188c19d806104b62e2c5d589750e320c0c64985431dd104ae04285b90c460cec15c80e700c210241da8919122a249448688fb0abe23dc0959387066e18044778b8b175609fc479891d10ca0c0c0e1806903760a4c7744359803e165403f8183953e094a095c90d124a11ec12d85b90c46021447b83370c021abc42c86e7104e04ac4328069198a0242095c28306b2439448e40f58cc60314325866b000616e434580f5064a0d7c1b182b70686188c042812b12022454492890d11f623dc2b486af0c022164413818311de097c5e48c8f047a348a0c1c67b040216fc2e9871f123904ae2dc86230cf62a0409581ff040200742df85d70ba61c64228936510ae216442d87ad104e1cfc0c1898513da288c24587f08307060c4c5897f09d211fc09d418383061c7c4ef4451950228fc514899514062934035845082572a040de85b90c46192c0958a3f13ce28a44da894f132a0bec162825f00d61954a82927706ba1cdc3d9870b16da0684098813301d623b4462861727ee))) (q (ReplayFast.packedGroup 6 0x3a4275819b0abe05242dc80c50d1a4f941a0868901b24fb423d819d0562124424c849b0c5a187c36385370cd2235415c82d309720aec16a8af7046222642a38b08856313ac360855f142e24244c18537037a1acc19a82590e1201ac503419d81d213ac360819b029216e4062868d27ca0d0406c93ed0a6a1acc334825905720b4c16a858515ee0904477893b244624a20cdc0c50d1a0d04344814908f603a40018919148629140de856b0d8213ac1588a0f0a82165c3fa86eb2362456c4d6830f05ee04c40aa819d0336150c19a833100c60b448e9897a856303a4062868d123215ac52181490682124424c849b0d5e4adc24440d982924fb407480c50006039c088810b068e0b54359865d01b20ac42dc93e5068e11ec001868902b61bb437484950926125c12c8cd70bb21bdc031807d13421cb412881a100ba0daca84870b0abe0d3c1958909120a219447988ef0ef7011c39dc02719190d3e29c853511b50cae0de87f50e1246c41a7832b0ce2278a385c91913b6283c4b68b1b11c51ba6376800302b616e49f2847b0912021438584a3093e113c02e86e9123228844fc8887141e25b41d18067008e38ea374c0850d361ba44908909120a243443286c10a6a070c3c746e98dee1ba436089e303f204e4667470b8d36000c0ad85b927ca11ec38584a10e7613ac521892113c626445128a15149204e41fc85ff1ff51cee66b80850006056c39d891914422904443898d270e17fc03387418c8e3ca239dc0850dd22424486891d10ca23dc1fc87398bfe01a4791470b99ae021434d800302b61bdc38586af0dd22424482890d123a23dc29a83f90bfe35d43c746e9837a1ba44ea8a0702720cac29a93608dd306f4374897d130604e4081470b810a290c49089910dd22892376c5b927ca11ec24884990936127431684890dda1bde27584e913fd1bb666b80850d36000c0ad86f7148624843768a248def021434d800302b61abc37b8905121a247443288f70b820e8c0348f168def1bb44ea887f130a288c4f6813900ca170476a46ed8dd225f4436813900ce2de2374c1bd066a01ac3848b790a2a144c78e46af923228844fc8a410d5e2632366ccab11950ac62dc86950562194a06cc0c500060444085865d02921a1c34680d90ca11b1e4918a511402289c52589930d5f170457c469b8ad6159c48640d98b3a011400180d90a5e477c0a940d981b21a2e2d580450b721b1c264460180ca2dc2244c25104a609d403f4359808a1ad45b78668829303140228adf029219a2120cad504820d6211bcca3154222520a4c0e9018a0114001834702920dc415d867b05a60b4416a810b0d6a1acc0ab8251046e0a4c2ef423789ca190c11b8231052600ea118c48918f608c456a824183d22b4a118cc2919ae15b412f823f04821804075892111f624742e1904f052a08c2300ccd7114622fc45e85c30dee413c41e829524ed15b647b80eb113d12261ac84c101d6248447b84891239130645f88bd113e12262e19043047e40321accad51f1a07b47cb423791de226449480eb046e3e6411f8f8c846f2264495894b046e151c149c5010cad08de7d78297032d05260628347008a000c15c810b0d6a19740ab81210a0a0a4a074c0c5008a03a435a814906b2055a0a4c0c5000603a4088810b05aa1acc11b8915068e197451d814913160cd423d86c1037a15b403081ff05f2250c16684890d9a49dc373883d0b0a180451c84c110361a2c62d89f48c03542c9bd888513ea009c59e45858bbe127c2ed456d931615b42c289430c021a2c31d85da8d17161c11e824315dd161e2c381ed03e63b62300c09f00f9162611e824320e9161e77281e91de916161b5898b122a2eac13f8279040628e4442807d12d618b40328a0d00ba17b40238e3e8adb0dac4c593ed054e24542b681e3175609fc101888500fa176403283b71b4a484c6d4456d93164fb448a8943098218ec9928495093627d450f8085073633440358dac8983250c51d8a390bb6170c7178417847e37ea0a4c47b054e08cc12989a104a209d413b806318b601fc4a1825b110a28e44fa8439059a05242798027249e1db211bc0c5000603a408883470d6606844c582370caa0d561aa85871dd50d5611e824320a50ba630b91de846f2454062800301d204441a3810b05aa1acc0d0898b066a198432e8a3b05d22764344868d18be28f451b89ab0a6e0c1c2b28355059208da174c01d08f628ec3608915037a0cac174820b12d64fac4d582c90982018412d80a70d9a22143738b3c8343161412840e9922a031402281a113b2105c35a86b70d660ae44e186690ada03a445b850b16c2055c146858920a61804128898b04863bac32ac09d00f9180682980a70b0a01f44c582431dd5162648a80e9116e1624128898b03b608f411f894324323c1a2c4c0a70b0a262c03e823d0b0f08fc7834585814e094c1398c5b007115b620b80c50d6e0ae44e186b3122a06844ec832b0ada3e3c7cd8fb3047e262c128872d04e609d413b896b1286221451c821d04320afc0f5839c8adb06844ec8417018a1adc15c828d1385150e18c8c0b0549105e33d8417238226aa244c25f04da262c57d8a38882f105c45b867b14761b041b88361122a06844ec832b018a0bec24382d30d66250c128898b04be08c42df85c30b8e28e49bd89f4890f) (q (ReplayFast.packedGroup 6 0x204547859d021e19a433d81cb007204742c987e78cee08023d9c09304de09844c7459380724fb412d82790d9e01642c981c30a6e18fc35f87870b621514369804323fa25ac3c8c95b0ace23f23c3c8cd15322d2a385c25104a61cb413992eb0e49072e334867b01820d342d5859d01022a3c087812f0176072c0d0463f947a25cc3008a008343232c4a6819d861a03120b8c6b301820d342d5859d0006125424d84a3093e1c24040938902622a3c31d86f100c2081c3858669021e067411b812f02e20564343863f128621a449b893b1266232c4a684e9038611340d0470b894612541a686b30e1202042ce865d17761c2a31fc1e30d6603041a687090c7618fc33b85848d3716e44ad818511b22a94500463b89461254040849b093e0e6c2dc840527da2ebc13e82810c76195407587250f06256c0c289ed0d3625fa3c1c02719aa2f3c5608c8d18f6386c7168dfb1c46088c20c84028eff171c5e78777843a38b2392c943124e24ec30089328e17128c24f803703fe161431f470984ee0942376c34d06e20ad412886eb81022a3a374c0470bda20da363c1450d291ac616f86af806e080a350c96f0bd225ca0a4c4a302911a6e023806914ae38fa32ac88510d621fc43b860187462d2a1b3c4eb0b8619cc1b393a481db000c086888510e221a442f80ed0481164e44288711112223443f887310ee21ac43783a30bd60a1c845459190c616c4446456d90e221bc439814f85f6053a2b5c2f112d5109e4dd8a1313a6109c4cf42f192de25b44af89670d8614d43ad41498b72125c0a480750c3d053e193814f050e1ddc3c182f08a8316442c983408a6f26f451189d51346109e3618341864e2c0a0d0c567129104d613781db057e04d20a4c5b9092e54ec30f4135804e20b2077c2ad280503a63b085352579036622e85b90102128c30f40c58da6151421340c1818219ec06c814927da03a406286b70d6619740778537026a06841a0834f84e609421a0c4970926124423d80030b720ac412c93e50d521a1c3468341123a242449189010bd23ec41778f8a868315042b68341069e25f21a0c56b037a2dc4032897f1306264c2748301068115b64ef8601131d15062b581bd10f621dc446887309d20c0444483418a821b0c2f4934f0d41068624482b1034224344c28a230d86098c1a0887f069f0194760823f1d990d064de8985065e06f4043827f15a207fc03084e9003a00b417c88b116ca0b049df41a189120ac423d81a10646128413f81ff0402018400e802d0b7e0be41a0806b12f625fc44f84e902761c945b2434191fe23dc48e8895065e098c2ff81c10582459a191c69b11ee01a443241a18b723b147608ecd0746110c11f8ec712fe1264202413582924fb406c80c1018a1adc359865d01de14dc07485b90682068432a81350072124c24c83e70ada10140cd86af06460d3c34d8ebf03d63b2a34dc06b00ce21b21a7cf9f088a3b02191c87f130a2c040328ec0826b0364060814901d24fb406286b30cba03bc35b853706822bdc53780bb0342195433d84a1093a125c05380a30bba1a6c03086a70546196411580d706461b3434681bf069e066c35793bb026a0e8c5548b01039a3e3209ac5b913f228040c2895b026a1e1a357cf9d1f2607ac7df434f9266251c49d89370d8611343c7434196c20d04250849d092e17741cd8241126621f449d43418b720d0462d84930932094c202856d0d5e1ac41a7802315e221fc2ff8888869f37246e7834f1ba11ac654688291d811abe7d28f9903d2375a2b6c25311de21a44a3893b125217fc0338ecc86831774656889910d224cc1a08025092237546e7839b18fd14de2dc84950936128c24f8489080a06745b0823706822b346e48dcf1ba2375c1a7c44316010d063588898846f19ec1a0419d894619ec07592270eb903be06280c10cba1acc35b867b01b205249f680e9046e2d8400e81a10caa0674019802d01de0d062e9875c81df03bc47b890510ca24741a0890d0bfe0e8c0348f1a8683098423d80030b72124412c890927ca1a1c3468923120215042f483010d42212c37388270122090c5a740ef88f616e40de856b01de25ec4e389b910e21b0c2748065172e1c0c37387c90fee07dc4de849104b226ec9f285410d0e272a0fbc5ff03ed067632a801d08f60674075819b01de25ec4e38341007226e424b84e90b8a26f409d920f0e3d0d062dc84a10926126443889bd080a01942ff8b87053a08c60f58ee8833716e447f88f703b6066c250849309322194486840515d9066e48e89050bba17142c48ef481d7128c24f8038818303640a493ed01d20314060819b0d6e1acc334825305720b4c15d82d105aa16142b68af7068203ac27688ef04621254251849f121a2b344328905074601a46d4434195ee161444c88bf09d608c424a849b0946127c458839b159a14c445583a31582386a0cdc0d90292066c062419d925e03bc47740c181b2052406280c103370ac41a5834e818306740cd80d9029203a406286b70d6619a415c82d305760b4416a858515ee09044778899126224ac494835504160bbc402829701823e348f28ebe833703640a480c5068214dc0cd866905720b4c16a858512962bdc1204537829203141a080d905620d3e95b832b84a2235433442b180fa125c042419b8336067695b82528337) (ReplayFast.packedGroup 6 0x5c4359847b04560acc8da80390862078c2b58427008e295c5e68e571d0a39dc7368e8d081e107c94e42b38456070c2dc93e527da11ec249849907c214dc2b584271696011c52b81ca853719a433d834d0642018404f806304b6192c9f6859d08f6000c5a995090362185c073803f0176035c08e830b0e5a214413c8081092619dc14d86e308a2070c04787030dce0dec36486c306a6263c15989c688a30e7c43d887708a2220a371c39f141a27d42288a2a8d930e7c65386c9194a283c22889f88d93275c3c489a6853724a44348947128624bc4988933125624dc49f8945065e070c361855f05360af414c430b813e096c334864b27da11ec02e8491093210a404082730cee2324361830b10d2250c49f894503863292185c6c3061633545e78ab10b8a0f1c363c3bf03d241921e3c6471c4d0c2e43b89b912b6273c4cd81c318d904d6334867b0d6603041a685b9026a05b49c4830b078e54dc34a43c78b3a01142dc83c7093a125c41743c78b3a01141e3805d03120dac128852f08ae02021e3c59d008a1244040825106d60624211852e861703040b693890d660d342ce80450b721cb418e806104f62d1c0c3808108ae1a5442889b3045505b62dc81470d8d059e86583bf1c5904d6334867b02e21acc060834d27da000c0b381e3026a0c2c396822b007e016c2508497013217746558a8f037e039c0b68a3d1496285c5138a010d861134375430b81821acc0b8866902ce04d40f1805f0616124c24b85dd078e17bc37186a1899a21ea2f7c1e3007217742f484b318021cec43d44b389661a822f4ce771cda07a46ce43c783c600e402f8863119a236c3bd88d88617030435981710cd2059c09a805f27da16e420283c7076e12843f885e910c6233446e88eb1696011c1858bcd088a1b222f4c5b9080a1fc402f84cd0fe616e420287f1099a017c2f48b4b179a17bc7558e6d0886073c99e45e98b7210143f8805f10d625bc4b186cb0bd21a3474e86bf87f225b2266c6e3009621aa1e3c0c10d6605c43348167026a017c0f1867b27da16ac0228003094a18fc3c3830d0a8a1a7c424884b0f5a209c0b686bf003a02749c48a8f02624ad434d8c430f9a0f1c50984cd12bd0f1e5528aa9078d1afe00180c10cd219ec359817102ce04d425293ed00be18fc3c385ab03c617740b6839b008a07dc496812f02be1a6c66a8c430f2a0e1c3e641f78a8a0c3434f884b104e210c3e481e30bba0e6c252834d27da02ec06281312712018c04f807500c20a8c46484cd12d6258c4ad81f712a5133602585eb247e27a20b6c545061a1a7c4268733069a16ac2ce85b102da04c405d938903620274097413583c619ec9f685ab08f6124424c849d007204d458980590caa1e1c31f86bf0a8a1b4c425884d23fa1b9c39981a10086487404980bb025e2b320d0c96b0f22258a09ac1e30bba0d34396822b010232ac01f9389026216c42c88a4b144e28044e589930bfe04d20b3c5b902ce1a349f286690cf605c435980c1069a4fb42d5859d099a124424c849d0e1602049c48a8f021e04c410380e704b605ac02c82790072068405d812e82d74fb423d822b0f0e19540df863f0d7e15140b5896b12c6256c375c5670f1d05ae5a5804302d62f3231fc22b0c7e289a0b5c04302d61cc439986e7109a023c3ff84450bd6288a266c67b27da11ec533805f005a1bac43d8a13141a285c46d8a0f27ba1b0c2f586e30abe2d2c75184cd17051bae33d805f005a16e49f293ed100a1bac12c806300f6206c46688eb04ce12cc023830b14b9206e371881b12de25cc13785e9061a297240dc26709660c247558e7714ba08fc4c946eb8cf6017c01685b927ca1294019893b1196249c4a283f90dc62f32019c67b0006175c5368201006609cc08686ea805b0d349f6859d0942125c2c98725151e043c0168c06900b22244468863110e21ac2f4804b179a2a9428d8ea282cf19a40b886b301820d349f680450b721a540b384a109261264634805b0fe21b2c434834f0c551b2e11586cb119a23745a584b3008e072a365c22b0dc61b2c3f9c973144e2d2c25981ca8d9708ac365806304a64e240988aa512c601a44a947f180b608ac43d8a13140e285c46d93dd0bd61b8c5a581cb979a110c75541678b721a540b886b327da03040e58491092e016c3f8806300f6059c3f989d31306082c9ee47f380b608ac31587f3119a479c47580470d911fce11586e30d9625cc4f284b313d622ea365c22b0dc6113418686c912de256436585e913d51b2613384b314b918ae115886d10e6082c43541678182072c9f686b30b721a543f88063092e124402d822b0cd205c41a6847b0262068c3f98805003a00dc53780bb1036059c4468863154a21aa0b3c44d003a19ec23d862b0402096c048870523fa45a40b391e70d3e23aa315c44d003a16fc0fd806105f21b2436580470c56480c47346cb92de1b2c46646c9889a12cc364896f0d971b8c365481b99b621ea402c6690cf6260410147f590d6009444d47f3892e12442ee8039119e2b623f8d3890a5a09620e5c6690cf605c4060834d0b3a072c24e8593151e043c07387ef128e250c49b893b1266232c3618567089a06fc3c747ef84fe1fca2c9d3ed013e027404c81ff04561c920e5d3ed01820d34359870b01024e2409880c127da0d3435981710e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c2df8af7050a12841cd85470ab21c340f581f3026a2afc45844e789324d74218414b884216fc101801d00da04d445b88bf116222e40a588ac826b210451d8a25026a2852210c0e701ad052e275879c826b290c276879c825f278c33a88a681af000c0a540c5805a197415381710d664fb406085b9018a035c097862d0b0a17641f382d31342124c1ef91e9080a02049c4816b0fe204d425981f705ce06843af8e7682d7000c278412f81ae08ac09780d7018a00b40b886b301820d349f684e70816124424c84210dda46d43c382b901fa00dc101872516262b340b58537157603040c684c7125a057c6cc872b1b2d14de45d8ddb0a3f2aa44ad416b805a03041a686b3018a1bb415c80e701ae05c4001813102d613c6343868902b1139e32e86b3069a11ec001839b09260f8437682b909ce09440409389040e0564343813489cf03f40738203073e096c1b5828504a6018c0d1919106f61a1c32784c7099a285443d8937115a008c07d44cd840607dc207841f125a1334267c8cd12aa02f444d44cd8b72101445d80ed179a17b41fc8a22883f251c2f68926881f39742f489eb12610dee2dc84050fe212cc0fb86cb0bd221a2097c0d7018a00b432e81710d6603041a693ed0b5604bc249849907de1bb415c80fd15ee2684100808104f24e2418691bd295d0c362dc840500060a4436780df0962193c3f884b303ee3a9c73b8e6d1d1a2ab474b41f78566133446641a19e423c3c2098e3e826b16e420287f10d9618aa097c02d0cba03041a685ab000604bc32994af0d0e1a2406e815916a904be06b80c502e200b432e8cd70d6603041a693ed0b5611ec00182d1057203f401b8203025e04d403082a5050a02ec06f825300f6193c38586550f0e18fc5668c350a8a1b4c8fe81a0826b011435382a31a0104be11580d7818a00b432e81710d6603041a693ed0b561674001803f00b2016c3968491093218b421480810dda4e245dd8131006e080c36685b101ae4fac06f864f0b22292c5288a27132625342e18cca81af000c63194ae818b00b432e81710182031434386530b72127424b840527da12842ec834d0b3a01141688713057218fc11580fd0f0e526c10187250a5e125c24e84a10262068c05486cf03ee16c2062c02d0cba128424e849701820d349f685b901ae1a54533805f0f0e18fc186865318be0c3c05d82f70262031206bc00301820d34344815916a64e24378809f0d4e0182016c0c1069a16ac2ce80030cd219ec09a86870d12192c0168159271206c406b809d0f0a04ba06bc0c1069a167400181350d0e1a24016815903624e24334864b0cf605c435985ab01ae0dec396831f01020184324849304f2038c640437b8b724f94193830b0922237443f8a2313aa26f451089a3037e099c361813706810c9e4b78957119a2564435895512da1b0c1378327037e04dc581430b80b2000c0ac88bb05662f34076851b1d460bc610e8e6881db283c4ed8a410bda27aa06bc0c1069a167400181350d0e1a24016815903624e242dc93e50cd2192c33d81710d664fb42d5847b08720204128872d04e64bac32480e3025e00e424c83e101ae03b45a542b38566010c35042b390c6011c46d40ed91760124076822102be1f1446d40ed979a110c7558e8f26123a92024c0490436087472940d792d6233416e81bf05e100b62dc81350d0e4f94334864b0d1219ec0b886b301820d349f6832100c2096c06b8253271209640988b0b05361b0c016827b0c920b5c9c3833701da043c0e184270f3a0fe439c898b09ce2622087c871050e21ca076c9ab10de267c4d384e70067070c3ce402da7da1acc0b881350d1219a432585b90d0e4f9406b829b04b22c2c060938902622a3c1a6859d021e094c33d832100c2096c016827f0066192425291b505ae03b4218867712d20acc43793bb12f201a4a3940ed82e204d434486690c9619ec060834d0642018412d85b90d0e4f949f686b301ae09649c4813104a62a3c2ce810f161600b413f82d70c9200cc14d847b01da16fc101811d056626ac9dd89a7094e431a16bc87f038614da159d1b504a64e1c16b8287138621c44dc897b0566270216bd1b510e627644be89cf13ae0ace03483a316b10a6e12c8a23138e277c4d78287270d03b636186351042209c3f5829b01da269a14dc5330a7e0a6c0e1858b05ae221214dc5370ac21fda076c88313ae27040e18788805b19ec1a6832100c2192c9f6847b008a0a14250849d014a029c2ee839b005a062c9fc88c90dc602ec36180ed193e269a076cca5094e30a467940d78cd219ec060834d026a0c84030825b0d0e192c34481710d664fb423d804500c6027c14d81310346192406b818b14de00fc4c0830b0922126402b8429010200dc13980ed1192070c04787070dce1c84159892d159a2aec1bd93bb193e13c414b8bcf11550dee70f8e1d0c4e386a185c09f00c6096c33d93ed08f601741cf872d04f211e41f7808101da233c0e18091084e1c0c37388350fd60acc12086e315762b1c2af85350a3e13442678c2f0b2d0ace4a3892f126224ac361878881af19a409a80030c92192c07086690cf603041a681350642018404f80bb0d6605c43438689053604c4325856d02de068c031825b0b5611ec09680d7003a024438287c30cd204d432586890ada070c2dc868727ca) (ReplayFast.packedGroup 6 0x1e1c2c983670f623e147bd8a611ca90d9e1b388b08b27411481c9029207e4c247a3456b8a7a00b406084c109da147c0b884970e32128433d93ed0cd61a9c1a282b901fa0184a4d827b014a09fc29b87248a7b00b406084c109da147c0b884970e32128433d85b90d221a3c6668593013a078c2ee853798f60b2c80781ed2085147e060802d098213b433d85b90a3e16fc3358345057203f429b86010d221a3c2a2814d0a7a124c02d81f7293617bc101856b1131180629b80c1005a130433d851f0b7e19ac1a282b901fa13b49f6864b0c921a9c030863503461aa412982590c0118d6016859d018201142dc81b726561a5c62a852e8c57162c30b4601800603841cf859d094a1c6404083ef036e2bdc2c5827900b207dc16ece5505660b7229bc0c1005a130433d851f0b7e19ac1a282b901fa13b49f6800309221264a4d82030a8a192c32486a7236a0384030860104e20cdc04086cd0a6e1ec4455885f1132009c6684601800603848da85bf04062324142825303462ef430b87250f0e24b42e287b1115515162dc86910d1e0544666932b01020dac128451f8a8a1264248840b018200b426084ed0cf64fb428f84230c020164109919f06ee1cb42ee8719010216221bbc5b906ee09e4348831f00c1162679690d7219a11142c492ce8c031244016859d018201142dc858b0c0202040db833f28b51806060802d0b1613b42ce80450b720d24128836b0ad34caca2d451f8a8a126424880c1005a1304276867b27da08ac32a851f0ad20d2407d85dd00721c94335859705721e1c07e8043159a25d44b789630bf638ba2b4c0c127da00b427685450922126428f822b0caa167402280810ad2010c3c3858b03120d7c0db45698e3225d44b5896f12c6256c4a9856904de2aa40348b908a3f08ac30080fb0e323a64159851e8c0308ac2ee80390e4a39ac6cd81e91ce9151601685450cd50ace737821d1d5507de15981f712bd165e02285b90b16062435383130d211516016859d018201142dc83450a8a165c115805b063a162c8c881b70d2e115c2974597818200b427683450a8a1cb42ce8081036e162c02d822a8b1716e40a381450d2d1516260867b01820d1415c802d09da167402285b90a8a10142c58081034609441b5919128b5162e2dc8545080a129402e80c1005a13b412987190b160f9c86b90e120862984754458b81820d142ce81b7005a130427682530cf616e4536828500c2081c35386908a8b03041a2802d09da4fb42ce854504b21aa40db45458182130433d8345057203f4016845729520cae249803700ba080c2988acd0a8a0caa276d3ed0b3a06342dc85f90c3a186c22e845504660d2421c84910926125c12788150372017413985dd007219ac07e8531159a0cac27685459bda366c5308e2c89db2b341cd84ed19a227ea298c493092e00e42c5889889db01742dc85c510ee06144ad8b4b23021ba2260c02d0cc50d3e10d895084db01ec12941978bfa25fa0b8c34925a1040e63d8559208503ee1a4834e818b031452485c513fd03162e185c713f500b69f680c1008a0d343598171005a1974062810316a64e245aa80e70de2065c2ed8af701f610e4136808104a21cb41b58189030e017405d849908460de420bc94b1132151c33a4379959a0b2c19584431bea386c0f58de68657388c5628df6859737bc63b8dfc84db011404c822583120c641908652832f26840cb84a104fe303a0cbc0810926176435740fb8656018c9f6847b0bb62bdc1128197010209b44a58869128e2b8413780fa832f0114128807b06d6065c05d818684db018c23d808109262ae4165888b111221dc66c826d082e0de2112c099013e089429f441780c611ec040849315720b2c43b886d19b2105a165c2cb04d6024407d870714761c8437b8118865722dc45f88bd116213ac249849700f6176401b885f113e080c13788990a622b341668c7b047e1db2081c0c5005a19740b886b301820d349f685b90262051c0b693e50642040c0d182b90656235416982d105aa176c27685970a8a226444d84c1039a228a2cbc16d064208a22a2c2d505a62bdc32e85db0642011429f86ed0922124c02e839b031602ec2c58acd0a8a21044ff458b892215ae5708ad88a8b2b343c18841111514fe2ed80870942127424b8ad10736289449d896309e300a43bf44ed85aa0b4c57b865d0bb60b4466b93ed08f6011421c86ed0942127404c839b0316089c46480bb0e4a2c4c1b381c1026a00a457a89ff0b860de21b3c8b71156180444d4103818a03040b683210b72051c9f28145026205c4016865d0d660d349f6859d08f6094c5478bbb04b2039c378806109e209ec19b847904f212942ed810307dd065e51288b1144624ec16685c3032d040e1cf85b9098e4c7c115803f020622c443f84ed1275040e2ed8cd700660d9c445887b110a2224443886f10be13dc2b385c31942040a1b3c4ed116e22fc45e889f059a17fc1b344ed8596008c3d9870723621c84a07811909da28ea019c94b10d2226449b894509ee00ca29bc253125a21a44a38929198224ea278c0c5018205b4190834d151e1bc4030802d0cba16ac27880a500ba05bc21488a889e30314060816d06420d3454786f100c216740168bbb028a051c098865d02e21acc022818b017616e49f293ed04b2094c66b84e70842)) (q (ReplayFast.packedGroup 6 0x55c17f800301aa19a45aa80e709ca07d40fc8501037e26c4451899b059e0be408c8723107619cc2df85c72936208a17cc01d00520094495886f04fe07fa0dfc02d008a0b0c0ab850101820d34036813b05fe000c06a866916aa039c27293eb054a317c3678a7905f20c6418d83730076177c09a8cd7037e0f6c4ff894b197a29221edc1c1281e0b3c419883b107a47f4391811907b631cc99b80290fa2273c194927687b71a745008a4b197a25320dfc8bf113e22ac4488899117a229c2f581bf09160ca4587437384020cde32085d883f353ac4d341f581821514036813b058600b4022815700060354258835881ab0d34285865d036101b601680450586055c060806d01aa07d419b86a907b6068c1b9846f0766141c0fc4373818207d42c5834d02760f6c0d1837287b703040fa80d5066e1aa42c5806d005a0b0c359847483eb035401680450586055c09d800303ea0f6c283850101be4fac32b43db805a0114161815707660f6c28181f900da0b0c01680c103464adc23b43db83ea00b402282c319d2055a0fac0d5005a011416181570276142c0fa93eb024207e20fac02d008a0b0c0ab85050006038c0fa40d58586030417f81a3005a01b406a8477008a055c33c92b681ab035401680450586055c09d800307664e3c284850701be0d66a75865685ff00b402282c302ae19e40fc426d9122226c021885e83f304ec4bb866283eb00b402282c305fe055a06ac02d008a0b0c0ab813b01820dec0fa850b0a0a035432b41f58182162c0a2814700da04c401680450586055c27281f50a0207e4547842101ce0e845a183db0d6609b423a83f7082e082c4ec89d706b2276a20bc98b131a26241acc55f0a66135429087ed0fc907e601680450586055c0fa85070182162c1a681f88387070c21741f58182162c1a6813b06f605b40a2814700da00b402282c302ae0ecc21081a3057230ac286864b01820d3409d82b9005a011416181570b76000c28680e103161df420b835903e9105e060834d0276018401680450586055c20b8681040510be0e0885e88430b0c016858d08ed105e03b807b050901b601680450586055c33c806c86f70c840b6432d84f609c404042f38b721a9c179406d818201b40d481f98276068c15c8668821b16e4125930a80db00b402282c302ae03042a28a8f00da03f4196406d8a8a00b4359841700da04d42df810d01761b3c320414b94a216c44744135805a18f2086c02d058615140608a8f01ce000c08686b30cba094c1da804502ae16d409a8a3b029614340fc84bf1eea090c758414b800603042a28a8f021a197401682c30d6601b4129804502ae140432893150d12108209ac02d008a0b0c0ab84e50cde19d441888b711621f8c2b384d309aa0e8c45585010ca222d466484a7117101b600180c10a8a2a3c086813b0cba335c20b86b304a61e2c1da8131005a0114161815706f61434328816b19921a2419082a50176469c219822b073e052c21085db07de00740368135117e22642e188bc86f7197402281570a02193c20d84bf0bb2150c3678c5f27d6526c10080af175a10bc1bd44178a8a04ec060834d00062a3c08686b304a61974073878b076a00b402282c302ae195c20d84bf0ca61a9c280842d02d64a540308baf0bb2526c10184170ab2160c14b84c08b07080c9c38bc5155e24ea2acc2030ab24094820903b261240d220bc5d9040624b420b4545805a0114161929b02ad0dbe29e87b111450cb6001832d02190b0e09d80c10b7215dc2c185450d1e0cfc18a82f7034e0dba09dc67b058604ea314cacd10d22b6c44c460195662b3c49945518a66123c3ad44eb919616c44a6413b8cf60dc4016813b256e1902243c9c9138a26ec360879d137904ee243836906c20304001813b05a613ac2c5932b0a8a06c2275c67b05b2195c00182d3021a0da401680c1008a160c54781570d0614040c585d90efa080a09dc67b238219ec2ed848706d20dc411486530cae15441da8601007617bc0628b130cf60aec31584eb0c5219cc51c89fb144622f441c802908fe1ebc09d44eb89d613cc4fa462b876a28ec4ff88bf03f200a470d46298c5627b44d1896315e60734314462b857619cc41c88270f5e0dc41b084810e3e0dd42fc825112fe262c44f8029027517be33d82bb113224ec493894b128e151c240826909ee17bc1ba4601805a0304022850107d6055c26385830c5517be1b883610bf217fc12889288aa319ec32b85db090e0da41b88229005a0304022858102ae106c2728683271e14040c5803b0bde00fc46485511132249c4958547126621a4134802516822af414b8e068aa300ec2ed8acd15760f1c2ed8559158215422f5c8bd113617ac46045ef80ee4fca2b5c41f126d121e1b483610182121c99585450de206d22a2c5b90aee160c34b453d8fd22a4445a4487890e0b4433d86630a3f05ac32944c1934625e449589af0bfe31ea0b8c0dd295d00b626081710a7a16e424d8495080a00b42ce80450a3e1a4434782070a5d147e26081710a7a00b406086a70a3d14f631c82770c75147e03083450cd513b63258784898300b433d866286cf16e4348833f0a8905c601693ed0b3a030400184c10cf613b428f84a1093a125c0b887190a7a192c2b585dd0fde09fc0ff809d0146058c2c591bd0c9216e4202839b17b6) (q (ReplayFast.packedGroup 6 0x13dc45288a30a82229a1eac04500064d1c070837b03150aa608c8135055204641b3c06d0cc9098e131826f10d90b76016857d008a13ec0ab849900ba016c18e803f023204d401980ff0386127c0e4806d0b72467c114825b065a09c40db861f026205bc0a38145084e0b5c27094af16160e142b083f90a6a107429087eb0f810466022802d039215f427d81570932046402d805d063a467c114832d036e196c2c54119826a00b401980ff0b7201140e4857d09f6055c24c8405093e000c115811906d60c3c30d83670b2e19240fb80dd05ba1c6412981a30ad10dbe4b1896f0bf625d216ec22b05b90c3e32d802c823300b432d822b005a15f402284fb02ae126424f81c90b72186c08c836701021c640df81f70b160c840c441bf845639041598a7d1cf104d601685b9037e19ec3258135054a0c3c186c65b0d210b0e27d8157075a0f9c1004135805a15f402284fb02ae12640e481bf0cf6127c2dc813500ba00cc07f840505860c341b786b90c3504d68cf822b23424fac1968135036d06fe0df802d0afa011427d8157093207241ea805d233e468419681b687ab00b42be804509f6055c0df81c9093e2a7c186436f805a011400185b906dd0c36016803301fe16e402281c90afa13ec0ab8499080a000c1868081035a29e41b7cbd905924ebc98f430d805a00cc07f8045039215f400181b727120d7c1b0836703120a94142c64f01bd06fe016803301fe039c2dc8045039215f427d81570932127c0d281a3050a02ec0df801d075a0f841f38b8105b20714100805d04e6187c186814506de0d64420889b115a011c42f43598b72187c1ac899086df0a8c1d7836f10820acc4b8436f875e035c420862714910a8e71f8eab1cda3a9c7468e9708964dda142c03303460694098802d01fe16e402281c90afa13ec0ab8499080a127c23d806d0d9e093c8d0861f00ba54440fb82850ca2052c09d82cf09ee13843388bc10fe220cc1c284b3089a2fa2142c16b0cc906fe05d8033034a00b4022857d09f6055c24c82a10546018409a822b0066068c01680ff01ce16e402281c90afa13ec0ab8499080a127c03685a10cca094c14282030b7e16d40df814706b219d4458889b117222b442f804707f22f321acc22b144a25c45248a151116011c2ff82b2837f04c40fb816b029619d409d413582de1c4a019c02d0afa011427d81570932127c23d81c900da04d41b1825b06d60dc40da81b90262018c0868081065a03ec0df82a50176319c1e683d7025a0b0c66b86650046051c34381f70b2204ec0a5808f276e503a011c1c300ba16e4202803306b2008c113888b10be221c43f84f70f39008e4b8889b004621aa1acca15115a21ec011c02310810b0e001864d0c9605b406f41bf805a15f402284fb02ae126409a81c906c606e4196805d021a020407d81b506e2000c0df82c3025a196c2c58b11230a19241cf94dd05fe0c4e29e836f11a10bfe4968049124d0b0e022802d09f607e40ab41bf805a15f402284fb02ae06fc0fcc3d709c506fe016857d008a13ec0ab849f19ae126409a81c906c606e4196805d0b72043404080fb036a04c41b8836b04b610140368003025a070c0df842703f2051c0c58033017603842b684c7044e25544ac834112ad089e0238a570bd107e601684fb008a055c001918518ce0f34a5741bf80da19943448652806700cc49d413b918216c44484135805a15f402284fb02ae126424f81c900da000c2d08119010206cc54781b90b162c44332871906be016c325822718ce19240fb83cd07ae0f540718e591caa3aa47438d9f1cf21bbc747411986920942036c02d0afa01140839371068a235403681c909f6055c2d084a104a20202036c02d020e0d1415c82d10afa011432f937100da055c06ac4e30183116c1d8406d89f2195a016c045005a0b0c0ab8679256e0304161802d008a055c036800302320ecc1da938f07b2142428381630cc6118403b852f038606fc360813b0176035409a88b7116a217c45c8551117904ee09d82c3005a01140ab81190766141c9c78358837f04ec161802d008a055c08c83b30a0e198c284938f117e0354a7581bf13610466161802d008a055c2a2811903f212fc06a42c980060bdc189830f01b90a4e05d80450642036c03081891362096c04b803f1682222a06ac0bb018201b4161802d008a055c17f800301aa039c27286510d0e045c5218a310a6628ec2af84a70525045e1678117281d07e605d80c1069a01b4161802d008a055c17f800301aa19a45aa80e709ca22dc0fc8501116a194434388b90abe129c299829389a612dc3ee87e483f30d345aa804502ae12fc2864119818215141a6806d02760b0c016804502ae000c06a866916aa4e242728119037e22dc45f82c903f21434455829303ea177c44c892d0b8e0ba4567829708362f3a174cad715750a4e455801d006e526c03b85bf116211fc67c41f985220a4a0dfc291018201b409d82c3005a01140ab82ff0006035432b834d008a055c00180d50cd22d549c480e709ca14040df81f5293607ec19b41f583fe080c14085d8837f00ec2ef81bf126624b405e82e911b106fe14881f5005224b40df80bd0ca6185c47441f59296250c0df802510d201dc49d83a30ace13543f1883122b506fe163872e823303042a2834d00da04ec161802d008a) (ReplayFast.packedGroup 6 0x37ec58a899681f724bc49583411261010601280bd064200b42be80030b72185c020950901c2095407d834d0d2e4ebc211919f00b903ee016857d017a000c012861701c200cc0db81b501ce010401b806d0c921994359810f040603eca6b8080821f000c30b80e1017600dc17285df01da2b3455d810f114a229c14388a2821f185c05d884113fe13d414940ed913203b44a540bd804a00b42dc816d0ca60c34020c045067e0b245bf4025805a15f4001802500b6010406e80bd0cb200b402284f902ae10a45e040bd8082009402c821300b6102c01f8033006e01b4016857d0b72113c18f919f0452096c13c82710bba02f427c82550c92117c214849107620cb430f81b702d61c6408185470b1102f62ee800301ba00dc189892d113224bc4a3893310d22b74160848b0b4d0106012805900b6000c020864b0a460a143674041807e00b42be8045017a04c40778b110ca213e40ab804123422a3c36780e7017604ec0a580ed89ee045a05ec02d0afa01142dc87150d221a549c4804102ae12f4024c4fd0ca10106248832d2341009601280bd0e2a00cc01b81350082084c03680030b72043c325864f01da177c8da80df0d9e4c6c32281f7092a0124207840514ae1e5446d410f805a009405e8715006601b42dc86910d2a043c32d8651097a4ebc08cc49509361012087c65b01d902f6020800301ba02f4016857d008a13e40ab810f00060374012803300da16e407686490cb61a3c34593ae821f000c06e8033005a15f4022810f09f2055c24d8c42821f000c06e8041017b0c4c024404389f213f432b40418456010c0128033006e01b4016857d008a000c4ab895b10d623343fa82c109ea123405e8135124e09ac02080bb17b2199c27c81f702ae126c32680ec8083249c148895b008202fc4b3864d0bbe25c42e38cb0808336cc6c68db91b6a370c0209224817b233400180dd099e25546c68db71b7236d4611830500820ab414381990b5d010e012803300da00b42be88a5021e22ac42f848d112200dc0e18043023204d444c8acd057e02f209ac04500060b640fa81ff0d9e19345ec411990be22440218267042622ac24680370386000c06e88a303062b3444c811903fe0d841b4867b036e4cac45f8063114e1b0404786e70f1104661b5827326560eba012c033006e01b40018131023219ec07780dd004a229442f889111460af418281350426099c0218183159a226411b81ff040609cc45e85bf113e1b0c1978165073a0c4c32485ea826b0094087c22b113500960018033023203bc06e802d006e01b4012830f1622192418986770456080c54d892681df00b4325865b162100962be804509fa055c23d867b006e070c012899b132e234443782f90582010c05ecc2101dd009633d8131006e04d401288d9008621da012c57d008a13f40ab821303ee124424d8303058e000c06e847b03860c2427a80bd004a010c16182dd11ba239c156865b037623b205ec3030262218c444887f017a1b0c185810f02a2221c29c8561232e05a209ac303058e000c06e8037026e0c240c18029004a21a443181ff017a096c09a41838586363c14b8d8c826f0c0c16389b911b221dc05e8267026b30fc1858e45055a059208cc033006e01b40018119026a060c0fa820305020da416c85bf045a0374131813713fe22ac4dc88d910ee266c02180bd06160624722413780da00cc08c8135030600dc0fa82d9040616fc1408369045a098c13688bf111623a409b89b104ce2e22136c06d006600dc0988119026a060c0fa82bb05b2080c2df828106d208b41318309000603740e186c109e60bfc193885f04da228c1338341114e054445c8563118a05ac09d4327804a218c43780bd06160624722821b1e750c2e723821b1e790c26452887111a6265c05e885285ff0b7416184f30d82070c154885f1122123407742dd9bc2086c6c842c39bc6086c6c942a9855e50e2131c00301ba00dc4ab897112b6133c44d87f51b6e36e40c4c2af0ce9060e01b81c3129624bc499889910d2232c36082cf004a123452d80ef8612099c02180931b2203bc6c94135806600dc0f18acd0bbe323409a81370b8e236443b80430456256a09bc88b11d2010c1158970826b00cc01b81e30bbe2b3464681190c4a01b46f6821b026a08ac4ab4135806600dc0f185df159a37ec55d806d005a132c15781db0cca1acc65682cb12ba068c70d91d91b590466019806d01db00dc2ec8203045603b44998899124e21a42a388cb004a010c6cd40ed8456176401b8acd157632340628e2d0442255c6f68221002631aa019c03301da068c09a802d03120b7408c85b9008a07242be84fb02ae126424f822b03ee04dc30f81bf0a3e1c6209bc02d0afa011427d8157006603b40d1849f0392060a076c18905520b74016857d008a13ec0ab849f023204d401980ff0b72072424c840500da03b499586950d2e4e2404093e706160c9a076c00301ba15f402284fb02ae126424f81c906d60da416181ff0b0a08ac17f84cf01da0c5432940ed917608ac0fb800301ba133407688db026e274a0c4c2a905ba04d4016803301fe01142dc83d504c606249a292dc84c700b401980ff026a0b74154857d008a13ec0ab849f0232072424c806d0262068c0a28a9f19ae070c2dc840504a613841ac8b0b0536098c21382d70f3a)))) (q (q (ReplayFast.packedGroup 6 0x35dc10340438086055a024c15709fe01d2019c04102620084011802d0afa011400185b9006605b4588869517c20d3407f953b0092055c250849d094605241d8865b14ce176402f869b0097012c1d6949b05b2194a024c033008600b2019c5b908120104011802d0afa0114024816b00661274029815704aa060427d91b4806700840248023069a00b491a80410afa011403b84a307e20a0c0ab8255075a00cc27e8d7680ef0104024816b06f6008454780e700460d34a9d802d246a1a242dc84090afa011430f865b09b613840ab84a1073601dc06c818b0176025c13f80ed018a035a04bc0bb004200b491a80410262008c036803301520a8400e829b012e210405e85c11155025e4e489e3029e26c203bc02d0afa01241a68023004254ec2dc861f0cb6011454784db02ae12842ec84e1008205ac91a8689014a028c028803304060ebc29f85ef026a2bd408140498b721024020802300da00b42be80450d2e01240ab8077014a025a03bc02300420cfca9d84a30e3216e4311802d246a162c03681bf00ee025e5f9820680ef128c24e85b90e3212841cd86230006029c13f86650bba192c32480e106263e142cf8a611ef501d605680ab04fe0eb2024c021005a16e434b857d09b62d7a020c021005a15f42dc81b727120cfc34b4021804600b404f80d500420124020805302d6136c5a94041805a027c01084ff09f61df427e84f9008204bc32b4041804601dc2dc80d500921a1c2048689005a027c27f84fb00421df42be85ab04ae13f427c84e5040601044a589331276226449f8931126e251436081c1070e0fe43ce82ef20f50106016809f09fe13ec010877d004601d406a809700921a2404d85ab09fa13e40228657125a0c6c11487130c8a0ebc0c381a3048204540208aba81370d3427f84f90006037c070817b05420182024c02d013e010e27c8048804300b404f84fd09f21944016857d013e03541a6802300ee13ec1d885ab04ae13f42dc8687081202c401080430d4e018413f809b021a177c3008e0b05862aec4a840d9863e48ba021c0450302412c738900314c218ba010c0b1004600b404f84fb0afa16ac12b804500ee16e406a8687081206043448699069a13fc27e84f909ca01d4036800300860a44a75831b01762f6406f8061245e04c40d1827f0136043414185df01b203bc1578145018a043c73a905b201a41cc5f28021075d05162ef8547128e24ec49485ff20e903be12080ec81b322940e08486808700b4021809e8163008c016809f0afa16ac02284ff09fa13e41b880b11aee0eb206ac02d013e13f41b3409f804601d403b806d005a15f402280030b72055c250849d0946027c04c809d01b20e6c20280d50e32199433d81ff0b2e17740778061067e06b43488b610c96192406e8313188a3d7c7a88f35125a4a72077c0450b721a9c179924881ab16e40118077005a15f40228157093a1014250839b00ea0364060809d0132027c251834d0cb6176410180d501fe068c29780ef02761c5434a831b00c248bc2f7813502062bcc57a83ae82770e6c001817081df011411240d5805a15f4271404b8946127425085d904060e6c06a80ef026e232c49b804b124d04de2ec80c502ce3352077c4a109461764101849d0bd631cc25993370a7e00a416585ff142503562ec820301aa17ac6398029191903562ec82030bd2151c753403380060184103837b02b1008e016857d008a00cc01180ff09fe055c06a80ef005a008c07f806d01f72a3c33240ef805a15f401180ff006619ec5b0803901de06d41b187e6811b0234901870513f628bc50987c3100503be016802301fe196c012864b14de000c2c58784804b2c44016857d0b722d4ca288690804700b42dc8025004604dc07d80ef0c961c5418641378632011406d81870c9e05b207dc06d01f60d34332410f9576031408b40fb80da199401991b5006e008c09782030c5200b42be80450b72043c0ab80fb02761acc09a849b092a04dc202837913d904d60228157008204d209dc57d008a055c06084e1037104de016857d008a055c0198037040618a403685b90936125420283b119a21acc6fd83790e122c0207dd1b5005a15f40228157026a080c03685b9126624fc56e80fb093612542028937076224ec1c38e0f1c1a1acc2218e14826b080c55d8e071266151c9878ac2821f00cc8da8037004604bc10186290522194434c810f1c1237fc55d8de3043a006c499893f070e2e92097d3ef2929043e27285ab004a008c18c8291006600dc036810f054a045c09786b30c7904be06280fa822f37b47098e2d00362f949128d9b02de377a07dc203113224bc4a58547059e03ea087c037040613942d58371057619140208899125e252c2a380fb855237ea020c0c5078d008e012802d0082162c011865b0cad02f60978675114a053c4514023805a16e40128041028e163c2be80bd04aa13e42c5834d028a04c41908033006e01b4022864901f6062c11580bb26ba139c2b6810f092a0ec427180e703461acc1298023040616fc06b4023876208ac01b85df004603b43c186c113fd043e01b85d9094a080c29880c5065503ee0988321006e070c0b7810f00ba126c248862d19ae0ec410182e500c2096c16b80fb0d660de2087c0370386113c114827119ae176412d827901f62b3449680c505d2) (ReplayFast.packedGroup 6 0x37c1cd88cb127e22644998937017e0e1c7b38dbb01aa0f0c2358f6081ab3d2c11f8f6a8187014400180df00aa0e6c1098a8b130625fc4c48991113e0e1c05f8f3f1e9636ec7a9800d005224a49e291e903120b4c4bd40b180aa0e6c028827b042616e41f880af092e1f7c1d8861f012e027c4bf8985053a02b449485dd008207b466840ad840647a433d85d8813f0ec4046809f015a0efc11f8eec815b08fc777409f93f617fc4f640979b623ba477c8f111e3607a48909273250d023611f8da480470084046823300fa00b401184fb09fe00dc27e84f900ee177c314809f015a025c05e40ad847a36b204fc02d004613fc27d803700ee18a427e85df1bf602f4016802309fa13e404bc44f0ca10236016802309f613fc01b84fd0b560084046809f00ee02b42ef8629012e37ea04fc037013e177c31480c31bf5027e01b809e811b00b401184fb09fe00dc2cd85ab04ae13f427c84e5045600fc046809f006e084c2ef8629018637b4709801b01621cb4062c3431731030e2ef80a904e2190c05ec0c50a8d0236016802309f613fc01b84fd004201dc056808d012f025c05480c50c2a01fc055408d815a00b401184ff09f600dc03b862909fa177c2cd85ab04ae13e4272822b007e084c01084cb1bda384c00d80b1017a018c03f846508d618547118e1b259e16a4205840d0822023422840bd84e200b401184fd0156519430c86648163177c31480371bda21b44bf8989113e24a413580c3220502b6016802309f613f427f803700ee177c010843900fe02ac494832301520102055c5b9102a118c35c844f0c3502a64bf89910b8e24a204fc279066e080a04bc93b125218542a3407789f613f410191e90bb2015e1b48172806708fc76c40258c8e40fa011c02300660c7c227822904f20582011c033063e46748cf809f012e00cc18f844f0456084c010802d000616e43968077009200e401a8023004a015c1be8155264d009604f872d0066113c109809700ee08ac18f8021009200e401a80230e3200fc01680450b72016c202802502ae15742b98697168e04c40b7922b15fe012400e80a901561c0c39b80ad130a24340329266815b01f4191829d04623cb2054c07d10da02a443f40ab8f66120c2478a22804b08ac3968033089e0c7c01c80350046008401f8025005902a643881db06460a72012c03907ae167423d8719076e00d400e807d004a319c91580e7033602a438187b307e621b2054d1a90e6e06444e68a2906462e3a011c02d008a15ec01181570932016c012818680ef008403e802d008a07242bc803902ae14dc24880770152161c121886d004e25fa054c39b00fa02940628649014e24744448a1313f62934517857119a21af427783a1160d029e2e28197140502960208ded1bf6384c00d91e480ef0114016857902ae11ec29b81c9004201f42dc86870cb614a403b825904860e844c7886d12fe264401382cd09e62dda04fc033089e0084022919f013620545d3409b80fe11b438b409780660c7c227822b007e21a404b82710451025e4a3848f04de0084477892900ca023c38191a90e6e025c3448687126225142b2813924cd025e9a98191129d01b677a823f1e5900ce115804500ea055c019849b175e4be2024c07f04a614dc02485870082368c0f58da48067011403a8157045600fc010802d0b72467c04b805700da124403f88150c3e00cc33d865b0d220ddc38c8b4700721774098853709d500ce24885b90c3e18b401982790d62080204bc22b233e00b402d831d04520dc404b865b0a86194a04bc5b90d1e0534348406d805a13ec0364033806600e42ed807d009201dc49489470bfe24ea03bc0c5008101d601685b90ae62ada036c02d008a16e424c837d156e055a025c323121a21fc032898480930c8c12189848083161c6d640338bba00e401980c518f6410a019c5dd00fa23bc43489290a8e32a2012c5ab023a07e2011c02100061a24343815a80430104115802500460114016857d00420104024849d09420ec42d594ff006601d4098814709c603fc0d28a9f2a7601b40b5865b0d361764025406d804600840168033004a010403a80450afa01242d584a10762138c0d2953b29fe2a7c07f81470b721274202839b00da2c4438c8665037e192c32491bd0626164c7bd8a611f0901d62dc80450afa012424e882e808300940108033199a008c036802d0afa011400185b90082055c24e840500ea017c0a39321036e4e249d780ff06be1a4433286930c96038203ac02d0afa008403a919f036d01d60118051004a00b42be80450082055c25083b1014a00cc03684e3034a01d4343831f0cca19ec0304075805a01042be8025004601140ab84a10762138c07f849d1622196c389813a80830084036802d09fa136c07d4025804200cc6668023005a15f402285b9092e055c02480252642119c0db938902fe13641af8691030e1de423b80e500bd0096022802d0afa008c0108497009207246188157006616e4296814708ea1f1c26c8b95004a250430e844f272a017a019c021004600b42be8045000600cc24b815709f213f427f804101be01d405786cf0cad0106022802d0afa008c0108033092e01240ab80410b72162c0298b95080e13643e34075808a00b42be8023004200cc24b80490142055c27f83ad09fa13e4020800302b2)) (q (ReplayFast.packedGroup 6 0x55c2ae857300aa036417b8061026219ec07c4097816200b402285b9012e055c02a80ed014a027e19e8b22812f008c04b8a9e80db01b454e409781d6127c251863707620e6c02e808d815a01ac036c21b043a38fa035c92712b601042c38cd080cb017449489531306089c43640338b7208cc0329171004208cc032808500d602c4011802d008a16e4019808d02ae15cc2bd807500aa0364294806d012e1c647918f2f043a258c35f895e812f036403a80230c820d8c5d780d7017e305c1ad406d804208cc0428023008a10cc216806d072e025c38c92e70c7a0d8c1b882830ba20bdc52f8656812f1d041aa406da36a19242ef8c9b017a01b2046c02104660194042806b006602c4011802d09961674046849b093212742ee83b100720124493893b128e086c09a85ff08be3902046c0330b721014046805d0146128425183b10736027c797821d012d02360198233017e04641cd83e107be023411f83b700da1fec77b406580d608cc0588023004200b402281c90af2055c1588497092a124402e85dd073603a41aa806d017e02f4032865b0e82029c9a940ad9dba2a7476f8da3077e256a035c233004200b402285b900d602940ab80ad01d312545d340ad8b72187c251804a814b15e42bd862280d7090c011802d008a16e403585790ae614a426e814680d708f4056824300460084022815720ee087447980a500d6125c4b140b18046008401680450b72078c07480b1046604cc2ce855d0af215cc2bd8055010a14a417394e70e3204ac025827f015e00c41d88147815a08f483b906b20ce0874222896282570d540198f2f1df2323c10e823b046a083c4ba87630256074a099c0b1046603a4010804502ae0ac41aa81330e8208fc3238ef282670d54323933a815b090c05640bf846600cc08c80bf0436257c0d0841508323c2a08ccf2f1e4629840df406584660ac402285b9080a072424b84950736017448e896f1112284c0328047017e0fd2058c0e90046008401680450b7202c409985290a4e055c0a38119131d051e0228157056216e429489530c4a051c4c281c90d46125c229839b130621b402e85ed008e064c15141478c4a01140ab88f70b7210e42028499093a0ec4436804b09c6064c0738203003a00dc08e86d724561c0c4bd8737171d04ce01080b111ee008c4a980e9005a04cc2ce855d0af215ec4c289950672539c4c7871904d212048b688590dce209c31985bf028e450c2f68982828f080c00e80d900ea1674219803f012621b413f805304020d8406b4133804602c44a980e9004201140ab82b10266128424e84a3092e260c4c78985076217b40a2c145028e433c22390c0828f112c22290d8828b04d477341338562254c09984350932261402583b1026a3ba477084431dbd04d609a821d1e3104d610e8b691e5d04ce436895303c601744c18047056604cc1cd83e107be080a099c04714ae38fc7368e771d1a4d5400d86da816303a4010804504a609cc058825106c20cf4100805502ae316c04e94d700fd03a6010802d008a16e435980e90af2055c09984950c3a09cc8e982010392064a077c2ef22a903a635985f9004200b402285b90c46186c1398237028a055c2ae857300aa036406f8135067a0bdc030938300c6026c09881fd01d20d4402980ee828b16e430d8623008a04cc57591d30eb904ee0de81c1112904ce22e8133013504d619e91da81bf00b42dc857901b2037c06b410f89f22f5a07dc689126103e607480ef9212286457e819081d303bc074819f0e7a1cfc3e7885b22da28a43b08a4681df243448c85350ec20fe407c87ca81d306f41a98339066228a45298a47139a11f407482d509ee2312076c5790af6186a072c4950c45035e010802d000615cc06b40df867a188a06cc075062a015206bc4c300a903560148cb680f301e412940bf848608fc71a40b184e607fc1b08250815b08f480740a591e601944354077847e3c42019c0331dd1015e27d84a102ad015601685b90ae65102028c4fd0cc9010e00180e324360c4c7af8f511e6a3aec157875e804700b402285b90456008c02a8051008613ec25080768087008c13d8057008602948e7949a814b08ac011805100ae028c02180a5004200b402280030b7213fc0ab85730af601d434b8155063e02ae8c88664814b00b402280030cf613f4a4d815709be01d4276921a808708ac011805701460154028802d008a16e402185d909fa01de0ab85730af6299c34b40438456008c02b80a3005a011422780750085015e03b91e900ae02b203bc22b004601dc5ad80a5013200b402280ab0bba177c22784fd00ea055a055c0770156467c39640ab8456008c03b8b5b014a026402a839b00a200b402280030b7202ac4658933126e02c492f857b02ae13e427e84ff01be24fc05e8899017e0e1c7b340b18456008c03b8b5b014a026413d86448157008c5ad80a50456026413d86450456008c04c805100aa00b402280030b72497c2bd815709f213fc06f80d6814b02ac12940778456008c02a839b04f6084c010802d099616e403b83f1015e02c405685dd092e0ec430f80c312fe263c4948bcf0b8a335436380a48187090c29b893b00d623ba03bc22b0046014402a8021005a011400182b1010a15e40ab84f909fa13fc06f80c300ee177c06a80d7925a1c4c18940d58006) (q (ReplayFast.packedGroup 6 0x195c011859b09f616ac12b84ff09ca011400185b90042254c4c8889f12fe0b3c0178983085a10dc200803f00520a9405d85b310da123413385a6805325fc44f804505b24fbc1d68929015200a4019402f805a009c27d802112fe13fc44f84f9131213f432b859b0b56095c0228387005e53ac16c93ef075a2cdc494402f805a009c27c8021131214ec27d897f070e13fc44f84fd13220b3c05d86830c0e007401481f51251008600f802d004e13f427c86510d4e008427f813b0cae008c2cd84fb0b56095c2728045000600bc16c82a503ea02ec087801d006e526c13f85bf0bb24b9403085f90c220c94021804700820cec024895f1212285450c89d304ba06443608054809301245018a53009628d2024c6bd009224144ad89ff139e064412e8055859e0bf48d5404980922484488804b859e3242024c6bd0ae206443fe8857146246c430740478276225445588b515ce231460488ac8087014c21b40418082046c38e8723235220ec356867314a5010616082cf139100be016802709ae00ba019c7771bd900be016802709fa13ec2ef85ab005e2e9c3228b57005a009c27e8ed311a900be016802709fa13ec2ef802109fe04ec27c8651004613942d5863d19ae02f401788ef124e24cc4a58899128e0cd412e82cf0ce6122c41e837524ee4d4c17e80fa805f009c2d5859b005a13f427d85df004618f405e84ff008a0eb412b8103005e256c06a889a805f097c016802709fa13ec05e84ff0b3601141d685df0b56095c0178137043a2f3a017c02d004e13f466b802109fe04ec27c865109f6139448289fb13fe22ac19a85fd059e19cc501883d0d1249dc17e89ce803f00b401384fd09f2194435386990cae008c2cd84fb0b56095c27f8021008a16e41d8802f0066018c00f80410bbe0eb41f880430c3e030a021c5df12a6264444f897f09e224a2020c01f005a0084011802709fa13e432b86510d321a9c01784fb0b5616e416c827f040201842ec919529cd007e01680270042008c27e84f90cae194434c86a7005e00cc031825323a654ec00f86b900a100ce01680210046009c2cd84fd09f2195c32886990d4e00bc27d85ab09fe16e401985d90bbe4fbc14094e700c21ae4311859500a100ce14882570996011401983ad05b2526a019c3b1040600cc04282332702335c05e80411c5a41cc8a890408083080c1d88041124e256c4b38cd5179e0e1c4854041876208748178ded201a409410f8217077e24144f688ab0eb215bc58e403384060fc403580bd1e560874772402f89f60ec42cd85ab04ae13fc27e807f006e04bc1018629005e012c0358daf043a368a017c4fb09fa04bc10182910b3616ac12b80032702474c05e82a51c0e045c0874027804600842dc80b10082009c0178033080a010c25180eb093e01741d8839b00922d2c02380550f8a2f342f4844512750156503890900ce21ea023c221008d0126479896300ce21aa023c5b9080a2d2c52b8bcd088a281a021c02f004e01040318021005a01142dc815700aa027c052804b05061902019c02f004e010403180b1004200b402285b909362e4c0ab85290af601d402a9395193600cc1f8809f009500ce96b83e50c92177a017c0270082018c01980b10046008401680450b72011c0ab85730af601d402a80ed0a520b9c129892912a623dc4c2898f00961c644ca8b130902064442c882721ca18c4319897f0bda16fc2e189830a6e2644a94802f0cf6197c324864b149e010a023c0270b3a2a7c02440278082018c01980b1004600b42658045039215e40ab8497092a124402e8039004e094c49489531306263c43685ed008e17a2013c491073612542ee84970072017421c845908aa015c493895b10d625bc4af8cd5004e17140a18e2c80af177401c805d1696015c2ee803900ba24cc4348ad90b5202241e18e7480af2d2c1cd805713d2089c43b405799aa2f3c1df83bd0436366a020c0330162008c016804500ae07242bc8157092e1254248805d007217741cd804108b211740464041892a177424b803900ca094c494898f12fe1714020406589220e6c24a85dd092e00e402e804508ae11a4032892712b61e0c43540658bba00e402e8b4b00da01944a3893310d224dc56c83c3008e480a032c39b0bd21f14032406d8736177401c805d0ad6019411385ed111101961cd85b9030a1e0c43d40578066008c010802d012e01b4024857b00aa015c042833d0911015e12989530e323ba410e8f2e809300cc0588023004200b4022815700ae126424e80390bba01fc02482531251015e02b808500fe316c0608489013a02642ee834b00ca249c1b7853680cb0e6c2dc840500ca24ec5118a070bda1f142f440658bba0e6c0328937142628642fd853680cb2d2c2ee8065083e17b452b89fb08323352032c7c50395015e2dc8405008a094c4a989851306263c2f68145259a0ec41eb805700c901b604b80330162008c01080450b7201b40ab84a301d6127c24d807f07361014129806480db025c0198023004200b42ce855d0af6015406c93430c82254c47b8085130a26541b1825b05060ce417b886d0262120c0cf873d0dce023c01f806c812f008401680450b72025c54f849b02ae2e4c2bd805501be0294294833d2a5209dc04d824e812f2a7c0108097010a0934022809b021a17e401684a30c26) (ReplayFast.packedGroup 6 0x84c941914e86ef006c9b14375805e1b421b7d35f290e4272081c4d1002e49545fb810286cf07ac781435b828e42d21acc14721350d5e0f58c1086ab369c00f8f04869b0d348814353828e43721a8c1eb005d0d361488394868300e4a7f85e0867f191c71b43398c8e3bea19bd5131ca10cd6845821d23ca3bf2199c1eb02690cb677e831f1c010cae323908c864f191c83c432380264b52190c01b20f90c7e00681e928fd0c4e2218312863b110c00b8313a2ae12b492a430d8826086c20142a5898e4d741cf83b7081645d2143c21b0ecd0666208819884ff05ec02c423b88862392010c23b004209fa11dc0211fb900be3a890f90d66178c0ef81dd054e08cc8b9924d0c45008614382a5005e08ec010830122520c4c323830c804300bc14382a5014e44a401086471bb22fec7f4431b86fe08dc33186b50d0a106c328431386263f5218cd1b50976306a189cfd11fae3f64313823f0886181492e881d095a447a187c23f14e90a1e152802f050e3f4a186cfe901aa3faa182c22325b10a96182802f04760dfc0a380210bca191c7f08fe9054a3faa185c4430596461a184c4d10886225a182c02f06fe08ec0a38fd3060a40047ff82a51fe50c166168ddd20023ffc0f4828484db006c25a86df25ea12b43d5826c82d71b7ca12402f82d600bc638412b89524732017c12b02d6008411d912903d6191c6638cc31fd21044017821d0956448467e83fc859f08fca3a412b82d60b3c0104003800604aa180c00325c10bfe0018c2485fb000c5f642f98006463a179c00315c50bc6001920c85d3000c91842e58006466a16ec00323e90b5e0019188800f000c00342cf8476191c1588fe8859708fc22182a282d705ac7f782cb1fa50b360f5815085973ff47f281eb0036054636e91070eae0542164c44326ed0b0e3528b448567087411e82b282d708ec7f7816b1fa50aee3cc880d018105ae15d8ff31ffe104400d8677043a100c0b5900109621acc95b855b0cca132c3cc82c1854e08c215dc003070245bc7ff90010be608fc6ee821d0567521c89b927e85630874156c01b08224bdc0b542a9843a4b62152c23f0886521c3b282a3902e2f0a14ec40b18050a6e8789356850f3ff47ff81eb050d0a4e0f48266850f000c9709001050b08fc8a390f1290d0a060e6820e84ff191c7ed426f8822006c36f819884db0fe41d5426b876e453a134c1e91ad5099e36d914684c7000c1bf8ae2813f027c1d9425f800619dc63285df05a60b643328a112785095e001935d098e0f8c1ef839f29b215540ab8a1109be52a212ac44b048e16a2120c003231508ee7fb86471fc508de00185bc846b0efc9364115808e0a949c6402b801604540154231a1f21d441d493cd03bd08b61238c48844f132c5994105877a0412112c0030be1087e00c8ba2842f132c3369335166507e60fc83a9095212b45f1838e83f31e843d287970f720e3c25583fc83ef247c01b41f58a0a140401b41f389222dd20ecc1ab00fd074e3408200839745140ef410b82c6042a0e1c0d1176a2c8484c41bf8c0a48eca7141bb9bf2389c0f58dea836f124c0e341b5848608fc77841b380fa160423741738c4e05ca0d2c18d0b59068624c83ea833f067c751821b2079067e11082f0833708748ae4173a23220240b9418b843a062a0ccc7bf0f3e0ff42559100832f4ce488890ee8327134488a4181954e32640c081f320b5064600d948a831707cc2d741898c8e42020c2c0152745060e00d800f1bd506060f48c9882ff3bec11e904682e707b42e64171852e50320b6c09516a105ae9c6922929b1059e20885f682cb508c80a415f887208cc92941518512077a0a7c4cb24ad05361239461029745e49ad414983d2451a0a3c00322dd051610d820e81ff15f407f81b482870e04271413b89f6138a08bc363022d04de157942a826b08f4886413380b2016c1098860825f10540af8011283504ae2f39230823310949c5411784fe501a087c4ff0ef9043699081b30b020ed2081c01728e903ee0f58017220903e63db94e281d748ec8dd40e984364bfa06fc6472149036605a8fee81af087484040d5968a43c4a6f40c38c8e3d9203bc0c300ee3bb2061c23d0486417a060c41122020e4405fc4b1076e1dba05ec4e11906198408e858102c502c62bc9366815b127c2e883c4815309c413a8bbc814f4f841e9809f813e30c41d8409f91ae4b3204bc2a12471023e1bf8bfc811b12fca724079801e2e7a03ac279040101b605983ca80d702d463140678b021aaa032c49b2729015e05b86ba80ab0ccc5e5404b89260d5a024c5490d45011e33b865106364e32022c6690af61992021c2ef051d0106115827925f100c62508031297100ce11e844503ba45f41fd402b878607b401592a8805f006c208821d221e4404288879b0f3e43dc400874d041e08342fb912103b20ca412f83010d3e0b14999402d873631640c986770b3a53a2014c66b0cca2efc633857d09fa055a013c6471ea5008e32390468043191c7e7401f844649fa001c02d004e13e427e8657003e00840018a7929d6186416886648007008400f802d004e13f427c86510d32195c2cd84fb0b56095c27f80030d06043c0148b5b03ea18a40114029806e526c03c86150bb1008e148812f03ea4e0405e81171c0d008600f802d004e13f427c86510d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x132c24284e9031a06f4a0b8661196500ce6018c4108161da411e80330657073c1064327803e03e4182c2d70641065600b8f6f185a3df40f5835681f3007c0ca80f90a360b06222823d05810956123935b22fe2fd207cc64705f2007c0ca80f906020be400f8195001a380c17c8305212a112c12a83ab039e20fa182c2f9212a1344265823d002e0be42258f571f56198460f818d054e45ea07cc647003641ec222851b0126420c182840901f10c16359907b222a132ca5442c18e920ffc0e787b70ea246e20cac195003e0bf42f1801b05d20c9a0f3c64720f5065600f800d002e006c17c819503ce024c1cc832b06aa0cfa0f3c00d002e006c1eb9479060a0b020cac00d00360be4200809303ce0652200c00d002e006c1eb85e528f10f5e098907b215e428c7078f6321ea02f47db435583d6066c2004305833607ac18240938c8e024a19fcf832a2638ba160c00d002e3de4a898e2483cf146c006801b047a475c10e87690e921ef421c8b490816079c11792f11c29079e8548c031c3d07960f18354832b42ec7188c2d219d024e28d800d002623e412384470df61edc0c7819522821d4440b807126aa44c4302848f03ce079404994190e05007e160801f1e021b5487b91091e4d007e00f82f905820cfc1a0c44506810ec615381e104662e9c3118495078a11c42ba8b7a86a3524c84b4341847a455c1eb813922a90cfe1a086d106ce43541d894db005d0b0600f82f905820fd419f86d10c8e0c4c78183511e0d0cfe1fa86df10261e7c3df94e30886191c7828f070182178c1748efa8583007c160944f067d1026841835120fd0cfe36882f9067e191c203d09106a2425219fc6d12282112c1239349292650ec92a8073067e3f0a202c33321ad0f76a3d909085830be400f944f05810ec61db933d239a10e42658a9f0ba24ada160c6d10cee0d9c1d886b3256e199426582c08763191c84a43678dba2074368844b048e50ec92a8b9d054e132c31286090cd50cfe1538c3c81931b743b491d7067d007e1b380c905f2007c78a83b11e4a07ac78082ef0b5e087479343b19e4e0e0410e8f0105de4b642d78dab03c6051c1aa436781920d9a1b7c23d0eae1da41b74367847a03bc01e43579efe0a147c04355845e2cb41ee8579014611d21a0c33321a1052611e80ef210d0326064814906ae1b743a58769043a44241b381d48293032417c8341197e0d5419c8381028e146c8ab8b2b0dba10e42088757045e05221a0cf21043a1b743b490fb1dfd0c16323909081930be4064834106090d5648392f086830e0436e876923ae1b7c3df88f9047a03bc0a390a0867f191c849430585f20e0436e876923ae424ca338189828e4362064c6df0f7e1b74064818911f20dfc36e8769028e475c86741898ed2475c86040c98dbe1efca3c864720f23e1c845401f85f203240c4801f1e2a3c747938e3d060a36ac1e98c2d1e4a07ac608874b07621ef421c916a860b0c1471e401f8312032417c833f06820d5400f8e81059a3a8200fc405082a007c2038e27059a3812203c2230dba00043a586f3182201340f1926a880b4b6c8684355a1b6524c18090de86830dfc61692d51b320c7c0a38ea4867f3a4c863833f218a0b34843433f85f242f420a801f1c32088c1f2908722060a5c191d35d1edd062606482f903120c8c1a083f506ae0d5419f43578c8e3c121aac223082a2d243da86f3225e01340ea808703c621145dc43418dba1da41a08e37221238fa1a0c6dd0e9630b43238354829336bc0a48f2e86473c4c71d94591e31062606482f90dbe1efc1a0832306ae062447c83011d520b34743418983120c0474f43578dba1d2c1ab830128b21b7c3df88f90803191c850435783120c0486c835721ad0c8e36e8769185a100419182e90bc63aac8848e8688031b7c3df88f9063e191c701434181920be41a084011cfa0b3474a44018dba1d2c200945928ed10068608357217d0d061bf81470682100474c43418dbe1efc47c831f28fe385c0f1867707ca0d02200d0c328b2433a0ddc1e903750626a49831f014e388a064c2f9019206248528e8b21563c348598415003e384411186dd00021d2c3798c11009a078c0f5808707ba42c20c4c1891c7247c4746418983123c2ca2c8f0e83131004a2c818888031b743b491d72159032612080c8869b0d3400043f9863e42521fac6471dfd0fce3238f568193032417c86df0f7e0fcc1fa8e93297e42f21fac6df0f7e0fd47488f871d2d0fd636f87bf297e51e21f9c2f90dbe1efc05d83f31d263c5485e84130a32145497a92e909de355c6ad84b7218e1f7421e916a87e7146ca3c40c985f21b7c3df80010e1e0fcc1fa8297220603243238e928193032411184b5218d0fd67b68f6f1f0e3dca1f9d0851cfa421c7aa8413096a180a1f1c1471e8d0e7615794d0807b47c484c401f844600f400f42b39df637fc159908086634794225821d0241072e92e81e30c4a0582090c23f23ca0f5c36f81350da2524ca1d82190662207c0f3914127f60e740384109816a048402b810909960a9c0e543db816a09021ecc21b17e2420a1ebc23d224d0f563b4913287974f3ca0f43c79cde00447a343b3828e40fa1d7c14720390eb6a898de287530fa41cbc1270ef90e561668f2481f73ad407d8f2487232cbc2e7438f828e420a1bdc3b706f3) (ReplayFast.packedGroup 6 0x36042c6412180e603ee36e836e80e703ec2f18073024204d47828f0105d209bc77d41418822444a09ac445047a1acc05e412181f60bf419a40fb80e60be407d83a1270e04347838f05047e087453d92ef081610446d38c031df504368f88121214103ee03980fb1e0e3bf4782823f043a521c3b48763225e49fc6d38c2d29063bea07dc073066a17942f982b3026a0ac40f48e0880e70be477f807305f203ec849821d10560a9c35994ce81f70cc484a407385f201cc77f4093847e0782039c2f900e6421417e909480e70be484282470bf229cc09a835703ca39fa019c147059e3c1a00fc033003e0be4039810d0126050400d82850c8e03ec1958f0c850b050400680170036024c00284450c8e0a140f58299055e063c1aa91b30eae1ea4380871b233201bc9f483b7010e044c01b831f828e38aa14cc005288a0a6415ec147296d0a669aa8c410ead0a16002943d06aa0d4a0a0c0930282053616686471e490506a488093800a050400d801701263c0428d814d09a2445c1fa414da8be0ce422182a51d5d024e00b800501263d6484b81eb02960d62049c0170a36024c0c9833882830d0478086d50e4e1b743ab874b0dbe1efc00280d106ce04f40a681eb26ae4d7c88381d5057a0cbc12e81410f46134492c83b70fae110459584b1053246d463e414d828e3cb2086c033029a006c006810d050a3c5478080fb1e1a544c6d54285821a00cc3238f0303d63bf414282fd1e0d0a161428f04821b0534006801700360be400f803300e604c40868647063e039c1aa80b9065a52c4715951321690cb60028327828e432218fc3d7287904360a6801705f2007c0198073021a425c7ac81eb0296426c17e90868297111c123814b26a904360a682f9003e00cc0398005012604340f5814703364282122c005028e4232086c14d05f2007c01980730126005c00d8ebd01ce04320a6c2f9003e00cc039814d048a0e543238245848a3c5479282fd059e3ca2122c31f03d6146c36e86df0daa1d2c3ab87bf0e4e07549af821327ea0ff4105840b027e057402f8e3682830cbc36a87270a36455c10581410f022e3a11cc1eb0a361b7436a910722ae1d2c3ab88070e4e07549af81df027a0c0c12282390bfe0af42e585cd0d8213cc372431f9e2e0bf479686dd0ed2537c795414da922007c01982f9029a01ca086c01f000a051c0198131219a42e4053810d18f6080c1d5414d829a0ccc117d4b1213d053636f87bf11f20d42039c32d00e6005c0a68f1d15963c7c77f8eb303d602cc76382af09a20c9a0a6c005029a0c7c12a414d802e08bc225814d0c8e50da196c07300360034064801b002e00343238f77217a42aca898e208193421483d80a71c0501ce03980c90293191c78e40c9800a52cc0a3840480e701cc77f4033803e0be40a4803301920cb400d8017001a105c7868eb5115e36aa20bc6470a36001418583f5828e3c1a196c0c900661b44196800507bb051c1658f28865b0e84323832c86cf110ca71432d8a3600140a3938722ad032601983f51e3900ce064801b002e0cb4222836700660f740c782af047a45ea1eed44507ba0c04a5b43dd98820e763b4946680670d9c006801b20fa00cc7024367802e146c04981930c8e0ce600281471b150cb6064800d002e006c1968f77215622bc710432d81920c7e00b8647045f00140a3822e81930d0400280c906ce09560a390d4845f42548479455089609520a4c01f045e052418f85e506723c3218fccbf1e2908be00f82f907ba0524002822f001a0c7c19685e5081e0e741da8439186e0d6a207c005071d0cb6006801d292200140a3832c845f007c17c83dd029200141178017081e179420b8647288a0d541ad4417a0fa024c17e9082881f08bc00b840101be191c07cc0f91c3110067009079115e3d52117c6df0f7e10042f29491045d0e76265839d0c8e13847dc422f9bfe41f4117843929c51006a488400881b111c1fd44019c0241e484389071805052606881491e2a2ed4793414981a2070c00d814887bb0f741fc85e5101d0fe60f390aa87bb034485e8bb521a50f5e11e82ef21fa4d7a1d5cfcb04a608f40c78b4c873307a40a8435787f2380a196c32d211903962f186b301ca2e9a1aac44702990cfe0a3909484af0edc44e40738da21d441ee401f85f2007c00d8017001a01cc12b8f1d1e1a3ad46d595131e2a0cae1bf82a5028e110c79442578c8e095a193cc4f2425095e039801f001a369c039801f002e006c17c82571df63abc77f851b04c64d7426383b7073e3b0c2059456864715e40a1425780e6007c00b801b04ae3bec19195131e2e3c6406a83011e350c8e75b8eb901aa0c0475d42579df630b41f2935d1d6106561808f8081f330b41f28322817b19dca5492690cc901ce07c801f001a005c00d832700e636fc708823d05de31341088dd30eca1d449af82571c4d01ce19380f9003e005c00d82f9017a0cac0ca8445047a0bbc16082112292146428a87650ed2102c3a8807318064d7c7be419585f2007c00b80f9064e006c05e837f028e006c00b80bd032a08f417782110eca1d449af88af2a264312195cf7705de1d7c15782631f8102f609890ab25da3d941778c4d0ebe08447dc82a70eca02f4628914117a24ac20dec7570ed20cac8dc4073888a1ea438087bd1ade46649ad80730a3a)) (q (ReplayFast.packedGroup 6 0xb0636f86dd02a21e7c3a581e305820a5c8e1910304263a8c8a787e108e50b061588f7e846301cc74082310522075a118d37f220501ce32386df033201cc7ae417184620b0418381711ec90c1e0988168858300fc17c907d0826086c186909b0456051a118c64701f6082610d86df0dba29cc3df8769046608fc107908305ce04d207dc4130dbe4bd43df84ab297d00f601e80fb018e0904102c2972206087486340c78482421a01ec0bd003e031c32381bd040a12d400f86dd0dbe4bd4984874b0f3e102c93683b7007a3a12102c2411ea9031e0638647007e41e4a538208818f104c3238ed70826086c7aa94a728fa0f547af40bd803e00cc17c823104da031c7bb8e9b211e025414b81d7017a3f04157929303cf078c01a82db180902f633b81a324ea01f421c8233040a4e9c05e86b304a1031e17c81e705f200cc00f823104da0fcc0638291052e39fc0ebd4dd27224e32063c647096a39fc04a80c7076e2f749038fab087249d2063c77d229e044c0f180c70e22075a136c26d1eee05c4847426d84da3d8c0b8907a84db0fcc0b884b52772424a118c231048242f2118c24128f101ce25a826d00e503ee1208f6e806703ec01982f900420b5c00d90ab0482429483e8677056642d435992b7216619942659109054e08c43b242b3a8ce0b2c3b242a9828e388418790d481f70b5c07d42698dba1d5c3b4914728ce07a4702419da67234340cb87b7076e132c3a8819c83130efc13440fb80660be401080fb039a41f207dc2f9004200cc07d828503110a5604a8cbb0ef908ae218822b12c109ae0f1826a850b07341429098839b1b743ba876901de054487d81db039a010a142c6df0f7e1b7440887690822442410e8ba9254a4ba41fe8d371a66059c183844108760eec28a9290846f426c88490de8313423c36e87692212434a07dc18907020be401080fb00660a1483e823701de178c11f90b4850b0e0401982f90042051c36e86df0ed2488486f94672131062607d8033214a00cc0c4420987b239ea0c4c2b1218d043684d8e81047e104c10d92ce81f703ec17c8033004242f41c086dd0ed2519c884818881f700cc17c908e8067191c16b82f90066005c00d800d01f60904200801b05f2008428d801f001a37fc0098e7b0616420c04a86b30cee4204a548665043a0a9c54a820921e500ce17c8021003e0a1436f87bf006604345a483670816300c18082239c160aa4850410d86fe0a3419f40338da2043414690950066088c7014033821a0a3484a907b00661b441d082931cfe0ea404a82950d6600bc33b94a903c6199468d810100690a562c686b30cee2dec055c31501550a4e10d834d0832424a146c6dd0ed2537c849410d8dba1da436f87bf0a36455c1b3814d0872420c2f186b32102188c10e925080671b7c3cf8f5720f612d411a8e03021a00cc73f428585ae0be40d2828d05fa0a12146c28d048242341498e00851b0be40d285f3050b41e40fdc2b1211506f612090788293443c2058148834b0904842419b8a9210b20a6c51b00e62cac1c3812a82930254003929918c2016c2a98a2c826f07ec4ce410d896a209436e92f50f3e1d2c205926d06f611ca07dc2d720f500b61f2802c80e71b7c8ab87db0f3e12bc1d1926c807b0de42394033a5a6424a00fc2f9003e00840398005016e02d401e80fb006604347928eb5280a3b22086c005016a191c019ceaf1e06005c01940fb807a0be400f802100e602d407d8017052a3b3a07dc03d05f2007c0108073016a02dc07d8f011d6a3b2414b82af0dba1d2c3ba828f1f8e304a07dc03d05f2007c0108073016e191c06880051d863bec2f28efd24b2051c9c3403d85f2007c0108073016a02dc01e80fb0036005c006810d1eca3ccc6df814d014e2cea086c647002e3f9c0f5819b293903ee01e82f9003e008403980b701f608f436e875726be3f1409b909681f700f432380fa807b0be400f802100e602d401e801b002e04347b294350bca06f47b7410d801a005c00d80b5016e191c7a98f571b723cc42f28c03034a51aa01ec10d050a00f2086c2f900e6191c06880050dba1da48eb90810bca051c9c3810c824313449d5407380e6052409082d705190a563238eb4851b006c159414d802e06f47bb412185ae052400b801b05f2007c0108295024205320dec23d188206f2090c28d1eca0484855428d8026006c745414d852a052400d824121490526039828d029a0b04146814900e60be43238f1d0da2191c1bf83dc85830b041468073052a0e52160c149051a01cc14a8f15185a0f446d5936b03d24a74764414980e60a3415982f900e60a340a4814d0c8e0ac4793416982e2191c36f86dd00021efc3cf874b0de605a2159c6471e190a661d085f90896094c12c8986852b191c039428d80e60a1611e9155051a50aa137c2412189088e0f4802e833b4ad49898c1e82ff000437986df1026105411185f7033a013a0b4c21b082652fc89d804f24ca33dc299829502d213bc39a84b680e70be400f802100e60b5c0bf412182de08f422282c10a1e04848d341e58d6600a20d2c40b09a2444a0bfc0170026006c77d907b1cf63d4c0b7824120f211140bf82c10a1e0564090c15505ce0692039c2f900e6048477f8f051e0607ac06a821d1e0e07542d7874b0e8e0b9c3de90f7041a08cc09ac5e30d66) (q (ReplayFast.packedGroup 6 0x1df428d83b7223a422a05ec1eb0826086c9fa8a8905861d2c173908d0f7a4abc2c640739eb63d5479892a11ebe03547ae403d9f52380473e811d034605bc149877d00ae0df40aa40338f521ef41114027807a05fc019801f05f2009c0398013002e003405e80f901ae008405b80b503f5035e006801702620acc06180e7060202e44578e2a8187001415e40bd80e6005c00d803d006603e405e80d91ec902f600d8017288a001487a835a80e7009c01e817f0066001400f82f900e603e40e68021016a035c36f80c30f561efc60192d707ca088c205854f0a2e10e405e8c13253a08cc0f191250102021401d809d035630e40ab40bd800a051c9614073804e00f40bf8033000a007c17c80f9039a008405b80b502e2035c039949f01be0b041ad4073a31a0b046e940278066007c17c8073004202dc05a80270bca04340098017001a02f40eb8e4a821b00cc01385e505f201cc01080b7007a001407c8fbd293e0c9a013c03305f201cc01080b5021a006c00b80271ec9043601982f900e6008405a803d000a03e40868b21288e527c1ad410d840a3dba07cc647007901ce00f8033007a191c03985e5021a005c00680f8821b007c019803d0c8e01cc2f28005028e4324016826880e7191c039801b002e003485294451c2243d4a5390b480e752c436e876928ce08da01ec1cb006605fc01e81e7000a051c08680732136500400b82cb0da101ce002814701ce04c484d807301710436019803d064200140a3817f0396007c84d907d088605ac4fb8bf1021a102c702821308e507ee7278dbf03af025496b83e503ea306a0e5c03d03ae00f483e803d039600ca0f3cf59002e00140a381e70dbe1eac3df81fb20fa426c111c4432672478c1d341fb9eb2005c0f382851f11079e0e5907d03af179484341cba10e2ed484c403d82fe00cc01e81d703ce13440e58005028e00b411141e783ce005c79b83390a360c2a0f3c005028e1b440f382cb1da1079e595840b073619dc18741d7807a00cc002814701a205fc0eb84d12106072e11f84430396050a0ebc0d1210608fc0eb403d806603440f385e5007a005c0068400807b00cc2f28005028e1b5487b908d005a08fca43803c83cf00cc002814701a241e40f3800d0be637fa0f3c033000a051c06886d521ee4204a6f908283af0344a2f80170daa43dca43908082ff0c34019800505f205fc1528005055105fe18681fb00660be40eb831b286a005c0bf90aa83af00cc0fd830d003e0be418d8021286a02dc05a8017052e3f0413682af1d364a4c04a81e703ad0c6e855801b03990c3632381fb85f2423c17c830d03f60a560068e0283f70c3414a81fb0cee097c187c3b707be227418d430d852a00cc00282a5828e00b214ac03301a20be483d41fb806600140a382f903f60a542f28e17061e430a14ac2f9006607ec0688005028e42bc1878e0e83f707ec2f2908483f7034400281470be6428a0a1c23f088616a206fcc13047e0c7a06bc00d03d24a7453a86dd0da208cc11f875721f2077c1538c47028e3f22061cdbf002e07ea05ec0170bca36f2039c443054900f61bf86dd0eae38240f49147028e088a019c2d7007a006c00680bd1272030c01e80130036007c01982f9000e035c06f90ab1d1605bc1d48095052604dc02c840b0426100c03990b481bf191c05e40d7807a02f4120801b01bd030e05e803d002e006c06140bd807a003400d8dff007a0ddc009801b05f2007c019907b048241e40038e7b02de0ea404a8293026e016420582130806420c039c2950d66050ca54403d85f200f403983991272035c32380bc81af191c7104073807a01cc6ff80d725b104260d190e902120b9c11990fd03b906261a78ae5210600bc3a24073807a0be403980c71c0a423c0c4909880e701cc1868315877e00048e684a90f2e08d2084c16f026e068c929807d02aa10e404c85250212055a186d2d9060f0874120908a84130be40d2407380e60ac470441fb852e440c10e8e2882ff0be41cc8e21017b0ac4714407385f2380a01ec01f006600f40fd80bd041201cc745809512d2084ca044073806600f40fd820900e602ec098817f2165082632380bd80e6007c019803d03f6090483c82091cf605bc1d48095052604dc4b4840b0426100c84186b301790a560d1922d0a9e026a05ec24120f202f4115c4e3295108260fd820900e507ee039801f006600f40fd822b05290ab626582a704ad0a56098816902a2078c14a8293163e453a14ac2b11d4508ae32381fb80e6007c019803d03f608ac740809512d2084c15690988457001c17c803f0436104c11541fb80e607ec01e429382de51ba12bc443047e493a0fdc033003e07ec36f86d103320c4c05e8fb121421e8c0178677279902f636e8757034602f49898c5083f709040fd4231814a050a039c2f900e60fe209bc52b03560552039c01f006600f412082f900e6191c1188e9b02de0ea404a896900b6084c2058295023a04947e082af2216078c0b081371302281468d83648463086c1a6841921a502f60d192b504ae1982039c241052639fc0b783a9012a25a402d821308160a5408e8125026e26041038d1b234d00f6039803d20fa3d9436e874b238642ca01ec0bd003e00cc01e817100e6191c73d86dd0e96075c14892ad210101ce01980bd007a05c400f80730462) (ReplayFast.packedGroup 6 0x7e17c80270056007c868801f015600ac01380171efa006c858800d1c4e544c263935d218a0e7c1db840b1a1a0c0486e401f8156005c00d803d00560be400f8f7721560214a1b91b30e9e131c9ae87f910160e7c1db90d308161724025401f8156003400b8013003600f4015801f008607ac0618097048201cc06382d71f72042474540c7848201cc15791b30eae1d3c38d87bd225e031c16b8e8b0526025420589692672084c85a926f052201ac5ef808d0226131404d818d01e1031e16b8e10818704c479c80b7016a46cc6df8f651c9e1d5c18c87a90f7a0f4c7b782230329010e17c802103d602ac00680170026006c01e802b004e007c0618097019e090403982d71c223ee4745811d012a00dc06380d5054e4d5c3b8804281ab307c6c384cb07d6050c2d090b4818f0744144829b21f5030e00680170036033ca2280c3018e034e019839c818f511406394992a26312a067c2af23661d4c3aa90f70ee643ec0e88042818f3dbc6df80a71ec902ae055802b004e0be486882f9007a031c0e68021019e02d400f83a1015600ac01380d31f8a098c85881691d4204240b781e3037648b49c88bea81a70abca4f86dd18264a7436f90dd0ed21dd411987bf026a0b9c140828e819f00f4013802b01563df436e874b2386436a063c0cf018e02d4055802b004e09ba067c0cf015600f40158027003e0be4069802105ca4312069c0ef01a608fc14b8f8325423dc2069c6dd0eea03bc02181db02a1033e055803d0056009c7e28b3b293e0e041a940c785f200f40e6802081570b3401ec03d0056009c84b94b12136035484c404b800a095201ec02b060a00ac01e82d720f900f60158027212e0be484781eb007a0b24025409785ae3d92042c2d7215501ce003837f2149012e1ba909a807b031c015c647019e012c26880ab007a03440028027003e01cc04280d3002e00ac06c838f028e382c0748103012d03660678027007a02ac0258073010a0c2406940d791ae06ca069c1eb09a200140a1814729a502167f3831d045d01ce02580cf015600f4268851b222e04c407380d1000a051c84180b9098e4d741cf83b708161e32025c03d01a200140258085048a0e3c0a380a700e5021601e80ab0096007c04280d3002e0b3a069c005028e534c06a949c810b146c00280d301ae09140a380a7010a003470540d781a2103a069c0d10472003406b80f3014e03ea025c0ab007a0344013801f0096005c83f90890da21d44117914703d2029c703404b81a23f9c844907f045e146c06c914704ce1d5c3a9800d00961ef487b83fd2266102c109839f181a017c0698dc081b308fc28d81e901b2073c10687690f7a0ff4205839b073e0f34a40841a81b32cac5f8840b043a303471640cf8c8e02ac01e8005004e007c17c80cf01b2037c0108f37016e0c740a38fb281bf146c06f80170109037e086833881b3034475e907f002e1b7c3d587bf044608ba067c0ab007a009c17c80cf01b2037c07b8129004202dc0538dcb17f63ec2094c01701f103ee06a8e08810b07ac36e86d922ae1d2c3ab8729087207549af823304161dac04240f98a361b645959157226a102c21c839f11860ed207bc24501e7035484540df867203546c240d9819e0344a58908301af035484040cf9d7a005c068907f289a146c36c8b2b22ae44d42058439073e12c425784cb019e0ed47df40cf99064222055c64701550326067877c815702ac0f5803d01a2001400f82f901ae004c00b800d052a5154a2580c9028e134484a823f168a0b0c2d487570ea6085410c843f08921ea438d87d921ee2f4c87683b707820bb483d91b5096212bc289813901ee03cc155811303821df462b879281af00f405581eb05f20014133833e8157009c17c9090807b191c01e409786023a1a025c00d002e004c74a83371b3500f616b803d004e007c17c804b0156006c0098017001a06f483f8e7b1ea637fc26881eb000e050c84180970042023e0478292812f420c04a84d100c6146c20487b70fa6538c5a484af0872102c258912516d6025c1258d46815702ac97f821d210200f497f86d121f250bc18340ab8096009c83f86df03324272025c2f920f6006c06b81a4807b0b5c01e83a1004e007c17c80d9009607ac06f80f91f4e39ec07d8017001a001c7a98dff02120474010877d27324e84297810d210616843598b7b0b1a2994055410d968a45f41b340fb83d6009c00f82f9021a00840848f53063a03ea086c23901f7102436840f9809607ac06c803d003e0be416480f90042545487c875116664d5c26582a724ae00bc7d940f98036053206fc1eb01be0622025c0d9007a009c17c8faf20fe006c0a6802101be3a0c02583151c0d012e00f81a3004e41fc00d83a105f2001c04a927500fa08cc6298095229e00d49cc93a118b6012c09440df803603ea06cc03d05f241ec00d80d785f2009c14684070da100f616b803d003606f201ec2d7007901ce8508bfb1c1500f6013801f007a41fc83c8fa725420b3c841403d807a0be40d2824100e502f6178802080e712d43ea8027003e0be48448fa91cfa2774700809500e649d421c9485211501ce25a80bb0042146c0a4403d837a0824013801f00e600f400e8203048207a400e8fa915660fbc49a82f2807b090400f802705f242247d48e01023a02f401e8e7d0042)))) (q (q (ReplayFast.packedGroup 6 0x136c02b4025804a02f402a80bd004a00ac012818901a2024c17c9033012e52847e9409781a202d409e409381a25124a1880192966402a02ad02901a240fa012c025017a015404b90230186110c7ca9017201608fc157949f012644f43ab83891141030e17c9032812f015405e80c3012e00f2061cf912022401426882af04ae0be481040978c8e3e3c26881970822406a02ac0bd00aa408c04b901701863f4c17c90330886402c09e823f28ce0674077876507122ffa061c0bd00aa408c04b82252066402c11f813d01863b8c14c82dc827b402c11f84431e82006410f86d1054640ea02ac03d07ee059401083670a361edc3dd87bf0ea2205c39486e1027a191c02a4165817a025c01e8c7508860fdc1d08647200608fc0b280c304b2094c4c382f082cb4bec18940c3823a068c02b82ad018d025e05e80c3205240fc0738def077e025c8e640c382ca06240618b2482cb08940b2403d8c8e00f20c5c64701bd062605e8c74829f0a9c0a7417f893a012493a41798a36064a05ec025017a0be40bc817f0042405c1b387bb0e5204f43db87bf0dc2205c3a8851b00a905fe0bf901680ab110c6739003047e2c9c04991472266445c30582eb05da0afc13291ab00a905fe2219003047e05fc7c78bf50f4a43dc3dc881922664c0c80d417f86fe0bc20bcc0bd0079022636f87ab0f7e088a004c00901121bf205ec2f90c8e40cc8058443047e02f47ca82af012644f43ab83b70f7a47541fd40bd8c8e0be4819844320160dfc05e82f1047e40cc01082ef00860a748a440bd8c8e402c17c8deb047e0dfc0bc80ef017905e600582f31e8105c6177851b22950096012901c82d7112c9fd4169810e01720afc42b29850546323800e829b057c0f040f7816a0b5a007c14d01ee37ac007900b05ca3e540b4800b02a105a60a6800f285a09020a8c381293e0eca0a6c0f702a200341cc80f702a24b143b4800d20de0874107828b2205023e9b98447048630cca31400f87ee03dc010814d1bd6402c0b4800f292203bc771823f011e40fa007c00f0bca408a0b4c043201505361fb802101ee0bbc0a8800d073241bc0a682b10bca41620a8c01f1bf10536006906f031641b209ac0d102690526053814901ee09040a5c0d1208d052607b904c8287007c81940f7814e03da09cd1a10cb1042605381088087010c00f903a826b007c8084117a03a007c82941098212045c094c0d10481045e07b8113a02e007c82640eb81d6538a086c5490a9a51ba084c0f70207404400f904681ef191c07b8b21048103ee208823d2291008e01180f7a0b203ce00f902281e30dc412840e982f20562073d029001e37ba055c0ab1b72003479e40ab802e02aa06fc0df0036003c6f140dfa02200346ff40d9888e5232034d16b082a2a5c034930681ab09cc08b40a986d602a2069c0b5176d033e05a90e8818f02cc628407585b201d2058c4930161019e24b80668187003c4fb40978dbe1e7c25483928087009c1208042811f11ac2f1801f0d664a8431186ff1f29010e00f902d0086408c1de808f207e025c686408f803e010c811902d011e3b8c082903c811f007c0219023018606440c18027000e00647a085bf011e007c02190230186060c0c89017205a0ef417c802105de031c11991250872025c8ba40c7a1fe0844153876522e643e411340c3803e010c8169023077a4ba404bc4112079010e16b8027804e0be400f90330c8e007c013803d85f24052013c0430c8e010c00f8027006702eca1882f9016a00f401040278086191c02180331642009c00f8f412046002c0538dea8067010c3238043004e007c7a0902d0032408c01994492962034c81f4033803e009c7a08019204640b402182af296240fc01987570125010e013801f012e010c80b80d1202252c480e83ad01a2404405d912b267e07b4004814b1cc23b6ca4083c9013f116c9664043812e009c00f8043202e031c8954043812e007c02182fd019e4cfc7a380c301a2007c79f8db5013e3d141db823f02e5033e00f8027012e010c063c0d1001640440538de2818704c406880e7004e007c05383cb204e08fc3138bd51dba52045f78439037d02ae0058de2812f001400f809701764cfc8959013202e146c2689117075d025e00f804301a2021404b8d3b202252c480e8367088600cc3db8757103a43e4a7a83a6812f009c021808501a2007c17c84d1012e008499f800b002240446f18e610156110c0cb83a508160e6c1db83e10836406c1168b291db608cc04a81ab00f902ae00f94aa812f13440138005003e146c88b80ab012e00140a384d1222e0f1c0c98ee901a240a426880e706320edc5e987a50f4e1ee489a83fd257212ba055c01f00160f8a04bc005003e051c6f74085803e404a039d14710124b7a013c01f05f2009c8198647004e0be4025c01f202900f6a5894b4804f012c323804b004e007c01e8b21014e408a01ec005003e40b401e90231746110c1d9403d8dbe1eac3df803c8097009c00f804300e603448088d3b010a012c80940859a761b7c3df800506ce0eba039c04301a2007c8088043004e007c03980a7202501ce002801f24b2110c1d7404b920e3032021c01f202d00f6002801f04460eca013c01f164a009c32381ed000a007c36e8757028e451c81f402ba02e0344808402783da007ca5882672039) (q (ReplayFast.packedGroup 6 0x62402bc381012a03ea02ac189046601540028381003e015c01286b3049609340308207057205d4014815280af0e0402b405587020e0c010802f05de08443b2801f00aa007c3a8809507020784012815f054e1acc21c802900fd06ee82c9063156a41a20d7c1af03730b5416991a2835f0cec64a8061062245620d2c2db05b2468a0ccc3810706096459a8986832b446c80491f920ad05f6002837f07060564a3785491765050e0a1906882e709ec94f414f85a25432001c003201d037e04a81a324ea05cc04d845d01af043469040c38186007c02a40c3803e0fdc06140cb8c8e00ba047c08f0c8e032617c80de811f023c32380c920c6191c8388df91662003404490688193191c831864720b241bc8388df900e241b415882f920d1023e0be808f0c8e098c7a6920520dd023e0be80c9032a0be4016808f01ad03260be814f06fe0b5c16e80cb25ae0f94064414f8c8e03dc0a741958c8e3d3459a906f238644dca43417d82fa26dc06a81951d5a47cc77b419582fa26dc323946c82fb03540be82ff034a0bfc0ca417d81aa05f40cc81a58c8e0416834906320de416483681051de506660be81958c8e41a483782b120b105f61c182dd01aa191c0a7d07120c63e847ee89fd1de50106020805c81ab025417c80d5032a04a494f807d224a06bc60c846f09224a62094c195012a04a40be814f034649d4239914f18b630642164195812a0654892807d0b0211bc2d5849303ed06560a6819481ab025406a811d23461df40a7807d224a124c0d7846e829f09cc0ca40d5812a053c1d480d5052625a40be912500fa30642c0829e82fb09c40ca40d58752025406a912500fa26a460c858106be0d8c0ab8229092211ca06ac19504e203549758473229e05f41f3842c832b0254128835f069208a403f819908e5053e04a819505260b744b4814f224a066660c8bb2829f053c3964195812a032c003817f01f701f44d48b5301f505fe04a814f04a209c406a84732346453c09381a0829f0d0c1a4834b018a01fc33586790645023e0a6825106c20804047414d86e209cc04740cb819626a41af836106c60532065c0cb04a20d7c1b0814d84520804a3840cb84e2035497580cb234504a6054825106be3072074c23301ad037e0079068817f191c83140858852055a017c01f005e405c0428129202102160398003032900be042801f05f205fc0179015029a037c05f901a81bf066480b803d004a0e1406f8095034a04743be91a3076e078c0fc80e908164064239805b03fa053c23c41a5807a0e1406f809503323f3c80b80250d66146c7c781a5203219dca5483a90cca2efc54a809a834b13441de942f03f21e9c1c6927c829b05fc017803d070a405c0d280df1bc60efc3d186d1029a3e3a0d2c03d0332405c01286b302de02d409b80950526102c0fc83b7077a00dc1cb9019023a08aa0ccd0171e7a4c2480d402f85f205fc7308015202a104c012901703f20edc1de90192766078c80d802f0575062e4d4912505262f7c22e91ca817f104436f92e9017e06641de903a8313007c01e417f803e40440d29012813b055c04e809a829f19dc35b814f1a4a19920a7c6b72951035e04a80d72249053687c814d029e4a1a0b9c09508da076205fc6df25ea4ba440980be82cb0044997415f8ea243e41d3826b03b9053687c8751029a325a0a0c445088e42a207dc345005103a61de86b301d20a9c8b982170cc903a60ef92130e9e132c3fc839081cb03942384073803e0be4074805701860e2c1bf935d2a260edc80d901901f6051c039901c81d3007c0d240e786d203a206cc0b702c903062d5817e813f16940af4069816648b201ec03d1dc632e401ec03d00d240b417c809e80d3532401e8cb505fa01a400194bc80d30bf408481410182062c17c94bb05f2111c8918021016a1b7436886d522ae1da48a086f50f72143c06c840d031a514c03440c185f240e481480e71bde08f436e86df0eae20443cf911920860304822414185f2042460b935d08160f44a5e8173081a1edc3a8814126a905ce9ae83d10212091c9ae83b71bd240d40b990368283191c07dcacf1bc501a60c48068807b00f4805802505f240cc021830120461acca54903d0996050201ed4c9007a111401286470372178c174850f0b1a0b9c80880fb203506e635985e3088a0fdc1d083ff222a1edc2658751256e45cca5483b0836715dc0dc41a5860200920cec44522ae12b49d54195860240720c9cbdf0a0a01aa0c4c413082239b2034ce6300d2409a0b4c52d0f1605542c08be082cb068c0a9413d804a40aa074c525040e03a2091c003207d02f600b8088813f025c80b4093804a40b2047c095180901c61e187fa8013056c64a8154800717e405e81090126027c80b80ab1db6000c80880d10dbe1b4436a87bf228243dc17c90152246023c7e740038126027c0558edb1bc6090c36f86d10daa1efc8a090f72592084c0018447081a0024038840b02d23982001c0032029027e05e864705f2025a049c0bd08c2048c80b8f3d015640540499011096a406c98b9010812702f423090151bc63cf404f85e52032406c09e80931cc104f63138221082a17d49468810824702f423080c38c8e025a049d4810836024a05ec02500ad025e0079032812746d41e7928f2902317202bd01300ab191c816402b8246) (ReplayFast.packedGroup 6 0xe40508061008e198c2db83c50d1d00e691393990eba00e201fc00507020e0c238810b0b4a125c248803e808b0e041c184df016211c42d28497092200dc01fc05b16d604740c3403180560e0c004801b003a0e042db80570f8e00c4118917280630e042db838305720d1c19d861d092a11c42ba858c8057002400d801d06c20da417b802b13520e041c1858d0aea0392015c09d0039002600d801d070216dc1c1802b0146028404a806708e202942ba857f001203ec3314009800a0024335402b803600741c0802b00fa4a7c0d4803f0062010615c81e480630dfc0d280d500624e44a56403f80560a4c2058969042605bc00d807d03524a7c21c801d00520dfc1c1818b052207148a7817d076e0b9c0ca402b8036007401f837106d208a41c083830f8e16dc02c805d02ee12448df81c70056187201fc01b003a00141bf83810b6e0e0c01f84710b324db42ba857f085a056c30e8baf040d00fe24884930077010401c4031834a0112015c37f0b6e0e0c54980650d1d006e21c801d000a0dfc1c182330c2a00c4015801b00c60254236845d049a00fc149803b085900fe00e85f900520e0c01f802100a601540248b4704fe0bda02ad00b02e2400a029c38300e901261c1837f0092014c82682ef10ea27848a48411106d014ea7187bf0dc205c4a4390508093416482b8171208d006e018802b0872006c12780a10091006e0148a59007a08cc1bf838107060d0c19e80c7019e274401092450376006c82b817920a901261c083830f8e00c4015801d0c3216dc127881504e604ec4b4805900720f9c07a8ce10d2d00c61c083830692019c03d8581102a211c238402b86fe00a44db801d000a0e041c180310146028404a824f08e20cf42ba802b02b60082018c01d000a0dfc1c18031009216642ce846d0aea056c19e8815085a0172024c37f07020e0c02487c7273a11c401c80370b4a0b7c13984c9022a0802024c031003a001422e824b049a00ec04d805500c206949c8804581aa195a01dc5a301ad00c61bf8029136e00741c08383004202a401580310076011497c805c808b168c2ab81f30aaa04e48ac403b803a0e0c1c0802906fe26dc01080a9005600c4a2e809a8063309c23885a50922061c02d402b8c2a08cc21c80050b6e11b40768a5928ca4914061401d87020e0c0158259003a00c41bf812880630e041c18259012a306403e858108de16ac248849325324a7c0fb402b805200741bf89b707020e0c0158a5904a6017c0cc89870062067401d402b812a449403f834904a202a493a814c803b00a4015811d024a2744022809500a6007421c807f0692094415c827112d22d4c07f866a803b00a41c1801d009201d6a659068803b00a4015811d024e27440228053012a018c092803f003a01fc440834904a20ae412d8273027626fc045893d0b7e0afc9828706809300a4015811d13a2011409383810706306403a80490aea0a4c297407587060e0460c802b023a00a409389d1008a014c5ae823306fe16dc03b802100ea0ffc3dd8729011a05740bd813f05ce1a5c1a581b715262e140bf408d86fe0e0c5d9946e80ef0014a2940758a364164805904d003603ba029c09507020e0c892807d0b0211bc248829300ad01161c08383007a296412c8253008a006c02f8199130e00c4090803b8486419a018c1b520d500ae01483810706007401580750142025452c80310076078c10085bf00a6017e02f9061088e419a02fc44b088a41aa029c03d008a006c12983810706096452c80bb000a06644f788b3130e070427a8053081612141c38a1d00be01ac06e8d5d134a0084a9a8061058e2594192811b16320c0c12e8723289e345c1ae405f81b6468402f4053800a2824029860d01b9011612983810706096452c837f20ae01dc0a0898680630dfc03a80a3008a0e041f5809500620284320816080eb0114015837f070200dc01a8075040206849714075806a010401b83e7008a01d41bf8383239501d601a8037000a0dfc1c080e100ea0f9c2eb8651272e010203ac075021d011601580050b56011404681f5006e00d407083e90ca201d49cb805c811b166c2d18029000a0dfc1c08383012a2964046850109f60fa401880d30a5e057c010816313a2063c082891b095a245a046c0a1005601142d5837300750116283803b006e02840e9402b854200ac002808c805700ac06f80fb0089037e1b0800507020e0c04a9125034a06e43be807d0b0230640e4806b0361011600280df007600dc16c82d3014603740708553008a055a06fc37f0702037c0fe80310342010206fc37106fe0e0401a8be7014619042ed40c38222274204ec2b501f62d5a012c025200d00a6014802e80570d840784029831200a41c08383003e00ac01086472066010c04986b305de533c6458095054e027487f92b70466489c5d3402b803e0624014800507020e0c01580df004a030c09e409d812a137c0808107234601f404e8273021a06bc2c6415f823a00141bf838117d600ec2cd84fb0a02034c085413b86fe0e0405082710072043e0d0805c805300a4073818881f70dfc1c082e105c619fc33e8be681cf0e0406a81b90cd20114271813b021d035617082e323450156002837f07060dac0b680e7085900a61bf838100aa03ec00f803d012a01f40d482b900521acc06a40fb80aa))) (q (ReplayFast.packedGroup 6 0x51453882c505f60ca49fe4011830a1b4c42588270dce106403c801507720ef4008932d260d00468a68221152e098404886dd259220449d285f4801300bc80140079ce200247a44005800a001a005c015003900160028647002100160178021209e004400580270bca006c0028df12006003436f87ab29da097a002d0030016004401385e5003613440028c0307ca102c0148e710d8a01d40cb814720a500a6009821b0dba1b543a586f515ca01340f19208804f00bc01440218042009c8014021804e008482480270052029c6f88bfb20a10086013802d002200a41809053001649c405e94cc8023004400f811300660044002801f0033051c0914011a016044c00f8005028e023c007d40b1ce5002e008800f001603cc0e1800b000a00640a380928033007c008c00f001600fc05b9443005241647ee801920160a5c912906e801f0084598800b007e003c82680b71fba41bca218e73002229fa007c01f007e0084007800b016651247a08093007a4e2c08c840b1cd2067c0b24021801e002c01094b10125008600f80750016510c00b800f20c602241809070801f002c2f28031005a003c005c021001600b617c80748017191c010803f005a00dc0598f49016e3f6c0a48df1001603e2010c2f9005a00fc05b81090c8e00e401080b30156530461b40398c8e012a01bc647026a191c014402d805a191c065803f0052414405b8fdb01663d2459885e71ce200ec1b6402d8082032c01f80b3016e01d43238fdb1e9200b46f8800b260252c4829402d807e02dc02080cb0c8e3f6c014807501663d24180905308860d9c3db802d102e413c82880370c4e03ac738816b00710106323801a807f010c020803f01a23e5400f89f2807f00fc021c9d100e602e40988043003e191ca244043805e3e6a020cfa70c8e3ee201fcfad01a22cfa01dc40b0442059201cc0e914b100de28d812f082a1be2007c00f209900d608481511be22fec827403185f2010c0a140298296413200ec413284d006e0179048801303dc0048c15003614b4020819a80370f6c0b780b502aa007416b801a803b00240208c1512d22f7c03581930a9e00c40ab81ab034e02bc1b8812c803700740b780b502aa00240208c1512d200a401e803505ea00c413a828305ba16dc03393970c3e536400d403582de02d40aa8009008230542a784bf02ae10b42c0878a8053469c0b780b502aa00240208c15000e04dc97581a3008a055c17a84b9185500760b780b502aa00240208c150312001c09b92eb034601140ab84bf05e900268cf816f016a00dc004816901ee00240b780b5006e084c00e82e7031200d4205807522be143c5f08599005210b201ac029006e05bc05a80071aa900a601b816f016a002400e831103120b9c109859d17c2143c296807522be102c01a8228801300dc01e821302de02d400482e5007206340d3803b06d60da41888b8d005207fc8d3819309622ec4287815701ee08940c4807514b24acc015844507fe1edc3da9141225e01bc0ea808700b6102c24d91c7221e17740c0403b80760a84004803b24f60a4401c81a7006e2054109816f00c201b401a827d007e027c042403f834e117c1728009007a00fc23883ed0312014416e85dd003500fe205803d09220624028807514b24acc02f874307f500ee01c81a705ca002401b8815007a05bc5ef806b03262ec408f815700c20b7401a827904fa16dc24884990c3e17740c4801b94b2006c01d403985ca002401b8815042605bc05a80cf02aa0b9c287852d0d1a1494295818900ea00e40c9803f02ad00e61508037019e0c440c4816f016a055429680750a1e0b9c030827b026500de05a8049062e00dc0d1814f00c203340b9403782de00dc02480390132016c24882a1019a020a01cc16f016a00dc0aa85250a5a00e40244037816a05bc02385a3098a00da023c1ab009205bc02381570132016c1508491019a0202028c5e30c3d011e02380490b5600e68d080f70071012605a800702de01248e8918480932f7c262819300d605bc05a80d90346047c0aa8207026e00d40608156808f02d411240458b46153c6a8403f807e2962020c969093a305201fc133041e0fc424b87690c421ef402f83fe807741bc6fc906320e201c48364039885a00d201bc0071aa100d60b7805b04f63052018c0b5000d00ae05f9048805305ec0598069171a038a004c00905e1001e0048006803b05640d981528037191c1c083832096412422290530486261a004c37f0b6e0e0c00e80090036018c01486230c3609dc1279465018a0cf433580510056137c34b84630a9601940568157014600ea015c0090052006c03185b7003a188c30d827728ca19ac1278051067a0e0468d858c80531acc00e401b803a00a452c86b30056007400491250496025403f85b70c3600c40dc80fd2346006c10040318b6e0074004861b012a00ac93a9125049a01fc335866501fe0354913875d234500ae00e8009224a093404a807f0702039c020401b806e175401a40098062002400d801d0b6e00ac04a846d08ba01f40d686b30c3a00e426d80ff152a055c8d1877d0cca174c9d04039812a01f41bf83810b6e1874335866301fa489c532877c805700c401583830012006c00e800506fe0e042db87c7008a00fc2cc859d26da15d42bf81110cc2187433182b70992) (q (ReplayFast.packedGroup 3 0xbc17c8097003640cc00281831bd60efc36f879f251640f2003c00d14d2001c0058022800f0be403a80070036179401a40078742001a006d04d0192001a005c00705f201d41588034800f00b4003904d001e001c005904d286641ba005c00d000a37e2003c647000e3f6c0058e710036004c00680051be1004e36f93010f3e414c00283011be2040c1df812b0469001e005801b000e005c18990530602414498481028017006c00580130c8e411c1808313022d002e10d84130016191c6828d0929aa01e43a58769002a448489d814514e208ec0f881ef05f60ca4124401b8056007c065902c802b1da43a58ae5050e) (ReplayFast.packedGroup 2 0xc00f80008007001c000c8f1005e00043238030800300041bf800300e60e2c0a3802480070004002830100050016000837f01960062000c0090002191c80540018196408c17c9033000a39a42098191005e025c00d94e10002204c379819f207a059c008804e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38582 : (runProg 6 (evenMask 217) (s38582,get4 s38582 0) p38582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h69 h82 h83 h85 h89 h105 h114 h115 h118 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s38582 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3764,(R Z7470 u105 105),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1037 u82 82) u83 83),Z4582,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1899,Z5759,Z1899,Z1899⟩,⟨Z2807,(R Z6830 u89 89),Z2807,Z2807⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4020,(R (R Z7692 u89 89) u118 118),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1245 96),Z4774,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z6134,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z3092 122),(R (R Z6985 u89 89) u105 105),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z548,Z4210,Z548,Z548⟩,⟨(R u32 Z1523 32),Z5070,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R (R Z6384 u82 82) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3388,(R (R Z7121 u89 89) u105 105),Z3388,Z3388⟩⟩,⟨⟨Z717,Z4384,Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5234,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),(R (R Z6636 u105 105) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3578,(R Z7274 u105 105),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z155,Z3826,(R Z7523 u82 82),Z155⟩,⟨(R u21 Z1105 21),Z4630,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1951,Z5955,Z1951,Z1951⟩,⟨(R Z2838 u115 115),(R Z6856 u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z391,Z4068,(R (R Z7723 u89 89) u118 118),Z391⟩,⟨(R u122 Z1349 122),Z4814,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u112 Z2074 112),Z6209,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3182 u61 61),(R Z7016 u105 105),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z595,Z4242,Z595,Z595⟩,⟨(R u96 Z1561 96),Z5133,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2319 u61 61),(R (R Z6432 u83 83) u118 118),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3434,(R Z7147 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z749,Z4436,Z749,Z749⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨(R u112 Z2476 112),Z6732,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3642,(R (R Z7325 u83 83) u105 105),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z258,Z3868,(R (R Z7552 u82 82) u118 118),Z258⟩,⟨(R u21 Z1163 21),Z4694,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1988,Z6038,Z1988,Z1988⟩,⟨(R Z2890 u118 118),Z6897,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z473,Z4114,(R Z7771 u118 118),Z473⟩,⟨(R u32 Z1419 32),Z4917,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2179 122),(R Z6298 u83 83),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7055 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4288,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z5183,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R Z6518 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,(R (R Z7208 u82 82) u105 105),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4486,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1826,Z5309,Z1826,Z1826⟩,⟨Z2645,Z6758,Z2645,Z2645⟩,⟨Z3671,(R Z7370 u105 105),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3976,(R Z7597 u83 83),(R Z299 u66 66)⟩,⟨(R u32 Z1209 32),Z4740,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,(R Z6084 u118 118),Z2016,Z2016⟩,⟨(R u123 Z3044 123),(R (R Z6948 u82 82) u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z509 u66 66),Z4166,(R Z7833 u118 118),(R Z509 u66 66)⟩,⟨(R u96 Z1457 96),Z4971,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2235 123),(R (R Z6352 u82 82) u83 83),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3328,(R Z7087 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z678,Z4336,Z678,Z678⟩,⟨(R u96 Z1644 96),Z5213,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),(R Z6584 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3515,Z7248,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4540,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1857,Z5524,Z1857,Z1857⟩,⟨(R Z2680 u114 114),(R (R Z6793 u82 82) u83 83),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3715,(R Z7435 u89 89),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3800,(R (R Z7493 u82 82) u83 83),(R u1 Z36 1)⟩,⟨(R Z1041 u82 82),Z4592,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1923 u69 69),Z5800,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2812 u51 51),(R (R Z6834 u89 89) u118 118),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z354,Z4034,(R Z7699 u89 89),Z354⟩,⟨(R u57 Z1258 57),Z4779,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u48 Z2045 48),Z6145,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u125 Z3135 125),Z6993,(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨(R Z559 u67 67),Z4218,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1533 32),Z5091,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),(R (R Z6407 u83 83) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3395,Z7128,Z3395,Z3395⟩⟩,⟨⟨Z721,Z4394,Z721,Z721⟩,⟨Z1725,Z5241,Z1725,Z1725⟩,⟨(R u48 Z2458 48),(R Z6674 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3614,(R Z7300 u105 105),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,Z3830,(R Z7527 u82 82),Z161⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4646,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1963,(R Z5977 u83 83),Z1963,Z1963⟩,⟨Z2843,(R (R Z6864 u105 105) u118 118),Z2843,Z2843⟩⟩,⟨⟨Z400,Z4080,Z7737,Z400⟩,⟨Z1362,Z4868,Z1362,Z1362⟩,⟨(R u57 Z2086 57),Z6253,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,Z7023,Z3211,Z3211⟩⟩,⟨⟨Z612,Z4258,Z612,Z612⟩,⟨(R u32 Z1574 32),Z5143,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,(R Z6494 u89 89),Z2336,Z2336⟩,⟨Z3446,(R Z7154 u105 105),Z3446,Z3446⟩⟩,⟨⟨Z764,Z4444,Z764,Z764⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5280,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6739,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3649,(R Z7344 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z265,Z3876,(R (R Z7579 u83 83) u89 89),Z265⟩,⟨Z1173,Z4710,Z1173,Z1173⟩,⟨Z1994,(R Z6046 u82 82),Z1994,Z1994⟩,⟨(R u122 Z2984 122),Z6907,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z484 u9 9),Z4124,(R Z7778 u105 105),(R Z484 u9 9)⟩,⟨(R u32 Z1426 32),Z4923,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2184 u105 105),Z6310,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7061 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z650,Z4300,Z650,Z650⟩,⟨(R u96 Z1606 96),Z5189,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R Z6541 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3493,(R (R Z7216 u83 83) u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4502,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,Z5385,Z1843,Z1843⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6766 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3680,(R Z7379 u105 105),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z310,Z3986,(R (R Z7605 u83 83) u105 105),Z310⟩,⟨(R u32 Z1216 32),Z4751,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z6109,Z2021,Z2021⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R (R Z6952 u82 82) u105 105),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z518,Z4178,Z518,Z518⟩,⟨(R u21 Z1471 21),Z5057,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2247 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3337,(R Z7091 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z694,Z4344,Z694,Z694⟩,⟨(R u96 Z1648 96),Z5220,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),(R Z6602 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3524,(R Z7252 u118 118),Z3524,Z3524⟩⟩,⟨⟨Z992,Z4554,Z992,Z992⟩,⟨Z1864,Z5581,Z1864,Z1864⟩,⟨Z2748,(R Z6798 u82 82),Z2748,Z2748⟩,⟨Z3722,(R (R Z7439 u89 89) u118 118),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3816,(R (R Z7512 u82 82) u89 89),(R u1 Z40 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4604,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1930,Z5832,Z1930,Z1930⟩,⟨Z2821,(R Z6841 u105 105),Z2821,Z2821⟩⟩,⟨⟨Z378,Z4050,(R Z7706 u89 89),Z378⟩,⟨Z1307,Z4799,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z6154,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7001,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R Z564 u67 67),Z4226,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1547 96),Z5098,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2300,(R Z6414 u83 83),Z2300,Z2300⟩,⟨Z3417,Z7133,Z3417,Z3417⟩⟩,⟨⟨Z736,Z4410,Z736,Z736⟩,⟨(R (R Z1735 u33 33) u50 50),Z5253,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R Z6718 u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3618,(R Z7310 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z186,Z3858,(R (R Z7534 u82 82) u118 118),Z186⟩,⟨(R (R Z1147 u82 82) u118 118),Z4662,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z1973 u118 118),(R Z6002 u105 105),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2864,(R Z6874 u118 118),Z2864,Z2864⟩⟩,⟨⟨Z405,Z4090,(R Z7748 u105 105),Z405⟩,⟨(R Z1383 u59 59),Z4905,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2136,(R Z6266 u105 105),Z2136,Z2136⟩,⟨(R Z3236 u59 59),Z7044,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z618,Z4270,Z618,Z618⟩,⟨(R u32 Z1578 32),Z5147,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,(R Z6504 u89 89),Z2348,Z2348⟩,⟨Z3455,(R Z7177 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z771,Z4458,Z771,Z771⟩,⟨(R (R Z1814 u67 67) u115 115),Z5290,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),Z6744,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3658,(R (R Z7348 u89 89) u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z287,Z3880,(R (R (R Z7583 u83 83) u89 89) u118 118),Z287⟩,⟨(R (R Z1196 u83 83) u85 85),Z4722,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2002,Z6065,Z2002,Z2002⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z6911,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z491,Z4138,(R Z7797 u105 105),Z491⟩,⟨(R u96 Z1440 96),Z4929,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2204,Z6318,Z2204,Z2204⟩,⟨Z3319,Z7073,Z3319,Z3319⟩⟩,⟨⟨Z660,Z4312,Z660,Z660⟩,⟨(R u32 Z1630 32),Z5198,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2386 112),Z6556,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3500,(R Z7223 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z900,Z4516,Z900,Z900⟩,⟨Z1847,Z5422,Z1847,Z1847⟩,⟨Z2671,Z6771,Z2671,Z2671⟩,⟨Z3688,(R Z7402 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4002,(R (R Z7614 u83 83) u105 105),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z4760,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,(R Z6118 u83 83),Z2025,Z2025⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z6960 u83 83) u89 89),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4192,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1489 u61 61),Z5062,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2255 48),(R Z6370 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3359,(R Z7099 u83 83),Z3359,Z3359⟩⟩,⟨⟨Z703,Z4358,Z703,Z703⟩,⟨(R u96 Z1652 96),Z5224,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R Z6609 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3555,Z7259,Z3555,Z3555⟩⟩,⟨⟨Z1004,Z4562,Z1004,Z1004⟩,⟨Z1868,Z5658,Z1868,Z1868⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6807 u83 83) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3741,(R Z7448 u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3821,(R (R Z7516 u82 82) u89 89),(R u1 Z44 1)⟩,⟨(R u21 Z1100 21),Z4618,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1943,Z5883,Z1943,Z1943⟩,⟨Z2833,(R Z6849 u105 105),Z2833,Z2833⟩⟩,⟨⟨Z383,Z4058,(R (R (R Z7713 u89 89) u105 105) u118 118),Z383⟩,⟨Z1324,Z4805,Z1324,Z1324⟩,⟨(R u112 Z2067 112),(R Z6190 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3158,Z7005,Z3158,Z3158⟩⟩,⟨⟨Z590,Z4234,Z590,Z590⟩,⟨(R u96 Z1557 96),Z5110,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2310,(R (R Z6422 u83 83) u105 105),Z2310,Z2310⟩,⟨Z3427,(R Z7140 u118 118),Z3427,Z3427⟩⟩,⟨⟨Z740,Z4426,Z740,Z740⟩,⟨(R Z1759 u114 114),Z5262,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2472 112),(R Z6724 u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3633,(R Z7316 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3862,(R Z7542 u82 82),(R (R Z190 u66 66) u67 67)⟩,⟨Z1155,Z4678,Z1155,Z1155⟩,⟨Z1977,Z6029,Z1977,Z1977⟩,⟨Z2876,Z6891,Z2876,Z2876⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4102,Z7755,(R (R Z455 u89 89) u105 105)⟩,⟨(R (R Z1407 u83 83) u89 89),Z4912,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z2162 u58 58),(R Z6274 u118 118),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u125 Z3252 125),(R Z7048 u118 118),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z634,Z4280,Z634,Z634⟩,⟨(R u32 Z1582 32),Z5160,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R Z6509 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3462,(R Z7195 u105 105),Z3462,Z3462⟩⟩,⟨⟨Z775,Z4474,Z775,Z775⟩,⟨Z1819,Z5304,Z1819,Z1819⟩,⟨(R u113 Z2517 113),(R Z6753 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3665,(R Z7355 u105 105),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3884,(R (R Z7590 u83 83) u105 105),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4734,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2009,(R Z6074 u105 105),Z2009,Z2009⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z6928,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z501,Z4150,(R Z7808 u118 118),Z501⟩,⟨(R u96 Z1450 96),Z4937,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2224,(R Z6330 u118 118),Z2224,Z2224⟩,⟨Z3323,(R (R Z7082 u82 82) u83 83),Z3323,Z3323⟩⟩,⟨⟨(R Z669 u69 69),Z4326,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1637 32),Z5208,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2390 112),(R Z6574 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3506,(R (R Z7241 u89 89) u105 105),Z3506,Z3506⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4530,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1852,Z5473,Z1852,Z1852⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6782 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3704,(R Z7407 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z336,Z4012,(R Z7688 u89 89),Z336⟩,⟨(R u96 Z1238 96),Z4769,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2029,(R Z6127 u89 89),Z2029,Z2029⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z6967 u83 83),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z541,Z4200,Z541,Z541⟩,⟨Z1519,Z5066,Z1519,Z1519⟩,⟨(R u112 Z2269 112),(R Z6377 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3380,(R Z7103 u83 83),Z3380,Z3380⟩⟩,⟨⟨Z707,Z4370,Z707,Z707⟩,⟨(R u96 Z1656 96),Z5230,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),(R Z6630 u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3564,(R Z7267 u118 118),Z3564,Z3564⟩⟩,⟨⟨Z1015,Z4570,Z1015,Z1015⟩,⟨Z1873,Z5744,Z1873,Z1873⟩,⟨Z2787,(R (R Z6811 u83 83) u105 105),Z2787,Z2787⟩,⟨Z3760,(R Z7463 u118 118),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R (R (R Z7490 u82 82) u83 83) u89 89),(R u65 Z31 65)⟩,⟨(R (R Z1038 u82 82) u83 83),Z4586,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1919 u69 69),Z5760,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6831 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z4022,(R Z7693 u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1247 96),Z4775,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z6136,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z3094 122),(R Z6986 u89 89),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z550,Z4212,Z550,Z550⟩,⟨(R u32 Z1530 32),Z5071,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),(R Z6385 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3392,(R Z7122 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z718,Z4386,Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5236,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),(R Z6638 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3589,Z7279,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3827,(R (R Z7524 u82 82) u105 105),Z158⟩,⟨Z1114,Z4634,Z1114,Z1114⟩,⟨Z1954,Z5963,Z1954,Z1954⟩,⟨(R Z2839 u115 115),Z6857,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z392,Z4070,Z7733,Z392⟩,⟨(R u122 Z1352 122),Z4817,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 Z2076 112),(R Z6216 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3184 u58 58),(R (R Z7017 u105 105) u118 118),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z600,Z4246,Z600,Z600⟩,⟨Z1570,Z5138,Z1570,Z1570⟩,⟨(R u125 Z2329 125),(R Z6433 u83 83),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3437,Z7148,Z3437,Z3437⟩⟩,⟨⟨Z761,Z4438,Z761,Z761⟩,⟨Z1770,Z5267,Z1770,Z1770⟩,⟨(R u112 Z2477 112),(R Z6734 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3644,(R Z7326 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z261,Z3873,(R Z7553 u82 82),Z261⟩,⟨(R u21 Z1164 21),Z4698,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1989,Z6041,Z1989,Z1989⟩,⟨Z2891,(R Z6903 u82 82),Z2891,Z2891⟩⟩,⟨⟨Z475,Z4116,Z7772,Z475⟩,⟨(R u32 Z1420 32),Z4920,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2180,(R Z6305 u89 89),Z2180,Z2180⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7057 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z645,Z4290,Z645,Z645⟩,⟨(R u96 Z1603 96),Z5184,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z6533,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3488,(R Z7209 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4490,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1828,Z5368,Z1828,Z1828⟩,⟨Z2646,(R Z6759 u118 118),Z2646,Z2646⟩,⟨Z3672,Z7371,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z300,Z3978,(R (R Z7598 u83 83) u105 105),Z300⟩,⟨(R u32 Z1210 32),Z4742,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,Z6085,Z2017,Z2017⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z6949 u82 82),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z510 u66 66),Z4170,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1458 96),Z5007,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2237 u105 105),(R (R Z6357 u82 82) u89 89),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3331,(R (R Z7088 u82 82) u105 105),Z3331,Z3331⟩⟩,⟨⟨Z680,Z4338,Z680,Z680⟩,⟨(R u96 Z1645 96),Z5215,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),Z6586,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3517,Z7249,Z3517,Z3517⟩⟩,⟨⟨Z989,Z4542,Z989,Z989⟩,⟨Z1858,Z5562,Z1858,Z1858⟩,⟨(R u125 (R u113 Z2718 113) 125),(R (R Z6795 u82 82) u89 89),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,⟨Z3716,(R Z7436 u89 89),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3810,(R (R (R Z7494 u82 82) u83 83) u105 105),(R u1 Z37 1)⟩,⟨(R u21 Z1044 21),Z4594,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1924,Z5813,Z1924,Z1924⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6835 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z374,Z4038,(R (R Z7700 u89 89) u118 118),Z374⟩,⟨(R u57 Z1261 57),Z4780,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u48 Z2047 48),Z6148,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u125 Z3141 125),(R Z6994 u105 105),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R Z560 u67 67),Z4220,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1534 32),Z5093,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R Z6409 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3397,Z7129,Z3397,Z3397⟩⟩,⟨⟨Z723,Z4398,Z723,Z723⟩,⟨Z1727,Z5242,Z1727,Z1727⟩,⟨(R u48 Z2460 48),(R Z6676 u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3615,(R Z7302 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3831,(R Z7531 u82 82),(R Z165 u3 3)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4650,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1968,(R Z5978 u83 83),Z1968,Z1968⟩,⟨Z2844,(R Z6865 u105 105),Z2844,Z2844⟩⟩,⟨⟨Z401,Z4082,(R Z7741 u105 105),Z401⟩,⟨Z1368,Z4870,Z1368,Z1368⟩,⟨(R u57 Z2089 57),Z6257,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u59 59) u61 61),(R Z7027 u118 118),(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨Z614,Z4262,Z614,Z614⟩,⟨(R u32 Z1575 32),Z5144,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u125 Z2337 125),(R Z6497 u89 89),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3449,(R Z7158 u118 118),Z3449,Z3449⟩⟩,⟨⟨Z765,Z4446,Z765,Z765⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5286,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6741 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3651,(R Z7345 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z267,Z3877,(R (R Z7580 u83 83) u89 89),Z267⟩,⟨Z1184,Z4714,Z1184,Z1184⟩,⟨Z1996,(R Z6050 u83 83),Z1996,Z1996⟩,⟨(R u122 Z2985 122),Z6908,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z486,Z4126,(R Z7782 u118 118),Z486⟩,⟨(R u32 Z1430 32),Z4924,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6313,Z2189,Z2189⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7062,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z651,Z4302,Z651,Z651⟩,⟨(R u96 Z1607 96),Z5193,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z6542 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3495,(R Z7217 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4506,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1844,Z5389,Z1844,Z1844⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6768 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3682,Z7384,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z320,Z3990,(R Z7608 u83 83),Z320⟩,⟨(R u32 Z1218 32),Z4753,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,Z6110,Z2022,Z2022⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z6953 u82 82),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z519,Z4182,Z519,Z519⟩,⟨(R u21 Z1474 21),Z5058,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2248 48),(R Z6361 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3339,(R (R Z7096 u83 83) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z695,Z4346,Z695,Z695⟩,⟨(R u96 Z1649 96),Z5221,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),(R Z6604 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3525,Z7253,Z3525,Z3525⟩⟩,⟨⟨Z993,Z4556,Z993,Z993⟩,⟨Z1865,Z5585,Z1865,Z1865⟩,⟨Z2749,(R (R Z6799 u82 82) u105 105),Z2749,Z2749⟩,⟨Z3733,(R Z7440 u89 89),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3817,(R (R Z7513 u82 82) u89 89),(R u1 Z41 1)⟩,⟨Z1095,Z4606,Z1095,Z1095⟩,⟨Z1931,Z5836,Z1931,Z1931⟩,⟨Z2822,Z6842,Z2822,Z2822⟩⟩,⟨⟨Z379,Z4052,(R (R Z7707 u89 89) u118 118),Z379⟩,⟨Z1309,Z4800,Z1309,Z1309⟩,⟨(R u112 Z2061 112),Z6155,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7002 u105 105),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z565,Z4228,Z565,Z565⟩,⟨(R u96 Z1548 96),Z5100,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2302,(R Z6416 u83 83),Z2302,Z2302⟩,⟨Z3418,Z7137,Z3418,Z3418⟩⟩,⟨⟨Z737,Z4414,Z737,Z737⟩,⟨(R (R Z1736 u33 33) u50 50),Z5258,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R Z6720 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3619,(R Z7311 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z187,Z3859,(R (R Z7539 u82 82) u105 105),Z187⟩,⟨Z1148,Z4666,Z1148,Z1148⟩,⟨(R Z1974 u118 118),Z6005,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2865,(R Z6887 u82 82),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z434 65),Z4092,(R (R Z7749 u105 105) u118 118),(R u65 Z434 65)⟩,⟨(R Z1385 u59 59),Z4906,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2141,(R Z6267 u105 105),Z2141,Z2141⟩,⟨(R u125 (R u123 Z3248 123) 125),Z7045,(R u125 (R u123 Z3248 123) 125),(R u125 (R u123 Z3248 123) 125)⟩⟩,⟨⟨Z621,Z4274,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5152,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R (R Z6505 u89 89) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3456,(R Z7181 u105 105),Z3456,Z3456⟩⟩,⟨⟨Z772,Z4462,Z772,Z772⟩,⟨(R (R Z1815 u67 67) u115 115),Z5293,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),Z6749,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3660,(R Z7349 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z288,Z3881,(R (R Z7584 u83 83) u89 89),Z288⟩,⟨(R (R Z1197 u83 83) u85 85),Z4726,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2004,Z6066,Z2004,Z2004⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z6912 u118 118),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z492,Z4142,(R (R Z7798 u105 105) u118 118),Z492⟩,⟨(R u96 Z1444 96),Z4930,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2212 u59 59),(R Z6322 u105 105),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3320,Z7074,Z3320,Z3320⟩⟩,⟨⟨(R Z665 u69 69),Z4314,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1631 32),Z5200,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z6569,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3501,(R Z7238 u89 89),Z3501,Z3501⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4518,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1848,Z5459,Z1848,Z1848⟩,⟨Z2672,(R Z6772 u105 105),Z2672,Z2672⟩,⟨Z3699,(R (R Z7404 u82 82) u105 105),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4006,(R (R Z7618 u83 83) u118 118),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z4762,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2026,(R Z6120 u83 83),Z2026,Z2026⟩,⟨(R Z3077 u59 59),(R (R Z6964 u83 83) u105 105),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4194,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u125 Z1502 125),Z5063,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u48 Z2259 48),(R (R Z6373 u82 82) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3372,(R (R Z7100 u83 83) u105 105),Z3372,Z3372⟩⟩,⟨⟨Z704,Z4362,Z704,Z704⟩,⟨(R u96 Z1653 96),Z5225,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R Z6610 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3559,(R Z7260 u118 118),Z3559,Z3559⟩⟩,⟨⟨Z1005,Z4564,Z1005,Z1005⟩,⟨Z1869,Z5720,Z1869,Z1869⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6808 u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3756,(R Z7454 u105 105),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R (R (R Z7517 u82 82) u89 89) u118 118),(R u1 Z45 1)⟩,⟨(R u21 Z1101 21),Z4622,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1945,Z5887,Z1945,Z1945⟩,⟨(R Z2834 u115 115),Z6850,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z385,Z4062,(R (R Z7714 u89 89) u105 105),Z385⟩,⟨Z1328,Z4806,Z1328,Z1328⟩,⟨(R u112 Z2070 112),Z6201,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z7009 u105 105),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z591,Z4236,Z591,Z591⟩,⟨(R u96 Z1558 96),Z5116,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,(R Z6425 u83 83),Z2313,Z2313⟩,⟨Z3428,Z7141,Z3428,Z3428⟩⟩,⟨⟨Z746,Z4430,Z746,Z746⟩,⟨(R (R Z1761 u66 66) u114 114),Z5263,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2473 112),Z6725,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3635,(R (R Z7321 u83 83) u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3863,(R (R Z7546 u82 82) u105 105),(R (R Z191 u66 66) u67 67)⟩,⟨(R u21 Z1159 21),Z4682,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1978,Z6030,Z1978,Z1978⟩,⟨Z2885,Z6892,Z2885,Z2885⟩⟩,⟨⟨Z459,Z4104,(R Z7759 u118 118),Z459⟩,⟨Z1413,Z4913,Z1413,Z1413⟩,⟨(R u122 Z2176 122),Z6278,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3264,Z7049,Z3264,Z3264⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4282,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5163,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R Z6512 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3463,(R (R Z7202 u82 82) u83 83),Z3463,Z3463⟩⟩,⟨⟨Z777,Z4478,Z777,Z777⟩,⟨Z1820,Z5305,Z1820,Z1820⟩,⟨(R u113 Z2520 113),Z6754,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3666,Z7358,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3885,(R Z7591 u83 83),(R (R Z295 u66 66) u69 69)⟩,⟨Z1201,Z4735,Z1201,Z1201⟩,⟨Z2010,(R Z6076 u105 105),Z2010,Z2010⟩,⟨(R u123 Z3031 123),(R Z6932 u82 82),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z504,Z4154,(R (R Z7818 u105 105) u118 118),Z504⟩,⟨(R u96 Z1451 96),Z4938,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u123 Z2225 123),Z6334,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3325,(R (R Z7084 u82 82) u89 89),Z3325,Z3325⟩⟩,⟨⟨(R Z670 u69 69),Z4330,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1639 32),Z5209,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2399,(R Z6575 u105 105),Z2399,Z2399⟩,⟨Z3508,(R Z7242 u89 89),Z3508,Z3508⟩⟩,⟨⟨Z941,Z4534,Z941,Z941⟩,⟨Z1853,Z5480,Z1853,Z1853⟩,⟨(R (R Z2676 u114 114) u115 115),Z6784,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3706,(R (R Z7412 u83 83) u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z346,Z4014,(R Z7689 u89 89),Z346⟩,⟨(R u96 Z1241 96),Z4770,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,Z6129,Z2030,Z2030⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z6982 u89 89),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z542,Z4202,Z542,Z542⟩,⟨(R u32 Z1520 32),Z5067,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),(R Z6378 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3384,(R Z7118 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z714,Z4374,Z714,Z714⟩,⟨(R u96 Z1657 96),Z5231,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),(R Z6632 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3566,Z7268,Z3566,Z3566⟩⟩,⟨⟨Z1034,Z4574,Z1034,Z1034⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5745,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2795,(R Z6812 u83 83),Z2795,Z2795⟩,⟨Z3761,Z7464,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R (R Z7491 u82 82) u83 83),(R u65 Z32 65)⟩,⟨(R (R Z1039 u82 82) u83 83),Z4588,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R Z1920 u69 69),Z5764,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6832 u89 89) u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4026,(R Z7697 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨Z1250,Z4777,Z1250,Z1250⟩,⟨(R u48 Z2041 48),Z6138,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u125 Z3133 125),(R (R Z6987 u89 89) u118 118),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z554,Z4214,Z554,Z554⟩,⟨(R u32 Z1531 32),Z5072,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R (R Z6405 u83 83) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3393,(R (R Z7123 u89 89) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z719,Z4390,Z719,Z719⟩,⟨Z1712,Z5237,Z1712,Z1712⟩,⟨Z2453,(R Z6656 u118 118),Z2453,Z2453⟩,⟨Z3591,(R Z7283 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3828,(R Z7525 u82 82),Z159⟩,⟨Z1121,Z4638,Z1121,Z1121⟩,⟨Z1957,(R Z5973 u82 82),Z1957,Z1957⟩,⟨Z2840,(R Z6858 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z395,Z4074,(R Z7734 u105 105),Z395⟩,⟨(R (R Z1354 u82 82) u89 89),Z4854,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2079,(R Z6237 u82 82),Z2079,Z2079⟩,⟨(R u125 (R u122 Z3190 122) 125),(R Z7018 u105 105),(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨Z605,Z4250,Z605,Z605⟩,⟨Z1572,Z5139,Z1572,Z1572⟩,⟨(R u125 Z2331 125),(R Z6436 u83 83),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3439,(R Z7152 u105 105),Z3439,Z3439⟩⟩,⟨⟨Z762,Z4440,Z762,Z762⟩,⟨(R (R Z1786 u33 33) u51 51),Z5272,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6735 u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3645,(R Z7328 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z262,Z3874,(R (R Z7557 u82 82) u118 118),Z262⟩,⟨Z1166,Z4702,Z1166,Z1166⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨(R Z2892 u118 118),(R Z6904 u83 83),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z478,Z4118,(R Z7776 u105 105),Z478⟩,⟨(R u32 Z1424 32),Z4921,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u122 Z2181 122),(R Z6306 u89 89),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7059,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z647,Z4294,Z647,Z647⟩,⟨(R u96 Z1604 96),Z5185,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z6535,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3489,(R (R Z7210 u82 82) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4494,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1834,Z5374,Z1834,Z1834⟩,⟨Z2647,Z6760,Z2647,Z2647⟩,⟨Z3675,(R Z7377 u105 105),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z308,Z3982,(R Z7599 u83 83),Z308⟩,⟨(R u32 Z1212 32),Z4743,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,Z6105,Z2019,Z2019⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z6950 u82 82),(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z511 u66 66),Z4172,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1463,Z5053,Z1463,Z1463⟩,⟨Z2242,(R (R Z6358 u82 82) u89 89),Z2242,Z2242⟩,⟨Z3333,(R Z7089 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z692,Z4340,Z692,Z692⟩,⟨(R u96 Z1646 96),Z5216,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),Z6588,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3519,(R Z7250 u105 105),Z3519,Z3519⟩⟩,⟨⟨Z990,Z4546,Z990,Z990⟩,⟨Z1860,Z5563,Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R Z6796 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3718,(R (R Z7437 u89 89) u105 105),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3811,(R (R Z7495 u82 82) u83 83),(R u1 Z38 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4598,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1925,Z5815,Z1925,Z1925⟩,⟨Z2816,Z6839,Z2816,Z2816⟩⟩,⟨⟨Z375,Z4042,(R Z7701 u89 89),Z375⟩,⟨(R u57 Z1267 57),Z4782,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2048 48),(R Z6150 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u125 Z3147 125),(R Z6996 u118 118),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R Z562 u67 67),Z4222,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1535 32),Z5094,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,(R Z6412 u83 83),Z2292,Z2292⟩,⟨Z3399,(R Z7130 u105 105),Z3399,Z3399⟩⟩,⟨⟨Z724,Z4402,Z724,Z724⟩,⟨Z1730,Z5247,Z1730,Z1730⟩,⟨(R u48 Z2461 48),Z6714,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3616,(R (R Z7307 u82 82) u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z184,Z3832,(R (R Z7532 u82 82) u105 105),Z184⟩,⟨(R (R Z1145 u85 85) u118 118),Z4656,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1971 u118 118),(R Z5986 u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2861,(R Z6869 u118 118),Z2861,Z2861⟩⟩,⟨⟨Z403,Z4086,(R Z7743 u118 118),Z403⟩,⟨Z1371,Z4875,Z1371,Z1371⟩,⟨(R u57 Z2095 57),Z6261,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u59 59) u61 61),(R Z7040 u83 83),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z616,Z4264,Z616,Z616⟩,⟨(R u32 Z1576 32),Z5145,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u125 Z2341 125),(R Z6498 u89 89),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3451,Z7159,Z3451,Z3451⟩⟩,⟨⟨Z767,Z4450,Z767,Z767⟩,⟨Z1796,Z5287,Z1796,Z1796⟩,⟨(R u112 Z2482 112),Z6742,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3654,(R (R Z7346 u89 89) u105 105),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3878,(R (R (R Z7581 u83 83) u89 89) u105 105),(R Z270 u5 5)⟩,⟨Z1194,Z4718,Z1194,Z1194⟩,⟨Z1998,(R Z6058 u89 89),Z1998,Z1998⟩,⟨(R u122 Z2988 122),Z6909,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z488,Z4130,Z7783,Z488⟩,⟨(R u32 Z1431 32),Z4926,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2191,Z6314,Z2191,Z2191⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩,⟨⟨Z654,Z4306,Z654,Z654⟩,⟨(R u96 Z1608 96),Z5194,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R Z6549 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3496,(R (R Z7220 u83 83) u105 105),Z3496,Z3496⟩⟩,⟨⟨Z894,Z4510,Z894,Z894⟩,⟨Z1845,Z5398,Z1845,Z1845⟩,⟨(R (R Z2651 u50 50) u51 51),Z6769,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3683,(R Z7388 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3994,(R (R Z7612 u83 83) u105 105),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z4754,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2023,(R Z6113 u82 82),Z2023,Z2023⟩,⟨Z3052,(R (R Z6954 u82 82) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z522,Z4186,Z522,Z522⟩,⟨(R u21 Z1480 21),Z5059,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2249 48),(R Z6365 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3341,(R Z7097 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z697,Z4350,Z697,Z697⟩,⟨(R u96 Z1650 96),Z5222,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),Z6606,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3533,Z7257,Z3533,Z3533⟩⟩,⟨⟨Z999,Z4558,Z999,Z999⟩,⟨Z1866,Z5603,Z1866,Z1866⟩,⟨Z2750,(R Z6800 u82 82),Z2750,Z2750⟩,⟨Z3735,Z7445,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3818,(R (R Z7514 u82 82) u89 89),(R u1 Z42 1)⟩,⟨(R u21 Z1096 21),Z4610,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1934,Z5870,Z1934,Z1934⟩,⟨Z2823,Z6844,Z2823,Z2823⟩⟩,⟨⟨Z380,Z4054,(R Z7708 u89 89),Z380⟩,⟨Z1312,Z4802,Z1312,Z1312⟩,⟨(R u112 Z2064 112),Z6156,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7003,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z567,Z4230,Z567,Z567⟩,⟨(R u96 Z1549 96),Z5106,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2304,(R Z6417 u83 83),Z2304,Z2304⟩,⟨Z3424,(R Z7138 u105 105),Z3424,Z3424⟩⟩,⟨⟨Z738,Z4418,Z738,Z738⟩,⟨(R (R Z1737 u33 33) u50 50),Z5259,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),Z6721,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3620,(R (R Z7313 u82 82) u105 105),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3860,(R Z7540 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨(R u21 Z1149 21),Z4670,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z1975 u118 118),Z6006,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2866,(R Z6888 u83 83),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z437 65),Z4094,(R Z7750 u105 105),(R u65 Z437 65)⟩,⟨(R u123 Z1396 123),Z4907,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2145,Z6270,Z2145,Z2145⟩,⟨(R u125 (R u123 Z3249 123) 125),(R Z7046 u105 105),(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩,⟨⟨Z622,Z4276,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5157,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R (R Z6506 u89 89) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3458,Z7184,Z3458,Z3458⟩⟩,⟨⟨Z773,Z4466,Z773,Z773⟩,⟨(R (R Z1817 u67 67) u115 115),Z5298,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),(R Z6750 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3661,Z7353,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z289,Z3882,(R Z7588 u83 83),Z289⟩,⟨(R Z1198 u85 85),Z4730,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2006,Z6070,Z2006,Z2006⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6913,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z497,Z4146,(R Z7799 u105 105),Z497⟩,⟨(R u96 Z1445 96),Z4932,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2214 u59 59),(R Z6324 u105 105),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3321,Z7076,Z3321,Z3321⟩⟩,⟨⟨(R Z666 u69 69),Z4318,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1632 32),Z5202,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),Z6572,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3503,(R Z7239 u89 89),Z3503,Z3503⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4522,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1850,Z5464,Z1850,Z1850⟩,⟨Z2673,Z6773,Z2673,Z2673⟩,⟨Z3701,(R Z7405 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z334,Z4008,(R Z7619 u83 83),Z334⟩,⟨(R u96 Z1235 96),Z4763,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2027,(R Z6125 u89 89),Z2027,Z2027⟩,⟨(R Z3078 u58 58),(R Z6965 u83 83),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z537 u3 3),Z4196,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u125 Z1508 125),Z5064,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2260 48),(R (R Z6374 u82 82) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3375,(R Z7101 u83 83),Z3375,Z3375⟩⟩,⟨⟨Z705,Z4366,Z705,Z705⟩,⟨(R u96 Z1654 96),Z5226,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z6613,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3560,Z7261,Z3560,Z3560⟩⟩,⟨⟨Z1010,Z4566,Z1010,Z1010⟩,⟨Z1870,Z5733,Z1870,Z1870⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6809 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3758,Z7455,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3824,(R (R Z7518 u82 82) u89 89),Z141⟩,⟨(R u21 Z1102 21),Z4624,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1946,Z5895,Z1946,Z1946⟩,⟨(R Z2835 u115 115),(R Z6851 u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z386,Z4064,(R (R Z7718 u89 89) u118 118),Z386⟩,⟨(R Z1330 u58 58),Z4807,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2071 112),Z6202,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3180 u58 58) u61 61),(R Z7011 u118 118),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z593,Z4238,Z593,Z593⟩,⟨(R u96 Z1559 96),Z5122,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2316 u61 61),(R Z6426 u83 83),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3432,(R Z7145 u105 105),Z3432,Z3432⟩⟩,⟨⟨Z747,Z4432,Z747,Z747⟩,⟨(R (R Z1762 u66 66) u114 114),Z5264,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2474 112),(R Z6726 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3639,(R Z7323 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3864,(R (R (R Z7547 u82 82) u105 105) u118 118),(R Z193 u66 66)⟩,⟨(R u21 Z1160 21),Z4686,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1981,Z6034,Z1981,Z1981⟩,⟨(R Z2887 u118 118),(R Z6894 u105 105),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z471,Z4106,(R Z7769 u105 105),Z471⟩,⟨(R u32 Z1414 32),Z4915,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2177,(R Z6293 u82 82),Z2177,Z2177⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7053,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4284,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5173,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3464,(R (R Z7204 u82 82) u89 89),Z3464,Z3464⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4482,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,Z5306,Z1821,Z1821⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z6755,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3668,(R Z7363 u105 105),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3886,(R (R Z7592 u83 83) u118 118),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1203 32),Z4736,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2013,(R Z6081 u118 118),Z2013,Z2013⟩,⟨(R u123 Z3032 123),(R Z6941 u118 118),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z506 u66 66),Z4158,(R Z7819 u105 105),(R Z506 u66 66)⟩,⟨(R u96 Z1452 96),Z4945,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2232 123),(R (R Z6349 u82 82) u83 83),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3326,(R Z7085 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z671,Z4332,Z671,Z671⟩,⟨(R u32 Z1642 32),Z5211,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,⟨Z3510,(R (R Z7243 u89 89) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4536,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z5505,Z1854,Z1854⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6786 u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3708,(R (R Z7416 u83 83) u105 105),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4016,(R (R Z7690 u89 89) u105 105),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1242 96),Z4771,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z6131,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 Z3087 123),(R Z6983 u89 89),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z544,Z4204,Z544,Z544⟩,⟨(R u32 Z1521 32),Z5068,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),(R Z6380 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3385,(R Z7119 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z715,Z4378,Z715,Z715⟩,⟨(R u96 Z1658 96),Z5232,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R (R Z6633 u105 105) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3572,(R Z7272 u105 105),Z3572,Z3572⟩⟩,⟨⟨Z1035,Z4576,Z1035,Z1035⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5746,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2796,(R Z6814 u83 83),Z2796,Z2796⟩,⟨Z3762,(R Z7468 u105 105),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3799,(R (R Z7492 u82 82) u83 83),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1040 u83 83),Z4590,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R Z1922 u69 69),Z5797,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2811 u53 53),(R Z6833 u89 89),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z353,Z4030,(R (R Z7698 u89 89) u105 105),Z353⟩,⟨Z1255,Z4778,Z1255,Z1255⟩,⟨(R u48 Z2044 48),(R Z6142 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u125 Z3134 125),(R Z6988 u89 89),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z557,Z4216,Z557,Z557⟩,⟨(R u32 Z1532 32),Z5083,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),(R (R Z6406 u83 83) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3394,(R Z7124 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z720,Z4392,Z720,Z720⟩,⟨Z1723,Z5239,Z1723,Z1723⟩,⟨(R u48 Z2456 48),Z6660,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3613,(R Z7296 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3829,(R (R Z7526 u82 82) u118 118),Z160⟩,⟨(R (R Z1142 u82 82) u85 85),Z4642,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1959,(R Z5974 u82 82),Z1959,Z1959⟩,⟨Z2841,(R Z6863 u105 105),Z2841,Z2841⟩⟩,⟨⟨Z398,Z4078,(R Z7736 u118 118),Z398⟩,⟨Z1360,Z4861,Z1360,Z1360⟩,⟨Z2084,(R Z6250 u89 89),Z2084,Z2084⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z7022 u118 118),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨Z606,Z4254,Z606,Z606⟩,⟨(R u32 Z1573 32),Z5141,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2335 125),(R Z6493 u89 89),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3445,(R (R Z7153 u105 105) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z763,Z4442,Z763,Z763⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5277,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6737 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3647,(R Z7343 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z263,Z3875,(R (R Z7578 u83 83) u89 89),Z263⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨Z1993,(R Z6045 u82 82),Z1993,Z1993⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z6906 u89 89),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R Z483 u9 9),Z4122,(R (R Z7777 u105 105) u118 118),(R Z483 u9 9)⟩,⟨(R u32 Z1425 32),Z4922,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2182 122),(R Z6307 u89 89),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7060,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z648,Z4298,Z648,Z648⟩,⟨(R u96 Z1605 96),Z5186,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),Z6536,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3491,(R Z7211 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4498,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1840,Z5383,Z1840,Z1840⟩,⟨Z2648,(R Z6765 u82 82),Z2648,Z2648⟩,⟨Z3677,(R (R Z7378 u105 105) u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z309,Z3984,(R Z7601 u83 83),Z309⟩,⟨(R u32 Z1215 32),Z4746,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,Z6106,Z2020,Z2020⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z6951 u82 82),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z512,Z4174,Z512,Z512⟩,⟨Z1466,Z5055,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R (R Z6359 u82 82) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3335,(R (R Z7090 u82 82) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z693,Z4342,Z693,Z693⟩,⟨(R u96 Z1647 96),Z5217,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),(R Z6601 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3521,Z7251,Z3521,Z3521⟩⟩,⟨⟨Z991,Z4550,Z991,Z991⟩,⟨Z1863,Z5564,Z1863,Z1863⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z6797 u82 82),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,⟨Z3719,(R Z7438 u89 89),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3813,(R (R Z7497 u82 82) u83 83),(R u1 Z39 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4602,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1929,Z5816,Z1929,Z1929⟩,⟨Z2817,Z6840,Z2817,Z2817⟩⟩,⟨⟨Z377,Z4046,(R (R Z7705 u89 89) u105 105),Z377⟩,⟨(R (R Z1275 u9 9) u17 17),Z4783,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2050 48),Z6153,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z6997,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R Z563 u67 67),Z4224,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1546 96),Z5097,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R Z6413 u83 83),Z2295,Z2295⟩,⟨Z3412,(R Z7132 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z735,Z4406,Z735,Z735⟩,⟨(R (R Z1733 u33 33) u50 50),Z5250,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2464 48),(R Z6717 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3617,(R (R Z7309 u82 82) u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z185,Z3854,(R Z7533 u82 82),Z185⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4658,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1972,Z5995,Z1972,Z1972⟩,⟨Z2862,Z6870,Z2862,Z2862⟩⟩,⟨⟨Z404,Z4088,Z7744,Z404⟩,⟨Z1374,Z4904,Z1374,Z1374⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6265 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3234 u59 59) u61 61),(R Z7042 u89 89),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z617,Z4266,Z617,Z617⟩,⟨(R u32 Z1577 32),Z5146,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2343 u105 105),(R Z6502 u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3452,(R Z7163 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z768,Z4454,Z768,Z768⟩,⟨(R Z1812 u115 115),Z5288,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2483 112),(R Z6743 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3656,(R Z7347 u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3879,(R (R Z7582 u83 83) u89 89),(R Z272 u5 5)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4720,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2001,Z6061,Z2001,Z2001⟩,⟨(R u122 Z2991 122),(R Z6910 u105 105),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z489,Z4134,(R Z7787 u118 118),Z489⟩,⟨(R u32 Z1432 32),Z4928,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,Z6315,Z2193,Z2193⟩,⟨Z3318,(R Z7071 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z656,Z4310,Z656,Z656⟩,⟨(R u32 Z1628 32),Z5197,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R Z6552 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3498,(R Z7221 u83 83),Z3498,Z3498⟩⟩,⟨⟨Z895,Z4514,Z895,Z895⟩,⟨Z1846,Z5421,Z1846,Z1846⟩,⟨(R (R Z2652 u50 50) u51 51),Z6770,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3684,(R (R Z7400 u82 82) u89 89),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3998,(R (R (R Z7613 u83 83) u105 105) u118 118),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z4757,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,(R Z6115 u82 82),Z2024,Z2024⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z6955 u82 82),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z531,Z4190,Z531,Z531⟩,⟨(R u21 Z1483 21),Z5060,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2253 48),(R Z6368 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3351,(R Z7098 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z702,Z4354,Z702,Z702⟩,⟨(R u96 Z1651 96),Z5223,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),Z6608,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3540,(R Z7258 u105 105),Z3540,Z3540⟩⟩,⟨⟨Z1002,Z4560,Z1002,Z1002⟩,⟨Z1867,Z5624,Z1867,Z1867⟩,⟨Z2754,(R Z6802 u82 82),Z2754,Z2754⟩,⟨Z3737,(R Z7446 u105 105),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R (R (R Z7515 u82 82) u89 89) u105 105),(R u1 Z43 1)⟩,⟨(R u21 Z1099 21),Z4614,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1941,Z5871,Z1941,Z1941⟩,⟨Z2829,Z6848,Z2829,Z2829⟩⟩,⟨⟨Z382,Z4056,(R (R Z7712 u89 89) u105 105),Z382⟩,⟨Z1315,Z4804,Z1315,Z1315⟩,⟨(R u112 Z2065 112),Z6174,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z7004 u118 118),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z588,Z4232,Z588,Z588⟩,⟨(R u96 Z1556 96),Z5107,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2308,(R Z6419 u83 83),Z2308,Z2308⟩,⟨Z3425,Z7139,Z3425,Z3425⟩⟩,⟨⟨Z739,Z4422,Z739,Z739⟩,⟨Z1749,Z5261,Z1749,Z1749⟩,⟨(R u48 Z2471 48),Z6723,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3632,(R Z7314 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3861,(R (R Z7541 u82 82) u118 118),(R (R Z189 u66 66) u67 67)⟩,⟨(R u21 Z1151 21),Z4674,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1976 u118 118),Z6016,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2872,(R Z6890 u89 89),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z443 65),Z4098,(R Z7754 u118 118),(R u65 Z443 65)⟩,⟨(R u123 Z1405 123),Z4910,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R Z2159 u58 58),Z6272,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u125 (R u123 Z3250 123) 125),Z7047,(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩,⟨⟨Z628,Z4278,Z628,Z628⟩,⟨(R u32 Z1581 32),Z5158,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R (R Z6507 u89 89) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,(R Z7191 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z774,Z4468,Z774,Z774⟩,⟨Z1818,Z5303,Z1818,Z1818⟩,⟨(R u113 Z2516 113),(R Z6751 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3663,Z7354,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z293,Z3883,(R Z7589 u83 83),Z293⟩,⟨(R Z1199 u83 83),Z4733,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2007,Z6071,Z2007,Z2007⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z6927 u118 118),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z498,Z4148,Z7804,Z498⟩,⟨(R u96 Z1446 96),Z4935,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2223 123),Z6326,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3322,Z7078,Z3322,Z3322⟩⟩,⟨⟨(R Z668 u69 69),Z4322,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1634 32),Z5203,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2389 112),(R Z6573 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3505,(R Z7240 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4526,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1851,Z5471,Z1851,Z1851⟩,⟨Z2674,Z6775,Z2674,Z2674⟩,⟨Z3703,(R (R Z7406 u82 82) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z335,Z4010,(R (R Z7623 u83 83) u118 118),Z335⟩,⟨(R u96 Z1236 96),Z4768,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2028,(R Z6126 u89 89),Z2028,Z2028⟩,⟨(R u123 (R u122 Z3080 122) 123),(R (R Z6966 u83 83) u118 118),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4198,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5065,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z6376 u82 82) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3378,(R (R Z7102 u83 83) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z706,Z4368,Z706,Z706⟩,⟨(R u96 Z1655 96),Z5228,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z6616,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3563,(R Z7265 u105 105),Z3563,Z3563⟩⟩,⟨⟨Z1014,Z4568,Z1014,Z1014⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6810 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3759,(R Z7461 u105 105),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3825,(R Z7522 u82 82),Z152⟩,⟨(R u21 Z1104 21),Z4626,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1950,(R Z5934 u118 118),Z1950,Z1950⟩,⟨(R Z2836 u115 115),Z6852,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z389,Z4066,(R Z7719 u89 89),Z389⟩,⟨(R Z1333 u58 58),Z4808,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2073 112),(R Z6206 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7012,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z594,Z4240,Z594,Z594⟩,⟨(R u96 Z1560 96),Z5127,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2318 u61 61),(R Z6428 u83 83),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3433,Z7146,Z3433,Z3433⟩⟩,⟨⟨Z748,Z4434,Z748,Z748⟩,⟨(R (R Z1763 u66 66) u114 114),Z5265,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2475 112),Z6727,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3641,(R Z7324 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z247,Z3866,(R (R Z7548 u82 82) u105 105),Z247⟩,⟨(R u21 Z1161 21),Z4690,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1983,Z6035,Z1983,Z1983⟩,⟨(R Z2888 u118 118),(R Z6896 u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z472,Z4110,Z7770,Z472⟩,⟨(R u32 Z1418 32),Z4916,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u122 Z2178 122),(R Z6294 u82 82),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7054 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4286,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5176,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,(R Z7205 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4484,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,Z5308,Z1822,Z1822⟩,⟨Z2628,(R Z6757 u105 105),Z2628,Z2628⟩,⟨Z3670,Z7364,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3974,(R Z7593 u83 83),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1206 32),Z4737,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2015,(R Z6082 u118 118),Z2015,Z2015⟩,⟨(R u123 Z3035 123),Z6942,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z507 u66 66),Z4162,(R (R Z7823 u105 105) u118 118),(R Z507 u66 66)⟩,⟨(R u96 Z1456 96),Z4957,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2234 123),(R (R Z6350 u82 82) u83 83),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3327,(R Z7086 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z676,Z4334,Z676,Z676⟩,⟨(R u96 Z1643 96),Z5212,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),(R Z6582 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3514,(R Z7244 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4538,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z5508,Z1856,Z1856⟩,⟨(R (R Z2678 u114 114) u115 115),Z6787,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3710,(R Z7434 u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4018,(R Z7691 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1244 96),Z4773,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z6133,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 Z3088 123),(R Z6984 u89 89),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z545,Z4206,Z545,Z545⟩,⟨(R u32 Z1522 32),Z5069,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),(R (R Z6381 u82 82) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3386,(R Z7120 u89 89),Z3386,Z3386⟩⟩,⟨⟨Z716,Z4382,Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5233,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2435 112),(R (R Z6634 u105 105) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3575,(R (R Z7273 u105 105) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4578,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5757,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2797,(R Z6829 u89 89),Z2797,Z2797⟩,⟨Z3763,(R (R Z7469 u105 105) u118 118),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38582 ok38582)
