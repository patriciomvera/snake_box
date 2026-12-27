import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s30708 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 1135039058432458864) (lf 141841429446666) (lf 141841429446666)) (node (lf 16174686353) (lf 8781397854696597929998) (lf 16174686353) (lf 16174686353)) (node (lf 1990885) (lf 135251071254566) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 9961593097067841052682) (lf 78074452492296) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 67623924949019) (lf 84669374873620) (lf 67623924949019) (lf 67623924949019)) (node (lf 139654017433774) (lf 137454792163436) (lf 139654017433774) (lf 139654017433774)) (lf 3211639)) (node (node (lf 50031738724379) (lf 8781541966586139164680) (lf 50031738724379) (lf 50031738724379)) (node (lf 614467) (lf 1107967979624366102) (lf 614467) (lf 614467)) (lf 68727731871803) (lf 734173611149213724)) (node (node (lf 22542605918217) (lf 76972793675788) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714383) (lf 1098962979258777626) (lf 16040714383) (lf 16040714383)) (lf 3244303) (lf 981880387217866798))) (node (node (node (lf 110512261111941) (lf 7822257255745224917044) (lf 110512261111941) (lf 110512261111941)) (node (lf 12617973941) (lf 909805195020877838) (lf 12617973941) (lf 12617973941)) (node (lf 7315742795) (lf 9076707902657212792870) (lf 7315742795) (lf 7315742795)) (lf 3457353)) (node (node (lf 10035244966473436872712) (lf 82472499068936) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4094074909) (lf 1107976775717404692) (lf 4094074909) (lf 4094074909)) (node (lf 68727597867093) (lf 111057654333490) (lf 68727597867093) (lf 68727597867093)) (lf 3416479)) (node (node (lf 85835946946058649289785356) (lf 639588117464072204) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57730333745221) (lf 134150485868566) (lf 57730333745221) (lf 57730333745221)) (lf 114852675792889672121417788) (lf 774708756708950046)) (node (node (lf 101166882300040) (lf 9529622542) (lf 101166882300040) (lf 101166882300040)) (node (lf 1080977173958426768) (lf 91266444738596) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3326231) (lf 1135006073083625524))) (node (node (node (lf 42333143932939) (lf 9395511308) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802505322663) (lf 909805197034340366) (lf 135802505322663) (lf 135802505322663)) (node (lf 139104396091621) (lf 15972810802) (lf 139104396091621) (lf 139104396091621)) (lf 3440993)) (node (node (lf 46732801187861) (lf 1107960283042971656) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341815) (lf 135247849472020) (lf 4228341815) (lf 4228341815)) (node (lf 134705544077493) (lf 134148204068932) (lf 134705544077493) (lf 134705544077493)) (lf 734173610343907344)) (node (node (lf 105014032031887) (lf 675616913275142156) (lf 105014032031887) (lf 105014032031887)) (node (lf 99740291233316286277107722) (lf 1125982378402840598) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 140204310388927) (lf 810740302842593320)) (node (node (lf 11142328850567662002190) (lf 675618013994729486) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5973385241) (lf 111055640870948) (lf 5973385241) (lf 5973385241)) (lf 3260709) (lf 981886984287633466))) (node (node (node (lf 774704907479523460) (lf 13556596769) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8120639513) (lf 9076870019049658892302) (lf 8120639513) (lf 8120639513)) (node (lf 69826572574799) (lf 134153707094086) (lf 69826572574799) (lf 69826572574799)) (lf 3178861)) (node (node (lf 13745439023113) (lf 130851011411976) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 84672461881366) (lf 17114325175) (lf 17114325175)) (node (lf 1144050661371822262) (lf 1126029657402867816) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 734173610880778264)) (node (node (lf 29140078370853) (lf 747674508521160716) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 10335174682) (lf 13758980237) (lf 13758980237)) (lf 3285391) (lf 900814494413422636)) (node (node (lf 7583703087) (lf 9002704740385986658318) (lf 7583703087) (lf 7583703087)) (node (lf 6241869853) (lf 130849266532388) (lf 6241869853) (lf 6241869853)) (lf 3162419) (lf 1080976071694614604)))) (node (node (node (node (lf 10872832132) (lf 6198817656675055681552) (lf 10872832132) (lf 10872832132)) (node (lf 1378133375302656034) (lf 9529868302) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16443613413) (lf 1071947978161668134) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 113810124972175) (lf 8707502788712033533960) (lf 113810124972175) (lf 113810124972175)) (node (lf 138001394393243) (lf 91262015537172) (lf 138001394393243) (lf 138001394393243)) (node (lf 13577380161132323209264) (lf 135256305746036) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3375481)) (node (node (lf 10404369013426501148682) (lf 8781559980984648679432) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1459212463588810818) (lf 747680006079299606) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 13946306040904549089338) (lf 810737553593761820)) (node (node (lf 57727649128485) (lf 909804095509397516) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532684431) (lf 1098962979258925082) (lf 131405532684431) (lf 131405532684431)) (lf 3440913) (lf 1135002774548742190))) (node (node (node (lf 756688309946753156) (lf 8043735278220454035508) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1499191) (lf 1098956382189010958) (lf 1499191) (lf 1499191)) (node (lf 1941613) (lf 1107976775717945382) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 9731956873) (lf 84671522357256) (lf 9731956873) (lf 9731956873)) (node (lf 8389107741) (lf 13556596756) (lf 8389107741) (lf 8389107741)) (node (lf 1675407239156768852) (lf 129749620686898) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3359103)) (node (node (lf 103914386186381) (lf 9076437672385918910476) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490512009) (lf 909809593067388950) (lf 13490512009) (lf 13490512009)) (lf 139105067180221) (lf 819744752982736926)) (node (node (lf 59926403915789) (lf 909805195020632078) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990803) (lf 409636) (lf 1990803) (lf 1990803)) (lf 3490073) (lf 918834390481076278))) (node (node (node (lf 42334217707533) (lf 78073983025166) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974287310998) (lf 9076707889463073259534) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 132507057627309) (lf 13288128580) (lf 132507057627309) (lf 132507057627309)) (lf 3539297)) (node (node (lf 1237015) (lf 7305658325498614562824) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 1098987168514752532) (lf 4228309039) (lf 4228309039)) (node (lf 9150688575524852891828) (lf 9076707920249398837318) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 810737552788455440)) (node (node (lf 104464276209814) (lf 9224047653772882788364) (lf 104464276209814) (lf 104464276209814)) (node (lf 13826097355) (lf 10335059994) (lf 13826097355) (lf 13826097355)) (lf 140204243271870) (lf 918826693899681832)) (node (node (lf 131404458746023) (lf 8781325797102559870990) (lf 131404458746023) (lf 131404458746023)) (node (lf 1794139) (lf 137447141163044) (lf 1794139) (lf 1794139)) (lf 3211559) (lf 1144016570873266234))) (node (node (node (lf 918828892453707908) (lf 1107996567665557578) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622839) (lf 9224480000436622770190) (lf 16711622839) (lf 16711622839)) (node (lf 61030076637231) (lf 129755928952906) (lf 61030076637231) (lf 61030076637231)) (lf 3285391)) (node (node (lf 84628054252200188107194376) (lf 74771354501128) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516145) (lf 7453178242589612261398) (lf 516145) (lf 516145)) (lf 113643749955258445145505848) (lf 810737553325326360)) (node (node (lf 1368103) (lf 9076545758776975998988) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 10335617050) (lf 1695823) (lf 1695823)) (lf 3350935) (lf 981879287706239020)) (node (node (lf 3288670225) (lf 909805195020763150) (lf 3288670225) (lf 3288670225)) (node (lf 6241755165) (lf 1099008059235991588) (lf 6241755165) (lf 6241755165)) (lf 3326259) (lf 981897979403911246)))) (node (node (node (node (lf 22541666230281) (lf 7822230218754297856024) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834789) (lf 9530310670) (lf 33538661834789) (lf 33538661834789)) (node (lf 62129453998121) (lf 91266444984358) (lf 62129453998121) (lf 62129453998121)) (lf 3293509)) (node (node (lf 113260302041231) (lf 747672307484491784) (lf 113260302041231) (lf 113260302041231)) (node (lf 137451571470490) (lf 108856349065236) (lf 137451571470490) (lf 137451571470490)) (node (lf 16175194289) (lf 111055641018418) (lf 16175194289) (lf 16175194289)) (lf 3473785)) (node (node (lf 120409073885339) (lf 1098953083654569992) (lf 120409073885339) (lf 120409073885339)) (node (lf 179225227747394) (lf 9224119716864478986262) (lf 179225227747394) (lf 179225227747394)) (lf 140204578660539) (lf 918823944650850332)) (node (node (lf 57727649128457) (lf 1107962482066784268) (lf 57727649128457) (lf 57727649128457)) (node (lf 1974479) (lf 909811794104107034) (lf 1974479) (lf 1974479)) (lf 3178773) (lf 900818892459933748))) (node (node (node (lf 900812294652559497) (lf 9371900851529957670964) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 30239992635415) (lf 78072305451022) (lf 30239992635415) (lf 30239992635415)) (node (lf 59930564993069) (lf 9224443984833743274022) (lf 59930564993069) (lf 59930564993069)) (lf 3539277)) (node (node (lf 11879456905) (lf 9127100424) (lf 11879456905) (lf 11879456905)) (node (lf 16980091067) (lf 16375513108) (lf 16980091067) (lf 16980091067)) (node (lf 139104664576213) (lf 1099008059235991602) (lf 139104664576213) (lf 139104664576213)) (lf 3506559)) (node (node (lf 12617752716) (lf 9395404812) (lf 12617752716) (lf 12617752716)) (node (lf 58829174317131) (lf 1098960780235522070) (lf 58829174317131) (lf 58829174317131)) (lf 139104597409980) (lf 927831144039825438)) (node (node (lf 103365905588364) (lf 1098956382188765198) (lf 103365905588364) (lf 103365905588364)) (node (lf 64327135043605) (lf 852004) (lf 64327135043605) (lf 64327135043605)) (lf 3473693) (lf 1080963977066709046))) (node (node (node (lf 9887797121271134789642) (lf 1056788) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825655861) (lf 1098956382189453326) (lf 3825655861) (lf 3825655861)) (node (lf 1135039063399366860) (lf 15972810820) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3260771)) (node (node (lf 152835740336151) (lf 8781397851398063046664) (lf 152835740336151) (lf 152835740336151)) (node (lf 8523341871) (lf 1107996566926999572) (lf 8523341871) (lf 8523341871)) (node (lf 69827109511223) (lf 8781713137456840015942) (lf 69827109511223) (lf 69827109511223)) (lf 918823943845543952)) (node (node (lf 270365) (lf 8781343810401557757964) (lf 270365) (lf 270365)) (node (lf 51132458688581) (lf 84669374955546) (lf 51132458688581) (lf 51132458688581)) (lf 1056881) (lf 1080956280485314600)) (node (node (lf 1071961176731410598) (lf 693632410356760590) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 104576584825608357357895706) (lf 909835981346619428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326247) (lf 981894680869027912))) (node (node (node (lf 25840603766799) (lf 76974940848136) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 82466727706644) (lf 12416524441) (lf 12416524441)) (node (lf 13503584176538449985582) (lf 137452510462026) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3457393)) (node (node (lf 12349284502) (lf 1062924286098292744) (lf 12349284502) (lf 12349284502)) (node (lf 1564857) (lf 9076491721079005593622) (lf 1564857) (lf 1564857)) (lf 136905708437688) (lf 918823944382414872)) (node (node (lf 1324087980348203042) (lf 111060070252556) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 61028197523471) (lf 135250265948186) (lf 61028197523471) (lf 61028197523471)) (lf 3547567) (lf 1144008874291871788)) (node (node (lf 11879702697) (lf 1098956382188896270) (lf 11879702697) (lf 11879702697)) (node (lf 8523604047) (lf 11140481062) (lf 8523604047) (lf 8523604047)) (lf 3359035) (lf 1144027565989544014)))) (node (node (node (node (lf 1188989885655154697) (lf 9372062974519473537064) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 64324987412501) (lf 135249460641806) (lf 64324987412501) (lf 64324987412501)) (node (lf 1621357445551554600) (lf 891803992664358950) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260743)) (node (node (lf 9346855575561) (lf 1098953083653881864) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 11140382740) (lf 4094124077) (lf 4094124077)) (node (lf 16846348531) (lf 909835981346619442) (lf 16846348531) (lf 16846348531)) (lf 3219847)) (node (node (lf 981886983818403986) (lf 639588115316588556) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 48933166964805) (lf 111060741341206) (lf 48933166964805) (lf 48933166964805)) (lf 1144052310303523002) (lf 1116982328255512604)) (node (node (lf 828759099802173576) (lf 675618010907705358) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679505) (lf 9224434971037418749978) (lf 1679505) (lf 1679505)) (lf 3162391) (lf 981883685752750132))) (node (node (node (lf 1812062219) (lf 9127862280) (lf 1812062219) (lf 1812062219)) (node (lf 65424633159703) (lf 1125977980356034574) (lf 65424633159703) (lf 65424633159703)) (node (lf 68726792233005) (lf 13288128562) (lf 68726792233005) (lf 68726792233005)) (lf 3391835)) (node (node (lf 1269907) (lf 909801896485879816) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 108856349179924) (lf 12684992669) (lf 12684992669)) (node (lf 136905641205973) (lf 909835981346619460) (lf 136905641205973) (lf 136905641205973)) (lf 102265520676922)) (node (node (lf 86441664369572614550798350) (lf 1098955282677137420) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 50033081278475) (lf 891795196571336726) (lf 50033081278475) (lf 50033081278475)) (lf 115457138711704186097745982) (lf 1134996726899245086)) (node (node (lf 1433647) (lf 675618011847245838) (lf 1433647) (lf 1433647)) (node (lf 2023575) (lf 16509747236) (lf 2023575) (lf 2023575)) (lf 3473695) (lf 900822190994817082))) (node (node (node (lf 112711552868493) (lf 294945) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 9003074035555431710734) (lf 3825639465) (lf 3825639465)) (node (lf 1135037413527748780) (lf 111063962566726) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3211625)) (node (node (lf 12282175639) (lf 108860778528776) (lf 12282175639) (lf 12282175639)) (node (lf 12819325087) (lf 135247849914388) (lf 12819325087) (lf 12819325087)) (node (lf 205617131085878) (lf 9224434997425697816650) (lf 205617131085878) (lf 205617131085878)) (lf 1080953530431176720)) (node (node (lf 303139) (lf 76972793561100) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 747682205102555162) (lf 59928551661581) (lf 59928551661581)) (lf 3219847) (lf 783720904101576748)) (node (node (lf 1450033) (lf 7453178238191565750286) (lf 1450033) (lf 1450033)) (node (lf 138003407790235) (lf 1098987168514752548) (lf 138003407790235) (lf 138003407790235)) (lf 3391789) (lf 1144024267454660680))) (node (node (node (lf 43432789794827) (lf 639585915219591176) (lf 43432789794827) (lf 43432789794827)) (node (lf 1531963) (lf 10334978068) (lf 1531963) (lf 1531963)) (node (lf 140203773255855) (lf 16509747304) (lf 140203773255855) (lf 140203773255855)) (lf 3178869)) (node (node (lf 17044376608779) (lf 1062924286098440200) (lf 17044376608779) (lf 17044376608779)) (node (lf 1515697) (lf 82467935780886) (lf 1515697) (lf 1515697)) (lf 2056315) (lf 1080953530968047640)) (node (node (lf 100066833784994) (lf 134149814779916) (lf 100066833784994) (lf 100066833784994)) (node (lf 16040714443) (lf 909811792090644506) (lf 16040714443) (lf 16040714443)) (lf 3326217) (lf 900815593925050414)) (node (node (lf 11879686289) (lf 7305658328797149446158) (lf 11879686289) (lf 11879686289)) (node (lf 1056863) (lf 11140923430) (lf 1056863) (lf 1056863)) (lf 3350935) (lf 1144030864524427348))))) (node (node (node (node (node (lf 1204357) (lf 1144046257687216240) (lf 1204357) (lf 1204357)) (node (lf 32439284441139) (lf 9002758783581515202574) (lf 32439284441139) (lf 32439284441139)) (node (lf 1876131) (lf 137450094542886) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 9961593105863934074890) (lf 639585918440816648) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11585104751533025091634) (lf 1062934181702746132) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1974385) (lf 134156391448686) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 32437673615371) (lf 9002902895471056437256) (lf 32437673615371) (lf 32437673615371)) (node (lf 46734412161093) (lf 1125982378402283542) (lf 46734412161093) (lf 46734412161093)) (lf 69827243630651) (lf 756694358065217564)) (node (node (lf 57727112241189) (lf 1062926485121548300) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 909811792090791962) (lf 131405532717255) (lf 131405532717255)) (lf 3293455) (lf 1080959579020197934))) (node (node (node (lf 92919001391241) (lf 7822320306140008218676) (lf 92919001391241) (lf 92919001391241)) (node (lf 134153036562613) (lf 78072305303566) (lf 134153036562613) (lf 134153036562613)) (node (lf 8255299691) (lf 1062940778773151782) (lf 8255299691) (lf 8255299691)) (lf 3195211)) (node (node (lf 10035244966473436856328) (lf 7305586267904576503816) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 8389107765) (lf 409620) (lf 8389107765) (lf 8389107765)) (node (lf 68727597867061) (lf 1062960569982206002) (lf 68727597867061) (lf 68727597867061)) (lf 3473789)) (node (node (lf 85837127663781805736280084) (lf 639588119879991308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 135249997512726) (lf 57729259970569) (lf 57729259970569)) (lf 114852675792886373586534460) (lf 783715955963707422)) (node (node (lf 1417261) (lf 78068681179150) (lf 1417261) (lf 1417261)) (node (lf 1794261) (lf 1062940778772611108) (lf 1794261) (lf 1794261)) (lf 3408153) (lf 1144013272338382900))) (node (node (node (lf 42334217674763) (lf 78073982910478) (lf 42334217674763) (lf 42334217674763)) (node (lf 135801968320663) (lf 8707773007988211138574) (lf 135801968320663) (lf 135801968320663)) (node (lf 132507057823917) (lf 16375513138) (lf 132507057823917) (lf 132507057823917)) (lf 3473761)) (node (node (lf 1243022086335823893) (lf 91268592222216) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4228341807) (lf 6979878932) (lf 4228341807) (lf 4228341807)) (node (lf 9298276040563618513108) (lf 135247849914436) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 756694357259911184)) (node (node (lf 105014031999119) (lf 7305586270103599759372) (lf 105014031999119) (lf 105014031999119)) (node (lf 99740291233317385788735498) (lf 9224434968838395494422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140204511772910) (lf 819747502097350696)) (node (node (lf 97318524477583) (lf 7453160223793056235534) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120901705) (lf 6979731492) (lf 8120901705) (lf 8120901705)) (lf 3309861) (lf 1080966176089964602))) (node (node (node (lf 918820095555379332) (lf 13557047370) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416639157) (lf 9224443971639603740686) (lf 12416639157) (lf 12416639157)) (node (lf 69826572574767) (lf 135253218738246) (lf 69826572574767) (lf 69826572574767)) (lf 3244397)) (node (node (lf 48929945329673) (lf 134149546344456) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226783) (lf 693636809342795798) (lf 12819226783) (lf 12819226783)) (node (lf 2039929) (lf 1099009158747635816) (lf 2039929) (lf 2039929)) (lf 756694357796782104)) (node (node (lf 1315075283132653602) (lf 7305658327697637818380) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 130305886871693) (lf 10335322138) (lf 130305886871693) (lf 130305886871693)) (lf 3293443) (lf 918828892922937388)) (node (node (lf 3288703017) (lf 747675606019506190) (lf 3288703017) (lf 3288703017)) (node (lf 6241820749) (lf 134148204068900) (lf 6241820749) (lf 6241820749)) (lf 3195187) (lf 1117004868713644108)))) (node (node (node (node (lf 9463472261) (lf 7822230214356251344912) (lf 9463472261) (lf 9463472261)) (node (lf 1378133375436873762) (lf 9530015758) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16376496357) (lf 1098969576328544294) (lf 16376496357) (lf 16376496357)) (lf 3195205)) (node (node (lf 113811198713999) (lf 8781289765007005958152) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001528610971) (lf 294932) (lf 138001528610971) (lf 138001528610971)) (node (lf 13577380161132188991536) (lf 137455329034356) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3408249)) (node (node (lf 102815008792731) (lf 9076707886164538376200) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459212463857246274) (lf 747680008495218710) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 140204713140443) (lf 819744752848519196)) (node (node (lf 31338833158153) (lf 1062926485121695756) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071970524325265550) (lf 891797395594592282) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3457297) (lf 1144009973803499566))) (node (node (node (lf 900803498022609028) (lf 8855392017465150701620) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 31339772796967) (lf 1107963581577969678) (lf 31339772796967) (lf 31339772796967)) (node (lf 62129722712141) (lf 9076861025044543668262) (lf 62129722712141) (lf 62129722712141)) (lf 3375437)) (node (node (lf 11879456911) (lf 7305604282303086018568) (lf 11879456911) (lf 11879456911)) (node (lf 12685107381) (lf 851988) (lf 12685107381) (lf 12685107381)) (node (lf 1675407239156768820) (lf 130849266532402) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3383707)) (node (node (lf 10537353356) (lf 693631310173995020) (lf 10537353356) (lf 10537353356)) (node (lf 13490503816) (lf 82470351814678) (lf 13490503816) (lf 13490503816)) (lf 139104664527037) (lf 837759151492251678)) (node (node (lf 11068532865974057410572) (lf 78072305057806) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16309248147) (lf 557092) (lf 16309248147) (lf 16309248147)) (lf 3244315) (lf 927841589735833654))) (node (node (node (lf 42334217805837) (lf 1062927586042937358) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986675685179542) (lf 9224281842053018107918) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139104127590605) (lf 13556596804) (lf 139104127590605) (lf 139104127590605)) (lf 3162467)) (node (node (lf 30238650343447) (lf 7453232278088559411208) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 1126008766681628692) (lf 4228309023) (lf 4228309023)) (node (lf 9298262528114529304756) (lf 1062958370959196230) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 819744752043212816)) (node (node (lf 104464276209806) (lf 693631310845132812) (lf 104464276209806) (lf 104464276209806)) (node (lf 14631403723) (lf 84665751076890) (lf 14631403723) (lf 14631403723)) (lf 1056895) (lf 927833893154439208)) (node (node (lf 131403384938639) (lf 9002686725987477143566) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398212635) (lf 6979878948) (lf 51133398212635) (lf 51133398212635)) (lf 3227943) (lf 918844286085726280))) (node (node (node (lf 1171471) (lf 630578715964833800) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 82465788182548) (lf 12416622761) (lf 12416622761)) (node (lf 69826438094895) (lf 130855440597066) (lf 69826438094895) (lf 69826438094895)) (lf 3309935)) (node (node (lf 101715094462601) (lf 891787497708077064) (lf 101715094462601) (lf 101715094462601)) (node (lf 466993) (lf 693636812966674454) (lf 466993) (lf 466993)) (lf 113643749955257345633878072) (lf 819744752580083736)) (node (node (lf 30239724216359) (lf 9395650572) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 129752707727386) (lf 61028197556295) (lf 61028197556295)) (lf 3449251) (lf 1080958479508570156)) (node (node (lf 7583703081) (lf 78072305188878) (lf 7583703081) (lf 7583703081)) (node (lf 8389369885) (lf 1126029657402867748) (lf 8389369885) (lf 8389369885)) (lf 3391797) (lf 1080977171206242382)))) (node (node (node (node (lf 40133852274697) (lf 7822230220953321111580) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299827) (lf 129751902421006) (lf 64325524299827) (lf 64325524299827)) (node (lf 66527500509225) (lf 1062940778772856870) (lf 66527500509225) (lf 66527500509225)) (lf 3342661)) (node (node (lf 113261375783055) (lf 9126969352) (lf 113261375783055) (lf 113261375783055)) (node (lf 137451705688218) (lf 6979616788) (lf 137451705688218) (lf 137451705688218)) (node (lf 16577896691) (lf 6979878962) (lf 16577896691) (lf 16577896691)) (lf 3506553)) (node (node (lf 120409073901723) (lf 1107960283043528712) (lf 120409073901723) (lf 120409073901723)) (node (lf 179225630400578) (lf 10066739222) (lf 179225630400578) (lf 179225630400578)) (lf 1144052860663513306) (lf 927831143905607708)) (node (node (lf 89464347826477860678582280) (lf 8781713105571002810380) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695889) (lf 1062934181703385114) (lf 1695889) (lf 1695889)) (lf 3277077) (lf 918833290969448500))) (node (node (node (lf 1006739467) (lf 9150512902146787754038) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258023) (lf 1062927584633323534) (lf 65424633258023) (lf 65424633258023)) (node (lf 68727060930637) (lf 9224471006431507546150) (lf 68727060930637) (lf 68727060930637)) (lf 3359055)) (node (node (lf 792713258540826760) (lf 74770146426888) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685058221) (lf 16509747220) (lf 12685058221) (lf 12685058221)) (node (lf 139104933028069) (lf 1126029657402867762) (lf 139104933028069) (lf 139104933028069)) (lf 3539327)) (node (node (lf 1302559) (lf 891789696731086860) (lf 1302559) (lf 1302559)) (node (lf 43435877294091) (lf 1125982378402398230) (lf 43435877294091) (lf 43435877294091)) (lf 2089087) (lf 981874339568369694)) (node (node (lf 129754989985965) (lf 1107963581577723918) (lf 129754989985965) (lf 129754989985965)) (node (lf 1999061) (lf 15838576676) (lf 1999061) (lf 1999061)) (lf 3490077) (lf 1116992774085738550))) (node (node (node (lf 86321394720901) (lf 10066599958) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825655849) (lf 1107963581578412046) (lf 3825655849) (lf 3825655849)) (node (lf 1135039063399366828) (lf 16375513156) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3309923)) (node (node (lf 152835740385303) (lf 9076545756577952743432) (lf 152835740385303) (lf 152835740385303)) (node (lf 8523341855) (lf 1126010965704917012) (lf 8523341855) (lf 8523341855)) (node (lf 205617131094135) (lf 9076897071433748742214) (lf 205617131094135) (lf 205617131094135)) (lf 927831143100301328)) (node (node (lf 270361) (lf 747674506507878412) (lf 270361) (lf 270361)) (node (lf 59928551710789) (lf 1062934181702828058) (lf 59928551710789) (lf 59928551710789)) (lf 3162371) (lf 1116985077504344104)) (node (node (lf 1071953480082833550) (lf 84671925010446) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16846119115) (lf 108858631045156) (lf 16846119115) (lf 16846119115)) (lf 3424553) (lf 1080973872671359048))) (node (node (node (lf 43432789811215) (lf 630578717978099720) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 891795194289242132) (lf 16711622825) (lf 16711622825)) (node (lf 140203907735759) (lf 15838576744) (lf 140203907735759) (lf 140203907735759)) (lf 3482023)) (node (node (lf 101165338640520) (lf 1071931485487251464) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564849) (lf 747680004066017302) (lf 1564849) (lf 1564849)) (lf 136905708437688) (lf 927831143637172248)) (node (node (lf 100617059377319) (lf 9396092940) (lf 100617059377319) (lf 100617059377319)) (node (lf 61029271330831) (lf 137449289236506) (lf 61029271330831) (lf 61029271330831)) (lf 3178761) (lf 810743601377476654)) (node (node (lf 11879702673) (lf 1125977980355772430) (lf 11879702673) (lf 11879702673)) (node (lf 6375989279) (lf 11140628518) (lf 6375989279) (lf 6375989279)) (lf 3391803) (lf 1080980469741125716)))) (node (node (node (node (lf 1188989886728896521) (lf 6862999537914772619308) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64325524299813) (lf 137448483930126) (lf 64325524299813) (lf 64325524299813)) (node (lf 1621361843598065704) (lf 8707755006783841157158) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3293511)) (node (node (lf 26939175854089) (lf 1107960283042840584) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124061) (lf 91262820859924) (lf 4094124061) (lf 4094124061)) (node (lf 2023667) (lf 108858631045170) (lf 2023667) (lf 2023667)) (lf 3277179)) (node (node (lf 981886983952621714) (lf 6124958620587021942796) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 57729259987013) (lf 10067181590) (lf 57729259987013) (lf 57729259987013)) (lf 2072701) (lf 1134996726765027356)) (node (node (lf 101166882300070) (lf 693632409685622798) (lf 101166882300070) (lf 101166882300070)) (node (lf 1974473) (lf 11140382756) (lf 1974473) (lf 1974473)) (lf 3211543) (lf 1080962877555081268))) (node (node (node (lf 5033287691) (lf 76974471151628) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730989123407855654) (lf 891790798524825614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 13429788193594314407980) (lf 13556596786) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3318163)) (node (node (lf 29139004497941) (lf 74773770305544) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091053) (lf 111055640870932) (lf 16980091053) (lf 16980091053)) (node (lf 136905641074869) (lf 1107996566926999620) (lf 136905641074869) (lf 136905641074869)) (lf 131952334995523)) (node (node (lf 86441664369572614550765582) (lf 1107962482066096140) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 58829174300683) (lf 9076707893861119770646) (lf 58829174300683) (lf 58829174300683)) (lf 115457138711701987074490430) (lf 1144003926154002462)) (node (node (lf 61026184060967) (lf 6124994650483552600078) (lf 61026184060967) (lf 61026184060967)) (node (lf 16577519767) (lf 16778215460) (lf 16577519767) (lf 16577519767)) (lf 3490079) (lf 918836589504331834))) (node (node (node (lf 95118293049477) (lf 409633) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825639449) (lf 9076861011850404134926) (lf 3825639449) (lf 3825639449)) (node (lf 1957999) (lf 13288407110) (lf 1957999) (lf 1957999)) (lf 3260777)) (node (node (lf 12282224791) (lf 111059801817096) (lf 12282224791) (lf 12282224791)) (node (lf 17114325179) (lf 1071986461069115412) (lf 17114325179) (lf 17114325179)) (node (lf 17114800375) (lf 9224444004624952574026) (lf 17114800375) (lf 17114800375)) (lf 1116982327450206224)) (node (node (lf 319523) (lf 1062926485121433612) (lf 319523) (lf 319523)) (node (lf 12249124504285601153036) (lf 7305658335394219212826) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3227907) (lf 810742501865848876)) (node (node (lf 3288719405) (lf 693632414920163342) (lf 3288719405) (lf 3288719405)) (node (lf 137453651968154) (lf 1071967769371164708) (lf 137453651968154) (lf 137453651968154)) (lf 3522861) (lf 927853684363739212))) (node (node (node (lf 43433863536651) (lf 5534662808028219293704) (lf 43433863536651) (lf 43433863536651)) (node (lf 67624059232307) (lf 84665750994964) (lf 67624059232307) (lf 67624059232307)) (node (lf 139654084813006) (lf 16778215528) (lf 139654084813006) (lf 139654084813006)) (lf 3277173)) (node (node (lf 32437673631771) (lf 1071931485487398920) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466222612656) (lf 82470351699990) (lf 104466222612656) (lf 104466222612656)) (lf 69827377979483) (lf 1116982327987077144)) (node (node (lf 100067236438178) (lf 135249326424076) (lf 100067236438178) (lf 100067236438178)) (node (lf 13893197967) (lf 84669375070234) (lf 13893197967) (lf 13893197967)) (lf 3244301) (lf 918829992434565166)) (node (node (lf 16174686381) (lf 7453232281387094294542) (lf 16174686381) (lf 16174686381)) (node (lf 778273) (lf 129753513033766) (lf 778273) (lf 778273)) (lf 3375425) (lf 1080983768276009050))))) (node (node (node (node (node (lf 1335429) (lf 1135043456478969976) (lf 1335429) (lf 1335429)) (node (lf 11289668611578937106466) (lf 9076545759876487626766) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1990819) (lf 91264028917798) (lf 1990819) (lf 1990819)) (lf 3522881)) (node (node (lf 9961593105864873598986) (lf 7305550239107557474312) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 94905178124558541550665754) (lf 1071941381091704852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129856946281) (lf 135255903092846) (lf 62129856946281) (lf 62129856946281)) (lf 3277175)) (node (node (lf 50031738740763) (lf 909801898499457032) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953868503918762827842) (lf 91269531746326) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 69827243499579) (lf 774708756574732316)) (node (node (lf 57727112241161) (lf 1098955282677383180) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 84669375217690) (lf 113813078204559) (lf 113813078204559)) (lf 3375377) (lf 1080959575597277230))) (node (node (node (lf 110511187435657) (lf 7822338320538517733428) (lf 110511187435657) (lf 110511187435657)) (node (lf 16376070325) (lf 1062927584633176078) (lf 16376070325) (lf 16376070325)) (node (lf 7449960523) (lf 1071947978162110502) (lf 7449960523) (lf 7449960523)) (lf 3244363)) (node (node (lf 79724190736521) (lf 675614717875765256) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094009373) (lf 557076) (lf 4094009373) (lf 4094009373)) (node (lf 66528305913909) (lf 1071967769371164722) (lf 66528305913909) (lf 66528305913909)) (lf 3506557)) (node (node (lf 85837127663781805736280076) (lf 8707502790911056789516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12101460469257547055112) (lf 137449020801046) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 139105067245805) (lf 810737553727979550)) (node (node (lf 26941055082509) (lf 78069889138702) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745043) (lf 1071947978161569828) (lf 1745043) (lf 1745043)) (lf 3424537) (lf 837769597188259894))) (node (node (node (lf 24740957921293) (lf 9529729038) (lf 24740957921293) (lf 24740957921293)) (node (lf 855785096552431766) (lf 8781559984283183562766) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 139104396091597) (lf 16509747250) (lf 139104396091597) (lf 139104396091597)) (lf 3490145)) (node (node (lf 1243039680132481045) (lf 747672308289945608) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341791) (lf 134148203773972) (lf 4228341791) (lf 4228341791)) (node (lf 9298276040563618513076) (lf 909835983359918150) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 774708755769425936)) (node (node (lf 855771350710796430) (lf 8707538819708075819020) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 120410416455883) (lf 9224470997635414523926) (lf 120410416455883) (lf 120410416455883)) (lf 140204511772862) (lf 837761900606865448)) (node (node (lf 131403519221927) (lf 675618016410648590) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973286937) (lf 129749620244516) (lf 5973286937) (lf 5973286937)) (lf 3326245) (lf 1116994973108994106))) (node (node (node (lf 918828891648401540) (lf 852001) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416639145) (lf 9076897040647423164430) (lf 12416639145) (lf 12416639145)) (node (lf 62129856700463) (lf 137452242026566) (lf 62129856700463) (lf 62129856700463)) (lf 3211631)) (node (node (lf 84628054252200188107210772) (lf 135249057988616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325167) (lf 693636810550755350) (lf 17114325167) (lf 17114325167)) (node (lf 66528440393833) (lf 1126034055449444456) (lf 66528440393833) (lf 66528440393833)) (lf 774708756306296856)) (node (node (lf 1315079681179164706) (lf 747674510937079820) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 15906480269) (lf 108861986488346) (lf 15906480269) (lf 15906480269)) (lf 3318163) (lf 927836092177694764)) (node (node (lf 3288702993) (lf 9529753614) (lf 3288702993) (lf 3288702993)) (node (lf 6241820701) (lf 135247849914404) (lf 6241820701) (lf 6241820701)) (lf 3277107) (lf 1135019267223158860)))) (node (node (node (node (lf 9396355205) (lf 6346436649659320827928) (lf 9396355205) (lf 9396355205)) (node (lf 1482805) (lf 108861181181966) (lf 1482805) (lf 1482805)) (node (lf 66528037642313) (lf 1125991174495420454) (lf 66528037642313) (lf 66528037642313)) (lf 3227973)) (node (node (lf 113811198828687) (lf 693629111150739464) (lf 113811198828687) (lf 113811198828687)) (node (lf 104466222637210) (lf 3355738132) (lf 104466222637210) (lf 104466222637210)) (node (lf 16175194349) (lf 137455463252086) (lf 16175194349) (lf 16175194349)) (lf 3424633)) (node (node (lf 120407194837147) (lf 1062924286098735112) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630279) (lf 8707610882799672016918) (lf 1630279) (lf 1630279)) (lf 140204713140411) (lf 837759151358033948)) (node (node (lf 57728185999397) (lf 9076689873965052117004) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695949) (lf 8707755000186771390490) (lf 1695949) (lf 1695949)) (lf 3490065) (lf 819754099167117364))) (node (node (node (lf 900812294115631236) (lf 9150539922645040398388) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 34638307680295) (lf 1125977980355887118) (lf 34638307680295) (lf 34638307680295)) (node (lf 68726792478797) (lf 9224434977634488516646) (lf 68726792478797) (lf 68726792478797)) (lf 3457357)) (node (node (lf 9731940489) (lf 693629116385280008) (lf 9731940489) (lf 9731940489)) (node (lf 12685107373) (lf 15838576660) (lf 12685107373) (lf 12685107373)) (node (lf 1675405039931916340) (lf 134148204068914) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3441023)) (node (node (lf 12617752730) (lf 76968230027276) (lf 12617752730) (lf 12617752730)) (node (lf 1663051) (lf 1062931982679687190) (lf 1663051) (lf 1663051)) (lf 139105000128700) (lf 900809546275553310)) (node (node (lf 130304007577741) (lf 1062927584632930318) (lf 130304007577741) (lf 130304007577741)) (node (lf 133055538430098) (lf 13288128548) (lf 133055538430098) (lf 133055538430098)) (lf 3293467) (lf 954863187500105782))) (node (node (node (lf 9887652997286160605194) (lf 1098956383061966862) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1107989974220062870) (lf 1062927584633618446) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139104127590573) (lf 852036) (lf 139104127590573) (lf 139104127590573)) (lf 3195235)) (node (node (lf 1252030385236410391) (lf 747672311913824264) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341879) (lf 1062960569982205972) (lf 8523341879) (lf 8523341879)) (node (lf 9298276040562678857908) (lf 1071965570348154950) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 837759150552727568)) (node (node (lf 104464276177038) (lf 84671790792716) (lf 104464276177038) (lf 104464276177038)) (node (lf 14631420107) (lf 891797393312612378) (lf 14631420107) (lf 14631420107)) (lf 1056893) (lf 954855490918711336)) (node (node (lf 131404458745999) (lf 9076473702282449567758) (lf 131404458745999) (lf 131404458745999)) (node (lf 67626072629275) (lf 129749620391972) (lf 67626072629275) (lf 67626072629275)) (lf 3260711) (lf 927851485340483656))) (node (node (node (lf 17043571204107) (lf 630578717038575624) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416622745) (lf 747680004065902612) (lf 12416622745) (lf 12416622745)) (node (lf 13503584177088541573166) (lf 134153975529546) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3342703)) (node (node (lf 101165338640520) (lf 909801896485994504) (lf 101165338640520) (lf 101165338640520)) (node (lf 96718788214909369626001440) (lf 8707556839604143472662) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136905775554745) (lf 837759151089598488)) (node (node (lf 1324083581899038754) (lf 9395798028) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 43435743043599) (lf 130852219371546) (lf 43435743043599) (lf 43435743043599)) (lf 3482023) (lf 1116987276527599660)) (node (node (lf 7583703057) (lf 1062927584633061390) (lf 7583703057) (lf 7583703057)) (node (lf 6376087631) (lf 1126034055449444388) (lf 6376087631) (lf 6376087631)) (lf 3506487) (lf 1117005968225271886)))) (node (node (node (node (lf 40134926016521) (lf 7822230222052832739358) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 130851414065166) (lf 29140480991253) (lf 29140480991253)) (node (lf 1621361844068098120) (lf 1098969576328691750) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3162439)) (node (node (lf 113261375897743) (lf 74770146295816) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548349) (lf 129749620129812) (lf 1548349) (lf 1548349)) (node (lf 16846332147) (lf 129749620391986) (lf 16846332147) (lf 16846332147)) (lf 3539321)) (node (node (lf 837756402579759250) (lf 639588114242846732) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13826064583) (lf 10066886678) (lf 13826064583) (lf 13826064583)) (lf 1144052860663513274) (lf 954852741669879836)) (node (node (lf 97318121824393) (lf 9003074034455920082956) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679561) (lf 1071941381092343834) (lf 1679561) (lf 1679561)) (lf 3293461) (lf 927840490224205876))) (node (node (node (lf 1812045835) (lf 630578723279699976) (lf 1812045835) (lf 1812045835)) (node (lf 65424633258007) (lf 1071934784022282254) (lf 65424633258007) (lf 65424633258007)) (node (lf 68727060930605) (lf 9224480013630762303526) (lf 68727060930605) (lf 68727060930605)) (lf 3457359)) (node (node (lf 10403111059) (lf 74771354386440) (lf 10403111059) (lf 10403111059)) (node (lf 12685058205) (lf 16778215444) (lf 12685058205) (lf 12685058205)) (node (lf 139104933028053) (lf 1126030756914511922) (lf 139104933028053) (lf 139104933028053)) (lf 95668450910254)) (node (node (lf 17044242358287) (lf 76972793430028) (lf 17044242358287) (lf 17044242358287)) (node (lf 58829040082955) (lf 909809593067536406) (lf 58829040082955) (lf 58829040082955)) (lf 69827243729007) (lf 1080953531370700830)) (node (node (lf 129754184654988) (lf 1125977980355641358) (lf 129754184654988) (lf 129754184654988)) (node (lf 2023623) (lf 15972810788) (lf 2023623) (lf 2023623)) (lf 3359007) (lf 1135007172595253302))) (node (node (node (lf 95117487743109) (lf 10335035418) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825655833) (lf 1125977980356329486) (lf 3825655833) (lf 3825655833)) (node (lf 1080994217999302828) (lf 16509747268) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3342691)) (node (node (lf 100615985504407) (lf 9127215112) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325111) (lf 129749620686868) (lf 12819325111) (lf 12819325111)) (node (lf 1684415537923153974) (lf 1071967769371410506) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 954852740864573456)) (node (node (lf 270353) (lf 9395535884) (lf 270353) (lf 270353)) (node (lf 42336231399437) (lf 1098962979258662938) (lf 42336231399437) (lf 42336231399437)) (lf 3187075) (lf 1134999476013858856)) (node (node (lf 1071961176731410574) (lf 693632411296284686) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698504347) (lf 1062958370958917668) (lf 14698504347) (lf 14698504347)) (lf 3522857) (lf 1117002669690388552))) (node (node (node (lf 43433863553039) (lf 630578721601978376) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 1107967979624251412) (lf 16711622809) (lf 16711622809)) (node (lf 140203907735727) (lf 15972810856) (lf 140203907735727) (lf 140203907735727)) (lf 3506545)) (node (node (lf 12349284488) (lf 1098953083654127624) (lf 12349284488) (lf 12349284488)) (node (lf 1548473) (lf 10066624534) (lf 1548473) (lf 1548473)) (lf 16712122552) (lf 954852741401444376)) (node (node (lf 819750800968704162) (lf 129751768203276) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 12322920488879339945998) (lf 84666959151130) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3211529) (lf 819750800632234030)) (node (node (lf 16174686383) (lf 91268994875406) (lf 16174686383) (lf 16174686383)) (node (lf 8523603999) (lf 108862791794726) (lf 8523603999) (lf 8523603999)) (lf 3473723) (lf 1117009266760155220)))) (node (node (node (node (lf 1188989886728962057) (lf 7822230229749414133804) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 64324987297813) (lf 78069889384462) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449976939) (lf 9002902911963730853926) (lf 7449976939) (lf 7449976939)) (lf 3342663)) (node (node (lf 10035172900632860393480) (lf 675614713312362504) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8389107771) (lf 91266444738580) (lf 8389107771) (lf 8389107771)) (node (lf 2056435) (lf 1071965570347876402) (lf 2056435) (lf 2056435)) (lf 3375485)) (node (node (lf 1286173) (lf 78074720927756) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 129752439291926) (lf 40136939708425) (lf 40136939708425)) (lf 68727732084845) (lf 1144003926019784732)) (node (node (lf 96768366002312) (lf 78067741655054) (lf 96768366002312) (lf 96768366002312)) (node (lf 1646737) (lf 91262820859940) (lf 1646737) (lf 1646737)) (lf 3277079) (lf 1080962874132160564))) (node (node (node (lf 5033385995) (lf 747674506507853836) (lf 5033385995) (lf 5033385995)) (node (lf 93696104730989123407757334) (lf 8781541969884674048014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13429734148749316948012) (lf 852018) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3375457)) (node (node (lf 46731190542357) (lf 1071931485487136776) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091037) (lf 6979731476) (lf 16980091037) (lf 16980091037)) (node (lf 139104664461525) (lf 129749620686916) (lf 139104664461525) (lf 139104664461525)) (lf 734170311808974864)) (node (node (lf 87421577519247) (lf 6124994649384040972300) (lf 87421577519247) (lf 87421577519247)) (node (lf 58829979607051) (lf 1071939182069088278) (lf 58829979607051) (lf 58829979607051)) (lf 140204578889967) (lf 774711505823563816)) (node (node (lf 61027123585063) (lf 82472901722126) (lf 61027123585063) (lf 61027123585063)) (node (lf 16510402710) (lf 4563812388) (lf 16510402710) (lf 16510402710)) (lf 3178789) (lf 927843788759089210))) (node (node (node (lf 112710479093893) (lf 557089) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639541) (lf 9224434964440348983310) (lf 8120639541) (lf 8120639541)) (node (lf 69826572574827) (lf 129755660517446) (lf 69826572574827) (lf 69826572574827)) (lf 3309929)) (node (node (lf 819742003801809042) (lf 9127657480) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292335) (lf 1099008059235991572) (lf 12819292335) (lf 12819292335)) (node (lf 16712130743) (lf 9224480033421971603530) (lf 16712130743) (lf 16712130743)) (lf 1144003925214478352)) (node (node (lf 417827) (lf 1098955282677268492) (lf 417827) (lf 417827)) (node (lf 12249124504285601103884) (lf 8781397861293667696666) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3252619) (lf 819749701120606252)) (node (node (lf 3288719401) (lf 8707556835206096961550) (lf 3288719401) (lf 3288719401)) (node (lf 6241869901) (lf 1098989367538040868) (lf 6241869901) (lf 6241869901)) (lf 3359023) (lf 954875282128011340))) (node (node (node (lf 43433863667727) (lf 639585916293333000) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638576115739) (lf 891797393312530452) (lf 34638576115739) (lf 34638576115739)) (node (lf 139654084812974) (lf 130857722298476) (lf 139654084812974) (lf 139654084812974)) (lf 3309941)) (node (node (lf 50029859676187) (lf 891787499989942280) (lf 50029859676187) (lf 50029859676187)) (node (lf 565315) (lf 1062931982679572502) (lf 565315) (lf 565315)) (lf 69827377979451) (lf 1134996726496591896)) (node (node (lf 1384489) (lf 137448349712396) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 1062934181702942746) (lf 16040714439) (lf 16040714439)) (lf 3293453) (lf 927837191689322542)) (node (node (lf 11879653521) (lf 747675610448707598) (lf 11879653521) (lf 11879653521)) (node (lf 12987084340327049003040) (lf 130853024677926) (lf 12987084340327049003040) (lf 12987084340327049003040)) (lf 3408193) (lf 1144034163059310682))))) (node (node (node (node (node (lf 1335443) (lf 1144052854756982908) (lf 1335443) (lf 1335443)) (node (lf 1378131176279400482) (lf 9224119712466432475150) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16242213026) (lf 91266444836902) (lf 16242213026) (lf 16242213026)) (lf 3547567)) (node (node (lf 96217938927759) (lf 639585920856735752) (lf 96217938927759) (lf 96217938927759)) (node (lf 11585104751533025091610) (lf 1098962979258581012) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 13577380161132323242032) (lf 137454926381166) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3309943)) (node (node (lf 10404369013426366930954) (lf 8707773004689676255240) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1459208065542299714) (lf 747680004871340054) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 67627146502203) (lf 783715955829489692)) (node (node (lf 26940786647049) (lf 1107962482066341900) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532717199) (lf 1062934181703090202) (lf 131405532717199) (lf 131405532717199)) (lf 3408145) (lf 1116988376039227438))) (node (node (node (lf 110512261177481) (lf 7822347327737772490804) (lf 110512261177481) (lf 110512261177481)) (node (lf 16376103093) (lf 1071934784022134798) (lf 16376103093) (lf 16376103093)) (node (lf 8255266891) (lf 1098969576328986662) (lf 8255266891) (lf 8255266891)) (lf 3293515)) (node (node (lf 9731956877) (lf 9076473698983914684424) (lf 9731956877) (lf 9731956877)) (node (lf 8389107757) (lf 13288128532) (lf 8389107757) (lf 8389107757)) (node (lf 68727329169461) (lf 1098989367538040882) (lf 68727329169461) (lf 68727329169461)) (lf 3539325)) (node (node (lf 85837127663781805736230924) (lf 8781289767206029213708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12101532535098123534344) (lf 82467935895574) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 139105067245757) (lf 810734798842003486)) (node (node (lf 33538124849165) (lf 891790796242714638) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794195) (lf 1125991174495322148) (lf 1794195) (lf 1794195)) (lf 3473689) (lf 900819991971561526))) (node (node (node (lf 42333143965709) (lf 9530515470) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974287311014) (lf 9002920913168100835342) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 139104396091565) (lf 16778215474) (lf 139104396091565) (lf 139104396091565)) (lf 3514795)) (node (node (lf 1243039680132513813) (lf 747672309497905160) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8523341883) (lf 1062958370958917652) (lf 8523341883) (lf 8523341883)) (node (lf 9298276040563618382004) (lf 8707773038774536716358) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 783715955024183312)) (node (node (lf 87421510402190) (lf 9076473701182937939980) (lf 87421510402190) (lf 87421510402190)) (node (lf 119860593524939) (lf 9224480004834669281302) (lf 119860593524939) (lf 119860593524939)) (lf 140204511707326) (lf 900812295390167080)) (node (node (lf 131403519221903) (lf 8707538820807587446798) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120901657) (lf 134148203626532) (lf 8120901657) (lf 8120901657)) (lf 3162407) (lf 1135009371618508858))) (node (node (node (lf 918828892453732493) (lf 1107996566926999585) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639129) (lf 9224470993237368012814) (lf 12416639129) (lf 12416639129)) (node (lf 69826438324271) (lf 13556842570) (lf 69826438324271) (lf 69826438324271)) (lf 3244399)) (node (node (lf 84628054252200188107210760) (lf 137448081276936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325151) (lf 7305604289999667413014) (lf 17114325151) (lf 17114325151)) (node (lf 113643749955258445950812216) (lf 9224444023316650246252) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 783715955561054232)) (node (node (lf 1315079681447600162) (lf 8707610877302113878028) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 129756131049612) (lf 111061009776666) (lf 129756131049612) (lf 129756131049612)) (lf 3326211) (lf 954857689941966892)) (node (node (lf 7583703085) (lf 78068681310222) (lf 7583703085) (lf 7583703085)) (node (lf 8389369933) (lf 137447141605412) (lf 8389369933) (lf 8389369933)) (lf 3309875) (lf 1144026466477916236)))) (node (node (node (node (lf 1122313) (lf 7822176175558769311768) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 111060204470286) (lf 31339638579237) (lf 31339638579237)) (node (lf 66528037642281) (lf 909818389160558630) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 95668115996815) (lf 74769206771720) (lf 95668115996815) (lf 95668115996815)) (node (lf 137451705696443) (lf 4563697684) (lf 137451705696443) (lf 137451705696443)) (node (lf 132507192107185) (lf 108856349327410) (lf 132507192107185) (lf 132507192107185)) (lf 3449251)) (node (node (lf 120407060603027) (lf 1071931485487693832) (lf 120407060603027) (lf 120407060603027)) (node (lf 1468216364308684866) (lf 8781397859094644441110) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 139105067032763) (lf 900809546141335580)) (node (node (lf 57727112224777) (lf 1062926485121990668) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695945) (lf 9002902905366661087258) (lf 1695945) (lf 1695945)) (lf 3522833) (lf 837768497676632116))) (node (node (node (lf 900812294652502148) (lf 9298113875234985246772) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34638307680279) (lf 909805195021025294) (lf 34638307680279) (lf 34638307680279)) (node (lf 68726792478765) (lf 9003083055948826001446) (lf 68726792478765) (lf 68726792478765)) (lf 3490125)) (node (node (lf 11879456909) (lf 747672307484622856) (lf 11879456909) (lf 11879456909)) (node (lf 12685107357) (lf 15972810772) (lf 12685107357) (lf 12685107357)) (node (lf 1675407238955171892) (lf 137447141605426) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3473791)) (node (node (lf 103364630364300) (lf 747674506507747340) (lf 103364630364300) (lf 103364630364300)) (node (lf 50033081294923) (lf 1071939182068645910) (lf 50033081294923) (lf 50033081294923)) (lf 139105000063164) (lf 918823944785068062)) (node (node (lf 130304812884109) (lf 1071934784021889038) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 13556596772) (lf 1744981) (lf 1744981)) (lf 3391773) (lf 981884785264377910))) (node (node (node (lf 9887797121270329483274) (lf 270356) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1515577) (lf 1071934784022577166) (lf 1515577) (lf 1515577)) (node (lf 139104127393965) (lf 15838576708) (lf 139104127393965) (lf 139104127393965)) (lf 3228003)) (node (node (lf 152834129723415) (lf 8707610875103090622472) (lf 152834129723415) (lf 152834129723415)) (node (lf 4228243487) (lf 1071967769371164692) (lf 4228243487) (lf 4228243487)) (node (lf 2023543) (lf 1098987168515031110) (lf 2023543) (lf 2023543)) (lf 900809545336029200)) (node (node (lf 270367) (lf 693631315408535564) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 909811792090529818) (lf 1679437) (lf 1679437)) (lf 1056889) (lf 981877088682983464)) (node (node (lf 855780697969049742) (lf 9224047654872394416142) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12765696389844770185242) (lf 134148203773988) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3309863) (lf 954873083104755784))) (node (node (node (lf 43431850270731) (lf 6124949611188743929864) (lf 43431850270731) (lf 43431850270731)) (node (lf 16711622837) (lf 10066509844) (lf 16711622837) (lf 16711622837)) (node (lf 13503521126143666798638) (lf 135253487173706) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3408241)) (node (node (lf 10268885128) (lf 74773770420232) (lf 10268885128) (lf 10268885128)) (node (lf 1564861) (lf 9002704744784033169430) (lf 1564861) (lf 1564861)) (lf 16712122612) (lf 900809545872900120)) (node (node (lf 1324087979945549858) (lf 108861046964236) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 61028197556239) (lf 134150754304026) (lf 61028197556239) (lf 61028197556239)) (lf 3514795) (lf 1135001675037114412)) (node (node (lf 11879702701) (lf 1071934784022020110) (lf 11879702701) (lf 11879702701)) (node (lf 6376087583) (lf 1126035154961088548) (lf 6376087583) (lf 6376087583)) (lf 3522871) (lf 1135020366734786638)))) (node (node (node (node (lf 40134926082057) (lf 7379481348182792060968) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 134149948997646) (lf 64324987412517) (lf 64324987412517)) (node (lf 1621361844068098088) (lf 1107976775717650470) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3211591)) (node (node (lf 1187857) (lf 74773770174472) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 137447141048340) (lf 4094124085) (lf 4094124085)) (node (lf 2007283) (lf 134148203774002) (lf 2007283) (lf 2007283)) (lf 3187075)) (node (node (lf 981871590655615122) (lf 5682236762817187397644) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1646665) (lf 108861718052886) (lf 1646665) (lf 1646665)) (lf 1135045111048782010) (lf 1080953531236483100)) (node (node (lf 101716168335497) (lf 9076861010750892507148) (lf 101716168335497) (lf 101716168335497)) (node (lf 1974477) (lf 1098962979259219994) (lf 1974477) (lf 1974477)) (lf 3326229) (lf 954862087988478004))) (node (node (node (lf 5033271307) (lf 9127075848) (lf 5033271307) (lf 5033271307)) (node (lf 65425170161703) (lf 1107963581578117134) (lf 65425170161703) (lf 65425170161703)) (node (lf 62129722466349) (lf 557106) (lf 62129722466349) (lf 62129722466349)) (lf 3359067)) (node (node (lf 1237139) (lf 891787497707962376) (lf 1237139) (lf 1237139)) (node (lf 16980091061) (lf 4563812372) (lf 16980091061) (lf 16980091061)) (node (lf 139104933028021) (lf 1126035154961088562) (lf 139104933028021) (lf 139104933028021)) (lf 100066497421366)) (node (node (lf 86441664369572614550798358) (lf 1062926485121302540) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 58829979639883) (lf 7453376400973216923670) (lf 58829979639883) (lf 58829979639883)) (lf 115457138711704186634747966) (lf 1116982328389730334)) (node (node (lf 129754989961356) (lf 5682272792713718054926) (lf 129754989961356) (lf 129754989961356)) (node (lf 1630359) (lf 16375513124) (lf 1630359) (lf 1630359)) (lf 3408159) (lf 1144014371850010678))) (node (node (node (lf 95118293082253) (lf 10335821850) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 8781713106670514438158) (lf 8120639543) (lf 8120639543)) (node (lf 1135039063399170220) (lf 16778215492) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3178857)) (node (node (lf 10671562903) (lf 9127362568) (lf 10671562903) (lf 10671562903)) (node (lf 12819325103) (lf 134148204068884) (lf 12819325103) (lf 12819325103)) (node (lf 205616728432694) (lf 8781713139655863271498) (lf 205616728432694) (lf 205616728432694)) (lf 981874338628845584)) (node (node (lf 1335331) (lf 76969169682444) (lf 1335331) (lf 1335331)) (node (lf 59928551710733) (lf 91269800181786) (lf 59928551710733) (lf 59928551710733)) (lf 3195139) (lf 1144006675268616232)) (node (node (lf 1071961176664227982) (lf 7305604285601620901902) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846119067) (lf 1071965570347876388) (lf 16846119067) (lf 16846119067)) (lf 3375405) (lf 1135017068199903304))) (node (node (node (lf 25840603750411) (lf 8707493781512778776584) (lf 25840603750411) (lf 25840603750411)) (node (lf 9150418326558640242840) (lf 747682203089190932) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 132507191861423) (lf 16375513192) (lf 132507191861423) (lf 132507191861423)) (lf 3539313)) (node (node (lf 1269787) (lf 74773770567688) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 82466727821334) (lf 1548465) (lf 1548465)) (lf 16712106168) (lf 981874339165716504)) (node (node (lf 95668787273890) (lf 130851279847436) (lf 95668787273890) (lf 95668787273890)) (node (lf 13893198023) (lf 891797393312727066) (lf 13893198023) (lf 13893198023)) (lf 3293449) (lf 837765199141748782)) (node (node (lf 11879686313) (lf 747675606824828942) (lf 11879686313) (lf 11879686313)) (node (lf 778333) (lf 111061815083046) (lf 778333) (lf 778333)) (lf 3506491) (lf 1135023665269669972)))) (node (node (node (node (lf 92918464454789) (lf 7822239241346715402292) (lf 92918464454789) (lf 92918464454789)) (node (lf 93091568025198314593337364) (lf 891790796242960398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255283307) (lf 8781559997477323096102) (lf 8255283307) (lf 8255283307)) (lf 3424585)) (node (node (lf 10035244966473436872716) (lf 6124994647185017716744) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4094074925) (lf 1098969576328445972) (lf 4094074925) (lf 4094074925)) (node (lf 2007157) (lf 1098987168514752562) (lf 2007157) (lf 2007157)) (lf 3391869)) (node (node (lf 15944730714125) (lf 639588116256112652) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 130851950936086) (lf 57729259986953) (lf 57729259986953)) (lf 114852675792889672658288700) (lf 756694358199435294)) (node (node (lf 101166412513416) (lf 747675606019375118) (lf 101166412513416) (lf 101166412513416)) (node (lf 1974417) (lf 91264028819492) (lf 1974417) (lf 1974417)) (lf 3293463) (lf 1116991674574110772))) (node (node (node (lf 1155085) (lf 747674512614801420) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 9002902898769591320590) (lf 135802102669479) (lf 135802102669479)) (node (lf 13429788191944845393964) (lf 15838576690) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3408225)) (node (node (lf 46732801155093) (lf 1098953083654012936) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 129749620244500) (lf 1564735) (lf 1564735)) (node (lf 139104664330421) (lf 130849266532420) (lf 139104664330421) (lf 139104664330421)) (lf 734172510832263184)) (node (node (lf 105014032031895) (lf 82472767504396) (lf 105014032031895) (lf 105014032031895)) (node (lf 99740291179273090748661770) (lf 1107967979624923158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140204578824383) (lf 783718705078321192)) (node (node (lf 61026049777679) (lf 675618012786769934) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973385289) (lf 108856349179940) (lf 5973385289) (lf 5973385289)) (lf 3195173) (lf 954865386523361338))) (node (node (node (lf 112711552966797) (lf 13288128545) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639529) (lf 9003083042754686468110) (lf 8120639529) (lf 8120639529)) (node (lf 62129856929839) (lf 130855172161606) (lf 62129856929839) (lf 62129856929839)) (lf 3342697)) (node (node (lf 1253401) (lf 129751499767816) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 6125012669280108625942) (lf 12819292319) (lf 12819292319)) (node (lf 17114783927) (lf 1108015258624950376) (lf 17114783927) (lf 17114783927)) (lf 734172511369134104)) (node (node (lf 1368227) (lf 91268860657676) (lf 1368227) (lf 1368227)) (node (lf 15906480331) (lf 9076545766473557393434) (lf 15906480331) (lf 15906480331)) (lf 3260675) (lf 837764099630121004)) (node (node (lf 3288719377) (lf 8781343811501069385742) (lf 3288719377) (lf 3288719377)) (node (lf 8389369947) (lf 129749620686884) (lf 8389369947) (lf 8389369947)) (lf 3457327) (lf 981896879892283468))) (node (node (node (lf 9961448981879765196810) (lf 6124958618387998687240) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 67624193450035) (lf 909811792090447892) (lf 67624193450035) (lf 67624193450035)) (node (lf 131957436039342) (lf 135255768875116) (lf 131957436039342) (lf 131957436039342)) (lf 3342709)) (node (node (lf 32437539397643) (lf 8707754990291166740488) (lf 32437539397643) (lf 32437539397643)) (node (lf 581699) (lf 1098960780235407382) (lf 581699) (lf 581699)) (lf 68727732002875) (lf 1144003925751349272)) (node (node (lf 26940786663461) (lf 909804095509250060) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165199) (lf 1071941381091901466) (lf 13893165199) (lf 13893165199)) (lf 3211535) (lf 954858789453594670)) (node (node (lf 16174686377) (lf 8707610878401625505806) (lf 16174686377) (lf 16174686377)) (node (lf 194620672196642) (lf 134151559610406) (lf 194620672196642) (lf 194620672196642)) (lf 3440961) (lf 1117024659922944112))))))
set_option maxRecDepth 524288 in
private def p30708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf961e083e48c8f15346c3463b8a9e35b2303c26b1a6d17e6132881886170bf418544eb8a9e13aa274c54f09d104960a8812482470544091412182a2048229cc54b0a7114de2a58536813b055404e430585fa0c12184c2fd06110c1e17e830689cf153c273416382b2058a188c2ff062105960ac816481470554051409f82aa027a245c551091503a60a980e881cb054c07240e782a6039a28fc54d0a3d148e2a685228a431534290433f86020cfa1a0c30106810d0e1808342890f154424345db8c0e176a2ddc6470b7500062fc80008bd317e42f445a18bf216822cbc5f90b2d15e62fc85788b5b18ec2d6459f8c76167a2cac63b0b2915f631d857c8aef18ec2bb46358ce618d2316c6730c59177e33985de8c3f1a3c30f46398d4218e22f9c6a10be518de35586368caf19a433d45938cd2164a329c6830cc515ee341857a8c931a6432c45758d3215d2321c6970cf1190634b865687ff194c1ff43fd8c920ff231fc64307f9180e32083fc8c0318fc1fe42ed8c060bb22b3c60105d900062b38000826f053c09b4139829e04e2050c1550141343e0ae8d0e84130574104416f82b605ba0b6c15b02d90c4e17f83128277053c09d46678846199a6b7c1551b05356e2a88d6e99d305646ad45ff8aa233a20bbc15f02ed05e60af817882f7057c0bd417582be05d22e9c19305da17fc34785d29a8f120c1b4847e8c0b0bb41fe8d470c0917ee2fd82ec9b530bb430386049b4f04f40484da5814a01926d1c0b5027a046a678c427083e31a2333c41d1901075e1ff8cf10ccd074e0e982f303ad34361a98d0c88e3108c2384d9f85fe367a2eec6ab0bb9368667a85be9b3f056c2d7401f803e023a6cec3a30985185e0058d72861f185c18745838c76160a6b1c1591ac5156e01c855a9b37139426b4d9987aa0d32342c6690d09059e0ac81668d3719a434d420b82ba082a6cbc2ff061d358e0b385bd87fe358c2de4cf782b233da691c2ff1a4633b2692c2ff1a4a33b26cac6830ccd364e677860a9a1705746854cf985fe33e2694c5c902dd11c629a84709a0304f404a46658d32199232ac65507fd193e3278d008b03056c694455b826a0214000855b0b0112f600981e5008a15c2258c4b1097a101a6c8c2b90261363e2a881eb0822122a6c6c2bd0a5d12262a884889b17035c0a64d89897e14b26c3c2a90a412ae606c826701e10c961df83030649174610b821d157116be2e8816e87cb02f41f285ae9b0b19d42c6c6470b19360e0f6809e8d4b068c034412787d6049c29185b38d4a191c2d94d81881e097c6bfcd2b09151a5615483eb0a3e1a2c27345af82a616ba2d2c68f0b4917be2ff82ec8ae3054c07480a30b4a1a3c2c4423d8d2a08f42b885ee9afb1a4c2d4c6470b5135ee06c80f2824f0aa40934d6d894635b22c5c3fd013e190c2b6c56d0b1516d635585b48b5f03a42d781269af313646bbc5e30d031a643404cf7861635a40b2458f8ae2163a337ccf707fd176633785d88ce31824185464b8c960ffa2d7c5af0d42168a310c56d0ce1133634886730c41131e2668401098d35d600580088bab15c42ea4d73816a00226b8cd030c2935be0f6848a9adb0a8c2914d6b85520fac27585230d171a2c34fc6a10d3d35a62e186118c7618426b3c409092e101a6b2c3070c130ffc3048d638d2e192a6b0c30100760cfa6afc13d022d34862e385738d2e15ca2e8c5d11a420c426aec0b90011356e10e81669a9735246a54d5985da13a42b585fe9aaf35140934d55856a04b231ec3fd1a5e1aa431e4d53855e354616a82fa99d70be41788cea9a9f125420345fd8bfa0bb26a6c48508dd352e0bd81989a8335041764d4982be0662550c2311541351e2b88648903305cc122468d8a96153c40c456b8ad61a326a2c3fd0b5e1a8431f4d359a6a0482322c6a10bb115be2b7864507f918be323862e9a870bb46978d418bf61aa635586a88b371a642cd45eb8d4217aa2d5c6830b5534fe1408c369a7b07dc15981b09a7712642034d398566088a69bc2b303ee0bea69ac5b305da15bc3014d3385aa0a32698c5cb0d0616022f8c6ab0be114ee2a583f10a7534be2a5853a9a5b1a842d74d2b85da19c43398600887715342a8843a8cdf1a8433746338d5618ca330c6970cc134a62e4816c8c9b19341ff4d278b9a1676334859c9a4b1794187461b8c76186a2b4c5690ba1348e2e883131a4315a430e457f8d3215fa2f2c61b0c76173a2b0c5e50ac2157e2af80008c4b1a0c3124d1f8616155630485550aa7154c0004d1782b6345a2e2c5690b8933f60008cfd02cd164634b8590820f00d408f810682e3056c0b845c987fe172434c864c82e306fc0b84d1d82b608cc685c3ff1a16082a68dc11f018d346667785e29a2f08cc10546518ca20ffa68ac5e11a271a5c2de4d119a1e342c1ff4d0f842e0822686c30108421572685c6511a1319a42f2455b8d06156a683c0a50125189e31d86268abb0d04312855d1a0b156c000462399ea188a681c6970c11340618083fe8ab315642e4456587fe194c2b1c5650ac6000267fc00119fb16f434b855299f700f40d48357023e014267cc3130c2f185c2acc5590aaf155c0004cf78c9a33d634c861699e7193c1ff4cf18d06193a677c6990b9133b60ad8170840b0574102420782ba081a675c15f039d33a60f584110911) (ReplayFast.packedGroup 6 0x124e2498e629e370aec0f781b0993b32746cb4f1986963c5e1c6834c9e2b0d7c73b4f13892a149428b4f118c9216fa787c55f0b263424063810104113c360da87629abf000c6af4623807a0dac6ee862306853c2e18383311b2d3a4e17e8e929e1336546a645f7858a0a1c2fb81389e0f06a40b14f058a7a11ea781c51d076208742574f01842a082277fc51d087d3bf61fa82d302713bee154851e9df3068c0b345618ac2082a72fcd031a260c2405f8164993b397c30a4031832e3274018466b84d619aa77bc40105660adc22c4ef585fa158a779c32309ca0c24772841a836f04f405a8e70836b06d417b81b69de300bc1ce80289ddf0dc418d8d969c5b10947164eed83da1222775c2e308ea1522301c3e30c05139e13084e699730bf41808cb89dd30b640a54ee785c2137c2a44d89856e3622772c6110cb93b8e1c283489dc30e6c1cf802c9dbf0e1c1a44edd87620c240628ca58b2e184a335c26302f1160e2c1866a993b099c0bc4a1f943e32741b7837119313276652836d19393b6e173814a9be30c746f84a1f944e287c1b58a209db314442a24e3985ca38e276bc39506293b561aa83069da70c8c1834ed1839605ea64dcc9b063a324a0bac17d02e93b3e0ac815d17513b3627b84e09d9715e43094ec9863a0c1a763c0e100393b1616f80db0299175e2ee85d69d8707dc15682fa9d830ec41844ebf869e0c2a75ec28f022916be17f85ae9d770c6c20c8d970c3619722d0c0d30626168430e4eb988fa0e442404343884e0f341a14e4582b608c47224eb7814a002c6d28eb580c60ae40964e0589ba3812759c2c104a217f2758c3eb009610e409285b30a413abe12e84a309cd3ab617084df0a890a4e1e9834a85230b9423d422785220bbc1494225844e0bd411245558aaa0c22755c36906993aa61a78ea786d20d226b1c1a91ac53a9601985629d47184433e4ea1861235a40b24e9f85fa159274ec7550ea210d439e4e9b85a614e2749ce93061537a632686491bd13a6605c83d7022d3a5e20285130226145274ac0a500550f3e1ef851f0d3a18dc1e745b1824a35bc2b685b089af1924340841b1b92135a749c1590c111a4624486210d2134a60ad8d289d2306140b64e8f8912361405045af82b608e42d74e8d8462081a745c12d00c5396e01c8e5a810715fc0414da5801636922dec1590b793a2668981648b7b128c2de4e8782b216f62de816488e30e8c28941d783ae11c2725c3170611134e72584d29d0b1944741cd09040d3a0630883089cff10440b14e7d881e093612683089cf7194c21e45c982b617240b84e7985fe15922c1c583010939de1ea834a9ceb004c2b84e039c0600b2739c15f080d34de11a8d369ce304c408a4e6f80163572330c49b080d134e29a84d2887f198421f4e6d8ada16e2735c18302d939a6078802a9ccf066c0164e65843a05922aec3010ab9398e20484068d371a6c22b4e6182b2394a72fcd030611397627284d29cb704d40424e598c36365a34dc1a302c5142634d85089caf06fc0b64e558072158a729c609061139463a8875708c61cfa727c78b08c21e0a726cd5b1b0a35ba725c6850ca139261188d0a88bb11741ff4e478b7e33bc0b74e458ab205ba721cd970af21872720c6210d5d38fe1b183489c7b0c6c6f84e3b9ae2365a6f8cd971be218526b2c31b1ac938e623c85489c6f09a427a4e3583a607540f881789c670b8c0a54e31893a0f5c05c83ac9c5f139420b4d8183723602716c36b067d38ae34f85fc9bf70d4c6fd4e29875e0f241d64e27845205e2712c11f00a215ec6824e23846605ba597c0b7165d388616c828c9c3f08e40b74e1d85560a3270dc235041538661eb85189c130c047044e1789ca106a70ac495097e145a255c4e5095525861ab835312c1384e34285cc9c23120c20c4e0f8266034a706c31d115935066a085389c170c8c3474e099a0a37bc312869899ff33fc0b14e078a32144c15885309c0b09a42794dfd9bfa018a126cd6902c5092e12682f10495380e0be85809c030c6c1834dff80c607bc6fec2b9036537ee1a083c9075a0ebc1854df9830a05ba34cc3170d3137de0c188749beb09c40cd4df38a2e14c417785488cc319843254df19a060c1a6f7c555060d37b630d83128c9f0cfc312864e9bd7186c1884de9890a10626f3c2351ba1379614b86049bc707cc0e84de1846613626efc18102c537761b583129bb708e46764dd98b36034a6ebc5bb05d9375631183428bef16ec2fb463f8c6a18fa337c66f0621374e2f985fc9ba3085c1034dcf86360c4240cc8190a713736052802c9b970c7c1884dc98452371e0be817891570c8c4554dc589ca12b26e1c36d067e188c1894dc181c203442ce855e9b7f158c6dec5e7040d36ee09e808e9b7305ec0bb81411b6f09941244db1851236c26dac4950a32145c29f852705f536ce10c82069b630a2c17d4daf857a04c26d6c6430bc136ae1b68cf89b0f0c7418846998d320c526c1c18f02c53606114817a9adb072c0bb4d478372351a6b5c2bb0a61355e0dc848308fd34de3268d358d02135a40cc56f0d611aae2ef85668d430d4c185469986d20cfa34bccf506211a5610585e90c511a3e1a983068d070db4189467b890e188431f467983d63602339c1511aad19a60a88d348cc7153434a412782a2049a32cc54d1ad5)) (q (ReplayFast.packedGroup 6 0x296e0d781ad05f5296618e888694a717142f484a8849b1a841a98613049a33da523c39108ad28fe10b84a8849b17a412649e19a26340c32181650612104c25649d19b5a12ba4dac53d09c1269e2e1899d8bce12a60b2824d82fa389c103421b85fa086c25483af136a26740ac824d1406297c52384250ca20ffc32a86850c36377451f83b5076e29944e582391e3e3cd44f08e3114cd09361d889d1134e0ec40ac82fd0ca234241da83b7049a26646f389a293e30ca418a49a78762269c4e8c9af084a26a24d3c3b102b20bf44d783ff0c36269c6ee89a8936b26747ba89d1136a27c41d88a5f083a108c52c8f6714cd27c64f889af07a6107433289ac936b056417e8401136a297c3288685076a0edc53289cb0472136479a85331ed6299a4dac15905fa10041d889af0ca21a141da83b71366266411c84d91e6a14cc7b589b493a33c5c4e889f10762297c2118a6693e326bc21189b493a30bf40ac83ff0c360d841a483690626364a4cec99d13e112a652d8f811ef2285c52d821b13a229747c08f6305fa056432a85c50952060c0b28217076a0edc4df81831c262862254ca5b0436274452e8f811ec60ed41db8a53095227127b1ca0313f610941da83b7140a3d8c4dd4f818436285252ec21b14b6274452e8f790436296c4e88a0d02b23e0a52ecf811401274617e840313c627bc4f4815b084a0ffc32a861113d63d5c43e800b1aba27440ad82fd1e3d296e10d89e514b6285420e842314ba0d8c1498a1a94bb3c5c52e4a5b94b63a4c1a78f9586ee0d2252dc40b14b628327c5c31d06113e0652f8a3d149e3dec10b8a269ef310945074e2f8b86059210dca1713ca38bc7bc821b049a3dd46c983b11f020edc4cc4f819ee22842717ca171ef227942eb821b141a28644fa84a90d370edc4de44a985fa100c11c8f8b1f023e54309865f0cfe0c2c1a78a11030613940b78e2f0952171c241851b1a261a6a7cac1590ad23c7c0b781810306221c73789da9f1729047b8c1831c253d8e0ac82fd0ca234246f389f69e3f00f40004e13847205bc7098d9a9b2728fc1d889a687070e0c4e3ced70691086e4f28f791f26086a2ebc379085b0d841a443058ae61854188424d94ca0ec44d9421b9f2a10b452d89c70436294411bc31b06123d64305421b941e10a422d8a1103060c6c7bd8d93049a0c1410d82370bad296e71f83691ee232724e3ca6514a63e647bd442d885a285a338c0b71f2d10b67ca867114b63e2c2168f630d0e3c7c4e380b71f2e222418e83091f3735c41884f97880635d278fc401047213642998f6b1ed910b620f82fd1ec6170c33e8f1f085a182c67a831306d20d341e989b4885b0c2c216821713453e2e0ac82fd1ec60ffa52dc2fd14b63e2c20f8a6905260d3c18586130c1e18447cb89b29f173e2c7ccc21d13653e565028a0313fa0c6c184860f0cae3e546e24f978b8a195c78f4f95843a267a78bc3d31e2e0a4a7b1c61b0c223d8a7bacf7514053e4e4d083b1142d3a3610b8e8c9f2300f42a94f8f82ca129420d4f8d8306085c0b24d93863639ac6c983089f03284c21083531d2510be7c5842d0616184c30785c50cae10bc0b3442d886210b40b38f81095d3e2e0ac82fd0ca2195474986570b8a12bc21c81669f133c8432a4f87843a2682338c159141e19c45094f85884e286a7c1c2fd07fe18447b883089f03195c2e0467185fa10841a986709eff06e47354f7d9efa109c20f8a429efb292c2108a5c9ef33de41da8a0c9ef327d450b89e51412085c7bc8a111ef7060c18d8ea09ef30ec44d04f7794520ec44d1499d876226727bac3b1133d3dce15884569ee30c6c5084f6f863a06047504f6d9436107c5094f6b87a619947034f6983ea073a7b3c3d30cc93d960638ce9023a1a927b1c30b1d520c4a2ebc1db0bad375e0a98dd69d0b05747424d3782ba34da269c42309a537be17e8dee9aff05546bf467b82aa19ea6acc1531ab136ae01d8daa9a2305646884de9883a37a233cc54f0cf1159e16085669e8307947a04f6182ba3c8a301c1550c053ace14b8eb29e9b05642b14dc38076370a25ec3c50979049e154812699ef0bf467b4f4383da3d32790c2ff1e413ac61538eb09d2b002c74a4efb878e3d0a0cfc3eb1df506760cf82f90339139e1e384e6868700f41a1464787d6191a2fcc2dd0bf13c9616f8f249ebf0b9c2a24f5d85ce053265cc2ff19713d6e13a84f69db30b6c76c4f5986361a5a7abc32306110c160ad82fd063605bc2e78cef0c3618443268d9706620c127aac27101e13d4e10b821513613d461b881bf1a453d3e17982f904893d3604f8d851e7136566ca85ca9e970f0c20684e89e9307bc0e745d78382175c0d54567852e09442b34f479476293c1b58a4082e707c416e8173039d3d1617c82f704413d0e13084e89e8301240d54d7f83da35fa79fcd1902dd3cf668d85910aa5135e27284d69e770e1c1a64f3983da121a79bc5b3024919ee0f6867a9e6b14d426c466586c60d2a236c66508d93bfe20f8efe9e6706e40474d5984c20f1c6ac4f318842159274dc3f51d353cbe26d84f49e5b12742034f2b807e028a794c56d0acd375e06582551bae04ea793cf210c3a365a337c2ff063619ba792c0db02913c8e01c80009e43056c000424384863b4278fc15919d208741ff842f885e12ba78ec2b30441) (ReplayFast.packedGroup 6 0x2d82712c5cf1f46389405c8b6e9c4b043c2048fd3126b02e453c404f9fde24d46568159021e0bfc2048ca901720d640d4804f16f600d471249359fde31dc2048159021e0bfc05c804f042a2da401a8fd719f9013e204815905fe000c5408ad5126a00d41ac81a90b8634146f781630af60c5c18e804e9fdf3fb47f48fb50b9e043c7d18fef1fe310244bc4fef92623f4e10a8fd29fdb043c4b94feb8a7a1462658c21d19613fa6087896a9e7b00d40ac821d1e793f9e58980b516c13f9601a8000950f2a1c2048a829fc706a46744fe18b2217827efc10f12d93f7610c8d1a9a2b34541044aef95da10245774939842a24e22eac217134d064e0c985d50ced3f6e2048c529fb30d647004fd7835231ca7eac217042a2ac249ac2ff126a3eee01a8562809f05f444b8fbb009d3f4e2e189a702ce3f465fd81a912bd3f3e31b83d09a33085458d831b1ef60c2458286111f5516b67468d191f4502062bf8080821304242d685e69f9b179c1044fb58636186c3088fb49c8f391c7e14fcb8b9e33b27e4c41d0ac93f1e1a78ebc885f0ec410e842e9f8b0f641a6410f86c2043a7e1c21502c93f061188fbf8302391c0b24fbd96e6107c5b54f95869e3e527ddc09700593ee62f38aab042a3eac1038b1b04622fe2753c34f1d4e365a7dbc31b0c3a184c7dacd971d5238027cbc3d3069e3e5a7d9cfa3030638d42e34fb189c6106a72ac2ff1ca93ebe20f85649983060c0b24cbd9982102465e4f9b9f36313a7d6c1b91bb53eae10a89a69f47060c7d14fa982f609940bb4fa783fa3e72042c13501093e9617f8f229f4708c40b74fa1847e05ea042c57f0b3602121f2c29b07c902160428d8101a53e7e20e8c409c7738ec7644f9d82ee05ec13281a0973b2f0c0c28b9c9f1f063c7c74edd81c23b727cdc41d18a13e6618d88ba887b0ffc679864b0c22194c689843d060d35e611a8d78821f0d241c9810e9f2f0d347cac3691c793e4e18d8ef39f360c1a087c003021e3ad675a80649b6f02e46db4eb7883a3a12087c0030696043c0314db79b6e3bcc75b4e2f9e9a38ba7c3c31d1d813e162e28e649ef302940018f789eff0c746cb4e43863e390c7b14edd863a3b726d2c003014a3694047814905de0bcc0d98d769b4b0e346d24f799d2a37fe7aa802c9b4b02940018dff1b493dd6652830a9cf739ec3064d95863a3272237c46f1b2a39aa73fc31d0302038473f8ec89ed7107462f4f65831e03841918f571cff3b2c00e443d9cfe10f27b1c31f031e3b1a77ec17d1ad93bce1b1840a9d7b000c10e8f649a0f029468380911d070b8c0a44e539efe120271ac31b1a26340c32081631c0210dc20c4db7807e016c5054d77825a0182699c03d13a529662f0820693b30d847ca460988421822444c353111120c60fd820100c920be15981b281db09b4076482d9f0a283a415cea31e05209e1558222904b283c2108a1290430c6c17e8e52903f36846cb481d880226d202dc2251f26016a40ac2351bce204e6bb8d9a90230c6c405c03d05fa3c7c2b2861d0c263c2a338c61d0621086e20084df0a32144c1588d32835f05ec6db817682530ca4015405b843604a420589e513620edc02d83b5088619c417a81af056209240bd81791c6a05f47508cf7062e0d3c18a847708ad19c62218f99051e11361d98e3088870b547cb444189ca34da02dc129076e04a410d840b13ca19c41da84030012002c4d88827088203dc2018009001603bc1da84ef076638c44108811105a0d940a982610a9e209402d881d088605ec0bc881f03e2032c0d0881505e20532221c821053203dc7628ead022a20544188053058a3bf440585b503ca17ea02dc443089a016c02a882b105e204c40583e7053a16c2413c00b13620bf407783b5028e11041d988211022205406588270206274a413cecf0abe3a0c50446719362000c05c89d3074a19c47ce8f99055e0d940344823855e04b2338c0b701720e9c4108829020a3d8a2dbc14d1d7911064e589c5139a21ec0c78ef286a3283c2128a148253102c4f2812906a226c44ec86650ce20e8c1958f79141a296441143518436102c09480b7019227944d883b90bae0ecc7ba81c906a238c42a2844086a310041d68f75029620541a88ed90883123423d43519eea209c1f98821058a04ec2db85b90d3e18d4410882708020eb422d842907b613e422083650a160dd4412882f06a20a74290412993ca3dac0948f869f3b06bc7cccd33051a3e5e16b817a9f0f26c44ecc3b313b107260e4817b05c21202094c3b302513dce0cb81788253102c09489e5136210041d688290172051c40a8f8710420ef47ba8f729f0f04144e9412982520ef2220c40108f6110428a4f83891e071423f41299ed6102c4f289b1074604a44ecc38b1f02209a4ebc9d913be0dac4eb4f81941e28341b58a149ef30cac411831b06462212094c3a31eea04a47b9c365091a11ec7828541051e06bc7b94129874e0e8c7ba845b08520d94246847b1e0a20ac7ae83db1e86202c08a8057025214b422b4f7588b610a4246839310563d0c4054f6b8816199471f89e5136210a41d1839307220e3c405882b1046393418d8a0c9ecf018c15c80649ec7051c40a4e2787ae04626d6c2e3029928a6513821714bd26c67c389b1042a28a2033c2ad00cd364e0b28a659d06170252ec2e50a8d))) (q (q (ReplayFast.packedGroup 6 0x2e45e38bbd17862d2c54683b1063600f42aa404f94f6013c087804d1f661a742048b311656183405b8b268c1b375410e8fe7007a05641d8831b1ef60c24750860d0c2605f431285970b8a3e9468d89411d7a0d3c7168b2f016e2c1c6b689be8d3b02dc596404f9b921a740ac8a7b021e0bfc408804f0636207420488ed07620c243098f1f1fa523b618d80c902b2043c17f8f75017200f478f85531bde1874309857306aa365c1848f63130a0da41b68f771a0e23d240ec811009e0c6c0648159021e0bfc05c8b7d007a3c7c2a98def0c3a15cc1aa8d971ec6260c1b4836d11e2341c512404f82b2043c17f804f07623ebc01e8f3d0abe154c68f89810b26344c7e3481182b2043c40e881115791a7653d8bcf009a043c34e80f70192056417f8ca30812329c6488abb043a0c6c1d88edd0612327479e88ed0c260da44bf8fa51a0e288255bc0b715ed29ee0878a7b1d9e01345e080b9156e2d2a598c0b716612cae05b8b2a9f6702dc5944faf81722dea7bac0b9170133fe0c18cfe9d0302dc5894dd5816e29c26e4c10f186d29ee0878a7b02b22adc7e94a7b821e013461d468386da3754341446f890a11ba40ec0b914f51a7605c8b78896702dc57a421b8a7a1004289821b09662072087c69d1756043c34e8b909b4b1084575c15d0caa3a142e28aea9afb02dc5374be3816e2c825c8c0b716292b9605b8ae4821f2e445f1869d021e35f45f985ad189935f665e8ff5179b304c2048c14821f2e445e6869d02ba0bfc7d58563007a043a5c4cfdb189d2e1e5c48409170d105e2a8854f082d08162e185e702ca37241024b7596ea31a253bc0b914ed346620e8c6a97c72e445e6842117c63fd434e82ff042a057432a8e850b8a08a47e18dc717e52f8e34e8c4c979b1a740268c4a97231a745524b5581722a025a8cda51a0d030e0a8815301852d3e77d8d7d01cd2bbe05c8fee950702e45c84a59817229fa405c0b915051a7652c8bcd169e2d4418d8aef0d3a2f8c4054b53976610245db480b81722d4c2048b548d3b0c6c0ae82ff0762086418486130c1e18442cb85e90cae0ffc0638207041212bc21382a90c8e0b0434e85f110160a1a577cb4f15de2d4418d8be382ba202a577cbcd14b22f8c57783b1016e3462577c0b9016e2bba5f1cbe308122d4418d8bcd1fea02e45b78b5707623a047d54be394b22f8c6b2c0b716392f8e5a78be3007a2d4418d8bcd14b2057417f8f1f1fea158c30e85c31b2e3f0c1b6836b02fa2fec5098d6d18f92f8e52c8bdd81722daa5a8cb4f179a29645ee84091eea2f8c05c80b707622d446b28afa9eeb2f742048b4f179a296463b83b1017202dc5b48d191acb00f410c815d05fe3c7c2b185530cfe179c2c884af095a081c10480c7018a08d41408efb0d16191a5a9c0b916a52f7652c8c72969f2f340ae804d05fe2f3c18d8d6508123ebc5ee80b9076208647ba8b4e9f5f35942048bcf06362f34026821518da0ec41848f7b0c223eac5fb4f758612184c2cb85e90002031c07fc0ff04113cc62048c769acb29640268c68979b2aac18d8bcd02ba202c49a4b75881231b252cc15d16ea296455bc03d156d325e17f8d64992b3dd468d457d8afa170a649cf63031e15d42df8fc295d737247e14a59979e2dd40268bcd175e085405b8b1915d600e45078c93083a31ac52c8fb317ed29666b68ed102fa08a471a8a589927057402682ff0c963a1471a8229046205f40bc8bf6979f01346334bcd809a2aa25bac15d009a02e45b48b6705fe10841a98d6495d70c6c0ae804d05fe37bc55b8565086233f410a8aa8956f0bfc798410f81722d8a026cab7009a043c575803512a92bae05c804d16912b0e5e68409179d2ade55b804d17552ade5618ecf009a2adc5e14ac39d9e0bfc2a98591156e02e40268ac315d610245f18b5116ea2a4a575cecf156e01345758bde96eb0ec47ee4aeb85fe3b3c000861d156e01347da8faf17cd2b0e026810f12a92ade17f80011f6d15ee1d889e0809f32a42048cac809b15ec05b804f156e01347f48b26809b15ec17f80b7009e02e455b8ae3006a0564000861316621024595804d1fb22cb255bc0b7009e2c5405b80b90af6013c0ac82ff156e3edc000803515c12ade05b80b90af6013c0ac82ff15d600d42b18fb8928302dc4a0457b821e013c05b893e80a33f8c551404f809e2b0c61b404d85fe324c0ac8003192e2dd455b8409006a047c64a8d050aa606a42bd8d1302c6360c028804d02fa23a41a7809706923f7e1c7802c9587013c05c8ac31fbe3fcc2d6821702b20bfc5c28563134e2fca7f9cfdf0172013c0ac82ff18a62a945b18409042a00d47f98c4e9feb3e8c0c18fd78b8e344c7e14ac38172013c0ac82ff1fbe2b0c7eb8563170b00d45b14ac3958608545c24ff3835233f25c2c159197a06a467e803517093f7e0278fde9fdf2e5c2048b929f6b0f4c1a68e2586d20c4a027c04f1c4a3ed47f4c2ff1fa600d47f482ff02b200047db8abc808308740204fe987623cf27dace25009e056417f82171fd23ed47db85ad134e000401a8fed81722d5a7f4c04f042e38940ac82ff01723f5c2ca86110ac600d40208a789faf085c2f389a71d1a2fe2020c3b1018e01041854e25809e043c7f68fb51fd2085c2d689a712bd013e0ac82ff1fde013c7da8fb7000200d47128fd38172) (ReplayFast.packedGroup 6 0x724414891710230ec417e8f3d1021245e4ef8a7e90230ec410e815905fa000c2b180010aa6347c2e186130b220d3c7328309018a3af40be831701be038440848299346043c55d457d81fe01040e4815905fa3c8c01c86130afa202c0ac82fd0aa616442b185c3000608741d88f3d1cca347c18480c502fa06041a7831701be3af4408c02f10e515f62be880b80822a8a2bec15905fa03fc01c85530b22158c2e185571e46184c09a80410392000c10e83b11cca0c24062817d062e037c070857d005e2312205c0411dc503fe7e980418392127c0ac82fd1016010407f8e8d0bc6179c67785631f4600e401a803d18ce043c76e40ff808207244058217093e102c01c8035007a3b740878bf718ce269c55485950762278406385e101fd102e0e4821702b20bf42b18553134e2fe42bd8a98808307240208e8d0bc633bc7d180b916d101067f681c90816202c4088829042e127c4d385950c2202e453c83b100820c2448b831714ef0dfc18a4829806600ec5ee80b9129a2d9c1d386649023072410b815905fa158c2a98cfd0b86179c33e89a70b22059410482071bce29dc0f18299045e0ec44f080c5095e12b42a68d58901701344058e8d0bc633bc7d18c5a901720444058217093e01344148035007a2fd44b78c59134e36dc62d8aa70c2223641d88f56905301345fa821702b20bf454343a5874e0e944144aef8762346a575c4250ca9102e0e4849f0852102a543c563134d2a161d88ebe91db03840624811809a2042405c21702b20bf402688ed0ac6202c2f38e8c91db00e4408c0b916c9202e0ac804d0ac6269c5fa41c98392254440581c911da204453fc03d187520464088159194e23b40e48c3a91db204447681c913bf043c50448ed91da07244a8cc3f0812310a476c8110392254461d881102b20bf4405803903920e0c7e48c4090230724771469d86463b1a0e4c80b03921a74408803d007223b47fa89a1021e2aa2476cc67021e2842408c69d02b20bf42b185cf1f462044508810f11da23c67988c7291db05646538c669023056417e85570b3608c409a80d28d3b013410dcaa71fea316a0e4c81111e2204440581c9043603dc476810f164e277c204869d16ea1094641469d94fe1a724efc69d101603dc0e4821b102223b4593810f05fa27744eacfa718d11a76408869c91db284c2048a169023202c0e4821b01ee0bf4064800311da2a6410a89f517f2043c5fb803d06a610844ef88111186170c7e1816702fa068c0d4895f014a35dc01482f501e123b607b8a8511da27545938a7f13b3108468c49d5950a23b44ea8a0e91db0bf41c189d911d92a165428a87007a2aa2543c159194e2aa2542c10f13412a0e0c78fc294ff0bf44ee421b82b20bf401c81350aa6155c689821b0d3a3f0c0be857d11e32fec2048bfe8d3b2ab42048ab0843700e40ac82fd0aa6344c2ab813512a2086c7e1817d0afa2fdc5fc838311e115f60bc82291bb1086e4a880391552056417e83831f922aba0e4c80b009a072410d8a81007a03dc17e80c9009a10a462d869d141a08544ef88d916a225bc0d48cfb0afa059a10dc80b039200f40ac82fd009a158c10d8a831f562a1210dc80b039200f40ac82fd0abe16747b08629026a03dc0268353084235841a0836f07920f34069823518c2317c632821b18c507260268a8105fa29fc07b80c9009a1a745068c5917ea07247b589dc8393072c1c381c902920252542cc1d0812306a541cf7515912a067bb8c5c94ff0bf4026869d17ea00e452cc1590ac63eaa4cdc5591cad24ae01e842106a63752446c353084200f4704480b901602e45b0888d15de3fd4543488d809a29641188159019229fc1a9842112a2382401b8a811f463fd42e7899b12561844705888d060d2a06540821505fa3a1253fc04d14b2056417e8a831f463fd46778a7f0c992a0e0268a5904620bf45418a81042a3adc1c18b9494b329f47fa8b8a93bf3d340c785c31f85204630886270d331a64183480b9fda02e4405881116d5202e40580b914f227545b049dd842a2baa4eac21505fa36924a8c15908420d4c5e7480b9fda02e4405881188122dba405cb611022275417e880b006625445b349d9842a3ed24a8ca7907062f7410a82fd1f6a27644a849d593ba2de408789d493bb296417e8b67042a043c4ee83831f6a277a52cca59021e266a405c1590ac6202c7d58b7917020e0c7e48b7e9017202c52c8fc915093ed620e8aea821304241054fb385e606ca7d7c03d16d53e9e2128c7c9d3f056474f4f7b9d9e00027bcc42507fd0f661ec834a97032e042048b7c83af108c0eb4f77881231827bac409158d3d8e4f08552922f016c48b4ee3809a30e276ec05b12393a8617e83590066347a73cc421155129fe210841d14fe2a161c18a84911b223418b8f788b0710742c18d4c9c5b151c2704dd582b238226e4c2fd1a3d328e1c481cb1ada328c7d38092994f0d4c2108e0899470e240e58d6d0126009c18a4bcf807638225e3c1cf08fd2ef616e81ce969701345d64b2783963b441c48f2501292c1e01c8fc894f7043c4f24941846205c2478c0390ac6173c2b28fa3083a2ff2476c10f142920761408c64902301345b2469d809a2a9a306c3451dad155611a8f34821f3b8c1c28ed6809f3b3c73c404d809e29ec087804d05fe3b3c5e08bc50812)) (q (ReplayFast.packedGroup 6 0x1e4c2928bfb06ae1a927bbc11d1f4e001c0af827902023dda7bcc15f17362fc410a8f63075e3eac2c98d09018e3de41044fab82be3dac1a58bf7084e0c040ab86509f4f057c5f9815f1f4e300c4f08f6317362fc454c82150f3212fc7b587df075e0d2c5fb840306a62fec22c81a305663c740b382f10b860a3c2ca87c1018e3de608e8f789f4f27847b1815f17362fc454c82150f3212fc7b587df06962fdc00284031c2a0aac110826d04d61bdc778874f17e6230c1a9801717f61f447c8c39b08a133de2028007075a057c7b589e117e22e6c25d8cf71eea1e4a67bc9e1097633dc0af8a9902be3dac1a58bf717e22e6c10a8799065e0e3c3ca4cf782be3dac1a58bf713c22fc45cd8405000e100c5f983ad19ee12d425d8a9906a608545fd879908a20cbc1c887949f1f057c5f88f7517353de60af8bf1000e09e41408f7782322d5a7bac21515313dae1ca834f19ef057c5f88b9b080a001c00283ad075e2a645f98215061633dc309817d0b2e031406f802f1186063c5fc4f63880a001c1d649e182be2fcc0af8bff1ec6057c5cd8bf117fe278418b82170612184c30785c50bd2195c0b384af1ed6343c1d1851b02be2fc45cd8bff042e101413c85171806140411287989ed7146c0d189e102be100c1ca87dd08b210e45fd49e182be27845fc46a582ce1a944af49e182be278418a8bf517e22e6c5ff8217044a1e4418d8bf293c3057c7b58bf505fe0da45cd8bff17e2085c002815708062fcc18d87911b2e185467a8d131a0619044f0864d02ca059c7008f8f02fa068c218834f118600bc5fd826d08b20adc1114f6b82be2ffc5f883b7076a092c5978c0109ca13bc3d946098c121a3a7b1c3b115313d5e62881bf17e515663c18759086a1e220adc15b0066156279ac1bf1881367e18e81811b3d3cc610a89a080b700fc02d4dd78596375a575c30115d51a0e01d86829e4f0c047bc4f2385fe158a78fc3011e3d19ee2a8867a9aff15446bf4f0f85fe3c9a572c0b915c9049e2a681269cdf057c7374d33807634ca6e6c00b1b9937ee2108dfa9e133b746c94ee384da088a76ec215154d3b2e10a8aaa9d7f125475ec4091ce53ade156828c9a9f10246a745cb807227d20aec15d0b953a9e29284589bb3186c7534dd58a36068c22c45f18be20a1a066c14f02a603325e0cbc512ae38fc5e04dbf884e30ea6dbc2fd1fc9369620f8c5c9aef31946b2c42718b13566632842318bd3536292845092ff00ec019897e996b10942138cb49a3700dc4a64d19870630ea67dc4251881339e2138b2499b70ec46e245758aea3b1a66cc2fd1f75329e1328246992b0b9c2a44c1d884e2ad260dc02f005607f40cd4ab788462ada5f1c0071a9d245e29289171e252f7629284ca979f08cc0b845598ab205c2068c0e101a12e56601842317f92e06638842318d52dfe6788c8096f32de4213842519cd2de666c842319ad13360ae84cc96eb0a046404b5f841a3ec42644b2d82ba2cb25a8c0071a752d2e2118b249663107466d4b2f960a08d460046998842184c3148698889708d42254a6594ca3f0a596ca530ca92c1e01c8135160e157a594c3af16512cae26484c3056e0882594c4e309912c1e2ce80d2956f1944543c6851e6929ee01d89f493bf0e0c55749dd883e321a4cdcecb1d8d24ae020800707530ea4203469986a600f434c49178a26223616d85489053132c261881184de13d22bec42118e1112e578823116bd03e61408bba808302dc020408584322f62020c0850082013458b4085810a2a8c22580b701f112ce0ac8183133503e62598159010a01042be8b2d08122cc41d888111652043c07c89be902312cc04280410afa2cb42048b31043a0ec4595815905fa00f47b1457d810a0104259815905fa15f4594810f070626fc5838b2e8afb24ac259c041010a2ada225c08500823f9a21ececf1e45021605b8085008202e457043a785ca11e42a340858afa0104042843d074e0ec410a881113c20bf40ae8f90874f0e9c214804110510e9e05b83a700822c721d3c085007a057465340858afa021402083a710520ec410c8d650966112c4f088108897010410c85e1041209e41408401016e2c941e982930896145a414cbe3016e102458e4085810a15f60208d7c810b0e9c042804105fa0e0c21e857d083a27744054811816e2c6a405c0b7160902161d3815d00820bf41c1843d042a15f420e86551d0a3d8411980848afb02dc58f443d808212ca1d3c041016e2c621d2c2fd06b206a421e40f980720e9a042c0b7021e0ed44e640418afa010405c880b16922a2c5d98b53175210241d88219044a03e4042803d1d9e0bf478783a481f3202c05c804116922a2c5a98ba9046203e2405c80b10220212405c80b10233b3c05c8041111a2d22405c0b900820bf440540f99d9e0bf41d882191b66178c2f3859b0b2a158c06380f901a5202e7678b49175e2ea453d838300722ed42b185cf1281172e1188dbe8ac325040df841d1e12172a266c2310ac10e9e17e8d1f069e0e9c1a54085810a01045cd40858afa010426689e500823b3c05c82fd16922ebc01c89c70aae0da404244cd821e2eba193c4cd064d15f60208b4a88df0864742440b883a35320e4c21d076215f207fc41d08dd010607f80410392102c01e8811101515f61aa8c94881715f420580ff0082) (ReplayFast.packedGroup 6 0x57c1db824b164608c41be87aa9a3f3114000815f1a3e318c1db824b164608c43d74d1f98aa0c0481f8331067610140038d1f075940fe81d8c55207b0c6c63c503b9b2e1854681903b066a0c1c62a503b9e1e000281cc3010ac940d60af800f002240d234fc15f0339161e1f3809f0a421a7c2c3503782be0674002802304e2066c0fb838d00c940d60ce87408183030405f86dea05700141b083490726018a549d02b0eb51fde40287f7094a1e82547c007000a1f0407e8d509513057c5448a8f111e2a4c19181850e8d40ce1958be9206a22d445b831b206540d60af8be9030a2e7c19190338faa103c3e94be98ea21d4c2068746978b0ac41474a95978a2fa410c8a94a0631f242358776a05f3d7c17383b9029140b621481a906ae3c32815c76701821c12658cc3718ae0a045b14937800a01a44c58995076224da656c1f715bb0ab40d84ad7889206d2345c68b042a0874656468b95ae085c55e463b8786097431d84a30d15111e15d844703f606ca55fcabf042a32c255fcabf042e2b72814c3ed204f0cbc1ba501d82be07bc0e845b3a03a2d220cfc5b3033d408e4b6835312e1252e80e894a89fb1eec3f384fd190225f40d48bbaa03f1eec811901f204b40544ca50238f8e10e43dd502180e21c1a80fc7c70f8a12843df501d929a06a45b547dd8fba02f4378501b808a011c3b15019880606d422881fb036118061f68600a02f0d641ab8c4aa02b31a41aa8c4ea0271f7c3dd850119011c6e38d84390e21404616c8e1c82530014094500f919a244c11988ee9fd707b40504d27800e013420348f5846217266768d2701a511b621185c8832f1214236864c832b06540cb82fa917f0af40964899913222cc45f8219111d226644c88f5043a225244cc217042a2262488c9111176085c4774b7f89323faa2beccf10afa2dfa218c7ab001104a61948431025117960b685e5062540361c7839b1e09402e3e584068d333c7c34c500980822eaa803cdb712a9401617e900386164006681864a9ac30db46b04fff8ac6179c70d49d987a60d324eac9d913a93ff618d8dc89ff7107c1ff4d1f875e347a753c4091d4d3fe617e8f7a9fef171432a4ff3842e364a704c3531c113fbe18080370ac53fb62108b789fd300d42b14fe78ae6154a7f2c18102c93f8e2f283109fbb0bfc7e9816c9fb71a146cd4fd38ac6173a7e5c5631f9516ae67a864c820f041c2d58d049fa300fc0d84dbd8ac636f27e4c1cf09013f1e34b85e294cb0854532467185fe19c27ddc1811c5d3eae68785630bcd19c67bd8670867f3eac19f4fb99b363ed634286509f63365c7bd861c9f5718946824fa786da365a767c2fd0762347a752cecf1d49055e76781569a1b3b3c68646099d9e18226dbcecf1b6d2ade7678ab699b33b3c66c4f899d9e3e22575cecf15d52c1e7678b069d433b3c7504f279d9e3c9a67fcecf19fd0e9676783a4992f3b3c64b4cfd9d9e33f272acecf1ca93e967678fa49a3f3b3c68f4f239d9e3c8a78fcecf1e3d19be767866e9dff3b3c77f443f9d9e10fa2b2cecf0ac936ae7678daa9bd33b3c6f441d79d9e075a269cecf09a51576767855c88bb3b3c22e4e099d9e3822327cecf0c9d37067678dc08aaf3b3c2ab45539d9e154a682cecf1a09157e767855e8cab3b3c32a46519d9e1942325cecf0c9533ce7678cf287ff3b3c1ff464d9d9e19322adcecf0ab533e67678cf89deb3b3c77a4def863a37267678dee8ac73b3c2b144e99d9e372211ec23d09d13e3e76786130c1e18442f4865707fe082427f84ae9d473a8c6e24f79802e224a7bbc195038605da4fcc9fb14020dac4fc4f6b85e20bbc1104d4387e2152c0f684611a853d8e28685448c7314347af421f84a2080c10f4601865e0f74300863907a1390672085389e27057c1224ebb8dda002272fc2b9036135ee0fc81b09aa31cac004468b8d1613aa318c2b50441176e15a813082b3099c6bd404385fe060c0ac831b1c7a3aec6a88d97193a185467a83e31a26059414f8f0f0086176c19a864c8bb7079c1ad86310bb606aa6a8ce3d086e3aea690c2cf027130c61318d50983f37e40c28d210d392d766188b5d079a307a597c34507b50a0e2f982828cb3128c32c4b2b852e09642fd49e18ae6060472f801c9043125c1d646a585ba07d417d430f81ea03720c4c1591041055e18f830e80031a941d18000820706240b2400182be2fcc5fc80010b7e170c2e08d1319ea1844684815717ea0edc081415785fa057c0ab831b1c02192c6cb834f06d20cc41a48bf68207057c5f98f8f17e2081c59783b51b9e2fd2000c15f17362fe47c789e1080a0014201816702ca05f40c788c31de2037c0008103077a0ca4016843187260c52081c0eb09ea2caa000c15f17e63e3c5f8815707720ed45828bf505fe0c6c33783110c2a186430e8d030b3a34240008e01019e10c41048103066a2fec5ab8f1517ed33de3f28f0d086a1f821a0c03706aa0d02352c15f1532057c7bc8c0317362fc410a8f631ed60d2c5fb89e10d4a09e470a8f130f262fec1a98bf28d4b1a942ca85e702be2e6c7808bf08d4b057c5cd8bf1042a3d8c1d780c71eee34544f08f6302be2e6c5f88215023a3dac35284bf02ce057c5cd80050806068c03484591fa11a960af8f7918062e6c5f8821519ee3dac1a58bf713c210140028403098a)))) (q (q (q (ReplayFast.packedGroup 6 0xd3c2018f90824f049c14d8059000a100c1378269049e0bd417c82f100221b2c40d83950da201940d98895096a3e4244ac6c902a6101420184cb0daa149422383c107c60a3c36c86cd0aa207ac448c2c11bc9206e364815f03621b140b08b9d04061b34147881b072a1b4240dc6c502be0d3c753839b0db210dc5ef81851745049e14d8059024d13f63b184fd0fc91ed63d7879904061f022d3c1831171049e82784ed04e609bc134824f05ea0be409384b50b4e1d0c3a0874d113602fc44a45a7879e169c44d881b0f5a02fc44b8183111d169e1e7815f0f1a1b242f5879703d2234c44883c1046a02f407387090b4e04c42b68f2a824f127c002840302be0e541cd834908a206cc0328131115e0f3c09385eb0f26232c4b088ce824f226c3d486cb0f6a1c2c3d8901b017610cc09348af880611443a087550e921d443818433202a417244dc81b0466226c460481b82be22bc10a88908bd71e343a088b30466060c460429b862a016482784ed02be09cc13782690536206c2f587430d86004c1f288b3118a085444d8890918b23a418d88ea91370854119889a9167057c807481b82be1e343a080e5043e0f943e78c9b11991f3e0c188c7063623222f5c15f01ca087c1f28215112e168e0c1889087cb22dc7cc88b48537413c139826f04d21e9c3a3879101ca0a6c3dc8203079f2314459429b84de1e441398747209e0bd417c82f1051a0a3c14d84b50a4a1f3c0d99050853713e407b8791093e1f5c15183d7079e1f42090c28111cd039600880170d9d016682784ed04e609a413a839d00b21bbc37586e301ca12d4090421fa0b2323c46241218dfa100c0af839f07321be437884510866104466f8ca90466308a072c39d0dde057c37a839f07321be437884110606304447b8181179501661ce831509da127c202800704e609bc1348275049e0bd417c82f10536068c0d981b100ae38fc01f805920b60a3c57184b5075a0ef41ed80c901ee0f9438a905f01ca168c69685eb02421c3440d8297043d04861508120a0bf0f041e287ce87cb1d043c887090f2e005c1f24ae388062b8a82ec0bb024d416e201852515c70e7c228429ba09e0e7418a84ed080a001c139826f04d209d417a82f115c60a6c14683d71c6212d428983bd0a920e7c06e813d19d611fa14dc2f105ea09a4137827309da413c1ce831515c6101414d83d71c6212d428b4ae3851e2b8c3c687410f22005c45888c50002060c64dc233122523160af88c495c72b8c3a187470e8a080c64788e911d60c6c4774c8f99360c7c1918c8ea0b322cc5df831f17852b8e0af8ae30ebe1e943dc8161002e22cc7bcc8c1046622ba571c15f15c6414c00b82030ec205845ce4ae382be22c40b0875d04062316462818311dd0a6e827839d04e609bc13482f5025a0a6c38787090e061c2c3868705002e080c0b088b28537054c827839d04e609bc1348275049e0a6c57180bb017a1e343a0878f0f221d6c3cb81e305820f1425a87a10a9a0fac3024ae395122b8c3a08f790f212b8e003905920ae33ac04380dd20b605843a1874515c61c7a82dc75d0ebe1c84571c203019603ec571505982be41640b0875d0ebe1d840b58203002e231282cc7430e8a080c55150578e7e05843ac5055846208cc53a50538e86005c3d350518ec202fc0b08a888e2b02fc05d8714a09f001413982751de141261ce802ea08f00fc0d881310dca012c36f503f8dc605ac37343e58dd20f943c7503d82d6000240dc75d00ae1c2a14dc29b054a0a8440d4f6982be09948244df583fe057c6fa4ca782be329a799c55103d617ea6e6cf6908f516ae2d58d96866f0c043268cf51f120ccc6cb40d581aa0c5c19b8c630ce200ec01e8a1916e20e3c1ce8da707790cde19483b72079035606a8369188a2ee40008ab3207e411c6318337006e00ec01e897b14322dc40528dcd02fa391c1188b23027a3ccc2f25047866e035401d837f143140fe5dc8001060223940c0903f143200ec2ab904719de318c72b833d190940fe81f80d4a09b06e42f25047800203541b490471e1d40fe1bf8c6311ca2acc1b4903ea08f0c7462a503f80022ee41898c550c2a278618e89e0a07b23945dc8c4515660854000815f04962c8c11880e10f1a03b437540d5988a2ee4000831518c640f422d836b208e2acc10a87951e8a412c81f877d01aa06fc3d58a1902d63404049874b04d641340528d48a09b2dc4559897b0256047c389504b9e8a057c7b581d0a07b0c546318dab2079410610a8ab281ab411c5dc8001000a057c16f80d5048e09943a5802f208141261708246a08f3114000815f04962c8c11887aaa0830604472503d943240f4048831518c6101420183990152029c62a88e512f60c741aa900aa07b286418a8c63190a411404381b9080a100c62a903d208212341cb8c7f06a6402a820c00117720e841a783070c1633bc820504588fe410e1cf8092866f0cdc81c50419cd631e281fc0010efa02540df8a18a07707c40e74d1f844a1e5219bd041207e0cdc2128c85067a318a19bd041066e108463f8425190a109c64683172076318c1c784031a3d410619b842118fe10946428427191a100c1b4904118c6347e76b8d1ea0830cec62a903d0ce1347e24684510a1611ea19ec37d06290cde2128c851a3e0cdc19e904119f2318a820cc450002) (ReplayFast.packedGroup 6 0x2cde1da83b9166d363e1ea8f189af302a40484d5f87a60eb226cc4810a661362696c2e7029112e629e847c87d712e427741939b1e00542088192824b0fac154812499c70b2c1f9813a99bf004c12a83c501cd2a8617782f703a929b682a8aa114d932ae17285449953114478d8454993700f401a8970985f06045adc2331c8d2d3653e8ae7169a2e2c5bb8ff516b530267768d851fd50c9e20683271e95097612e84ea97cb12d427b461f858a04e2279c4b509e5180e13a80f2864b180c30f832497470b640a648d39abe35ca033c2af00cd21fe26d84f090f70b6c7b14509975a31740d4896e88af0d3c21c830308ae262a139c1bf143509a66bc8e1a824f1424328405990fe09cc1348275024e1bac1c7905304de09a4093878d04ea0164002827310f5049e43f812700b209cc137827507260e3c1c888cf11222264364879b11a610443c848d383d2057c46688d3173b05ac3b9489181ca224435e4aa1846a2a8237fc15f0dfe0f3a571cae30306338c10b8caa95c730bc10b8c08945307ac0f1876a92c31df43f584630fe123a650f8203206122be1a687e90f6a287a44ed03f0dd521fe093826f04ea21fc45786e9206a005c364839d0f2121fe13a8273119e049c137889d0f2a23a43c8887f073e0e643cd83490f26104447b890506060cbc3cb83a30f3121fe13a826f04e6233c44e86e911d21e441e2879504d21e34093805902be093c17c82f10d9221fc0f48ceb03a201ac22d80a109de0f3c2c285890b1a133c35485a50cea039c2ff822f0f3614ec23a87a291d309d41378273119e2274134878d024e01640af82f905e20e741cd887f03a211ec26d84ee90ff1b243ca815f0ee6024c0b5807510fd234e0af82f905e233ac0e8806b08b63a3a467c0051de122be45788cf073a09d41348273024e22cc02c8007000a057c17a82f109de0fdc8068203051e1b340088eba919f22bc13a826904e6049c459805902be0bd417884ef07ee080c467801701ca1ee41cf8f05051d233e00380050dde3aec00a828f0d7a0e7c78248c5802e03943bc839f08ca1f4a460c6e700221b1a45ccc25031e2e92457c27504e6049c17c82f102be074413488b3115e0002459c6eb20a600441ce86ca915f40fc0b5801700221de41ce86c6914b1ec472686ca90f700bc44c412790f609d400282732092049c13782730e82227602c889890f709cc093826f0e82016400282750052226228fc6c3000a00a43a586e30e86001c06e871f0122032c039887a824f09cc13a86e304de1d04134805905ea0be41788895024e147c1ce839b09b6227244fc28d051e144407b84f90c021d3a44ec7510d861d2c0af875708f611840e8873f012601d451489ee8a3f1b8c44a874b02a61d0c18a8747078a004c361839f07321d443a48551191e080c3a2828d051e03dc27c860107ae1d3a093c4ef00b309cc13a8059024e1b8c28f889587260e3c339c6c30ae3004c3a3451f84e609d409386e300b20e4c28f838f078a1d1a28fc12704e61b0c137874104ea1b8c02c904f0806093c17a82f907220e343a881ed09da06cc0d88451007e12d42b880bf0e9913b63a487510d86001420180650e7a1154024843710ed049e02c904f09da09bc1348275049e0bd417c851f07260e3c1c8812701ca19cc07283cf0d961e9c3d881e9078a104445d8161042a1d747e885709037085445d46ff846a08c446946dd82be229444e8183113d148e0c78b0a8a3f1e343748393071e0e4407287910f361044459412780b20e341c982750a461bc202cc4ed080a100c139826f05e20164093874b07e20fb43ab86dd0e9d049e02c84ed080a100c13782f1024e1e541f883ed0f461b743cc412785e2093c13a826904de09cc24f84ed209e0164093851f10360fc437f481b8ce61eaa37fc05907da09a413984ed05e2093c13a826f093e413c093851f0ce6101420187af0f6e1b762a2850b0d4f0e8c265451f82be005c00883f707f60fc41f6851f073a414c3ec87d104063b643dc451f8d961b7436b82031db21b321fdc7cd073a1b4a1fcc18504662f921fbcb9d0302063c603412787f60fe41fb8007000a057c37586e90dc61bcc1f883ed0dfe1bdc2a28ed90a1613e475d86fd04060b0414b83cf0a3e2e7435381871b51016613a82f505f2016409385230de2206c37281b306ca06c2448c0150ddd206e13a812700b21af429186f104e61b8c13786e904d21bac82784ed02be05841ca83150dde00547bc90588ce7226c1e7452384ea1af413986e304de1ba413486eb209e127c002824f05ea0be4178834f0a4612d437a90470ce61b940328161026203044964673800e00140af81b3088e10a429286f9051e3aec10182c1052e0f3c6bf818f1739148e35e81e902aa093c17a82f90dfa153415183e705361b940d981b1085200fc29186a30d4e15b46d4809f059201ac67586e685370d3c002840303460584024843900ca11644ad412780b213b40af827304de09a417a82f90536049c3a187410d8622440d8873d053e0e543a480490ce612d43aa881b0872259c4c18233132d19ce3a0874d02620f0405f83e30e0620ec339489184e6049c02c829b11220e543a4489184e61b0c137874104d21d0c0a98005049e0bd417c82f1069e01940d9881b096a1494223874d051e1d441e083e30e8a15440f688909037)) (q (ReplayFast.packedGroup 6 0x10dc39e501b88722a52521ceb320361c12519ca4314660d544924285894604920a8c76b0eba1c143af86c50eb61da42a881ed058205440808284a1531f7c3fd843712e93ace85480451d6542a635f80490e21429e36582030d993f3e1f681550146420c2c2832f07ba3f3a852c1550c01421636981552109428e1c587eb0f621f0c3cd8203143d416e3a887430e8a1d042a885668dab1b44367905b0da9306618e81811831422e202810d2115428620884331997332c18e890c9d67406c368443988723aca84fc15f12ce256c0c08876a037406c02586c4932725c41b58992a13b406c2d8509b8d8a004c372509982be07f401181989d63028c0f681df0f051f5e20284030ec2402c3878eb10fad425e00a884511ed425620988dca127057c0fa81d0a123024c7ae508f807e3d0a846c049086e3d0a844c00502be4222845c10b0a2d4226138802b03393ace3b584330edd1a461cf908889d71a442754283850610dc3dd83950f710a0e14c81ed02aa0b0410182831d65420e3d487e10f76420c3c95089872641f4043847e8c73001c31c850b0231421e3d087930eb63ac438450858f561fac3de879521071544840c2c1050941fe01680f4a0fb057c1c981f308fd18d62b686350c42027c1ba83571e71409e1168f288c7f409c1ee863ea08b0e04822507b870241e60e380ab012535e60af81f1033235e40e7507783e2074283ad0750e4601d4360507580fa01cc363506b80b241aa839c15f179641b2838c18313dd41be394903d0e4541b60028ee0a0d7057c5e54fdf800a14fc17d849101623f7c23f4939800224e458f5069811e0e4c04a506787c20f743884c1b88060e341c8845083e707cc0e74afb863a1d1a579c15f03a2074c0f980908dbb00140af8c1a8a47057c36e8af30302148a579c15f0dba2bcc0c28afa9e6b254c4588185176127f60af89fd030a063c4f149fd82be27ac0c089fc95e3000479a8a0895bf00041198b2295232b7c1198af08be317c42fd4085810a085410b8ac8810b02145485065873e11ea831c231000141861788220a0bf12fc112505d82be0de41bd81d28ff31f9c3ec87f920b70c0c47b505980fa11ac50a505380fa285255fc075142904460889052887310dc21c8800952b2afc54a429b85361dea5eec15f0ea21f4c3b58bdd0f3525864b08e4f9c9e11ac232880285371cfc3b987590d8e0a6c3c4505594ae249c1ac8a34a0a70abc146505186b2408a547ca8f020203ec3994fd18aa2153c3ff48f782be22d447b818f0302304247bc15f07ca23da3e7c2e505ae14521f2c7cf07c9122e16c8113029507ae0f5848a9f0b05ac2328a009013053c0aa8808953b0b9c04a48ad90ea047c456452b80e2293a137c52508121254261852b04de3c747c245a38b462a745454f97806a24fa7c2cea70812149477bc39708a53a0e00b88c7912e23dc0c188c693a32744104424185fa3ec211fc241047e0bea496c85b0432085c4964dd985fa0c6c64b8dd907fd193e01b83550c9d35a67c38d691cc9055e17f815685273e5c1494aff81223a0c0494a9d8302063c54e4a6b95fe2bdc10c8a6a9b8b05ec0cd4d4182be066a683c0871c65067e15b819e97bb058445a40e582be03942d14bd3817602f43cb451f81be19cc28f4bcb83fe066a45ac89707ca0c8c18e8bd2912f22d45e58185173d223e188861b1081168e44b85a3111d261617b813092bb152c6a0480f877e0f1440745ed896a13ba13ac27509e908ee2b786050bda084411d49538302060c46e4939837e26f2432c86111722342430c1810306243a42ec161113225640c2895290b7257449c8984896f080c4b5419f84de12dc1114125833e04922aec0370ab9216646b8e311152237c1e483d311b600f482783530ab919fe10e8dc503063e1433f48558b2e19fa429c03720710cfe01b833e909f0c6c760484591b222c4000815f11ba0674195818306361d1a295c49508122f72263c52b09863bdc263484185fe0ffa41bc4e10d4f0b6c2a34107806a041a30ac66b05f5143e24b850f0d4d16661c7839d01210ce61bd8348814b006442f83b710a6054c0a780cf109e166200cc0a5106e006442e40a5a0a218541b480a50006001c05c80b71fa2215442080391a0e2112052c61506d2414442c8855014a366443040a586d2216442a885b02aa00dc01d83391082211405286d71ae9216e0a88155029e0f5443080370076210442280a51aea1b0408686be90b300d401e8841085a218230ac85d10ca0c6c6cb8615109f164442788590186085442d505190ba19c418d88649fa300d400480b910a9368e4698fd11b450c16201804d001100660a98155063a0c1400c45738ae616622a0c54104823b32827c42111bd16ae18d85aaa0930e7c823c39908a939b67128d009b870d5c6e145f383de06cc71f81b0850b0a5c1018eb30be60a1230fc09f1cda187a618c2ab186140fe10a84a89fc3081c7f088eca06b0bbc17b81cea01f046c08b8fd1855e04c27ccc263048e0bbc1114f91846637e240fc31f103e360a455c8ab1c1b0c6c70648ab91562e2a6b8cd871ae23b227bcc2331b3d3d8e08b8ba302313cae788841a9ddb109c6454ed985ee0be41114e8f88420d4c64b4e5986d639647934de58c3618446cb8ea9060d190e25686430c95332620f83a4966f2cdc59d83b71991) (ReplayFast.packedGroup 6 0x6b409590d902610f460d684c301c2035c1ca839b08060f44285845109160434095448b836a290c1d1899487a306b45d184c3072a0e6c1c78405080611ec24583d108aa176c17b8531074613221e8c38f073611ec24581ad057606c417981f907ae052a0d6c3950736001420180630c5611448638005072a019431581ad0736100c228842900c60ae401f8ba31fa2130c07080d721b60e3c06d84f905ce143428582fb04ee0f440a5806b0126232422d86371c3a3d0c3ff86f90fd638643f04e1da1b61b6c35e86d30da238661e383ed0c7d38565e98f430da60cbc3684bd38fd60cbc3f046378dae3d0c3fd43d185ce035c86d834902be03dc09e8f4908fe15241dd88af214607848419085065e0f420f0c1e103da1b1a1e8d083210a0f741f683d106b518ae002839500ca018c15c80e107360e3c7d981b303f207bc0a5847f132e42f21e8c3d10c6e18aa5dfc0591a9a0ee42784ba380b203843b8c3b909e918063b2876b08c21dc22edc1b5072a0e6c1c7847b0d1a122c4b08977148642f415e812e8987038406b838f072a0d241cd80050806057c2618059033e114478e80651e8a176c52186f11a9221c414289751d3a10e430046f183363bc2261c6f1071e0e6c2028403174611ec1738225177e130c1d18e1d1c292efe378838f07362e8c23d8225080a001c25f850b07592e8e1c78ba32096024a5d1cf6b02951bc6070813d027e0e3c1ca839b000a057c1128f451a9a073c417847f00ca176c52186f11d2e265e1dc85488de311fc8588eb2850b06d437286e30de21ecc35e40e181c20bdc17c8221000a0e54070838f05e605340fc806508060e6c22a9079012623240a482f905ee0a142f680f310f642f474b8a430a6212d44cac931128b03045e9870890f7136c2a445ed800a17b2142c00501c20e3c179814d20f2024c46482f9050a17b60788ef0850b00141ca80e1071e0bcc0a681f900ca052417b8285026217b23d9c0492046427a2f6c0071c4d0a1607082f901e60e3c179814d20f2024c464839b1fa200141ca81f900ca100c22a814901ee036c202815f09f2044c0858c9f1486168c84f90af12ee0a14270850d098a21748654285871e0e541a4839b192a408c3f387db08c21f82070c39507360e3c06d8405000a100c0af84f917460ef4194819d0f66024c57f82e30d1a03dc1eb847b0bda21ec144810b1b62114403180590366290c07084c521960a1421c8945132e265484f898f1c26259a142c7e30e220a143f240e1948601647e8815f033a09b486d80e1193d180600886d081c309b402c8225093e43545df83c701c2180264fd0a50e952efe37e81250dbd17b671883d702be067406d8405000e145c08c85ed21b20bec077905f04ed1ece20287b297470e3c202900d0d1a024c3d9c1471eba2e8c70c468d82be0b8c0e840db82be036c76282df1e9e092c346838f201a0e740e880928d1b3c9406d815f0496137c85e82df048a099c002826304ca3bc417a84dd01ee3d3c76284f914ee3c5c1eb8e310766127c33181b306ce01a43468391072622545218bbe8d1b1a341cf869111a21ecc275468d800a01a45218bbf0e961a348524bbf82be148c44885a3079e21d44378ff510d90d9e002839900c20d9a2e8c085193e17445df4ccf9222085c18e8cce9037206c1e750e1801e005c00987410d9207f46a450df8f561dd423587b6a1bb14f412350d7a1ae11f286dc15502a61af286cc2bd211507e60fc81ef0125435e202844703f636c428a4987928e08c44c350d5900a049438c50d3837e0002868c7411d3a2a525e9c0c117a61ba2867c15f08f6074c4b08aaea19b42542b8c8910d8615c4371509591321e7c3a090950f21323e0af8c8f07ee1d1a37fc005005e1b8c3a0874717d21b0c00989108cc7101420185250989038602c824f02be168c29186ff07ee038411a86fb0dbe198c37e47b392c2232a300c7b30f5e1ea42a786010f5513ae02c824f0dc61d2c39e87530ea22fa40f383c709d60be4178815f08b611940e8873e8e2b1be437284350df9196602c824f0ea61d04381875517d23a7432c46f5a1561d22060c0c10e2a1bd2865c00500c21d6c38487410f361e843648045086a427a6fbc86f1bee21b2245c4050a2a0b6424550c990ca21845d2818517c1431e85e88be891710140af85150a26044c2458e2101260bdc0e850c5880a3b0c0fb851505760bea7d9c2ef1f653ace4b0897694873acc5218762a187101485e812f0a4e0abc28a50c1a17a04b26a6c4031a9942fe38986d3008e1f6a85ec405021a042c28c48bb800a0e3c015840308aa01940af819d112a224445d85a6a173057c85c48bb917621d4816890c912b0e3c0028393005a225437150bb8fda103c3f550b9811a074a83bc7d90fa640ce23187789bc736840b149058faa31d2468c15f05c6378a465c15f10ca40cc5f048c982be0b8c83b47d591921ffc20887d49193103c20987d2917b224446e48b782be224443085a706d6232447e8183116d169e0af89050b4e232a430c15f117a218446850b7871a42d60328130912b0e3444a84eca167025c1c983fb0fda1d2c00b9094a14b1d4c36186e30e921d3c1e390a4a163001c285850d023142b60af819d0806115452189752156168c85690af8e0a1d6c05d86e4a15b0d248548971086e0cbc3f550ab8ea2))) (q (q (ReplayFast.packedGroup 6 0x2ec06b8f5507c3001401680ee83f31b24726879a817b136c1de40bb817602f40fc82a5856a04b411284bf211507e605e80bb056a418405e80bb056a430400280e102be00ac05e819d0ae202ec15a8405000e38c41d6812f0292052c1dc8549208a0e0423a83a106ca2162080c15f1236247c1198928817b040471883b3017604040868f19017a42f4173810b057a038406d8525096a07e40984261800a00ac0af83a1033a22543ea88ba83f303dc15e80050056436c0af84f904c201941cb838d1fa20c540ce827705f6076484281f91122168c1e788b70faa14f440d85eb11990986002802b21b6057c22381b303de3f440ec81f703f222442d187d5103623345ce878c83f31d0c3a090810e89040605d88bf017b02ec07084050806422c05e83b3098a01644118f2f0a2902f6002802b080a100c0af84cb025a208c17b82f50a2a066443f90cc817703840028405080602ec03180bd03f209842658397128a0402130c40508060ecc26283a300b23cbc28941f9817a001405d806100c600fc070802b01b6111c15d844f1f6635ac0d981d903ee07bc13084b5071a0c540fc847f029642c44b088cb17d231d2130c0050056057c4a285a30dc61d0c3a386c3101e095473a40bd800a02ec030806306ca3d1441740bb84c2089413080e1017a068c0c980bb033e12fc1fc839714860e4449889750692408c3ee8710817702f40d181930176098480880e1080a100c28a851705ce3b6c1528d9d10f611d482242a587f2136c4084261817a038413082a5128a04041378931155a06a4545410187a20402152c3b304c202f40d180e1080a100c0c983f900b212d427a84db0a2a143c289426181761014201826107220e8c1d982a5098a149c71085191a5a3b6c1dc8eeb01250a961c883a3080a12d428b851305b23ba443d8475012509864a280bd03460e5c12dca431261048e18e867082030014015815f0d3e168c37f40bd8176038405e81b502460bcc0fd814b03f203961c681011a9a0f4205ec0e501760384002802b0ec21c1484d826104b61cf43b08225112602f43b384bb0eda104c4564261a15e224a0c9c4030a4a3bdc753412381ca0384002802b080a057c0da812303622b7417a8529033214540c9887f212a224433941939e5e198a072c0bb01c2001401590db01b6057c27c86eb0dde1af436f80e50dca06d421481230dd20944150819303622b7417a85290dda066437e82c10dc6153432381e91c55064e0ec81f703de07ec371889d03261be2091c2b31e8a06c2072c6bd0dbe001401590db008a039412d86e31122094c091425b82be09ac7a2819881cb1af436f804503ca001401590db0dd2130c44886e301ca352417882f500b2052c71086fb00d61bb42a7809f0ada159a072c2f71c4212dc37640bb81c20014015815f04c2096c05d86bd0dbe1ba40728045098622440ce86e281cb02ec13086e5054a06d474b852507a102ee00280e104c2096c01580db01760a9474b83d1096a251407243d180b213da072c15f0a4a06d40ce80e50e790a9602c8f2e84b7089425d8e3081770164002802b21b602ec3c8878d0e121b248708255008a048e41a82a48177016407b800500560f4405d870f008a1b3a05dc1a314860e341cb829f04b6436c25e83c50176004c02288d50002226c3898717045a08cc26d8d430e3902ee14f80f70d7e1b6436980bb0aa22a8c85381130dae0f841f68d4502450f4614f825b000a00ac0af848b097a130c00b80130d861afc0cc80bb03b20f42261c8d510da0854435448b853e096c0af87a70e1e1b3c05d81e507a320ec551892f045a19a2130c0f701c2001401580db09f20f44245869f04c112f637586cb0e161e3405d84bc855308c41198b4e84c3001401590db0ea61d0c3a386e30d861c0c2a7826100260a9439e82a903690a960af82a503ca0114051886f204e21ca154c429088e11243aa874907ce0aa432380471e6d122e1e880e1000a00ac2028403112206b424584c308261c3c3678047008a402c56b876089871b6c38c8047008a1f8c56b876c89170384002802b11790f4607080050056036c1fc842907a2057c002802b033a1d0c3a386e30d862fa43a880131ab623344778675046216a466f43f982be0014015819d036a0fe43a386e30e7a1b0c5f487030026011443a43f9800a00ac1e8c89105071f5446e41ad82be37da080c15f000a00ac201819d08a2353422a852903623b6437f85a307662512070c0db080a001c002840302be13e41c7839b072a038406b8ba31fa206b41e8848b020203dc08c828308a21154654850d195a11fc27089611de2327c4308865117222cc1fc83f685070384080813f091606b41c78395073606d4521828308fe25dc4cb89608507122c1ca81ad036a290c0708101027a04fc07b80050986035c1e8839b17463f441c784050806057c27c81d3039e3c1423d81f10c723bc44988c9f098a432c42e90ae8203122c1e881ad07362e8c7e884c301c2035c1c7839506920c5c06d8405080613e40808e210a2e146476d806b012632a478d8a4302a225c485483b917a6325422d8e151c3a408c3d482830f250406002839507360e3c202840302be0bbc17b82f502961bc40498d49195206d45218931215e040415884c52196217486841018b6606d452190ad21521c4408087ba8917) (ReplayFast.packedGroup 6 0xe440488831036612340e98429007e13e4318819b1dc2076438f86c30e7e1d543a4874103be01c4151858683b3057c04881d3043e13ac261412581ca0e5c002883103661014150405f81ca00fc0258405000a057c27c82831f66076402f8395071a02447a4847f054a016443d8515218a258475b802d01ee087c27b87550e06127c09242a5871a11fc0af84b703ee42240cd41d981ca0a0c7d9803f0096001427c8063057206cc0ec82f903ee07bc25d811110f618c41524111880a144c0888514854b0d9404784050806131425e852b059e0a943f18793081e159a167cfd10e6a1ffc36c879b1002053c167825f013e0a8c79442a5880a100c26282a50f421e7c219840f14990a962b3840f0db60a944024567944627ac10b8a508a571dcc3c187890d8e0a943bd44bd880a100c262907505b213ac869838f0ee61e0c3c4877b0f0e1de43ea83e7086618ea16cc0db071e0b6225dc04b01ca0a0c0028063057206cc0f781f705f23ecc003815f08fe11f425c837d1fbe091c224c30f07790d9638f86c30e7e1d543a487510e8201c4152c2a30866161a141c40306ca1142072c04b080a057c0da80e50892113c14182a51836024423f87cf1e910a0e0728399050603941c684ba850734f414144bb82be012c04881d301ca06d41ca8449096e016427b826f09760a0a25bc0db08e30014016808f09d60acc39f875108ca1d2a159c7d501c10a0e14180e5036a113c1ca8005054a0acc016847115ba0be407a4471880a145407a80ef05e2265a159c15f04e207dc0cd42a587320392141c0e5072a0014141839900550a0e07281b5089e0e54224840507320a0c150c05909ee13d413784db08e10a0e331815f033a1bfc2b8828283f7001436e802b05ea35ea072c1b501ca111c0fd901915ba397c17782f505660e7c20285150a2e0e8c150848d0a910a8600283b901e20e6c01589450d3e15c444940eda0ea1cc436980710ef903960da8d4d0806114415d81b11db207dc17c81d905e6012c65480ed011e10a41528eb7025e12dc25e84c30a1e14ac07286c10d8e1b64364814f058a434c2a885b081cb012c83a842902aa039416280710e0e1dcc3c1877d054209641c78d7f08221de2072c04b09f21cd439287310aa20e3c072908102b21ca2295c56702aa14ac39a87230e4a154486982c30b63096414b85a99a56121a2b3c6c101f61afa295c0fb2041143e39586cd00e21dda261c9fd110112f638f86c30e7e1d243a887410e8a1c0c038829701f60fa402385b0896f012c0478005005a0ca41c7834908fe13dc25b871f0d861d2c3a2870300e603ec4eb44b788fe0d24025808f096e142c2a484df20de428c45784bd098613ae83a90d30ef9130e23f8349098642ec85f8922898711944eb80fd0e0d12f623f808f05b241d450a44b788fe012c047896105b241d44d789d714be291451a89ef0392249a152c1b51a9a100c22882bb03623b640fb82f903b2012c65480ed011e00140af84f90176435c0cf838f12c20a9410f8ef11eb60b64245d075149e0fe68388a0085b3057c3ca90bb15c62f82152c9610e3e1b0c3a5873f0eae1d243a883f51d3601f431a86ae843f057c864419f811e001401684f701b639443ea80e121a61dcc3bc86c7002a2442070c9fd110d036e002802d02be036c3ea886517c1036e047871f0d861cfc5f4852a8177012c003850d0a16046a057c1b501da1142025c0e10176012c06d80af07ae0e7c0a38d0702963b6c1d180d708fe0bbc1788961025608841f640db809602bc05d80050732036c034810d02960bbc09640db81c202ec1cc839d015a0e7c02580db033e051c683814b1db63ecc5df80aa833f0f5c05740e1872602ea057c0bb07260a9402580bb000e02bc8458e971ec60b9c34883b9192902be05d839f054a067c85890d90262067c17380bb009607cc23f887b08063d7464a839d07760a9485890d91b16036c0af80af015a015c0709049033a14c410f849f216613ac14188c51195067e1a682a5009602ec06d84050a320b640f9839d073e067c05780ad1b620164055419f8176012c16c81f3073e2584002839d08060e6418a84811b160ac485e80db080a03b422a853112ee067c6d880b300b23bc41358c7509920ebc86790af0a1208dc628419f88060e7c1cc80ed08aa25841ce8481016207f4055819f096a251456d8a89205a2b3a0f9c15f03e50a96025840502963b6c16c8518843f227400040ed857635ea055c40509c2120418a815f12c203b2025c0bb010e022406d8405073a0e7c05580a7015229dc822804b12c2087c02c83d121860a9417d82d902861454301819f096a0fb64a28aae854b101420185270a2a144c155850e843f10140af84e101db067446587570e861d4c5f484d118f1012e05d839d010e411453b80a9014e02ac64a83b902be02ec173887b033a036c6968e3107ae038402580ef054a09da025c2f51af603dc0af839d08060e7c0ce8399080a13e485887d7009603b484384c507da1f5410f88f7199e22d21f6c75307861962025c403073e0e6422a815f073a06741f683f909161c0c3a4804b0e79122e3ea8ccb11ed0fe60af839f033a0e6438a8e9d08721564859801710c211943f043ed82be06741f687151d3a005c0d643ed82be067484f8be9131d038600382fb1b62436408c40bb81c2)) (q (ReplayFast.packedGroup 6 0xb3c17687230eea080c3b989d301f6355438342ed942e279410b83f705da11a468f43f786020d9678b8a0e85db00044f28e850c9605ac6898fc313410b3e35c87770f7a11a450b8d1113c90216059804b012a00a404282cf088e0fdc50a836505da1df43d5820300021e540b5826b0e95111e025809514110fde0598085059e012c04a8029142a0d9417687310f56080c4e9879501f6088c15a871285db3f441fb87350ffe1dac3d88783029e0fcc16582570532076c17680010b7608c409d43f788ca1dd41e8c203077f08943b943658f861ddc23287bc859f012c04a805910fe03064b08a14810b0f441b2804b01da00a42018085208e14c2042c04b005202cc076839d06ca0b3c0fe840302be066c13580e5033a008c18a8095080a114c28b83c9077e0e6405683a3069204bc85182a313aa030454a8485010a1a0c56743bf873a0c541cc80ad025e0efa167c19f03d60b3c1f6c22501c90d96059804b01da0e7418a8029080a100c17782f705ea0d9415b82b508a6145443d8dc503d60e641dfc00500d231d486987590efa0dc428443658166012c076839d033e00a407283d105ea0bdc6e281eb059f0b3c16dd0d318e90b3e3bb905704062f0a059c04b012a00a420180b3059e0d944b0845505b6143443d828d05ee0bd415582af064e0e746e281eb14220394869855920ae2f7a193c00500d202541934365812a00144118069073e0c9e0768a4312390b3e059804b07320e541cb896105b621ec146847105ee0bd46e240b38166012c04a8a15073203b2072c7730f2a01f439240b3864e012c04a8029000a100c05982cf0a6211544118069073e0392167c04b012a0c9c059828d05e2209c16d8029080a144c1d18823000a001c034836512ee03741dc8a43213213c41cf82ce816700a40258007000a100c17b82f505620aac157845900d225dc521839f01660ecc1b280dd0046434427b890486cb03c41f643278052012c1b282af064d0d960258029025a0c9e1ca8095000a01a41ce80e581da290c493402980520e740724325846608d4587419f8e521eac03e877481cb039401480ad033d0b865368ac1157a2a345388f7115350b3e0f58c748547287c578877c833f039401482a30726029c0af819f03a50a8e07280290096057c167839f05461a7c1c9831508fe0b843bc87830e7e22d420888f718322372170d0d3043e0b663a5807d0e3d0b3e02590688547015c0d1815f073e0e4c815831508fe0a8c15f87790efa27e434f873f01c206141f242bf862a22041598a0d063a282a159c7d308ca1f32151c88b13de280451a8a3d0302058c6d08d868543036c0f590d31421097e00281f980561a7a0f5c7d517d1067e202815f1e921f3c29f844708f5049646b83151089017e1df83248053017c15d844701ca00fc0258405000e057c27c802903ee06740cd82650366003c1788059211209c413584290a4a113c18b838f01ba024471f8f4908fe03b409284e10a1a142c19490a3054a22bc0f08f43033e11947e78723020a1dda0cfc7310f7a0414842412588fe057c092854912c1049652789ef1402297c4e48f7114c100a602f82bb088e039401f8405000a057c09281eb00520bc47d984290a4a113c27b8d3904be0e3c01687d5033e0b5c16e81d305ca1464035837f03f2229448883a307ee1b541018e4d0f85067e002802d043e0bc427b87d50096057c047819f0566237428682e121a6143c1fb877504061dca12fc04b000a057c04881d903a600b4150896109160b62014c1eb024a017c223804b000a407412f81d9005a0e540f5901d00be111c092825f009607641a4800501ca407402f8447057600b401482a112c20c5c007804b011e00fc0af84f906520afc55c83b320de35340d982f901e2032415185851d621b1c1fd86cb02d641d44fc42bf800a38c475a42a58d920fec8538a1e85471aa42da8e9b0f6e1fc483a8ce28543001405d83951d15097e025808f000a0e3c016821f071a097c15089fd21a61b1c00a87788543057c46e87d500b22f9415087350db21f843e988030fe60fd41f2854b077e0c3419242a1882240cc3ec425f843e0e3c025808f0a16152443d8f19099e0acc1c590d3061a1e0c36387790f0e005412f83c3064d07ae02f82bb088e0394025800502be07ac1418f4908fe11f405d838d1d150a0e1c0809083d7116c092805f088e039401f804b080a001427c82bf05e214fc7d9847d08f610a4292844f05ae0b741c784f70a3200b419e87d507461b543fc81e903be1abc2b68621014607ac00a87d283bf3a6c29b873709a21ca2092c05f0576111c072803f0096057c40486c30ea207b40ef81ef036610a4292812508b6121c7a1862100d63d246758bbd05ae34e482d41df8ea207b4025871f09f21cfc038809f0b0a1aa42da81df0a1a142c3a2874f07de041469041df9ca23a6c3ab412580be111c3a886c300961c7c072803f02be10a429281250e7e40740e982f100d6024427b8e4d071e2fa2092c7510d8601c47268f4308ca1d2c1c783d117d1017e072803f009600140af84f900be0e5c41883910736018c04882b9036610a424681d3024a0a0c178908902223b840ec88090eaa1d243a987470e96077c2a683c3113d077e38f86c30e7e1d543a4874503be01c414e85868507017c00280e5072e018c15c815f0096) (q (ReplayFast.packedGroup 6 0x1c0af8d4104e203740ef833d07790216112808483bf0e3c1ce809107362f1a042c085071e009c22d80290096100c0af839d072a16641cd900d08aa11ec23f853f206a33ac298824709e2044480d872f0ec61ea43f187e10fca1d240a782cb053e10d433c41118e4a1d6c364879b0f2a1e4c039908c817f129c3fb4085817e0be41798085004e012c003822b061e044205fc027017e077c17782f501ea08ae002802d20da088e054907c83bf077c17d80270a7e079416b8eb883bf021405f81df004e0cf4178824f00b203ac1d980071e2e009c22d8029009610141d68e31025a0a340f2850b044608ac1cf839708ea0c9a115c00508064254647815f1fa207ac5ee845306ce434403485a314522a4c24480a5203e16cc33b829904fa36a2111c00507220e341c98c1b03d6432c52180690d1625620f2c0270052101420185150a62123423d838d08a9077e013833d022201641de8405136902fe04280bf000e012c06e8111804e101419e83bd0a7a3b3205fc05904ed021601380850a7e0b7475c409f87260e341c88260810b0ecc0028ab9005e009c19e8e050452057c04287410ea61b8c3a68899017e12945448a9f1592367c56240859572057c2d189451c6222fc096811105ea4372022c79508d61dca013c04505f2057c17881d1004e099c13282f5010a3814014804b0806233c834809f0a6241240f2845507360e442b880ed03b221f43a081df0e7d07962228395071a12da04fc04b008a0bc401382f51dce101408885151d320a32022c0271dce057c02282f3013e3d3a022c1e5080a009c17d82d50a2a14c428c8085005201141eb812c808b2ae4702815f074625141118395088a066c36e804484472ae44a2822282770fd409d422388060014034904904b50796013815f05de3c4c04fc3b9048d0216202815f1db2098c7cc8c310446137c15b8514804f009c0028029010a027c1c98064813f00a40138085013e08ac0f2429b8e4a1d6c384879901fa252a115c3931486100c112825b0766079c1c8905d0f2e1154100c93720461e4a0f3c92d10b608744ab41e5813e009c04280290096100c1c9839120d2290c22a897701b61d643c1877b086e2a541df40dba1a6247204fc15f013e036c0ce412f82be07c40cc82f103a103960d48c7c80e31c8403886c481b7027c0028027071e0e4c015827102be26140cd40b3872600b204fc0b309ee009c1c98085071e00a4025898501b6023c04f82b5057a0a6c1c882a0813f0214013838f0052012c09783d9013d036e042802700521014201815f0722074422a82ef0a621f3a059c085004e0e3c014804b02be0bc417c82f500b2074409783d90726027e201808f0722098422a81eb01b60a9c2988a1121a60a6a042c38d004f00a402584050806057c01381d315e6024417787cf209214c2022c5a3151207ac3458740804f00a40258095010a03dc01380b301ca1d64391877d0eea1b1c0a782cb07e6079409c85b90b6a15b404f80450e0e08041538773053e09442fd884d1092085c42140e58166009c0428fc501ee012c04a802909f22bc44f281df01ca0a240f38ee30f2a1c943c6875b0d92053c16583f303b634842dc85b50ada027c0d38001108e08ac2fd41e784f202544f28a1715e2077c1a8800701ba0b3a072c09513ca077c57880f7000e04540f380e5054e037483189bc81cb1e3c3ca872501ca1d6a153c2b51dc502ce01380851f8a03dc0258095005213e4059839d062a0a8c1e882a713c90f463ba83d10eed0a9e1ce831503be079c000835102d632e474341e78e521d743d587a501cb0fcc14c85f68167012c04a80851f8a009c1a880f7000e09e414480b3049e01640f380e51dc603744f282a715e2285c167c2cf0d6e3a12167c09515e226f41a8815f046227ec1808d10854f012c04a8201800e037439187750dce032c4de41e78096025401389e501660164013804b012a00a40ef87590e461df43ba81e70f0e415c14f83f30a9e09c46eb86e683bf3d4c57840e5809600a43b987950e4a1e343ad879f029e0b2c1f981db0a9e34842dc85b50bbe17ec15387a10382143423587a28167009c04280f700960254014815f104e36c40fe82010166039450b89e5042e1e6c3ca878d1f0a1d02072c7590e461df43ba87730e7e1e0c0a782cb07e6094414f8f330b6a04e2059c9e715e2415c3b94027810a3f14025809501da009c151839d0629009e025819f004e080c1f640278096067c07680850052009c391877d0eee0b2c16781e703be02cc1278251104e03920f3c0290eb2079c1cf8782859f012c3be80ed1f8a0dc41b7839d062a31620efc759053e0fb2059c04b0e460fcc0a784f912ba1e2c446850d0a22136c1ce87890f021e1c3bc854d07be0f0c30240278096067c042802921a60b2405980270e42076c0ef903d0e3d077e014804b0e4203b427c81fd1b62093c02c827104d61cdc37080e50a9e054c1e3829f0bf617bc354856b03be1cec446850d099e3abc39c4027a1a6012c0cf80ed010a00a40af807d0eca0e7c3f582cf1b6201641fb819d00b21fb4003802700461f3406e86f3081a032c59e43f782be1d2c0b590bb18490b3e86980ed02be07f476c874b01ca05ac0b08ba481670b3c39540858096021405982ed873e03b2167c07d0f7902ce0258095141202cc0258095142a) (ReplayFast.packedGroup 6 0x96e002802d00ca1bd40f287b3086e1b620f2c403080a402c84b86d0817702ec12d81df80e201840138029009600140af819303be0e541cc802d012207640e9873e83bf077c04a80910b3229dc57980a9014e0b940f2873d0c02087a0f2c34903ca1d2c3f587db086e09f680a909e83cb07943a487e10fce0986230821e83cb14240f290ab086e408c3e9835911ed079680a899283bf0d240af81d30eb21df43bd8783086e079418a8329073a077a12dc0bb00e2018401380290096057c0c9839f20da0e5c048834903a6077a05dc0bb072e02ec1a7806100963c1423d853f072a0e6418a822b05060a840f58887147635c451840bb88b60184013802900960d24753825b20f20a0c1308f0508f60e7453b80a9014e09f415082ab0a1602ec14d87630e5e1f7c3dd81050b650aae01384050806367428b42a180b213d214dc45b004e00a40258405000e36d428b83ad00b20ebc25f8fd117ba0a8421b829a85431c843b287610ed21db40a783f3078618fa13ec02700523a9c1a4804b080a001c2868511075a0ebc13e843905361cf43b0876b0ede428447b429b82be142480a8871130624c44ad898b12ce08547b7427d880610143b187490fb61f84397900b0fbe1f9428480a50aa217fc1f988f707be19d418c856e84c3012c12d839f0505096e01380291d4e0d24002826108f611fc29f81f304b509861a48005073e096e03280fa8403057c39e876101c227f41f241df800a019439f87590ef61ecc3634071804e00a40258005037201c40ef8095040211fc0c9839f072e01941a480fa8403012c0dc81df012a01c44f28061004e00a4002819304020e5c1ca8399062a00b40ec873d0e961d440808f8108ca0d844934201800a0d2407d8065015a0e741cf82bf1429077e03881b9004e00a40258005032641a41c9838d00ca080478b81de840300141c68393005201940259069004e064c1bc80fb93ca283c509902d123901c60dc8061004e00a4025800501f6064c0f38369071e0df41c98391071a00b4032807108fa12e4284853300020c4c30c86850402211446b42018ae2323c13a81eb1bc231e20f3c2ed08fd03ee04290d300c2009c014804b000a064c07d8393071a019403880e512ed03ee000808521a60b640c18c7480c33c5c0304085a1a62ed2030c04b010a06e483480270052064c030800501f60e4c1c6806503be01c4869897701ca2ed20efc9e503be036c080876314660d5c1ac8a2e820306a450940fb81f6012c04281b920d2009c014819300c200140808317073a0e54076806513ca077c06d84650eca0fec02487da83bf295c522902d12ed040607d804b010a06e483480270052064c03083150202077c0f284371f0206e4076807d07321cba0efc04b0052009c0308085032603ec08081b903be03b486983990fb610dc63e41df809600a40138061010a064c07d8101037241a40ef83990fb610dc50941df809602140dc906901f61f34002815f033a4224508802b081a3d543b887ec82030c540dc90690e421d843b2807d08ca291452b8a3d02020e643628a3502570c7418d8c0882031d8c1a98a3481f7012c04281b920d2009c014819300c205f40028f17025604041cd8391073e0c54076806513ca03ec3b18a3320aa036c8168a0e81f732e47c087310fb61b4c07d9054820306e4834817d000a1cd43b586bb0fc2077c1c9806502021b620efc15f0fd601f47c0831506520672095c1b920d20e341cb83950732077c3f540859e2e00a4042875900c2009c025819320d204ac1ce8399073e0e4c3bd87830efa0c5421b81e59f020794668836f198d07961b8836d19ad04ae834872302560e341ca877d03bf03b418a8f8082571b1c35a875902fa0014032877b020301244bb80fb8092057c811892512ce01b47e98e56810b01840af81f1056a0742030c04b02be018404282a7072211f40f88ceb03350216030804b08f612040af82a704c10186025800702be14fc29e8f6900c207c471c81cf1af2166453b827101ba0ef2030c15f00c211fc1cd839f21122f2a030c04b20d2009c01481930a7a3da429f8007000a0e3c2398393071a0de41be8065077a0374138806105f6149c07d8a431d32040449889710a12021428882ab053636ac48c8215123d02160258e99004e00a46da83a3010904063ae875900e2040207dc027055e04ac1eb8db480c30014014806505ee04c417b800700963da406e8029004e064c27c8e99051a0182042c94b01f625d404284390e5d03ee3dc87bf0f8e115c3dd408581f61c6c4ba406194860bdc138800500ca1014201822109ea13241d1815112962a3c8548701020a1c32013c029000a100c013808504b608940f282a103be0be40fe81ff04fa018423f838d06f2290c22a81e7076608043cb41e5810a009c02581f103ca077e0428027009614fc29e81de856f09940cd425b84b60a8604280270096079615081e484b70214013804b0a7e14f412d82f903bd096e013808504b600a413e40bf817e1fdc250879e84fb00146a0849105ee07c40fe90b708fd096e12d802700960214150827c856b0bc40cd42a1854e3ae40af82a0854f0e04832828285430b5c81d427d84b60796042815f03ca0bdc17a819a84c333ac5e5425b8096021401380290a7e14f400281df092207c40fe847f00c20e3412d41df994e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7960f28b79083e2cc20a2c53502890a76272829d08350efe213865486b7387c0d585ce859f0b3c6d08dca8207040c4b5429d9fb6196a081c10312d906ae18083be8207040c7f88974831b00ec1b682bc820725544b98217020606346e885e30bc21a042bd8d9b12660ed449d418d820625cc4aa818d030605f4114817912c60a7411a81aa853b040c4b98955031a060c0be817912c60edc49e418d92e625540818437042e364c0b285c11a12343c32b85c30c2216fc3408d1305fa063414e8317076224cc11482fd02f60ed41db83151c7224ec13c8401046a3974255864b0a06146c28a8948853b0c2c25684af053a16f427f83e70a421a8c316835b066a158a21bc2171b2605942df85c30c220634760896f076a135c49d418d831a08c411a896303570ed44b4418d831a0edc1dc8963046626320c6c93d128608cc1da89868207255410b89730206213c0d5818d030624ba0d5c95512e60c6c0d58fc71ba106ae4aa8973042e08a46e3818d82ca3d642df410392aa085c4b986130c2217142f4816502ce040c6878dd10306063414c82c1035619144d3883f107a17f221ac043103d10360df89411a62396a205c0271a750fee2468f04847b0b0412b823c87b30c7412043d1808210046828f7b0c4a06563098dfa8293035c0a441778e7e002209bc3f3026d0156371880d00aa002203dc3631dbd01e60ca817680ef0bfc03b85c901a616842ce807b0abd01de17f80770c3a0c4c03e80791f9501de2b48f2100ee33b2124c4011c0d08962728fb509a907562ba85be803b3f9c00e4197884e15920a2c41d032d01c60bd8fa91f3a0bcc124404d860200ec52c404180820c04038404187f610d4020840b009a2e440ea83d0809b0104026844b086a0fec5f98039028901c61ec80710082113c1c18c508443060c22441d59fea2eaa0a2ca59175503fe10a8d151f8501c621a83d100820134225814503aa0fec23580b707b201c41108b0915f206fc07f422180820134225814503aa0fec235822100720f64038845b026a3d5c2c1422187b207540388145009a112c0208ae5044208941e841d5809a112c0ea8039081702e422b4221808202e45c341d587f60f441ec804d201208540ea8a530cda102c11081b902ee114c0bd440b828a11c2110c45b090a102c1b4831507361e743c2866b154208820eac3d908b601342b185c31f8605f40bc817705ba075417c80b7076a0922112c56101722d62038c04d089601041b4836f138e303c0df80b9016e0ed421a8b83166a01c409a85c8828b402405c83d1086a051421b80410b5a2fca0a2c3fb086a087424f843700822d8c112804d0896032401c8135028a154c2b18d1313390516393840d028a0b8c0bd447180822e22224c4491f8511ae65e8ac3179a06fc0c18fd71cd50136804804d086911a67688d6d08a708a40be8a64809b11a42298041009a02e41fd821518922fcc5938a5315d63142234c43507f60f4480480411fea2e4222ccff71f85115e0208b6288a70f64087844f8082312a225c041141511267a685c2888f00f481c44458602158c793443780822e4221ac041186d1036112872705be05121fdc04115490fde11981831e7e37421f6c2331f7d0f7e18084210ca90f66020804d189101c6118807087a3010462643bf8076158a1b3cf5714150d5e10b82ce867b009c6a74327929a25ac140897c861f390479c42ed886e3d0216cc48d08a10b3e0c78164857b0bfc7d842b582aa350a155c3010c11027e1c7809e85470e2c151429b87222252146ca910192112a05fc3af017d0a1620484c682770b4c09d425b893a357a0f2c32d1fd9077e1c483148033006442f411185fe3e22070c495122d02ee0da81f71bf901c611a8c1680c3072c04a404b85c60b7406e402982be23dc60c88b4804f009c014804b000a018405d807101c204441a48ea7073e41b41cd8065062a064c28480fb02a240544b8909f06da1d2a0a8c7db0e5e01cc36840fb8a120d240a881a901f62eba0c9c7210eca01cc362415186921424811897106da1f6a088c39701c301c405d806b00c2009c014804b080a0014201815f09f2064c0ef845b03ce3c1423d8ceb206a14fc0e7907d048e03841ca834900ca079446782750262290c74c8f45051a132408883a302a2096c498895b042a260a12dc5b320462a3c38841e580e2077c00280271e0a03841ca832b005202ec035847b0a7e41f4032834902be012c0f38ceb048e40d40c98061076e03cc1428131148621c44ba86f50a46004445980cb0d8103860af807103be3c1405d806b0096079c675847b0a7e091c0308007062a08ac2244071817601ac0388061004e00a4002815f071e064c1c98391071a019401680e103a61cfc3ac877b0f061b1c21b8049213d0386002838d07220e4c016806506d20df41bc80e10e7a1d84362876b0ec623dc00a841120a22432070c005005a019428480e10002254c5d98baf12aa03ee2108dc281c30014016806502be1d1c36184ed0bca026418f8964817701c403080270052001405d838f03260e4c1c6806501c20de41c080fa81c30e440028393005a057c0f281d30e7e1e0c3bc841101c10796002838d07220e4c016837b06fe079439e8761212e1b120f2c005005a0194284825b03ca1d443a386c30e9213b418f80491c99079684f901503c9) (ReplayFast.packedGroup 6 0x35443e087c90f860fbc16980fd020a0d3c1ee80db07261b341878f3909f619d43e3862f0a5e0d7401f8ca8820b009c1138105003903f60138227003a001c0028d5101fa04161c687ba81fb009c113801d07261b34013822702be40d40e9801d08ee1f0c06d84c70f820f741f7845b008e0df41c787b90cf60c641908b8a81b7009c21484330a5e1f1a023c01d068a009c1138391020a0f241ed905d06f2036c3e18777008e03f404289e481fb085407e8aaf05fa108c231812681b70d14013813701f1011e00e837920ba0e341c98027044e1b343dd878f0eee3554386902b008e036c4bb413785fa00041a280270502135450d8039096631ea082c01d080a001c1c68027044e3c641d6825f151e067c09b81051b1235541368f1d18361c34382871b060104163c78725020a1e620cfc345004e089c07c8bbb175e0f343e04137868a009c113821501fa0a043e083cd155103f60138ab480e7085453c401d85fa03f4039819f01be0d14013813703ce03e4140800118e2286c699836d103a0c5418b832912a6007409041e7826e067c12f80fd00e6067c01389d316ce0db41b7847109aa0c541db832903ce33ac0794137804e03f41ed81370fd201cc1a28405000e0eb45b98027000e001428285010fe21fbc7568d890862080c3ca41378fd201cc0cf810504be1cc207ec073068a009c1a480fd06c20d7c0da832706021d940d480f90b6504b626f8a1a81fb0d24039819f004e057c1b0839706be0e5418a847101fa074c6758e3308f632ac1728d7904560ee407940fd81fa06d4039847f0eb213541b8810081fb06d403981b908fe13541b8846502021daa039c027044e1ef407e834900e61ddc1af8361073206d4366875f00ea0402039c0fd0692009c11387bd02be074c81a85f30ebe01cc1cb847a80e7001c0138227000a38cc6a882e503e61b341b0835f00e6040207ec4c7000e009c113800504e635443de819f0f8203f4756812d0eee01f409b85430a8e136c17882f3051a0cbc3dd839707320e546e284b6851b057c2558a44826f057c23f8df507361d1483689fd062a1ee41f28886825b001c0028d510f7a009c0af81d319d611d465582e508b61f0c26d81f31af21f1420786cc81fb067c01382270f821ef4003800504e635441f9815f0f920a3416981d319d612f422d87a5025a1ac42dd80fd01e104b601382270f82101400385391a5e13ec26784d10f8e1f1427983ac81fb03240af903505a6009c113813701fa04b2207c74500e627f42078c0884e7067c12fc0d7028d067e013822704be067c281850b090209cc3de9031098e1f046438c6b079a2db2285c00702be074c0258dcc84e7067c281825f04e6120426a4503804e001c76d84ff9d5a0372139c345004e0004281828118e2286c13984fe8a072d9c4e990d309ff0dbc3be44bd82be074c81a8ceb0d4a11ea146c027044e1ef43bb84812062414a0cfc25f004e089c0038005033e3aec14684c70f810a360038027044e051c0028d510f7a0a343bb807d1436274c1e68a0e851b0f240038027044e051c0028d5102be40d426187a5019612f41a2815f15d20a344db836d076a2b9a25eca8f025b04b4386419f828e097c1a28027097a13c40cf84c3000208c43d58729020a2d9c4e98b7306da141423887b7076a32aa261c15f0985067e2788147068a009c000823109fe0a0428289d3033e3ab4240878b21a62db227fc4f1068a00041188147004e057c6388a1b16e6067c082824b0e620ed41b6847089e30d140138ae105022c9225ec14704be12f44de84c70fd21ccc03986d709e201f43c044f182be074c278829103e513c6675815f206a0d14013822703ea1a940e78f6b0f6912f612f802707b612f226fc28113a513561a2802716da0a0464344c39e9e2ef225ec147004e057c3f486f70e66032c3d78f4f1d5a2ef43fe848120b21e0220ac96101da222a12fc349004e089c002815f072a0e6418a802b04be15c44228cb103221d121a2c4150372135426184bd068a137c275c3990125137e26184d5097a0d1420a81b915e20e5c23f44bd882a130c1a4833906f22bc220ac4c3004e089c20a84df06920d7c1b084bc89bf009c11384150eee417426144bd836a1d7c5d48c3f035225aa20ac4d5098612f401383a3082a137c597838f20ba135a26fc02709860d241ca831508e20d3c25e84151f2630f226bc77b0efe0c0c3bc44d59e32130a263c02707b5131611b8c3c89870bf461b84bd1b7e2d8453f8ff90ca912fe17e8e60885b0dec21644bd804e311a227c15f1acd0c0661f8b7516d50bfe2b282fd86020bf417f8c4a83a307bc0e882ef03650bfe17f834906ee113a25dc281041112ae50781bf17ed12961bc83488943009c796448b83663d9c0da42ff86020bf417f8c4a89132b1c565851d159111c62388c38890702240154473876a150a17fc2fd05fe31243068f1888e320745b243a980820ea2229c23508a5034606885731d8d11ae703888d1be5115e0c18b5a88a7204c6d9444f85fa0bfc624444b884240e20cac629032911261408ab48323231c44b8191031e304221bce7b060d06167488d570309106e2a28fc8882b34fc5b1440185fa400418343e78d0219242728e5d082a14cc241847a8323060444b4185830a1062080c91d02022792074c3c70ad6169477d819101d1)) (q (ReplayFast.packedGroup 6 0x3f40e3819b04e21a7c0be81b90002011c0138005025202a4238802b02da0c5c7f140fd81aa007407e81f50d1a0e7c04840fd81aa057c0828af305e20bcc0cd801d012a011c07e84d4820b007404a804709aa035446480fd81d2000406d818301bd03a63a8875708c21d2a06fc047068a009c5b4828118f50356023801d01aa037c23f84d5012a258206dc047068a009c06d40df85fa0da406f8047003a009c0748471062641a467a8381205e135407e845f0c9903f617e83130c36037c22e878a81bf0bf4023802701be03a4238836901aa1e0c00e831320d233d41c0902f09aa200c233864c81d30dfc00e40df81aa011c00e847f0fd6135404a8e4e81b703e45a44045808a1e8a06ac01d013f0e448214087824222a2023c01d008e41140138227008e021c23c87bd08ea1f0c2a880d501be1e94267845b003a01ac003800509b61f1412b809f1aa202440a783f305960e743dc8f4b07861a2434986330b6a15bc1ba8139065a0f2c1ed87c0813f009c8178087804e089c06f87a501aa133c023845b003a101400380050f9213842a580db059a01643bb81c7039a0bec14a809f010e052404686cd1d761ef423d853b20d61d1486d82550d6607a46d440df81aa133c023845b003a01ac1a28027044e001c002815f01fa0ba417580df0f8a3ab479287c91aa2036c1fa87771a5e073435686b10ad616ec09d80c9048a17e413382630e8a3aec3c780e90432139a07ec027044e03f475687c881fb0354267804708b600740358345004e089c003800502be152c06d8777039a037c3e28f251aa2053c1fa82d31a5e1ab435886a90ad616ec09d80c9048a093c13382630bf63aec3c7821309cd037e26e80d481b7011c00e81b92089035602380d5208a007206ac0d5003a02340438aff004e089c06a8f5f0f92007404687bd010e1b340aa83f1008e11ec2a5845b00d60e6c1cb87b906921eec26387c10c7e0f1406b86ec81ab009c11380d50f9232ac834801c81ab14cc04fc047054e007204ac0270a8e297454e4049812a0b745794047804e089c0238777003a29743e480490f7a027c1cf80a90f8604bc230821f0e89027e013822700921ef4023877714ba1f2400e800515fe02440a188c901ae424c778874504c21f0a024c027044e011c3bb8a5d0f92152c00e806b000e00141bd838f07260e441c690b907b61ee436687c30f7635443e0815503da0f741fa809f0dda01242c58d6f078616143e285b500b204ec06480f080931eec201815f007e012465481d10ebd027e0aa83c500260ff42c78fea808f011c00e81b91e4a41a2023c1b9003a009c11380d50dda011c834814905ce027a023c027044e035437687a5037200741a2823102d6011c3a280d704e2426404740d5804e089c3d281b9003a0d1400380df01b603740a185470096027c11983b901aa31ba06dc027044e1e941a29063008d027e01382270f9206e400e815f00960f6c3e08b5d2062118c3de83910f85012e19c837b09d5011e00e8345004e2c7c5708b2515ea2b7c21183b5162e2c543118e9f163210b47cb401d804e089c003800502be011c04f814701fa3aec6a881050f4a032c00e81d301b5007600e83790095041600e804b06f203f40138227013e130c3bb815f003a0e3c3dc804b071a0d2c3dd83a306ce0c0c3df40fd813e13c4025801d068a009c000823101fa041426a8f5106ee11c2082c0fd013e13c41a280010462012c013838300ee11c207ec345004e04b206dc9390eed027e023801d000a027c778838f07260e442b883b9054201b204fc01d008e001c06d80dd02960bcc178838f013e00146a583930055036e00e838f008e00141c9839100560ee406d82651a920bcc65340db800a00ac2b88e3700d9027e082804b808e007406d8e33009603f4000404b99d6001c0af804b01ba3d2412384dd013d03f600e815f01b6074c1be838f072606e40238369068a009c11384c303ce08c43d28d2308e1036e00e804701b6140c07e837d017a067a0f3c0050056009c113800709e2228475d87b900261b320cfc047003a0e4c002838f00560e440b9c69f026f15c403640fd81b6007401384730715036e00e839108fa0e2c26383b502be0edc12580db07260d140138227000205cc278813704622dcc07e87ae82e711f43bb850f0f921f0c2318a14826f000400e8369068a009c14084d509e2103450d40db808e00741c98005071e00ac1c8815f1db6051c0a5847d05e20bcc1c58199077615c427a806d83d62372023c25f05fa011c00e802701b604dc00089d316e60e4c1bc837716da2d9421181bf0e461b1c1ff806d1e4504de06d8105a0ba007206dc027044e007408280db008e274c1c9850e820b011c08241279bda2102082c0271962009c5b38b4916e6109c6998e9e81b7011c00e815f03a6036c1be8001004e00741d384c7071a04143ef80fd16e5041617e8027000a00741c78cb1072611c40af81d308b611dc1d381b906d2041409382c10626179467a817d005a22ac32687d10e5a1f4c36787d90a0e10ac1f7830e824f1ca43db87af1a4a053c16283ef0a9614141ee83191031041600e838f02be074c0dc836904520b740b98d250456383207ec345004e101400385050a022d2440383ad1b1201cc3d140db82be074c22d801d08ee009c1d39035098e089c00380050806) (ReplayFast.packedGroup 6 0x30606080fd804e0ee42a140fb802600740138007000a057c23d847f206a0b941478f49216a0452011c01306920e84054802300fa11ec23f82e5045501f6009815f01ea0d9c03e87eb0f9a1d2c20882db142101f607a8013062a02ac07d87470e3e0c6c03e8a0c81f7057c009831501f61cb4159807d07f103ee18d8411141a01f439a40f582be074c00983150efa1e0c3bc873f082202ae7a380ab19aa0db466640ab86e20dbc662406781ae02ac1dc80668167004c048831502be0764059812106cd019e0098397069203d41cf8091080600141cd831502b2009c202815f01fa12342488df5083609d41778fb30a5e01944148ee300ce04ac0c9815101f64092095c013062a04da07ec0130692024418a802702be074c151854301da279407e801306920c540af81d30546437c095877d09ae27e41198a368257004c18a815f051a2834440813906cd03d61d1801d000e03d2055c13b02be050c0e980d70026051c1cc80ed1dae0e54055836106be06d408087590ec21b143b582bf141a04ac1b3414780260d2405540f58236037c07a40ab8276057c0a181d302b2035c0098027076e0ee4151854312c202ac07689e501fb28044458a3d01fa2982055c013073a09d4055414381ae004c00e8d011b4e2bcc06a80a705de06da09dc013004e11ec23f82e50772151209cc36b063a1f3209bc101040104c611982311675035606a801305ae1a3457940d5804e0352097c961043d015e15c80571af504b66d28c6482431d343a383030e91044e0138bc4820b03b406040fd9ef228d2073c36b0c9d00be43b88f906aa241a009c02f00b21dc4009402988fa0c8c18e8ccd0052394206cc47d0e8e41dc10f40cb9b0a028a05fc05f12e902ce00280070ef205dc26b88f680cf02fc0598796808f087c4878cbf15f63332017c38f002600bc1c8839301ae00140158172805f0e3c00e8027080a001c002840300ce0be417a80df022a046c1c683910726011c017826d02620e8c26480650a5a306c0d94067871e0074003800500ce04541c88393019600b407a802e81970e3c0af869f03361b7417b90370261019e1c78013004e001c0af8391071a0e4c03380dd0196066c06ac2f305ee0a3a065c00520fd019e013800501b20b54015828f0d3e0abc156806703d615c45218874816702fc3fb84a30fe9000679a800080270e3c00940898302229a036c2fd0b01011e1c99088805f15c4002802f00d9004e0238013000a00740138007071a0e4c044802d07c215c40658063016606d460d82bb03620bcc2db40cb808e0e4c201800500260e441c6808907c215c4016801d004e101400380cb007e3d9c03288d701aa306c7d981b3029a0a3c17c8f4502360e8c26584f71132236c0f5879301b70d4c48640d5804e14b42b88005005a035424f8571004e1d1c37187510e921b0c1e281ed0606028c3a685891b1212d42b5874103d609743a940d591ba00040c188b08197011c1c9800501120f842b8802d1b2202ce17e838d07220da4013840302be0a6c22a81910b4e06b42be8355067d011e7aa80468113363c00e405f8806115421c8cf6808f00141c981f880270074003800502be004c7a7808901b6017c13281991e26120c74a804680bf057c009824b09ba3d3c06d8005005e0e441c98136808f0bbc7384013802602cc00283931cd1004e065801300be035426d837f07020e441c9869f0ae22374073800111ba06e40b580470e8e394418d88fa81cf1e9c3a184110f61035600981b90d3e035404f806c81ab1a7c02f83930ae102ce05980cb86fe0ef2059c05905e2004c0dc8027080a13848228546811715c446e401380260002044c0df05aa3c4a009c01306d200142f2817d01660da400985e51a46022c3bc805f0dce035404487230196148a06ac017078a094c03586c703d202842c485a501ce08c446a408b80260da4002808b0002348c2f2817d005a017c44883cf0462148a02fc159004e101430180f306fe0ef417883811c59004e000801300be03543bb80fd0dba037e01380de81fb01ac00e80f7004e00148348391071a0e4c0a0811302161e0c01686c7051e1e04383906704e23b0c14a909c81ab001404580879bfe00aa009c05f004e1014043838106fe0e4c1de8013074e04bc270860301aa15c40234013804e10143bb87790eea1b1c41b80470c06004c37340df85e20bd4147408782be092c0ac84dd07220dfc043405f82be0dfc02f824b1e9e137406d80df0722021e1c9869f0ae2021a06fc15f1e9e036c00282b7005d036e002815f02b2099c0548e6680bf09e41bf801d004e101400380db06f60ef41c8838d0726037c3ba87a70f621ea436583a7011a154427087b702361ca430183f50746003c02f87ac81bf0bf40138d77162e00141188e0301e6011c1388c8e81b70dfc58b8381072603541188c3881ab0014015815f0eea1e9c37586cb025e004c3a183e511f9021e0f588fc808f23ac11888a2803b037c1c7801d01aa037c045836901b606e40008047004e00141bf84710bca05f40c0802d010d037e06d80df0002060c1a280d5037239ac2e38d131f86011c013844905fa037c06d8001030603540dc858101fa009c5b9842716ce0e541a440fd8002037c06d818301fa011c01383150e8e11c418d8cb0810f011c1a28027010d03f60af80d5003a))) (q (q (ReplayFast.packedGroup 6 0x1940098349204500be0028049073e0e5c0118491091a011c03280130692057c0ce839b062a00ba024c69f0091012e3f08f430da10126009802308f611fc172840300921a441ce839920fa0c541a480a7015e32a4025805f005f00043a387490e7a00bc80a8509063a262a025c01d004e001c6c681130229012601280ef0026008c23d847f05ca00940af80491b5a130c7a4804b00021b8c28f839509d9012e009847f004a36b42b8839501f50126000802320f601ac009847b08fe116c01287510d8607b40248c090142163433a84870852012c1ca8315017a07aa025c04709d901263618751080615c41ca8749211a03040238429211e32a2023c0050915008e008801302be0674011839b073e0e5c18a8349008e1df4363873f0ef2024c00a83e50155011e1cf8013003a057c0e9909302820242011c15f033a00440128013003a009c00380050046011c10f81770d861d2c3a881d301aa2974035809102821d143ab868d203a0b1c17c8f4f0e7a03cc3a1908d05321b8c3a48255072a0ad42b8832511e5011e0af819d0022004c0138007000a00040bb8a5d01d10116012801321222582011c15f033a0044009801d004e001c201839d07320d2407a8095014e02bc824802312c203a446880d5022a363402f827d09f9008e201815f033a00441ce801307320d2407a80a7015e412409040118026100c0af81b90022411404f80950126029c0258961073202a40579049004606740754023802206e400980930152027c8228095025d00460dc8013002200a423f8022805300140af839b073e41b401582711795008e0088025000a008c1ca8399010d008e00881b90026009c2018349008a00a4011839d015a1b740fd82f105ea037c82485470a5e2584065404580260d2400881b9004a3d744b0804507420c5c1948a1518be063463540458372004c0128f5d12c205341778027080602b405790490a5e035a011c01100520e74011402980260d2400881b9074203b418b8329051a283472c8a1480230bf40dc80250026057c0ce8045008e0124014839d072a0d2400880ed03b20a344de87490ea21d2c199846514023914578401180520e541ce81b9008a0124023815f033a00940098005080605347ae82f112c203cc10f80850d86019422a873d00220402014c1b9008a0124023815f033a00940098029073215c4079860305e2053425b402980260c540dc80450092011c0af819d004a0d2403e83671eba00a406c4049808e057c0ce8025003a001c1cd839f072e15c407982f101be053408d83a30165011e0af819d004a004c23f839b073e03bc2b840458372004c02a88e108fe0e6c0098124804b004c00e800502be0094023839b073e0c540158da7033a15c402b804900ce01143a386c30e9601d4442831b110501160338047073e0094002839b0056004c00e8da7072e0d240af8045033a15c402b804911b6123418a819107ca1f3436787cb00ea2222033c047073e00941cd815f000a00ac0ce808a80af0114009801d008e0e7c6d3802508ea142a024c047073e00941cd815f000a00ac022819d0ae21234009839706920c54373873f0ef61de474185a707ca036a022c013008e0e5c1a4801d073e369c0128005073600ac18a815f03a60124022857100aa1df445b873e80ab434c44040458092004c00e8047073e369c1cb834907360c540af81d3054603f40128005005607fc6a4826504d6037c86f8045040623a43de4049808e0e7c1cd8025000a00ac34f8013003a011c1cf8da702be074c1cb8349004a00141cd802b062a15c44458901121202ec1b686d2808f0094009801d000e057c09d80fd00ce0e741cc831506920124680896100d2068c02b80af015a067410f804701b203d402a87030e921d443a5875703d60f140a983e90aa20fc4168805909ea133c31e4069802604ec07e804912c2019c1cc8027000a100c0af904901ca01a40568d8d033a087c74e8c7c8093019c09d80250026001c0af81d311a2012406e40e58806019c82480250276004c1cc834901ca233c090c21f01d71d2437a901512ed03962018067209204ec07e801307320d24013815f03fa066c17a80df0a5e032e27e897700be4052057c399080602ba033c13b01fa0094009801d02be369c0e98961010a019a05dc01300221df439f88c112020db44844011802601d4379874b00222382042c15f03a6004c0038005010a00ac0ce821f0ae21b0c3a5817700ea222a042c15f03a6004c0038005010a067410f86c30e962afc0bb408580260e541a48317000a057c00788cf0252021430381f70176066c21482f501be09940d890a3054a00fc0f680cb090d019e009813b02be00746d381d301fa25840128027000a100c033869f00560e54032845512ee290c6c680d780be31f2042c15f05e20bcc0cd40678276057c009801d1b4e074c0128027000a100c033857101820e540328455020203b409f854712c225dc0728099010a1b1a033c025119e04ec0af8013003a369c0e980d7027e019c20a40d782be074c00980270a8e258447040c18dca1b14008873c80cf0094013800709fd0096009800501ae019c0758025072a0e5c1cc802d018211ec23f82e51af10306012839901ae004c048815f03a603b41cb80c0804b035c03380eb20e6004c0af80230b32009407d81d301da) (ReplayFast.packedGroup 6 0x2da20f0c49b16ca076605081ce83af2d9c0518b9316fa02b406e8b8d19de0edc7d18aec83a3340c07441cf810a073a0cac0db0329073e4548007129907360c181cc80cf027c0318b49076a2d9c04a849b0326019c3378b68839b0c6c1b58d970086378a0dbc42516d906d617e83be800300041d441b385fa16aa0a2c2fd028906c617e8220835b0bf471741a385fa08920cfc2fd0881066e17e8fb883330004330410785fa041a0cbc0011b45064e0008e6283230bf47ff417785fa11b20b9c00111a505c617e8dbc82d70bf47fd415f85fa3eaa0aec2fd1f1d056e17e8fe882b30bf4752415585fa05720a9c2fd1c91054617e815a829f0bf455b414d85fa13320a5c2fd0965052617e8b06828f0bf4237414385fa33fa09fc2fd087904ee17e8cfc82730bf479e413785fa3d82097c2fd1dfd04ae17e843e82530bf472241258002185a090c2fd1bd1045617e8d3682270bf40eb410d85fa134a085c0011ab9041617e8f4c81fb0bf46e040fb800235ca07ac2fd0aad03ce17e855281e30bf42af40ed85fa1952075c2fd0ca103a617e864a81cb0bf467940df85fa0ffa06ec2fd0c99036e17e8f7a81b30bf42ad40d7800212c2004c0010011035617e8d0a81970bf468e40bf8636380471e860b06d219247088f04813f027c5b140bd87f60da42f28391037212e204fcb6700c62d2405e809f017e14f403a8b690306032c1a98b651c6a38f42e383691ca5032e17e8b8d063637ac1ff409f89320304002809f07f60e4425c81b916d2032c735409f800a027a033c2fd1fee019a04fc499013e2d9a065c5cf0b8e186c6898dcf00cd027e5b28b6d084a027a060c001080d02fe5b5835316d22d945b6836b1c7902f61da8062813f00040208b6f16c2085c0428023013e253205dc2fd07a102ce1e382a881630bf45c9894f0842358a057c2fd1f75018e0318b70815b0c6c19b8c9681570d4c6b040a3884e10845cc40a1863a0aaa045c2fd0ac5018e031808a813f35d4454408b81162d5a04ec2fd1a21022e5b38b490116021c04ac42716e5022e1198b60810f0bf45b080731d0902161aa855d1c523a4a03ec3b715c101d62108b6a80d32dac5b48e8f16c9019e5c58b8f1f1a2dda031cb7100c62d245ab8b6716c22dac5b48233084201960c1804880c72d5c19e8b4916de2d841fb8b6880bf06040244059950e186202bc2fd0caa192c25f85c50c820ebc5af816480ab0bf40bc8229156d012e7728e1680930bf4694404785fa0d64801404585fa40047c3402f85fa2cb2016c2fd03021162015c2fd1d0900a670b8f1102c9009e24b83ad04de0f6a012c2fd0c85008e6c38da11fc9007617e8fd302e1005617e819680270ebc11b401186fa27c2003c0011ae9001624980018002001c1ca8005073200ac0128dfe800f00040128013004e00140af8029002200540038429003a41e4023806500be14bc17a819b0bd9007600a80070852004c014801108fe11ec1728027000a057c81a8f490a5e019402f4015802600a4008847f08f60b941118000800f004c014801108fe11ec172845b0692005400e8405000e0014201815f07420c5c01181a303de3d24023806b012232a452d804b00c60164086802d005e0eb41d780450406012436986d90db61b5c1978c91194239f45e04049803a004c0af8029002211fc23d82e500463d240488005080607bc0238ca900c6043422d801500d6012c000800f013a3d0c2c287eb0ff618cc8144045804e100c01480230026004423f81ef008e1144202801d02be11ec1728f49012200146548063021a001c1d68d8900d6116c00a879b1e861b22017c0130052004423f8403004607bc0238ca908f60b9452d802f02be3d24035845b002a1ec47a186ca805f000401282670bf2233a016c0130052004423f847b05ca100c01181ef008e1144089815f1e9201ac22d80150f863d0c366402380520054002840300ca11544ba4011805200540008013004e0014201815f0022074c054809105c61a3480e82f700ca115429780be802300a400a8001001e004401280130f0600b4363809303c2028c2c68675004600bc042848701e210a417c8046805f00443c181e10d8e004c3be8015003a03dc0138961008a1a9c39180ed0eee0fcc30f40238052004c008877b06920054002840300ca1154011402d802600443be80290f060d2400a800108060e7405680a9015e412418a897712ea1214055402980520002011d02312e9005600080250026009c002815f005200541ca8399005600b4138819b05e607c4049847f029a151c0824015805e00fc00080110026100c0af80150ef632a402480b10152008a024c03f036a004c00e8027148636343f280490122042c086901280933c34008877b004a004c6d68151020100be01f80010022009400980270806057c1a78349005e02bc0da83a108a232a419482bb012611fc15181b105e63d3c0a685470eea03b44b08b1f04622802017c403069e115400a801306924052011c1d30522073a00ac03f0002009400e8027000e10a40da805f0a5e363415882ef14860454054814c8003004c0248397069200bc00a901700920e5c0af819d00021d2200ac00500920e7c1cb802309221234023806502be06741cd8405080601543688749201600540d64055805e0014024839f072e008c248848d008e)) (q (ReplayFast.packedGroup 6 0x8442e185cf0cba3c9c0b18e6b02de076c11681c10bba072216bc03712e50b565ad8aa885a725cc00388dc85a30cf463442b7856e2352166c42107490b2e35581c0858f109462842bf9faa00aa15ec0b900d1097608e82311c1e3a62047c13d01f605cc0cb8053011e097404842bb806e0aca15cc33b066a37c215bc00712d50ad6289888d0a2d0ace06d862906aa0d0471484e8854b2284003893e852b18447c5427598ce2aa47fa8b18804f3c5c01380690172004a123c03312e102be01d80331311008e119808b049e173c2f382111c4633b468b817f05fe0b0c14384250382177c2fa4013804602bc5058f17004e01a41238a11002638c2123c2a5048e283448e8a11006e060c094869a848f28344d08007076a085444083ed143102be1b280239e2e0a940118c4b0076091c62640239e2e09d4152802300760a5410a81b1015e093c1598dab18b50a560d585cf052a3e8c55542b3800e0ed447242b195660ed45534023855a085400388db00460fb462c83b518dd0ab678b8aa88553218c6e94275854a09d4156803b03623c5c0138069189a0aa41aa84e9075e38c2156c2a504ea3c5c10a82a902b2170c6608c66855325c44b98183007606b417f8217084225e4081849501810a9e0c181610543055458d427584ea24c214ac295054109d678b8aa904ea0a9214acaa5052a2aaa150caa7076e29ba13acdab0066036c55382a1076a09d2152ca09054a28241378f17004e01a461e82a9076a0a9a154cc451c620ebc19e8c430cfe2a8a153cc37052a30e2152c26f00760a8e2258c3e852327540fc426f9e2e30ea013c25f004d095620582228393105c2fd414b807a1112013c14b004e0a4478b82a9007a022c2e781c9056227020e4c08b0b9e0ab42f385c3093a0a940e489b1198227141518a228393036c309808b0b8609bc1d7830909d20c6c1a78a231d4e085477c402782963c5c507803d004e0ee44d28a1d04aa28da013c3b9093a052c148803d054a022c2e181ed01ee3c5c1598027136233040e489aa854b065452682a503060a9a0e4c03d011619f42e1849d01ee0654526802714a20ec40e4821d1d9e33a42578923069e016c6ea40278812009c29283af09d20d3c16c42b394c226bc12a8a26856328747d18a30855b26644d18fa313550aa64d489c314823fd451042a78116170c0ca8fc314490a964d2819513590a8e7468a508523052c50683b5141228444d08457143109ce46b819511bd088e6228e1f1625052e0a582911b5600e407a8cef026e0a8411182a3076a09cc7d181b114e509ce1398b38854700e407a8cef05463e8c0d88a74854709cc59f42a181ea33bc1198e2307be05c40c182150d160cf456a42238072088c1dc827598f206c45594223807203d467782331c4605c40c18eca82970a4478b8223007203d40a58c6b04ea00e4554825518dd0a6e5e78c6e84473c5c14d822318b10a6e1db8c58852b060c1b6831b0086378c7d342919e2e30ec01c849d1546022c2e18c3d03063994621833d186e065461f4223876a2c641118c6e851b1084055427584ea05b213ecc4b085e2aa213ac18318cd052e0a58c6684e708c40a4427184462ee2136c0fb00ba05ca135cb6507062db2133c6111da5099675482bc84c72eb41c18bb484c30c746f2425f8082128212ec3692099095610a824f846605c2123c1b11549091601a8039123908de20e83a484570c8c0904227801a002200ec039003908961af822482730ec409c4225893a0f4c1da846a844708e40a4422186ae063c18f8f2a843f0c7c72c420383ea02c2033c23500cd07ee0c18b5b14f1028e0518f7e83ef109c0fc41e1846a03520ecc217005506de1098b6e8163036c30e80f31a060c6c78582fe812b085c08289a6810f1084704406980d207845b38095169201d65b0820114f101a6034807516c501f618d8e9f057a0cc46e4407596ce07845a483b5010e01d405880df16ca3a3c7d7807c810f2d24043800503b206dc5b483fb06d233e40fac3351f25076606f81f7063637aa043c3b516c901f67918b8c80d32dc45b18b6700fa021c03440b181be18445bd8b8b1726080c1a981d9060e125c4558b97000e085c058407d96c601f45a4808703c22d9c04a80df01d6186c68481f5016e07ec101cb7b04022d520fdc1fb1b9e2b9c2388e1a83eb07845b08b67012a03ac6848b69040607d2109c0ed0b8a03ac6848a3e84072d9c04a8027075e062453e84711e01021e03e8b67010e2d22100c215005d01f603e8b7083f300ec17f41cf80763a7a03ec07d093a2d9c5a48b6300ea2da406f861103f224ac70581ce83f33ebc77a41ef842e07ba03ecb63067a07845b3807d03f206dc5a48b6916ca2dbc5b0831b042e06340148efd13a507ee6e78b7683f30cf40fa8b4883ef03b42e280eb1a122e5c51f8b7a83eb03b42e280eb1a122dbc51f8b6080fb0cf40f08b67169207d40db8b6f00fa328c69981f716c107d619e81f483ef085c0f341f596d22dbc03e819f16c107ce24b819483e3085c11a81ef807605c20f6c36b19f107ae4958194810f025403e8087046a2d820f4cd3501b9079e11a817083c3018c5ab416d99de33d429e816d0372389424041d78b8a2baa051ccf501b9027e0458fcc80cf0854015406396c62d9c04f80670146018c5a481d7076a078405b8b4d1d1e) (q (ReplayFast.packedGroup 6 0x3fe40da401580c6282400a8063092e064c0e44063838a00540b089e500220edc031818302aa17142b48fc31f462662031c3b7092e127c15089c501da00440b4832d04620bfc78f805f005600dc0318215017221e4003891482c307144f28015038a0edc24b8193065a3df422d801101ca0374329859b19de26f411880cd02de33b406a802b02fe0b0c0e081610bba2cac21d884a838b00540088497076e064c01d81c504ba0bfa150c42111e203020aacaeb01da109c5314015876a00440aa80151456288c51689e7030606d42b48e1f076e26fa00ac15500220edc01d82a1002a2f22150c2a1030607e42138b3306b632da150c03b002a32ba0aac3b702a90a462138bba82ab00440aa82a10522109c52a8a670b5a27ca0aac03b02aa0bfc2138b4716062d041fb8b4482ab00ec11881550356173c34382ff084e0a8c5f38bef1b362fb2151cfa3042e3392150c9cd139626e44e78233042e109c015429184620a8212ec421084e2d0a0e7c183175107260e481f8838b00ec17f81ab0842109c2e781c51f4633820e4c421084e32ca0e2c44b17d505b6470814f11cd015e0c78056828700dc01d891c80f30bec0e28078810f0d4c8024011876a05b40e781c904ba282412e814300220edc75f82d9010e26e407ec2011331021e75f82d9052203f45058087125600dc003891c852327b410089ac802309740a18ebf076e00444de80fd94260cb441282ff1a6603f44f2425d84ba00ec0a18ebf054509760a18ebf0522050c75f801103f20edc210825d1639050e0a18a090076050c0798c43175230dc10e8aa28287050c16942d98842109452b42d3876e26f450c89e5102a285a148c32d0521050e169803b076e050c57a42d3865a06ac169844d00d10b4e0a48235191217545dc41c982da073c0e48a111d7e1274626803b03d631ca156c2350291072661e83b70391073e0b681cf055a282215ec4e502190ac629a81a2855b286c213812913c90a860158a17042e279213ac1f705fd095e2138c7a839f05b40e781ab092e0cb406f8ebd0af9073e0e781f903ef109c62341cf8356179c2e1803b05fe109c64581cf09522eea0e7c21704322a5a0b6c3b513ea073c5cf816d039e07dc01d80db07be0cf460941f7839e301460b81ab0bce30546f383b71611073e4fa8b9b17e207dc0b681cf08420a841db833d065a2c3412b827485430cf461541f783ee00ec1508c0b01e6087454d42a183ee0edc5ff803b035603cc2f3821d05c2374213ac235029201a20fbc03b02da12745d08c07185207dc0f5833d184507de01d8c27042e079c1db8b0a82db0ed40b641ef884e300a0b6c3b703de10840b681f9137505b60f7842102da07e450241ef84ea07dc15081ef054f125c0c941f7985a07dc4ff4275962207dc4dd416d84ea037c11a81ab005605b44f141ef83de09d2150cc3503ee281213ac9f703ee30320f7c23504ea2e9c50381ef186509d611a8427036a037c2f481ab13c63744501427386d20d0a126c03b03d503f671883b5075e03f401d8a0b1342085412640fd817212740ca827318aa08d407e8aa484bb0ed450988df18fe00ec11a80fd1559095e71883af17f62fcc4fa8353007613a2112c3830449087610e857a84ab00f468d41038852040a11dc04116a1088e128823a83e30bc42a040b384ae02ca0e6c2810d2a0d0a0e4ca1117622c6c63c81f118ed06c610e83b1018d05b610a899e82872c4c04a8b20825308044d040bf98f631d40a78c78817b08d40a7408f80462eaa013c4251769008e78b80bf18ce04a405f80bd004e05b407b83d701722aac10a8023006e0b4c0c08e47011e08c458d402380d613e404580f5004607b42e1814282db04a405f80bd1e2e01a401e808b01ea170c0f68ecb049e050e63c8c7502da059c1dc82a6825302fc05e81431c6202e41d78c5b15560edc10a8b1b025208c401b8fe105a5050e05f80bd1e2e01a401e8aab042a0a841db8c5a825303c42ce80f30b2238c41d78215049e031c12e8b39076a2cfa05fc0bf02520ab205fc183017a009c0358f170362029405f814305c506c605f83b702522a9a05fc129017e29ba0a1c03d039104a605f80bd1e2e04a40a181831f8616fc67a8457166e0ee46e78cba828702f478b8274825302f40c18fc30b86165422b8215025202fc0138f17036200f401b806907ae38c41d780c7023a05cc59182a5076a0b3c58b4129817e35f405e8f17025202dc13a41299e2e0af405e803d036102fe05e8f17019209d405f80bd1f46173468485cf0b3e186c118818302523fd478b803d006e01a41eb80d30266046c13c8e1b1262001c1588dcb112502fe05e80c91e2e09d405e8ff5030604a401e8934817b30f405e82d91e2e02e40348a7f03060104064808b0b9e095205ecc3702860b6478b8c3b187a060c18d81cd0b5e310462280bf06a602f461f4143987a0b6461c8143056e2a8c1da8c37183e08e46224143987a0b6478b8c3b154600dc0c180c9035a050c045821d0352173c6218c3f000a088a16cce8116260b6461e8183004e3c5c16d82e380d20f5c04742db85b630dc78b8c3b007a25ac003812311a90b6e0138f17007e0b6c61b803504de0b761aa8ffc85b701a40cbc3d7032d0b6661c83b7162508b64898007132106162e7865d0309083e0208be28393060c0d6808b041e) (ReplayFast.packedGroup 6 0x2762070c235084a051c54c40bd81c2000a043c0110006021c05e80bf021f0534070c3851b3102fe1eb8f1701c2275205ec0bf0179043606e804919de254c4588df9176102f60018a7706fe0e742cc8093026606e447a8c01017a300a05fc0031c620dfc1d78a77062e0e742cc8093026606e447a808f17e5021e004808713aa0cf40a64087802201545fb8c67026201240c18bae80af08c40e84055888e01a2008c003021e000c65180550022310202ac01100aa000c6518c6b18a2321458f8c75046a015c0b080871906051c557408781be184405f819118fa382c47040578006328c58f8c5118d638c402b83af1d7e27540438c7c80ab000c6518011163e000c651801100aa04166358b6d190e32140b082c280ab015402bc0031946321463a8c83102a2ed202acebf0006328c6358b6d18a21a6463e401180ae004409f800315c22c8c5928b151636002458c8f2700aa18440be82bd1642125c1bf8a77062e0e7408683950b320484184809309c6050458e83af0386102414286150991015e02b80110012311c61e8c37188a30ec79380550aee05f40c888d50d3a2a8a05fc2350056083406f86110006125c2048a77062e0454594830880af0044004814d00ae053c5dc4057802200240a68149020a05440758685046a116c0018497081229dc0c883170aaa02fc0b6805717750416004810518aa31fc6378c7903223c9c1a9826711c904160f080110cce037c11a845b032201c40dc80bf020a31a40a28c70820b18440828e0b028a239a082c61119022ecc46f8113020a0ccc76941e18022199c0a44011802204fc5708e3104e2116c11289d51c620ebc06f861116322c543508b1c8323000c1948a76802304fc0088b61186e30f45d48e31075e000c5518a771eca0ca446a4011827e00445b88c5518f22ee471883af00062acc53b8f6506522392008c2350322116c112842513aa2ebc75f8c670022204c636419188b6089409f80df0c22000c0348e31075e05247258a7682ef08d40f080eb050234240accc8b1b662ad20a8c23501da00ac2f48fd5151636cc5db414f84022aca0a6c45b084a2e020a4cbab154a080461b40d981b21094625413f800629dc07b837f01fb0e7457f40d9849a30da067c42317f230041588bfe819314d4134409b80662532044c03312bd01761eb80e080432aa410c8c6c802739e45664011987631b46f38b18800700440018d190022000c1c18a0f0026000c008838300b9004e00183830022004c5d78011076a0e0c63782351552085453281e7006625c400588db031e319a009c10b0022000c1c18baf00060e0c0348013029a008c01c838300220ed41658cdc8027000c1c18069000600441da81490072022c2e18383045208d4610817902fa3f0c5684003800628240018c410026000c6c78f17188e108c076801d827e2d82009c003002230ea001c00300130ddc4e34003800600446354003800627940018009002600841da80890466053c00e4089876e2732010c01d00420edc4dd402188460edc07e401d9e2e0edc4e7401380220edc4e140098006002478b8013046200742118a1a803b3cc401540138012000c1da8f17002628145348423076a0812009c235029e3c5c50d400980060ed40088a49046a002412e8a4b084600ac10a89a8801300441a882011351000e0018009076e2bd2004c009076a004c05e8bb880273c5c5dd400980222eba001c00900060084009801d076a026c1db81770466108c06f80030112001c0ac894681370edc592401d804200240018013013608c40a88169076a0b4c00e897d07aa002c170409b80420024001801302d20ed4008829a8043008404d83b71609026e01083b70136108c1008a6e8137026c1db8f1700422c9204dc021002201761db8b1880430ed4008802117ee300411a805d08463dd4015405d9e2e300a010c0090042026c02e80bd076a06446c78b7080bb0ed464680cf0192000c16c803312fa2dcc1ea8e7700ba3d8a067c03905b1026e0048021076a004404d8423017a0804568409b802231c2010c3b500223c5c01080691c6209c44ea807f84022aa2010c039026a04dc06c814901ea184c1b48373045208d4117857f0b360c540bc817b197621a443380cf062e05f401081b906120c1c0d6890b00fe0f8c1e0809b0445053601c828102990b8e10a84ba8113108c0df817700da08cc044401d96e63234601823300390b866468c0311ce08cc0c0804902a2199c332897c85b70edc58a415d87620572004c0010011081610089b2813f085401c8281013d064601c8281011608140c8904085b303c46848de705fe199c2278c8a85372e04076856917ee0a6c63542d3846205da165c08b0bce079c70d821505022b4a161c28103c10ad62ea8c6c854720b417f422587a6127473983b50082096c15a80d7044a0ddc1a342719d7e0eca12ec9fb004627a206cc1491b020362127c421189d09366268c53033e31520e8c28101a9042614083cd0211023e0e88308802b0a9c61f4011802a0044047802313c907260ee82c3038b0a5c12c82ca811f004400a83b5011e00ec0088015076e008c24e81c515ee2c0412781eb15fa0cf453541c580220054011832d038a09c403441c580220054011849d1c6209345d981c1867a0eca0bfc42718ad05862128427190d05562138c8c80c7))))) (q (q (q (ReplayFast.packedGroup 6 0x25f409c8ab48193054406481c6829f000c0de814e838f01040608497188503260a8807503360104060849702f603220a8c151054e310a0dec1c71881053e61c814f186d05460a88074837732342118c8482a302340cd82a702a205ee64584231905054607685e919162dbc1718ab0811b044c1ea808c80eb066c0b54013802601d461d81511ada05f4768822900263fcc0bd4151802601d4001819f04fa31a203ac49f033606ec0cd8075022e03743408c45188e066c62085351cba30f203ac19b0006054410b819b022e00ba009c01318da066c03a81bb893a0f4c23540758006066c03a8c43022e08045584075827e2f62009c013041e01d20cfc13f17a1004e0bd801304de01d2009c0751e2e312c0dd8ed11ada08a40be8a650026067a0ddc0751e2e275403a8f171896067e0018c590242037c3088c6911b6001c4b88fd918cd05ee03a8f17175d05e62be800318b2048446d407580ea066c61d817900ea066c2be819b00fd05e603a814983362eba0a2c2e30502386c6be4075829205ac03a81e5000601fc64c866f194101d60b581490006045c03a81451872053e3378c3c828b045c0644075822e000c03a8c3f1872310461e823702420ada08bc667033d01d60a78223000601d408b812118be316c0de8c5c822f03b42f485c5040206ec140820b045205e40bd817d0372058c0a28007022d051646e88df028a2382111c00302260ef2064c14f017201d410081bb1afa032455741499f360522106c16d17b508161638c4a83fb319c16788da83ef00dc4b541e99e122eb20f3c2891b6208fc7b941dd839607720f0caad155e08dc55541df863a09946f741dd827a36e2099c16d17ad0086140820b0042179c099862704e601820ebc1c300fd07467848c38839f07dc61d41c78846311a0e2c2d718cd070e0b08b80837b063c11540719ada072c7ce807103fa36ea0ddcab50402311a0d1cb6916c229e454188a8833f277463e4117955a06a4498408d822e02341a6419b870e072c2758ede83233564017414184022a9a046c141011a06ba08dc42316e5045e08d8117055e110c14741778236354c08b416d88b605ae09f815b80062eb20a8c13f1759053601e81ec81930a04064405980b23772041c033010504fe09f8bb480bb0174226414b8c3a3dfa09fc13f1e2e2ebc212836b022a2eaa09fc10502632eac447831b176104560d98bb08227044c08a412792aa001c4588121863a223a070c31d01c104561ea813d201d044e1ea826d1ced02661b4834f1be1020e04c808301e9043e01b8954821b2eec5a4815b02d503c601a80f08213107c5d941059776108c5da40fd86d2049a077c37b027d03866f280de81b30c7c33840d794ca2ad2069cc53067a313a05fc18f0646360c769801b08320bb42ec8f38817b00dc74f409383ae2a0a048c2011261021e00482fe80c710845fd40579d460c2a001c3b70005008601e8108802b10945fe4003876a000a008c03712bd002601b896c800700845898003002a008400483830022092c5f88c3d188a073c7098c43092e064c02b857d071208e407580ed0d0a15a47d684d8802b0084004838300222fc461e8c4518762d8411c803d017e311c0fb83cd186e066c68680151885015e2508e3107d6035a010c00300120e0c008824b00ae0364048808701a608c42778383004232246468c6f084e0482010c389014a077c18b838308b601ac03180cf070602f411884e507ce20cc2f180f5040e0cec010409180060e240ef83170706125c0c9839d0122024c09981b901c223d458c82db05562c72070cbf717e60aac5fd40d9894238c41f5844d01af38c41eb84a1093a000c0ef838901ae13040c8839d01de145c0ce809304ee071c6d840d396322c845918b1b19ce08cc0cd405780ae0022067c25718cd03361488bae817b3bb4636408797ee2ffc5828bf9180207bc0cf40638462032c0f4804901be00ac06e854f0b3e33bc0698ced058a07740e240578006077c1c480fc8013015c58980571882015c0048087187a311411c81cf02de15a405e8aeb18750026043805716c230dc0048c3b14fe02fc0318c46817f008c5d4408780ae00445f8405780ae2c7c02b8b23010e015c06680cf04662c6c59080bf01c2051c53740cf8172125c05e8b1516362c642128aeb0ad23e44152808515e9033602b80111609021e02b8b230022021c58240bf82262c64212819a810f00241198ae11632109406a8281164a008c57a40578022015c5fe8c75010e320c2d68bb4810f31446428bfd0462021c05e8c6b017e05840c8810c817f02fc0674087801204140118bb480af021c0088057180231e464485ad1771015e0088057010e033406c815101c3043c00140d98226008c06c80cf084a2eba067ce31075e008c11a8115011e01242098bb0819b08d45ff8bf9019e044c5fb8425033d015e043801101c203346008b71191a108c02b40cd810e00440708235019e0334098814b02ee2da45b782b116e5052e00183850cce04fe1af83488263053463882c316cd033611a8425019a052c29a8b6903462dba067c0cf1805038608980e118de30046448425046204860a38ab281c3044c27c80e100462ebc066c235084a032c02480eb01ba00ac12c859d19de0a5c0668ddb037a06ec0a588570be103860898bff01c22fda089c003070a) (ReplayFast.packedGroup 6 0x316200bc003154e005c22780030096319410a8da5005d005e025800300c2019c00b83631cee2d9200bcc65002e39bc5b2401798c22d9462483d50172085c00b827902323174553811d07623c0c42a80c6802f005c1d88aa6802f085c68789d10bce122428e85950c2203fc76080c5002e23fa033c04b0006207401c815f18c101860018c5b00c231244b78aa7199231742278c61043a17841718d8f16c90186001804b18c9017666d885515dd014e14480788097012c026c0031871012e0ad8f1700062834553804d18b1007e00980530476007c00980531e2e30ec0258c4106d604fc1dc8b1300ba25ac00388d51546390c61e405d987600dc02e40538026126c693801f00260ee40298ed11ada066c589822902fa073c030896b000e23545518c37063a0342030c013003e066c61d849b006e0acc61b4053803e014c0338cb500c225aa033c053006e007c02e405380a6007c0338c3f12d63e7c030cc37000e048446a4053803e019c61f806100a5019e0778c3a80c306a46208f9f186e0d6461e8485063610da02ec1ed1881014e00f8ba880430d3c7c9401f8026007c11d8013003e012c09f8f17004201a4029803d00963c8c2e185e703da40fc55740538026007c78b804b027e0084034805315520854625805d000e236c6498c6680bb326c4b8813b027206a41688c6c80a70ee40258f17163e053458c40218026007c025813f1c62070478b804b13aa014c003802080ab377418888e1063a3142029c10b07ae126c0068f7703ce04646d785168097072c29e8eb8803f004c24d8d27009635b40be8ed10452066c009801f00a6001c6c98a65042e01744988fd5000a015202ecc4b18ce31b418d80050afa223a029c053003e0174213802080bb004c00f804b1ada05f476882290336312c6c9821718da00140bc4055806e022c0b885c3042a3c1c556405380a6001c0258d6d02fa3b44114819b0026007c638897d006e022c2e185e71e0e05640028c8080a7004c00f83b900962c946b6817d11ce315c18e80531569012e025801f002601740e1807f000e126c043805501ce024202ec04b000e007c077811704022a940f0893080ab0aec4bb404b8096007c19681c30041012e00f804b03ad014e0ea8fc28097007c07781170043080455281211125007e09f819b003e012c05c806917763b4411480208097004c00f804b000e043c148849b12aa0acc5d5404b827e004c00f829103963e846b6804b1756014c5d981a11f060da408a4053827e007c6b6817d06a622c418e8ec913362a2a025c01304862bd200fc149027d004e030825f0006007c61c801f00c2004c0258007175231144b580551da235b4250822902fa30dc61e831b059a0a744a8404b803e01840098c4511aa014c7688d6d094208a40be8c37063a02844a8829d1879007e0258d6d02fa3b44114801f000607a2025c01f00c2127400980030096317c2128c49010a25bc03a8c5a8097000c099401f80c2127400980551da235b4114817d00ba001c00f82550096019c2108d93042e0a8405880d280971284033842117722ec44aa8b5317560c6c0258ed480cf037c12a8f2280bb018402a8d6d02fa3b4411481cb093a004c196801f00d200f402e8d93042e3e740ff847f06d2111c1508157209e113c471405d807a2ec40588baa80ab01840098053000e017412a806700aa31d405882c680ab0cb402a406780ba001c12a81ec80bb001c00181970779014e0308013065a014c034803d00ba019c4708123058d019e196805300a90176009832d00c2014c0a6806880a70cb400183d7021601744ea83bd032e05cc02980fd1b4d018603080031872004c1968071017201a4030803d00cd01c603080031872004c1968071003e01a401e806104e901c6030801300e2001c0fb806680e301840098c4111aa087c61e4067865a073c027406180e2004c1968003012602e405b806900c235dc6318aa700ce2c5a030c0c903963b446b681af045205f416f806106d2073406b40c9807a03e406485e7028a0b8c55940f983da321a064c03d1e45024e0498d6d02fa3b44114807100260cb400f80690192113c5328c1d057d03262be8a650892035203ac00300e9024e009816100e2000c0a0801300e2058406f861b04022abc1b58aa501ce3dfc4988007112501d60038aa701262362038c013065a05ac7688229003e01a407c820b0bd206d45dd401f9ada072c085807103ba007a009c01300ea30ec00980c900ea053c05b8c6f18ce0cf46368aa908a62c620a7c01300ea03240a7815100d2000c6378c5918ce0cf4636821709ca088446d800712e2312c554884f194a2bba0a8c01301920f5c02e81cb1da207740388fa91eee05da0a7c01300ea2eba064c01300ea30ec009807501923b4422782291ada05f45d78ff318d90326001801300ea075c0cf40759e2e01d2046c3b100ad01d603a819b029d01d604680c900ea066c10b8041000603041d5834d06d2294c109861d0626356208fcb4b163d02360648075011a05440cd81bd000603a406f8591187230dc5b0826111aa001c4b58aa3023e06c20a8c0750192023410b819b000605440c88217033600bc2118c5116da12ec2f3859504c22384003897715de2aba0a8c2170336000c0178d59042e315c5b98a530c3a054471f800706d23dfc473415198ae)) (q (ReplayFast.packedGroup 6 0x5c5d58baf06da045202ecd8f005e2d2400b802f00ba2eaa033c53d0491018600b802f00773c5c01d405d826e2ec402bc61d1b9d01460288bae80a704245dd405188422eca01dcdab175d00c6627841f18ad00be01d8a09005e00ec018805100a639bc50781430545014e034882d00e1014600b803b00a2126c5058053000a030402d8d8f0206285c10b8a53134e184c2ca89a1109e2bbc4ed40518076005c0288053089e015c69389b10756294c1a58613142e2a144d04057805e00ec0288053089e001c02b8e7713620d3c50c8a11142e02344d040578076274c50c891d1422285c10b805d1341014e018803b1eda04a2018c03b141200bc030805700620f5c5bf81e705f2014a018c02f00c2015c29e8f170942014424e803b00ce064c1fd81f1071e0e341c9803100f214a428a8eb7148d019e5078d330176284a02bc0510942127401d8f1700ce064c02d8103012638c41d78a0f1432284450b8355042e015a049c03b00d226c44d089a70b2a2bbc50b40678076005c0288f17141e284c7478a1080c3005c017803b00c2024c71883af1e2e0d44737818900cd024e78b8e6f146a2484517836b006e33e2030c03b00c201a41a88071888e283a033ca4f1482039c4914061802e00ec03340538516014a028ca0b007700bc00b803b00a239bc038809300c2073c61d836d0c9e06cc4c040939c620ebc2628c3680e3366473b8369069e024a028c03b00a210a4017801700c202540578071094202ac61e80db0c260c6c427818d15750256030803b002e02c406d8fb7187901c60e78e9e80c330dc01dc051002e113c03081ab0bce170c01d8a3f18a601f463b406180a2113c0178061012a005a030c061005e014400b844f1faa294c4d38f231caa00cc7db89731cde2da2030c02f00a2005c0618033154a25b4737866516c60f4c038405180c2005c0178051015e30fc06d8629010b30dc1468c3a80a330fc61b8051001639bc18280b109423c8c042884080a3027c05c8d270162125c7918050813f031c042809e818f096c1d78ea112d502c601c8b60815f00e4063897e815723c418d867080c3005c0178061015e02c40558f230b86179c51f84a9042a3a7c2be84a111e201f456640ab815e02c479180db0b86179c31484a9042a39e40558aa8816300e401d803300d239bc4b840af815e02c417f40af807202bc063ce6f00d101860178017018e00e4030800b1cde001c1828d270942125c7de81b680c3363c03040c7802e031c79185e70b8640fc55640c7802e00bc0638f2301b6170c2f38613095208547ea84971a4e2aac0038fd91261031e061803900662d8c737896c81873c8c2e185e70952085455240b1849e312a04fc2ff006625aa028c5c300a1026667d8c3a812b025473782471e460ad204ac0691caa0ad203fc24513a50186122809a805f01845048095002e00bc1b6803b00c201fa04ac061186d00be00b8061005e235461b80911875024e61b8e3d18790216623841f187d01466218c3f00a225aa030c093012a01840178017010a220404c831d111e0cb42278f7c813328e42138098810b38c41d788811416268418e8c9d010a0cec1988dee8133037c308861b05fe282c18e8f7f06660c1a042c0ed0b8a03ac684859309f203dc10a80c31f8600ac0b382090316061c1608299010a0a1a04ac061005e024c01d8497017206ac2e185e7089e40fc55281951559024e030802f002e024c6c7844f1896236c67881208127024c6c78c7081273c5c554821503f9020e646841f18fd01be4be842312ed006e00d806f1b2d018603080170106285a042c8471ba5020e10b8881059e2842030c0171b5600bc0308017010a236c625808318e22aa410b815d1f0d020e1868e3101060ebc14a408790563e1a042c06118d9020e27c821701ee170c2f3816702ca343c6e881e305820a64129828700320aa2030c02f002e018478b83d5010a19944408a0b1eda020c3088840810b02e41134083863a0214183406187aa021c03080830cca024478b88e711be107c07e8d9881073c5c0418091863a366473b8369069e38ea041c217061a05a4473801910e220e4019813b035a05c479180db034a069c12985e71a1e3edc13f85d280c3021c1ea8f1700c2199462b8083189d018610b88d71d560182043c3d518a6238c1a680991ced02161a78e7680c301844b64083883e084a030c033010605c40d681b9045205d2017c02f16c200bc0308a0880ff0f6446a4061802e00bc46a8c370072048a017c02f13a600bc00b8061141e220469980f31a06025450b8a0b063a1a3c2278a1280c300bc00b806100ce286c03a844f1ed901d607685e905c62682033ca110526282a030c017005e220450b82171416018450d84bb0bce18447c389a080c3018412281ad031e2842030c05b094100be00b806700d2018409b86130c5200e403f808500ea00bc473831d0d1e113c6404075807204dc03a8085810a0db40a5844f094202ec46f40858246236a03fc03918960db446b8157189901d6638809f1551018600b806700c201a2033c067002e2d8c454831d1bd6170c0d14067802e00e40338123002e39542e18c4d15062a92038c09f18ad019e46b81371f6e2372030ce550bce170c7ea84a880970cc4120402f86da0d0a00bc15b000630e40018a0d0096000c00b8d7703f2) (ReplayFast.packedGroup 6 0x116c0688aaa804f0054011800b070601e200aca8b001700540b6800b004e041478b8bda80170054017800b019900be01d816d0042001403d8f3b1dbe098c4aa834f175637bc01a83d51691005601780050302008c00a8e471f8608c42e08d09164a01841718d8f15c100be0018c39005e00140c08c371ad2310a017c2a70041005601c8043002a00bc0208bf6805f00bc01c804316ce2aa46258005175e008c638804500063592022cbaf004631c44f085e105c630ea021c42700060114021804b005300a415c8004809704545fa402980520012022c003000a00bc5b18c49007a036462640438082005601c8043002a02e42128039005e0014034803d040a000c0918c5e8087046c01c820d0046070a01cc021000a003c05b803906c6089a01cc4a51e2e00e40018d5880733c5c04680051e2e00e413085cf0772005c0828b95030205bc0de8233037500e678b802f0042001404680031ab20c7419c834f06c60c1c30980711b6e01ba018c3631ced00be0188051008600e4022802f000a060408d83b905aa0172022c005008601440058bf317ee005402589f500062fd40228e3080a30ee4009404b814e065a01cc03b019a2ebc0058425173600e45da40439e2a0082018c0311e2e06f4018832d08b602540028091186d010601c8016806300c404c4015802a2fda018c1cf00622ea40118bf10073090c0094031839e005c01d802317e100be0f78bf6804300840178f170042045c1c1812c805f00bc0638031007201040298005086a0da418f8117004209840c240419806107c5fd4039824e0082017cf1700432754010802f104a328c06040218042018c0108bf6805f01ac00b4029863a012c6f740218afa008c028400580fa0014005c0231e2e04745d7400580fa002c0018005038603346bb802f019d0016001800b00fa00846c78029000a00ec0298bad17622d2403d900700ad0016010800b000a23740638199085223c46c78b690082001c4b9813915550016005802100fa00a40cc845b1b1e000c0178115010209ac20f80051502010c66c808b12de00e403d805a80870cb42e18cc1042e0252017c1830636015c6f585c50ad219740b18e6b0832351c0214029822e043c01482a702f500a608281bd0b5a0ee408f40218006002c03e8021022e04146ac810f03760c6c0c182a702f600a410b81bc8043000c005807d0042014c04080c701060c6c0c185af005e030c04f80c88043116c001800b014a01f421480211162236406888dc8043000c00580a500fa025c01080db187a2c6c62d8c7918f601dc508807b1e7625cc1e483d515562da4140810681b710a422d832d0006036c58b80950b5a0a9c63040db88b6034618d81831f6e37942e285690cba33040b18e6b02de105c20c8251053e076c16485a88043000c01d8bad1762008476f409788b6000c07f809701a200ec5d889551dbe026c18d834f01ee2d22068cf15019303245b48b7103f62d82064c0ff01a230f463c8c7b019225ca068c00308b603fc04b818301a203e401a893108ae25aa068c31b1fba3c3c79081b906d2197c708847e812f0cb45d68c5b18c6025422b80da8103369408a4079955e108c55a400b811a034462b88d70062363c5528b6301e2002c03d8e3f06c603fc75a8a0b06d22c5404b8079026a020407a40f197562d8c4b680f11a120b8c61b4127822e042e0cd801680fb042c78b810b00fa005c0cd8003003e3562087cc75084631ea085c07d0216000c2128017003e2eb462f8c3908d22a9a060c01f0181042e03e80b98006007c62c407d821e230c03e810b13ea049c020880b017206645f88b57055a3002093c38317ea042c4fa8bf3024e0d3c73b8b571f4a015c5fc4127800e0e0c5fa810b13ea2fcc0448ffd17f1042e79d83d31806107c0778bfa80fb2fdc5fc800317ea230c5f980110016042c5ab803d00fa2e6a008cbf70022000c5fa8bf317f20b744af410f97fa10945fb8f171729042608d812705fe0cb401e810f021201a2093cbab11620c7419b840081ab037467780d500560724676411d893a046c08e80231a4e2eac15d8126823b13e408e411b884e046c08ec0030229046e08d80231762080c5d5411b884e31ec0bf832d019a000c2138c6503ea01f208cc27b0422082208acbad00463192089c1b30666325a084c0b9000d040e18e8696814f04f40538282815304f4054828281ff02dc00340b3800a3152047c00518f101161d7804480370c7c30d8577003501161b68d94804b08641d880e9028e009404780450b220c6c05980c481fb29fc5b040f996e200d44bd40f7806a3722079cb8512d9039e4be803516e500260048c4a81b7277c55340d7956a109c55440d387aa3cea068c17f1895032666c82810bce345a063cc73083e31ea04ac0951871030e473841f11bd030662e842118b102ee01e8bae816b00d408840b1993609545b340af8286091c507409598760e0c620407f812a01fa008c01117ed02ae78b8068813702d408940958072026a00fc01f002d004e0098016807727940018bad00762eac09880cd17522ec46c780951691027e6cc8f951ced01de1198076812b04dc02b409380063122046cc510846315a03cc03916c501c608d8b6c80c3339c58c405d82aa31ba017cb25083e2c7200bc017005e2ea200bc02f13ca00bc030805d019a))) (q (q (ReplayFast.packedGroup 6 0x2dca014c013005201b402a8bae8027004c1d7804680270d6477980d100ea189c0278b6f00b203246218bb700b6004a02cc3c907aa01dc636404f8636034406583c900ee319c1ea8b688087004461f81eb1875004e1ac8f93003e2fe2008c043002201340018bf500262eb2025c00301aa2a9a009c00318b6060c76e80c28023010c001801307720042021c01f008601cc077803a8087010c61b80191879010e025805f0012013c0218059196201ac03080b318a5016601a861b00a615a46c78c4d189639ac6d581b91cda282a021c00900860164140801900fa2da446e80d7024a071202dc49700ce08cc06a805b1561019e24d849719120094559405980d6018400c808f18ed013e02f8c5700be006463d4045809e060c022801906cd012e00f8bf117e600d430d804b00b22ff44fa8eef17f1012e02f8c0300ce342408c80390c8200d430880530b8a15e4214845b0096230c05f8bf8809700d4025800700f602644fa407b9dbe0d3c7c98bf88097001c025407180ca2fca02fc071015a3c5c02f806880e3019401180ad013e02aa032c00300260ee400f8011802230e202fc0bb0015016602c813e8093007c027804917f9016600f804f17fa01245f9404f80ba002409f8023009e026c02f823300ca026c63a8c6700b231ea02fcc7918de023462a404f809e017409f8071018e04fc02e805f00e200fc02980390b8a01ec0c180311f862a9203dcad91986278406740718466019406a8aaa80bf002c05880f301f203540188aaa805f008c01780e7001501761dc8008805f014c2f4802f05c624c2024c04900962fdc1b5800700ba230a025cbf70122257a024c009009227d404d8b57013a2a62024c0491186001c044804280930dc402e40098012007c008402b8bae005a008c15b00f60026024804b046200240ad800300210026025804f0096002478b80490056017c658807080bf08c41ea805500af02f4552402b8012035c015405580763cec09f402b809600240248f170462015402b802b01cd015e78b8055000e015a02ac0551775015e78b8231017a2ad40628081115100ae062802a80ab03145a4404b8012009c5f9803117f10026004800317ea000c5d6821b0091004605e8aa6801300240088055000e230a008c011001301540248009012a08c405e800711250026024804b01b6002404a404b8462012c04a40558092037402b8017001e017c1188109030205bc2e7861b00a9017e5fe836b153204fc7218bf880af0124039805f17fe028c54c805717e5017e118805f012901260248b19016e022c45080811629022e0018b1700922c6457a8b150086035c57080071f2d012658a80b7003e2c1419680730122025a006c0fb014e02a40064017802e01cc0248bf3186e2c540608aa48093037400b80730012000c06f804917ea2c5c55382151f82001c46c404981be116c024808b17f1012601f80490462025e537802d0199012605280bd10a201246d5809681bf000c61c8bf1011a30f2041c00318720d4c0038e7f11a9002624b800901be020c4b540df81be020c4af40df810624c4060893e8013000c5f98c490012013a00bc003002e3b446b6801f045205f40e88bac81bb30ec06dcbaf1632000c62c801f17ee08c405e8aa8807b013c03e80b1007a001c46d4073800601cc5cd40d9800631740278bfa81af010467a8e251b31035611980bc81a3336403a406d8072344c0d48359008e059c253806c800300040f940cf800208b2066c0010549032e0008820800f000400340c980020eb2041c0010105031e637803d16e101ce04a8bac805701cc015407b800601ec55340c5850201c2061ce890071030611880bc812b04245d7408b806a025404540bd842a00aa05cc233005502de0018b16816b04dc02940ad8942102422640a3846a016a014c0370051027e0298f1f1e2e2fda04ec0530bd23c5c60182e3173502660448f2280430f5c0104005800a214a04bc00501a9025600281128123001405e4025800a0092046c0050159020e00282ba81030014070407d800a0482032c00500c901ee0028200808f0014023402d800a00b202fc00500bd01e6002855c80ef00141a04075800a2102038c00502a501be00283a480db0014095402b800a00aa035c0050139019e00280ea80c700140724061800a032a02ec0050145016e00281d880af00141d88189042e3e1c309860f0b2e17a432b88ed018a082410384ad01c608f2029c00501d9013e00281108097001415f4049800a0122022c00500d9010e0028e9e8083001406e4039800a03a201ac00501bd00c60028dd8802b2824002803b002a01d450d402f800a02d2014c005009d005600b80148043019c0cc4015800a0bfc00a8f1714f627ea00cc0050cdd0056011803a80170bfc002c019002a10941968021000a003c00580031aee317c2278c5b18c2312400b8bad06463b440e5818f04523e7414e848f0972318a005c0190016009e0018bf480330054014801f004d0056001802f1e2e006400a402f8172005200cc01f0216356200ac019002a000c0058bf5000a002c0ef8bf2804f002c5f9401980162fdc78b800b172a00645ab80270112034c4fa40278062008200cc00b004200d42e5807b12bd00565fb800b8016005401180d7004e0054011800b154e01e45528015004e006400580210852) (ReplayFast.packedGroup 4 0x8c0398fd518aa0fb446b40238002001c0158017008200940818892802f004461d804d187e23540508c36800300040118017186d008e0158001012a024a00bc001002e08cc02b401780423152000c0070056005c010800f0022000c01e804d00860034034802317a202ec0008bd48047000c011881d00c2318a021cac917b2334c6178902802f003c0048017188500f6015800f001a00f4034403f80ca009a010c0210057175c0074021807e003c00883b900560084003806500862ffc601802717362fec54c88c3010e2fca021c00900222c4c5d48c3b186e30fc0418aa2807f0ee424d800901fa010c61b403980262532018c01117f62fcc009895e8053004461f8c37002625aa007c029001e0132014c00900a2003c0018bf5001e017400fc00318c6012c5d6400f827e00a4007801f17e6011461b4029989a003e0018031005231d400f8bf9027e00e40e98a11037e003c00388dc801f003c0c0831d0656067440b4039806204fc0248c3c805300c40148972806300fc09f8e8f003e00e40188bf68073060c71a8038807f004409f801f007e2fec0088045187d00fe0088c728053004c068801116d601d47f780d718d1004e009835901a200fc01483c9009e007c036805507aa011a02ac09517ed013e1ac8078808f004405585b3025e)) (q (ReplayFast.packedGroup 3 0x445098011187e00446278009016a002c03e8b6b0066237c0928974801b01c401f806500322fe2002c03b00030004011800d12aa001478b802102190016000800d12aa00145d7400d804a009c00480230002003c006801700722d8a00bc017001e00940138009001a00040174027800200a2012c0031892000c000896f004601bc62d4023800200444ba800318ba019462780d116d60084634803701b10086069800e802f0194000802700ca00c2000c017005601940008bf7000e00445fd88c301422fca00bc065004e00060158021000e000c000849f002e008c2e880b918c5008e00380210056000424f801700ca) (q (ReplayFast.packedGroup 2 0x1fa002c005001a004c449821512a6030a009c011001a003c0028181001600d4016801b15550046002800d0002004400a8a0913a600240098101024a2684016888080270014001800d001e000402985c51412002400a89d31bbe2204092891d0026282a007c04d00120ee400f800c800700440018c5d0002) (ReplayFast.packedGroup 1 0x3c02980010006004406b801c80070044007800300c618940428001801e00040048005000e049400580d7015d001e000800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30708 : (runProg 6 (evenMask 217) (s30708,get4 s30708 0) p30708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h104 h105 h107 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u41 := (R u105 Z2083 105)
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s30708 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4714,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1247 96),Z7103,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u113 Z2508 113),(R (R Z7576 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩,⟨⟨(R Z322 u3 3),(R (R Z6736 u21 21) u85 85),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1485,(R (R Z7196 u74 74) u116 116),Z1485,Z1485⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7681 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3852⟩,⟨⟨Z628,Z6852,Z628,Z628⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7318 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3115,Z4122⟩,⟨⟨Z992,(R (R Z6986 u89 89) u116 116),Z992,Z992⟩,⟨(R u104 Z2013 104),(R Z7441 u89 89),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3385,Z4402⟩⟩,⟨⟨⟨Z183,Z5601,Z183,Z183⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7120 u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u49 Z2687 49),Z7610,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3656⟩,⟨⟨(R Z378 u40 40),(R (R Z6767 u21 21) u85 85),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u32 Z1531 32),(R Z7225 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2958,(R (R Z7706 u89 89) u116 116),Z2958,Z2958⟩,Z3875⟩,⟨⟨Z692,(R Z6891 u98 98),Z692,Z692⟩,⟨Z1832,(R (R Z7340 u21 21) u85 85),Z1832,Z1832⟩,Z3182,Z4194⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u104 Z2079 104),(R (R Z7495 u82 82) u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3430,Z4462⟩⟩,⟨⟨⟨Z256,(R (R Z6053 u21 21) u85 85),Z256,Z256⟩,⟨Z1404,(R Z7146 u116 116),Z1404,Z1404⟩,⟨Z2771,(R (R (R Z7639 u21 21) u85 85) u89 89),Z2771,Z2771⟩,Z3760⟩,⟨⟨Z478,(R Z6804 u82 82),Z478,Z478⟩,⟨(R u32 Z1573 32),(R (R Z7246 u74 74) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2992,(R (R Z7756 u98 98) u116 116),Z2992,Z2992⟩,Z3982⟩,⟨⟨Z764,(R Z6921 u89 89),Z764,Z764⟩,⟨Z1896,(R Z7387 u116 116),Z1896,Z1896⟩,Z3255,Z4262⟩,⟨⟨(R Z1172 u21 21),(R Z7058 u98 98),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2255 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3493,Z4534⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6461 u21 21) u85 85),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1432 32),Z7168,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2795,(R (R Z7657 u21 21) u85 85),Z2795,Z2795⟩,Z3810⟩,⟨⟨Z567,(R (R Z6825 u21 21) u85 85),Z567,Z567⟩,⟨(R u96 Z1605 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z3047 u115 115),(R Z7836 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4054⟩,⟨⟨Z894,(R Z6961 u98 98),Z894,Z894⟩,⟨(R u104 Z1954 104),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3324,Z4330⟩,⟨⟨(R u32 Z1210 32),Z7079,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2352 48),(R (R Z7553 u82 82) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3553,Z4606⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4768,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u113 Z2553 113),(R Z7584 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨Z335,Z6743,Z335,Z335⟩,⟨Z1502,(R (R Z7202 u74 74) u82 82),Z1502,Z1502⟩,⟨(R Z2865 u40 40),(R (R Z7685 u21 21) u85 85),(R Z2865 u40 40),(R Z2865 u40 40)⟩,Z3858⟩,⟨⟨(R Z644 u9 9),Z6859,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z7322 u98 98),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R Z3131 u57 57),Z4138⟩,⟨⟨Z1002,(R Z6993 u98 98),Z1002,Z1002⟩,⟨Z2022,(R Z7450 u98 98),Z2022,Z2022⟩,Z3394,Z4414⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5633,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1360,(R Z7125 u89 89),Z1360,Z1360⟩,⟨Z2734,(R Z7621 u116 116),Z2734,Z2734⟩,Z3670⟩,⟨⟨(R u104 Z386 104),(R (R Z6781 u21 21) u85 85),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u32 Z1535 32),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7718 u89 89) u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3880⟩,⟨⟨Z705,Z6899,Z705,Z705⟩,⟨(R u104 Z1851 104),(R Z7345 u89 89),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3193,Z4206⟩,⟨⟨Z1114,(R Z7045 u74 74),Z1114,Z1114⟩,⟨(R u107 (R u105 Z2125 105) 107),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u107 (R u105 Z2125 105) 107),(R u107 (R u105 Z2125 105) 107)⟩,Z3437,Z4478⟩⟩,⟨⟨⟨Z263,(R Z6127 u89 89),Z263,Z263⟩,⟨(R Z1409 u89 89),Z7150,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2776,(R (R (R Z7643 u21 21) u85 85) u98 98),Z2776,Z2776⟩,Z3764⟩,⟨⟨Z512,Z6809,Z512,Z512⟩,⟨(R u32 Z1577 32),(R Z7262 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2996,Z7774,Z2996,Z2996⟩,Z3998⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6931,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R (R Z3262 u111 111) u128 128),Z4278⟩,⟨⟨Z1192,Z7064,Z1192,Z1192⟩,⟨Z2295,(R (R Z7521 u82 82) u89 89),Z2295,Z2295⟩,Z3500,Z4550⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6623,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1446 96),Z7172,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2803,(R (R Z7662 u21 21) u85 85),Z2803,Z2803⟩,Z3823⟩,⟨⟨Z591,(R (R Z6829 u89 89) u98 98),Z591,Z591⟩,⟨(R u32 Z1629 32),Z7299,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3077,Z4070⟩,⟨⟨Z936,Z6969,Z936,Z936⟩,⟨Z1977,(R (R (R Z7428 u21 21) u85 85) u116 116),Z1977,Z1977⟩,Z3328,Z4350⟩,⟨⟨(R u32 Z1218 32),(R Z7087 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2363 48),(R Z7558 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3561,Z4630⟩⟩⟩,⟨⟨⟨⟨Z158,Z4984,Z158,Z158⟩,⟨Z1312,(R (R (R Z7112 u21 21) u85 85) u116 116),Z1312,Z1312⟩,⟨Z2647,(R (R Z7591 u98 98) u116 116),Z2647,Z2647⟩,Z3639⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z6751 u74 74),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7206 u74 74) u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u104 Z2876 104),(R (R Z7689 u89 89) u98 98),(R u104 Z2876 104),(R u104 Z2876 104)⟩,Z3862⟩,⟨⟨Z654,(R Z6871 u116 116),Z654,Z654⟩,⟨(R (R (R Z1789 u3 3) u43 43) u51 51),Z7331,(R (R (R Z1789 u3 3) u43 43) u51 51),(R (R (R Z1789 u3 3) u43 43) u51 51)⟩,Z3147,Z4154⟩,⟨⟨Z1008,(R Z7025 u116 116),Z1008,Z1008⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z7462 u116 116),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3412,Z4430⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5637,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1374,(R (R Z7131 u98 98) u116 116),Z1374,Z1374⟩,⟨Z2744,Z7629,Z2744,Z2744⟩,Z3679⟩,⟨⟨(R u104 Z398 104),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u96 Z1549 96),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2978,(R Z7724 u89 89),Z2978,Z2978⟩,Z3885⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1874,(R Z7350 u89 89),Z1874,Z1874⟩,(R (R Z3210 u110 110) u128 128),Z4222⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7050 u74 74),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2156,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z2156,Z2156⟩,Z3455,Z4498⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R (R Z6187 u21 21) u74 74) u85 85),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1414 32),(R Z7160 u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2781 u117 117),(R (R (R Z7648 u21 21) u85 85) u98 98),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3771⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),Z6814,(R (R (R Z536 u3 3) u9 9) u43 43),(R (R (R Z536 u3 3) u9 9) u43 43)⟩,⟨(R u32 Z1581 32),(R Z7270 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z3006,Z7787,Z3006,Z3006⟩,Z4014⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6942,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1929,(R (R Z7405 u82 82) u116 116),Z1929,Z1929⟩,(R u48 (R u32 Z3284 32) 48),Z4298⟩,⟨⟨(R Z1196 u85 85),(R Z7068 u82 82),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2319,(R Z7531 u82 82),Z2319,Z2319⟩,Z3506,Z4570⟩⟩,⟨⟨⟨Z308,(R (R Z6719 u21 21) u85 85),Z308,Z308⟩,⟨(R u96 Z1456 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2813 u51 51),(R (R Z7666 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3829⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z6834 u89 89),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1644 96),Z7305,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z3100 u116 116) u128 128),Z4086⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6974 u21 21) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1996,(R (R Z7432 u21 21) u85 85),Z1996,Z1996⟩,Z3339,Z4366⟩,⟨⟨(R u96 Z1232 96),(R Z7092 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3589,Z4646⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5416,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1317,(R (R Z7116 u21 21) u85 85),Z1317,Z1317⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7599 u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3647⟩,⟨⟨Z354,(R Z6761 u74 74),Z354,Z354⟩,⟨(R u32 Z1521 32),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2930 113),(R Z7697 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3868⟩,⟨⟨(R Z669 u69 69),(R Z6887 u82 82),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1820,(R (R Z7335 u21 21) u85 85),Z1820,Z1820⟩,(R Z3157 u117 117),Z4178⟩,⟨⟨(R Z1036 u82 82),(R Z7037 u74 74),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7482,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3422,Z4450⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z5983 u21 21) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1380,(R Z7136 u98 98),Z1380,Z1380⟩,⟨Z2754,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2754,Z2754⟩,Z3735⟩,⟨⟨(R u105 (R u65 Z450 65) 105),(R Z6798 u82 82),(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1559 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2986,(R Z7733 u98 98),Z2986,Z2986⟩,Z3931⟩,⟨⟨Z748,(R Z6914 u74 74),Z748,Z748⟩,⟨Z1886,(R Z7364 u116 116),Z1886,Z1886⟩,Z3235,Z4246⟩,⟨⟨Z1148,(R Z7054 u82 82),Z1148,Z1148⟩,⟨(R u107 (R u105 Z2231 105) 107),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u107 (R u105 Z2231 105) 107),(R u107 (R u105 Z2231 105) 107)⟩,Z3464,Z4514⟩⟩,⟨⟨⟨Z289,(R (R (R Z6353 u21 21) u82 82) u85 85),Z289,Z289⟩,⟨(R u32 Z1424 32),Z7164,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2785 u117 117),(R (R Z7652 u21 21) u85 85),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3794⟩,⟨⟨(R u107 Z548 107),(R (R Z6820 u21 21) u85 85),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u96 Z1601 96),(R (R Z7281 u74 74) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R Z3025 u43 43) u51 51) u57 57),Z7811,(R (R (R Z3025 u43 43) u51 51) u57 57),(R (R (R Z3025 u43 43) u51 51) u57 57)⟩,Z4034⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6953 u82 82) u116 116),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,(R Z7413 u98 98),Z1943,Z1943⟩,Z3320,Z4314⟩,⟨⟨Z1201,Z7074,Z1201,Z1201⟩,⟨Z2341,(R Z7536 u82 82),Z2341,Z2341⟩,Z3528,Z4586⟩⟩,⟨⟨⟨Z315,(R Z6731 u74 74),Z315,Z315⟩,⟨Z1466,(R (R (R Z7190 u21 21) u74 74) u85 85),Z1466,Z1466⟩,⟨Z2833,(R (R (R Z7676 u21 21) u85 85) u116 116),Z2833,Z2833⟩,Z3842⟩,⟨⟨Z620,(R Z6843 u98 98),Z620,Z620⟩,⟨(R u96 Z1652 96),(R (R Z7310 u82 82) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3105,Z4106⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R Z6979 u21 21) u85 85),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u104 Z2006 104),(R Z7436 u89 89),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3359,Z4382⟩,⟨⟨(R u96 Z1241 96),Z7098,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2459 48),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3613,Z4670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1255,Z7104,Z1255,Z1255⟩,⟨(R u113 Z2510 113),(R (R Z7577 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩,⟨⟨(R Z323 u3 3),(R Z6738 u98 98),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1488 u21 21),(R Z7197 u74 74),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2840,(R (R Z7682 u21 21) u85 85),Z2840,Z2840⟩,Z3854⟩,⟨⟨Z632,Z6853,Z632,Z632⟩,⟨Z1723,(R Z7319 u82 82),Z1723,Z1723⟩,Z3120,Z4126⟩,⟨⟨Z993,(R Z6987 u89 89),Z993,Z993⟩,⟨Z2015,(R Z7445 u98 98),Z2015,Z2015⟩,Z3388,Z4406⟩⟩,⟨⟨⟨Z184,Z5610,Z184,Z184⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z7122 u89 89) u116 116),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u49 Z2692 49),(R Z7618 u116 116),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3663⟩,⟨⟨(R Z379 u40 40),Z6770,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u32 Z1532 32),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2959,(R Z7707 u89 89),Z2959,Z2959⟩,Z3877⟩,⟨⟨Z694,(R Z6895 u116 116),Z694,Z694⟩,⟨Z1834,(R (R Z7341 u21 21) u85 85),Z1834,Z1834⟩,Z3184,Z4198⟩,⟨⟨Z1095,(R (R Z7042 u74 74) u89 89),Z1095,Z1095⟩,⟨(R u107 (R u105 Z2110 105) 107),(R Z7496 u82 82),(R u107 (R u105 Z2110 105) 107),(R u107 (R u105 Z2110 105) 107)⟩,Z3433,Z4466⟩⟩,⟨⟨⟨Z257,(R Z6115 u82 82),Z257,Z257⟩,⟨Z1406,Z7147,Z1406,Z1406⟩,⟨Z2773,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2773,Z2773⟩,Z3761⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z6806 u21 21) u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),(R (R (R Z7251 u74 74) u98 98) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2993,(R (R Z7757 u98 98) u116 116),Z2993,Z2993⟩,Z3986⟩,⟨⟨Z767,Z6923,Z767,Z767⟩,⟨Z1897,Z7391,Z1897,Z1897⟩,(R (R Z3258 u111 111) u128 128),Z4266⟩,⟨⟨Z1180,Z7060,Z1180,Z1180⟩,⟨(R u48 Z2259 48),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3495,Z4538⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6463 u21 21) u85 85),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1440 96),Z7169,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2796,(R (R Z7658 u21 21) u85 85),Z2796,Z2796⟩,Z3813⟩,⟨⟨Z580,(R (R Z6826 u21 21) u85 85),Z580,Z580⟩,⟨(R u96 Z1606 96),(R Z7296 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z3052,(R Z7837 u116 116),Z3052,Z3052⟩,Z4058⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z6962,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1960,(R (R (R Z7424 u21 21) u85 85) u98 98),Z1960,Z1960⟩,Z3325,Z4334⟩,⟨⟨(R u32 Z1212 32),(R Z7082 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2359 48),(R (R Z7554 u82 82) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3555,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R (R Z7108 u21 21) u85 85) u98 98),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u116 116),(R Z7585 u89 89),(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z2574 u82 82) u98 98) u116 116)⟩,Z3633⟩,⟨⟨Z336,Z6744,Z336,Z336⟩,⟨Z1508,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z1508,Z1508⟩,⟨(R Z2866 u40 40),(R (R Z7686 u21 21) u85 85),(R Z2866 u40 40),(R Z2866 u40 40)⟩,Z3859⟩,⟨⟨Z647,Z6861,Z647,Z647⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z7326 u116 116),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z3134,Z4142⟩,⟨⟨Z1003,(R Z6996 u98 98),Z1003,Z1003⟩,⟨(R Z2029 u111 111),(R Z7455 u116 116),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3395,Z4418⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5634,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1362,(R Z7126 u89 89),Z1362,Z1362⟩,⟨Z2737,Z7625,Z2737,Z2737⟩,Z3671⟩,⟨⟨(R u104 Z389 104),Z6784,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u96 Z1546 96),(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7719 u89 89) u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3881⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R Z6902 u74 74),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R Z7347 u89 89) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,Z3202,Z4210⟩,⟨⟨(R Z1119 u21 21),(R (R Z7047 u74 74) u116 116),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u105 Z2128 105),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R u105 Z2128 105),(R u105 Z2128 105)⟩,Z3445,Z4482⟩⟩,⟨⟨⟨Z267,Z6151,Z267,Z267⟩,⟨(R Z1410 u89 89),Z7151,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2777,(R (R (R Z7644 u21 21) u85 85) u98 98),Z2777,Z2777⟩,Z3765⟩,⟨⟨Z518,Z6810,Z518,Z518⟩,⟨(R u32 Z1578 32),(R Z7264 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2997,(R Z7782 u116 116),Z2997,Z2997⟩,Z4002⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6932 u82 82),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7400 u82 82) u89 89),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u48 (R u32 Z3274 32) 48),Z4282⟩,⟨⟨Z1193,Z7065,Z1193,Z1193⟩,⟨Z2304,(R (R (R Z7525 u82 82) u98 98) u116 116),Z2304,Z2304⟩,Z3501,Z4554⟩⟩,⟨⟨⟨Z300,(R Z6714 u74 74),Z300,Z300⟩,⟨(R u96 Z1450 96),(R (R Z7174 u74 74) u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2807,(R (R Z7663 u21 21) u85 85),Z2807,Z2807⟩,Z3824⟩,⟨⟨Z599,(R Z6830 u89 89),Z599,Z599⟩,⟨(R u32 Z1636 32),(R Z7301 u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z3078,Z4074⟩,⟨⟨Z941,(R (R (R Z6971 u21 21) u85 85) u89 89),Z941,Z941⟩,⟨Z1989,(R (R Z7429 u21 21) u85 85),Z1989,Z1989⟩,Z3333,Z4354⟩,⟨⟨(R u32 Z1219 32),(R (R Z7089 u82 82) u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2364 48),(R Z7560 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3564,Z4634⟩⟩⟩,⟨⟨⟨⟨Z159,Z5120,Z159,Z159⟩,⟨Z1314,(R (R Z7113 u21 21) u85 85),Z1314,Z1314⟩,⟨Z2648,(R Z7592 u98 98),Z2648,Z2648⟩,Z3641⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z6752 u21 21) u74 74) u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z7209 u74 74) u82 82) u116 116),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2921 113),(R (R (R Z7691 u89 89) u98 98) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3863⟩,⟨⟨Z660,(R Z6872 u116 116),Z660,Z660⟩,⟨(R (R (R Z1791 u3 3) u43 43) u51 51),(R (R (R Z7332 u21 21) u85 85) u89 89),(R (R (R Z1791 u3 3) u43 43) u51 51),(R (R (R Z1791 u3 3) u43 43) u51 51)⟩,(R Z3152 u117 117),Z4158⟩,⟨⟨Z1014,Z7027,Z1014,Z1014⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z7474 u116 116),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3417,Z4434⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5684,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,(R Z7132 u98 98),Z1375,Z1375⟩,⟨Z2748,Z7631,Z2748,Z2748⟩,Z3680⟩,⟨⟨(R Z400 u80 80),(R (R Z6795 u82 82) u89 89),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1556 96),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2983,(R Z7726 u89 89),Z2983,Z2983⟩,Z3886⟩,⟨⟨Z724,(R Z6908 u74 74),Z724,Z724⟩,⟨Z1875,(R Z7352 u89 89),Z1875,Z1875⟩,Z3211,Z4234⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7051 u74 74),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110),(R (R (R Z7507 u21 21) u82 82) u85 85),(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110)⟩,Z3456,Z4502⟩⟩,⟨⟨⟨Z284,(R (R Z6245 u21 21) u85 85),Z284,Z284⟩,⟨(R u32 Z1418 32),(R Z7161 u116 116),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2782 u117 117),(R (R (R Z7649 u21 21) u85 85) u98 98),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3773⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),Z6816,(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,⟨(R u32 Z1582 32),(R Z7271 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R (R Z3020 u43 43) u51 51) u57 57),Z7794,(R (R (R Z3020 u43 43) u51 51) u57 57),(R (R (R Z3020 u43 43) u51 51) u57 57)⟩,Z4018⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6946 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1930,(R Z7406 u82 82),Z1930,Z1930⟩,Z3317,Z4302⟩,⟨⟨(R Z1197 u85 85),(R (R Z7070 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u105 Z2338 105),(R (R Z7533 u82 82) u116 116),(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3510,Z4574⟩⟩,⟨⟨⟨Z309,(R Z6720 u89 89),Z309,Z309⟩,⟨(R u96 Z1457 96),(R Z7179 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2821,(R (R (R Z7673 u21 21) u85 85) u116 116),Z2821,Z2821⟩,Z3830⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6835 u89 89),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1645 96),(R Z7307 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z3101 u108 108) u128 128),Z4090⟩,⟨⟨Z967,(R (R (R Z6976 u21 21) u85 85) u116 116),Z967,Z967⟩,⟨Z1997,(R (R Z7433 u21 21) u85 85),Z1997,Z1997⟩,Z3351,Z4370⟩,⟨⟨(R u96 Z1235 96),(R Z7094 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3591,Z4658⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5432,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1325,(R (R Z7117 u21 21) u85 85),Z1325,Z1325⟩,⟨(R (R Z2652 u50 50) u51 51),Z7600,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3649⟩,⟨⟨Z359,(R Z6762 u74 74),Z359,Z359⟩,⟨(R u32 Z1522 32),(R (R Z7216 u74 74) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 (R u105 Z2933 105) 113),(R (R Z7699 u89 89) u116 116),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩,Z3870⟩,⟨⟨(R Z670 u69 69),Z6888,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1821,(R (R (R Z7337 u21 21) u85 85) u116 116),Z1821,Z1821⟩,Z3158,Z4182⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z7038 u74 74),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3424,Z4454⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6035 u74 74),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1382,(R Z7139 u116 116),Z1382,Z1382⟩,⟨(R Z2756 u50 50),(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3756⟩,⟨⟨Z471,(R (R Z6800 u82 82) u116 116),Z471,Z471⟩,⟨(R u96 Z1560 96),(R (R Z7240 u74 74) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2988,(R Z7746 u98 98),Z2988,Z2988⟩,Z3959⟩,⟨⟨Z749,(R Z6915 u74 74),Z749,Z749⟩,⟨Z1887,Z7375,Z1887,Z1887⟩,Z3236,Z4250⟩,⟨⟨Z1155,Z7055,Z1155,Z1155⟩,⟨(R u107 Z2235 107),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3465,Z4518⟩⟩,⟨⟨⟨Z290,(R (R (R Z6449 u21 21) u85 85) u89 89),Z290,Z290⟩,⟨(R u32 Z1425 32),Z7165,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2787,(R (R (R Z7654 u21 21) u85 85) u116 116),Z2787,Z2787⟩,Z3797⟩,⟨⟨(R u107 Z557 107),(R (R Z6821 u21 21) u85 85),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1602 96),(R Z7283 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u107 Z3031 107),Z7814,(R u107 Z3031 107),(R u107 Z3031 107)⟩,Z4038⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6954 u82 82),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1948 u40 40),Z7414,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3321,Z4318⟩,⟨⟨(R u32 Z1203 32),(R Z7076 u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7542 u82 82),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3534,Z4590⟩⟩,⟨⟨⟨Z316,Z6732,Z316,Z316⟩,⟨Z1473,(R (R Z7191 u74 74) u89 89),Z1473,Z1473⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z7677 u21 21) u85 85) u116 116),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3847⟩,⟨⟨Z621,(R Z6844 u98 98),Z621,Z621⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7314 u82 82) u116 116),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3108,Z4110⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z6980 u21 21) u85 85),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u104 Z2007 104),(R (R Z7438 u89 89) u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3375,Z4386⟩,⟨⟨(R u96 Z1242 96),Z7099,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2460 48),(R (R Z7573 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3614,Z4694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1275 u9 9),Z7105,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u113 Z2519 113),(R (R Z7578 u89 89) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩,⟨⟨(R Z326 u3 3),Z6739,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1489,(R Z7198 u74 74),Z1489,Z1489⟩,⟨Z2841,(R (R Z7683 u21 21) u85 85),Z2841,Z2841⟩,Z3855⟩,⟨⟨Z634,(R Z6857 u116 116),Z634,Z634⟩,⟨(R Z1734 u2 2),(R (R Z7320 u21 21) u85 85),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z3121,Z4130⟩,⟨⟨Z999,(R Z6989 u89 89),Z999,Z999⟩,⟨Z2016,(R (R Z7447 u98 98) u116 116),Z2016,Z2016⟩,Z3392,Z4407⟩⟩,⟨⟨⟨Z185,Z5618,Z185,Z185⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z7123 u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u49 Z2693 49),(R Z7619 u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3665⟩,⟨⟨Z380,(R Z6773 u116 116),Z380,Z380⟩,⟨(R u32 Z1533 32),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2962,(R Z7708 u89 89),Z2962,Z2962⟩,Z3878⟩,⟨⟨Z695,Z6896,Z695,Z695⟩,⟨(R Z1840 u40 40),(R (R Z7342 u21 21) u85 85),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z3189,Z4202⟩,⟨⟨Z1107,(R (R Z7043 u74 74) u98 98),Z1107,Z1107⟩,⟨(R u107 (R u105 Z2113 105) 107),(R Z7497 u82 82),(R u107 (R u105 Z2113 105) 107),(R u107 (R u105 Z2113 105) 107)⟩,Z3434,Z4470⟩⟩,⟨⟨⟨Z261,(R (R Z6121 u21 21) u85 85),Z261,Z261⟩,⟨(R Z1407 u89 89),Z7148,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2774,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2774,Z2774⟩,Z3762⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6807 u89 89),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),(R (R Z7254 u74 74) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2994,(R Z7770 u116 116),Z2994,Z2994⟩,Z3990⟩,⟨⟨(R Z771 u80 80),Z6927,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1899,Z7396,Z1899,Z1899⟩,(R (R Z3260 u111 111) u128 128),Z4270⟩,⟨⟨Z1181,(R Z7062 u116 116),Z1181,Z1181⟩,⟨(R u48 Z2260 48),(R (R Z7517 u82 82) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3496,Z4542⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R (R Z6469 u21 21) u85 85) u116 116),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1444 96),Z7170,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2797,(R (R Z7659 u21 21) u85 85),Z2797,Z2797⟩,Z3820⟩,⟨⟨Z588,(R (R Z6827 u21 21) u85 85),Z588,Z588⟩,⟨(R u96 Z1607 96),(R Z7297 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z3054,(R Z7841 u116 116),Z3054,Z3054⟩,Z4062⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z6965 u116 116),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u104 Z1966 104),(R (R Z7425 u21 21) u85 85),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3326,Z4338⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2361 48),(R (R Z7555 u82 82) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3559,Z4614⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4937,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1307,(R (R Z7109 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2645,(R Z7587 u89 89),Z2645,Z2645⟩,Z3635⟩,⟨⟨Z346,(R Z6749 u74 74),Z346,Z346⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z7204 u74 74) u82 82) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u104 Z2869 104),(R (R Z7687 u21 21) u85 85),(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z3860⟩,⟨⟨Z648,(R Z6869 u116 116),Z648,Z648⟩,⟨Z1765,Z7327,Z1765,Z1765⟩,Z3135,Z4146⟩,⟨⟨Z1004,Z7007,Z1004,Z1004⟩,⟨(R u112 (R u104 Z2058 104) 112),Z7456,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3397,Z4422⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5635,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1371,(R Z7127 u89 89),Z1371,Z1371⟩,⟨Z2742,Z7626,Z2742,Z2742⟩,Z3675⟩,⟨⟨(R u104 Z392 104),(R Z6787 u116 116),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 Z1547 96),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7720 u89 89) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3883⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R (R Z6903 u74 74) u82 82),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1871,(R Z7348 u89 89),Z1871,Z1871⟩,(R (R Z3207 u110 110) u128 128),Z4214⟩,⟨⟨Z1137,(R Z7048 u74 74),Z1137,Z1137⟩,⟨(R u105 (R Z2134 u97 97) 105),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,Z3447,Z4486⟩⟩,⟨⟨⟨(R Z268 u2 2),Z6159,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1412 u89 89),(R Z7158 u116 116),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2778,(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),Z2778,Z2778⟩,Z3767⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6812 u116 116),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R Z7267 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2998,(R Z7783 u116 116),Z2998,Z2998⟩,Z4006⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z6934 u21 21) u85 85),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7402 u82 82),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R u48 (R u32 Z3280 32) 48),Z4286⟩,⟨⟨Z1194,Z7066,Z1194,Z1194⟩,⟨Z2315,(R (R Z7526 u82 82) u98 98),Z2315,Z2315⟩,Z3503,Z4558⟩⟩,⟨⟨⟨Z302,(R Z6717 u82 82),Z302,Z302⟩,⟨(R u96 Z1451 96),(R Z7175 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2809 u51 51),(R (R Z7664 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3825⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z6831 u89 89),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u32 Z1642 32),Z7302,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3082,Z4078⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R (R Z6972 u21 21) u85 85) u98 98),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1990,(R (R Z7430 u21 21) u85 85),Z1990,Z1990⟩,Z3335,Z4358⟩,⟨⟨(R u32 Z1221 32),(R Z7090 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2403 48),(R Z7565 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3578,Z4638⟩⟩⟩,⟨⟨⟨⟨Z160,Z5240,Z160,Z160⟩,⟨Z1315,(R (R Z7114 u21 21) u85 85),Z1315,Z1315⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7594 u98 98),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3642⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6753 u74 74) u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1519,(R (R Z7210 u74 74) u82 82),Z1519,Z1519⟩,⟨(R u113 Z2924 113),(R (R Z7692 u89 89) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3864⟩,⟨⟨(R Z665 u69 69),(R Z6884 u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7333 u21 21) u85 85) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z3153 u117 117),Z4162⟩,⟨⟨Z1021,Z7028,Z1021,Z1021⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z7475 u116 116),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3418,Z4438⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5955,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1376,(R Z7133 u98 98),Z1376,Z1376⟩,⟨Z2749,Z7632,Z2749,Z2749⟩,Z3684⟩,⟨⟨(R u65 Z443 65),(R (R Z6796 u82 82) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1557 96),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2984,(R Z7729 u89 89),Z2984,Z2984⟩,Z3919⟩,⟨⟨Z735,(R (R Z6911 u74 74) u116 116),Z735,Z735⟩,⟨Z1881,(R Z7354 u98 98),Z1881,Z1881⟩,Z3222,Z4238⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z7052 u74 74),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u107 (R u105 Z2229 105) 107),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u107 (R u105 Z2229 105) 107),(R u107 (R u105 Z2229 105) 107)⟩,Z3460,Z4506⟩⟩,⟨⟨⟨Z285,(R (R Z6301 u21 21) u85 85),Z285,Z285⟩,⟨(R u32 Z1419 32),(R Z7162 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2783 u117 117),(R (R (R Z7650 u21 21) u85 85) u98 98),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3774⟩,⟨⟨Z544,(R (R (R Z6818 u21 21) u85 85) u89 89),Z544,Z544⟩,⟨(R u96 Z1599 96),(R (R Z7278 u74 74) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7804 u116 116),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4022⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1931,(R Z7408 u82 82),Z1931,Z1931⟩,Z3318,Z4306⟩,⟨⟨(R Z1198 u85 85),(R Z7071 u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u105 Z2339 105),(R Z7534 u82 82),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3515,Z4578⟩⟩,⟨⟨⟨Z310,(R Z6725 u116 116),Z310,Z310⟩,⟨(R u96 Z1458 96),(R Z7186 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2822,(R (R (R Z7674 u21 21) u85 85) u116 116),Z2822,Z2822⟩,Z3831⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z6836 u89 89),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1648 96),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4094⟩,⟨⟨(R Z984 u115 115),(R (R Z6977 u21 21) u85 85),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z2001 u40 40),(R (R Z7434 u89 89) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3352,Z4374⟩,⟨⟨(R u96 Z1236 96),(R (R Z7095 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2411 48),(R (R Z7569 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3594,Z4662⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5436,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1327,(R (R Z7118 u89 89) u98 98),Z1327,Z1327⟩,⟨(R u49 Z2682 49),Z7602,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3651⟩,⟨⟨(R Z375 u40 40),(R Z6765 u82 82),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 Z1523 32),(R (R Z7221 u74 74) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 (R u105 Z2936 105) 113),(R Z7701 u89 89),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩,Z3873⟩,⟨⟨Z671,(R (R Z6889 u21 21) u85 85),Z671,Z671⟩,⟨Z1822,(R (R Z7338 u21 21) u85 85),Z1822,Z1822⟩,Z3163,Z4186⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z7039 u74 74) u82 82),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R Z7490 u82 82) u89 89),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3427,Z4455⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6049,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1385,Z7141,Z1385,Z1385⟩,⟨(R Z2757 u50 50),(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3758⟩,⟨⟨Z472,(R Z6802 u82 82),Z472,Z472⟩,⟨(R u96 Z1561 96),(R (R (R Z7242 u74 74) u89 89) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2989,(R (R Z7754 u98 98) u116 116),Z2989,Z2989⟩,Z3974⟩,⟨⟨Z761,Z6919,Z761,Z761⟩,⟨Z1891,(R Z7384 u116 116),Z1891,Z1891⟩,Z3248,Z4254⟩,⟨⟨Z1166,(R (R Z7056 u21 21) u85 85),Z1166,Z1166⟩,⟨(R (R (R u107 Z2240 107) u108 108) u111 111),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R (R u107 Z2240 107) u108 108) u111 111),(R (R (R u107 Z2240 107) u108 108) u111 111)⟩,Z3488,Z4522⟩⟩,⟨⟨⟨Z291,(R (R (R Z6453 u21 21) u85 85) u98 98),Z291,Z291⟩,⟨(R u32 Z1426 32),Z7166,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2789,(R (R Z7655 u21 21) u85 85),Z2789,Z2789⟩,Z3799⟩,⟨⟨(R Z559 u67 67),(R (R (R Z6823 u21 21) u85 85) u116 116),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1603 96),(R Z7284 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u107 Z3035 107),Z7817,(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z4046⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6956 u82 82),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1950 u40 40),Z7419,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3322,Z4322⟩,⟨⟨(R u32 Z1206 32),Z7077,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2350 48),(R Z7543 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3536,Z4594⟩⟩,⟨⟨⟨Z320,(R Z6734 u82 82),Z320,Z320⟩,⟨Z1478,(R Z7193 u74 74),Z1478,Z1478⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7678 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3848⟩,⟨⟨Z622,(R Z6850 u116 116),Z622,Z622⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7315 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3109,Z4114⟩,⟨⟨Z989,(R (R Z6981 u21 21) u85 85),Z989,Z989⟩,⟨(R u104 Z2009 104),(R Z7439 u89 89),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3378,Z4390⟩,⟨⟨(R u96 Z1244 96),(R Z7101 u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 (R Z2471 u40 40) 48),(R (R Z7574 u21 21) u85 85),(R u48 (R Z2471 u40 40) 48),(R u48 (R Z2471 u40 40) 48)⟩,Z3615,Z4706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1278 u9 9) u57 57),Z7106,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R Z7582 u89 89) u116 116),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩,Z3620⟩,⟨⟨Z334,(R Z6742 u116 116),Z334,Z334⟩,⟨(R Z1490 u21 21),(R Z7199 u74 74),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2864 u40 40),(R (R Z7684 u21 21) u85 85),(R Z2864 u40 40),(R Z2864 u40 40)⟩,Z3856⟩,⟨⟨(R Z643 u9 9),Z6858,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z7321 u89 89),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,Z3125,Z4134⟩,⟨⟨Z1001,(R Z6990 u89 89),Z1001,Z1001⟩,⟨Z2019,(R Z7448 u98 98),Z2019,Z2019⟩,Z3393,Z4410⟩⟩,⟨⟨⟨Z186,Z5625,Z186,Z186⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z7124 u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u49 Z2698 49),(R Z7620 u116 116),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3668⟩,⟨⟨(R u104 Z383 104),Z6777,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1534 32),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2965,(R Z7709 u89 89),Z2965,Z2965⟩,Z3879⟩,⟨⟨Z697,Z6897,Z697,Z697⟩,⟨(R Z1843 u40 40),(R (R Z7343 u89 89) u98 98),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z3191,Z4203⟩,⟨⟨Z1112,(R Z7044 u74 74),Z1112,Z1112⟩,⟨(R u107 (R u105 Z2122 105) 107),(R Z7500 u82 82),(R u107 (R u105 Z2122 105) 107),(R u107 (R u105 Z2122 105) 107)⟩,Z3436,Z4474⟩⟩,⟨⟨⟨Z262,(R (R Z6123 u21 21) u85 85),Z262,Z262⟩,⟨(R Z1408 u89 89),Z7149,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2775,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2775,Z2775⟩,Z3763⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6808 u98 98),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1576 32),(R Z7260 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2995,Z7771,Z2995,Z2995⟩,Z3994⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6930,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7397,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z3261 u111 111) u128 128),Z4274⟩,⟨⟨Z1184,Z7063,Z1184,Z1184⟩,⟨(R u48 Z2261 48),(R (R Z7519 u82 82) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3498,Z4546⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6621,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1445 96),Z7171,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2802,(R (R (R Z7661 u21 21) u85 85) u116 116),Z2802,Z2802⟩,Z3821⟩,⟨⟨Z590,(R (R Z6828 u21 21) u85 85),Z590,Z590⟩,⟨(R u96 Z1608 96),Z7298,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z3075,Z7845,Z3075,Z3075⟩,Z4066⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z6966,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z7426 u21 21) u85 85),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,Z3327,Z4342⟩,⟨⟨(R u32 Z1216 32),(R (R Z7084 u82 82) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2362 48),(R (R Z7556 u82 82) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3560,Z4618⟩⟩⟩,⟨⟨⟨⟨Z141,Z4945,Z141,Z141⟩,⟨Z1309,(R (R Z7110 u21 21) u85 85),Z1309,Z1309⟩,⟨Z2646,(R Z7589 u98 98),Z2646,Z2646⟩,Z3637⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6750 u74 74) u82 82),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z7205 u74 74) u82 82) u98 98),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2870,(R (R Z7688 u89 89) u98 98),Z2870,Z2870⟩,Z3861⟩,⟨⟨Z651,(R Z6870 u116 116),Z651,Z651⟩,⟨(R (R Z1788 u3 3) u51 51),Z7328,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z3141,Z4150⟩,⟨⟨Z1005,(R Z7022 u116 116),Z1005,Z1005⟩,⟨(R u112 (R u104 Z2061 104) 112),Z7458,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3399,Z4426⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5636,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1372,(R Z7129 u98 98),Z1372,Z1372⟩,⟨Z2743,Z7627,Z2743,Z2743⟩,Z3677⟩,⟨⟨(R u104 Z395 104),(R Z6793 u82 82),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u96 Z1548 96),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7722 u89 89) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3884⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z6904 u74 74),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1873,(R Z7349 u89 89),Z1873,Z1873⟩,(R (R Z3208 u110 110) u128 128),Z4218⟩,⟨⟨Z1141,(R Z7049 u74 74),Z1141,Z1141⟩,⟨Z2136,(R (R (R Z7504 u21 21) u82 82) u85 85),Z2136,Z2136⟩,Z3452,Z4494⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1413,(R Z7159 u116 116),Z1413,Z1413⟩,⟨Z2780,(R (R (R Z7647 u21 21) u85 85) u98 98),Z2780,Z2780⟩,Z3769⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),Z6813,(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,⟨(R u32 Z1580 32),(R Z7268 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2999,(R Z7784 u116 116),Z2999,Z2999⟩,Z4010⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6940 u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,(R Z7403 u82 82),Z1924,Z1924⟩,(R u48 (R u32 Z3283 32) 48),Z4294⟩,⟨⟨(R Z1195 u85 85),Z7067,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2318 u41 41),(R (R Z7528 u82 82) u98 98),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3505,Z4562⟩⟩,⟨⟨⟨Z304,Z6718,Z304,Z304⟩,⟨(R u96 Z1452 96),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2810 u51 51),(R (R Z7665 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3827⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z6833 u89 89) u116 116),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1643 96),Z7304,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4082⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6973 u21 21) u85 85),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1993,(R (R Z7431 u21 21) u85 85),Z1993,Z1993⟩,Z3337,Z4362⟩,⟨⟨(R u96 Z1229 96),(R Z7091 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2405 48),(R Z7566 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3579,Z4642⟩⟩⟩,⟨⟨⟨⟨Z161,Z5330,Z161,Z161⟩,⟨Z1316,(R (R Z7115 u21 21) u85 85),Z1316,Z1316⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7595 u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3644⟩,⟨⟨Z353,(R (R Z6758 u74 74) u116 116),Z353,Z353⟩,⟨(R u32 Z1520 32),(R (R Z7214 u74 74) u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 (R u105 Z2927 105) 113),(R (R Z7694 u89 89) u98 98),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩,Z3866⟩,⟨⟨(R Z666 u69 69),Z6886,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1818,(R (R Z7334 u21 21) u85 85),Z1818,Z1818⟩,(R Z3156 u117 117),Z4174⟩,⟨⟨Z1023,Z7029,Z1023,Z1023⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z7476 u116 116),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3420,Z4442⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5981 u21 21) u85 85),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1378,(R Z7135 u98 98),Z1378,Z1378⟩,⟨Z2750,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z2750,Z2750⟩,Z3733⟩,⟨⟨(R u105 (R u65 Z447 65) 105),(R Z6797 u82 82),(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1558 96),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2985,(R Z7732 u89 89),Z2985,Z2985⟩,Z3927⟩,⟨⟨Z747,(R Z6912 u74 74),Z747,Z747⟩,⟨Z1885,Z7362,Z1885,Z1885⟩,Z3233,Z4242⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z7053,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u107 (R u105 Z2230 105) 107),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u107 (R u105 Z2230 105) 107),(R u107 (R u105 Z2230 105) 107)⟩,Z3462,Z4510⟩⟩,⟨⟨⟨Z287,(R (R Z6303 u21 21) u85 85),Z287,Z287⟩,⟨(R u32 Z1420 32),Z7163,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2784 u117 117),(R (R (R Z7651 u21 21) u85 85) u98 98),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3793⟩,⟨⟨(R u107 Z545 107),(R (R (R Z6819 u21 21) u85 85) u98 98),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1600 96),(R (R Z7280 u74 74) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R (R Z3023 u43 43) u51 51) u57 57),Z7808,(R (R (R Z3023 u43 43) u51 51) u57 57),(R (R (R Z3023 u43 43) u51 51) u57 57)⟩,Z4030⟩,⟨⟨Z830,(R (R Z6948 u82 82) u89 89),Z830,Z830⟩,⟨Z1934,(R (R Z7411 u21 21) u85 85),Z1934,Z1934⟩,Z3319,Z4310⟩,⟨⟨(R Z1200 u85 85),Z7073,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u105 Z2340 105),(R Z7535 u82 82),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3527,Z4582⟩⟩,⟨⟨⟨Z314,Z6726,Z314,Z314⟩,⟨Z1463,(R Z7189 u74 74),Z1463,Z1463⟩,⟨Z2823,(R (R (R Z7675 u21 21) u85 85) u116 116),Z2823,Z2823⟩,Z3832⟩,⟨⟨Z618,(R (R Z6842 u98 98) u116 116),Z618,Z618⟩,⟨(R u96 Z1649 96),(R (R Z7309 u82 82) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R (R Z3104 u108 108) u116 116) u128 128),Z4102⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R Z6978 u21 21) u85 85),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u104 Z2004 104),(R Z7435 u89 89),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3357,Z4378⟩,⟨⟨(R u96 Z1238 96),(R Z7096 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2456 48),(R (R Z7570 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3595,Z4666⟩⟩⟩,⟨⟨⟨⟨Z179,Z5591,Z179,Z179⟩,⟨Z1330,(R Z7119 u89 89),Z1330,Z1330⟩,⟨(R u49 Z2686 49),Z7608,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3654⟩,⟨⟨(R Z377 u40 40),Z6766,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1530 32),(R Z7224 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2946,(R Z7702 u89 89),Z2946,Z2946⟩,Z3874⟩,⟨⟨Z676,(R Z6890 u89 89),Z676,Z676⟩,⟨Z1828,(R (R Z7339 u21 21) u85 85),Z1828,Z1828⟩,Z3181,Z4190⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z7040 u74 74),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R Z7491 u82 82) u98 98),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3428,Z4458⟩⟩,⟨⟨⟨Z247,Z6051,Z247,Z247⟩,⟨Z1395,Z7142,Z1395,Z1395⟩,⟨(R Z2759 u50 50),(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3759⟩,⟨⟨Z475,(R Z6803 u82 82),Z475,Z475⟩,⟨Z1572,(R (R Z7243 u74 74) u89 89),Z1572,Z1572⟩,⟨Z2991,(R (R Z7755 u98 98) u116 116),Z2991,Z2991⟩,Z3978⟩,⟨⟨Z762,(R (R Z6920 u21 21) u85 85),Z762,Z762⟩,⟨Z1894,(R Z7386 u116 116),Z1894,Z1894⟩,Z3252,Z4258⟩,⟨⟨Z1167,(R Z7057 u89 89),Z1167,Z1167⟩,⟨(R u48 Z2253 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3489,Z4526⟩⟩,⟨⟨⟨Z293,(R (R Z6457 u21 21) u85 85),Z293,Z293⟩,⟨(R u32 Z1431 32),Z7167,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2791,(R (R Z7656 u21 21) u85 85),Z2791,Z2791⟩,Z3800⟩,⟨⟨Z565,(R (R Z6824 u21 21) u85 85),Z565,Z565⟩,⟨(R u96 Z1604 96),Z7294,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u107 Z3044 107),(R Z7835 u116 116),(R u107 Z3044 107),(R u107 Z3044 107)⟩,Z4050⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6959 u21 21) u85 85),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 Z1953 104),Z7421,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3323,Z4326⟩,⟨⟨(R u32 Z1209 32),Z7078,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2351 48),(R (R Z7552 u82 82) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3540,Z4602⟩⟩,⟨⟨⟨(R Z321 u3 3),Z6735,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1479,(R Z7194 u74 74),Z1479,Z1479⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7680 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3849⟩,⟨⟨Z626,Z6851,Z626,Z626⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7317 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3114,Z4118⟩,⟨⟨Z990,(R Z6984 u89 89),Z990,Z990⟩,⟨(R u104 Z2010 104),(R Z7440 u89 89),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3384,Z4394⟩,⟨⟨(R u96 Z1245 96),Z7102,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7575 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3616,Z4710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30708 ok30708)
