import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31609 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3457393) (lf 1071984262045827108) (lf 548875)) (node (lf 1342104577880981514) (lf 900822190994817082) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1495245659191222284) (lf 9150548926545760272430) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 2007157) (lf 1071931485487136776) (lf 2007157) (lf 2007157))) (node (node (lf 25840603766799) (lf 116559171977232) (lf 134155988795496) (lf 25840603766799)) (node (lf 16376103093) (lf 1144046257687216240) (lf 16376103093) (lf 16376103093)) (node (lf 64327135158341) (lf 9298276015816687157320) (lf 64327135158341) (lf 64327135158341)) (node (lf 13946297033705294348346) (lf 9003083041655174840332) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 13745439023113) (lf 900805692213452828) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124077) (lf 6862900449926877265948) (lf 4094124077) (lf 4094124077)) (node (lf 14698561690) (lf 1318932) (lf 14698561690) (lf 14698561690)) (node (lf 3490065) (lf 2550431764) (lf 3490065) (lf 3490065))) (node (node (lf 52228882915343) (lf 963864889196724268) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 7600977379558972555294) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136905372803241) (lf 14094180434) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 130851950936086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 1071965570347876390) (lf 22541666230281)) (node (lf 4228243495) (lf 963880282359513160) (lf 4228243495) (lf 4228243495)) (node (lf 131405666967751) (lf 8043735278220454035508) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117027414004367540) (lf 108860778528776) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 113261375897743) (lf 734172511369134104) (lf 1108016358405095534) (lf 113261375897743)) (node (lf 1107989974287310998) (lf 954846689523597328) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134155184283844) (lf 9372026973210245202010) (lf 134155184283844) (lf 134155184283844)) (node (lf 115457138711701987074490430) (lf 693632416128122894) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50029725442059) (lf 810737553727979550) (lf 50029725442059) (lf 50029725442059)) (node (lf 12684992669) (lf 6862972507520915324956) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 1157559254720086038) (lf 14832804045) (lf 14832804045)) (node (lf 3473689) (lf 8187592724) (lf 3473689) (lf 3473689))) (node (node (lf 855771900802187406) (lf 963877534318641198) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111478853765) (lf 9150404808059149271080) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980517069) (lf 1157559258746617938) (lf 16980517069) (lf 16980517069)) (node (lf 3391821) (lf 1098962979258679322) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1006739467) (lf 3539325) (lf 130850071887910) (lf 1006739467)) (node (lf 3288719401) (lf 1135019264605519939) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 9372080996614564446262) (lf 5436448785) (lf 5436448785)) (node (lf 136905775308983) (lf 9076897037348888281096) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 115459056910483) (lf 878304192119652376) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416639145) (lf 954849988058529808) (lf 12416639145) (lf 12416639145)) (node (lf 135254360342726) (lf 141296371286024) (lf 135254360342726) (lf 135254360342726)) (node (lf 3187075) (lf 8781532962685419290638) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603019) (lf 1134996726899245086) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325087) (lf 8855274910680699322396) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 141303216980004) (lf 8523603999) (lf 8523603999)) (node (lf 3227941) (lf 1071984262045827092) (lf 3227941) (lf 3227941))) (node (node (lf 161631296618535) (lf 954862087988478004) (lf 161631296618535) (lf 161631296618535)) (node (lf 117661570228418) (lf 9371729710346070769708) (lf 117661570228418) (lf 117661570228418)) (node (lf 13503521126143666798638) (lf 7231763262812585050120) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3473751) (lf 9076743924857162055706) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9887797121270329483274) (lf 107212987154448) (lf 127556637229126) (lf 9887797121270329483274)) (node (lf 20535754804) (lf 1144030866671910996) (lf 20535754804) (lf 20535754804)) (node (lf 120410953392339) (lf 9371927876426256826426) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554793) (lf 891789696731234316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1252047979033116695) (lf 1143997876692082712) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516155) (lf 8043483061248158040088) (lf 516155) (lf 516155)) (node (lf 1794139) (lf 17248124940) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 9003083042754686468110) (lf 3383707) (lf 3383707))) (node (node (lf 51131384569877) (lf 927833887450095656) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788214909369626001440) (lf 6862945487022662680606) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 876611) (lf 13154394180) (lf 876611) (lf 876611)) (node (lf 3326251) (lf 1071939182068531222) (lf 3326251) (lf 3326251))) (node (node (lf 101166882300040) (lf 900819991971561526) (lf 101166882300040) (lf 101166882300040)) (node (lf 128107132035271) (lf 7600896323561772761134) (lf 128107132035271) (lf 128107132035271)) (node (lf 13577380161132323209296) (lf 7305586267904576503816) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3195235) (lf 1044942872669356068) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 134148606820388) (lf 1335429)) (node (lf 1342130966965370890) (lf 963872585778118714) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14027432077) (lf 9298140893534214635566) (lf 14027432077) (lf 14027432077)) (node (lf 68727329169461) (lf 882780298319020040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863536651) (lf 117653516083216) (lf 135255903092846) (lf 43433863536651)) (node (lf 4228309031) (lf 1135043453861691459) (lf 4228309031) (lf 4228309031)) (node (lf 64327135043605) (lf 9372026965513663807564) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227619388) (lf 891790796242714638) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 84628054252200188107210772) (lf 954852741669879836) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 7822131141761518780444) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 141302814277652) (lf 8389369947) (lf 8389369947)) (node (lf 3277077) (lf 115454224138260) (lf 3277077) (lf 3277077))) (node (node (lf 86440483642843358226989070) (lf 810743601377476654) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 680003) (lf 9298140884738121613342) (lf 680003) (lf 680003)) (node (lf 136355549880488) (lf 17248878696) (lf 136355549880488) (lf 136355549880488)) (node (lf 3260741) (lf 9076743922658138800150) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188989886728896521) (lf 3539321) (lf 15570108454) (lf 1188989886728896521)) (node (lf 61026049777679) (lf 1117002669690388552) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855844044998) (lf 9150422830154240180278) (lf 130855844044998) (lf 130855844044998)) (node (lf 69827109511255) (lf 127552476479496) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 44531361898509) (lf 756694357796782104) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 711654505045000208) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 9372063014101892137072) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754603065534) (lf 1044913185855143950) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 50031738740763) (lf 837756396606275614) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 9371729701549977747484) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 84664811528218) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 1044943972181000212) (lf 3375389) (lf 3375389))) (node (node (lf 270365) (lf 1116988373153112110) (lf 270365) (lf 270365)) (node (lf 918844288368394372) (lf 9371783751342576058408) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 138554573144268) (lf 1157559260223012968) (lf 138554573144268) (lf 138554573144268)) (node (lf 3359055) (lf 8560172040397571784730) (lf 3359055) (lf 3359055)))) (node (node (node (lf 122891) (lf 3473791) (lf 115461874925636) (lf 122891)) (node (lf 7583703085) (lf 963883583041880142) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 9298059835337991585850) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371822262) (lf 78074720927756) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 46732801187861) (lf 927825091357073432) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 783720896249823248) (lf 12416622745) (lf 12416622745)) (node (lf 1108003719927611542) (lf 1071945231127920648) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3252619) (lf 8560181040999756775438) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 783718705078321192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325175) (lf 8043681221830785957916) (lf 17114325175) (lf 17114325175)) (node (lf 778273) (lf 141300398063654) (lf 778273) (lf 778273)) (node (lf 3162407) (lf 135248118464532) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663461) (lf 963869282075697204) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 9371873825534146887724) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735759) (lf 639585922064695304) (lf 140203907735759) (lf 140203907735759)) (node (lf 3391835) (lf 1098962979661971482) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112711552835723) (lf 94562496643088) (lf 13288554566) (lf 112711552835723)) (node (lf 4094074917) (lf 1117010363385823299) (lf 4094074917) (lf 4094074917)) (node (lf 133604958691475) (lf 9372062984415078187066) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153058410315284664) (lf 9002893890470824935436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 100615985504407) (lf 756694358065217564) (lf 100615985504407) (lf 100615985504407)) (node (lf 483355) (lf 7896026202248525037592) (lf 483355) (lf 483355)) (node (lf 52232909905947) (lf 1157559254048997388) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 891795194289242132) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 1080956280485314600) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564833) (lf 6862999530218191224862) (lf 1564833) (lf 1564833)) (node (lf 1925283) (lf 1098986069003108385) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 10066640918) (lf 3195187) (lf 3195187))) (node (node (lf 1044936280432255112) (lf 954870335600754742) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 114912455598217) (lf 9371783754641110941742) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194345) (lf 9076473698983914684424) (lf 16175194345) (lf 16175194345)) (node (lf 3342691) (lf 1071965570347876388) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597579) (lf 3162487) (lf 945863679390810150) (lf 1597579)) (node (lf 4094009381) (lf 1080966176089964602) (lf 4094009381) (lf 4094009381)) (node (lf 14832738445) (lf 9372026949020989390894) (lf 14832738445) (lf 14832738445)) (node (lf 139104664576181) (lf 1071931485487153160) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961593105864873598986) (lf 131952334995472) (lf 16509780086) (lf 9961593105864873598986)) (node (lf 7986405415) (lf 1144052856904466556) (lf 7986405415) (lf 7986405415)) (node (lf 121510330785989) (lf 9371927887421373104206) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549853) (lf 675618011847245838) (lf 16980549853) (lf 16980549853))) (node (node (lf 87971199107208) (lf 1080953531236483100) (lf 87971199107208) (lf 87971199107208)) (node (lf 8389107741) (lf 9150296715071022415900) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 10805526548) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 107756703236116) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550765582) (lf 900815593925050414) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 7379481348182792060968) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 16510099574) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 9076870023447705403414) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110512261111941) (lf 3277179) (lf 999462) (lf 110512261111941)) (node (lf 104465417232526) (lf 1144024264971190339) (lf 104465417232526) (lf 104465417232526)) (node (lf 130855776862350) (lf 9150485880549023481910) (lf 130855776862350) (lf 130855776862350)) (node (lf 1684415537923154006) (lf 9127804936) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 82208726765350394861289480) (lf 783715955561054232) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639543) (lf 981870486713761808) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 141302814277665) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056893) (lf 9529769998) (lf 1056893) (lf 1056893))) (node (node (lf 10404369013426501148682) (lf 927831144039825438) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309039) (lf 6863008536317934354460) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 1157552657918656538) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 14093533204) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 819754092724666420) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 9371873823335123632168) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554572898476) (lf 1157560360137310318) (lf 138554572898476) (lf 138554572898476)) (node (lf 3195219) (lf 8560181047596826542106) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10403045515) (lf 94568939282476) (lf 135253084520516) (lf 10403045515)) (node (lf 11879702701) (lf 963886881576763476) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 8043708259921224646714) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 891789696731086860) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 981874339165716504) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 981886979388424208) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 1157560353292206088) (lf 5973401625) (lf 5973401625)) (node (lf 3318163) (lf 115458251046926) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 810740296400142376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516153) (lf 8043735265026314502172) (lf 516153) (lf 516153)) (node (lf 1056849) (lf 141302814277670) (lf 1056849) (lf 1056849)) (node (lf 3326247) (lf 8781343815899115896854) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241161) (lf 981891933230809140) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 9150395804158429397038) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411798191) (lf 891787497707831304) (lf 131407411798191) (lf 131407411798191)) (node (lf 3375457) (lf 115454224154660) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112711552966797) (lf 100066497314832) (lf 1044943973389238342) (lf 112711552966797)) (node (lf 7852171301) (lf 1080983768276009050) (lf 7852171301) (lf 7852171301)) (node (lf 8929206034056162730178) (lf 9371873840927309676616) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827377979483) (lf 891789700221157388) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118208171532435) (lf 783712101566103580) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466222637210) (lf 7896134288639582126104) (lf 104466222637210) (lf 104466222637210)) (node (lf 12765570287955625000986) (lf 10805690382) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162383) (lf 1107967979624251412) (lf 3162383) (lf 3162383))) (node (node (lf 990895282853224602) (lf 1144006675268616232) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 7600896314765679738910) (lf 1548449) (lf 1548449)) (node (lf 1908841) (lf 141300398506052) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 1107967979624382486) (lf 3326259) (lf 3326259))) (node (node (lf 7181033517) (lf 981891933365026870) (lf 7181033517) (lf 7181033517)) (node (lf 936859236700815496) (lf 9298059828740921819182) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192074417) (lf 8559982879317617229832) (lf 132507192074417) (lf 132507192074417)) (node (lf 3309929) (lf 14093533220) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 9463472261) (lf 3309943) (lf 1107993268392067110) (lf 9463472261)) (node (lf 12684992653) (lf 1144016570873266234) (lf 12684992653) (lf 12684992653)) (node (lf 12322920488879407095878) (lf 9371765743541136310324) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 136905641074869) (lf 8560172030501967134728) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113811198828687) (lf 138549404860432) (lf 1071984262851182696) (lf 113811198828687)) (node (lf 135802102669463) (lf 774702701744422928) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 9372081013107238862932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089087) (lf 7748308128972945932302) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 1144000075715338268) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 8043537106642709839900) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 10805755926) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 127550328455188) (lf 3326231) (lf 3326231))) (node (node (lf 105014031999119) (lf 954858789453594670) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459212463588810818) (lf 9297942731852075089960) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1958123) (lf 1056890) (lf 1958123) (lf 1958123)) (node (lf 3424585) (lf 10335059994) (lf 3424585) (lf 3424585)))) (node (node (node (lf 109962438189188) (lf 3416479) (lf 1071984262045827110) (lf 109962438189188)) (node (lf 1071961176731410574) (lf 1080976071694614604) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 9298140897932261146678) (lf 7583965263) (lf 7583965263)) (node (lf 136905775538391) (lf 9076842994153359736840) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 82209907429036952849055752) (lf 810731500307120152) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 810734797835190288) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 1157502079175065608) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105597) (lf 1107963581577871374) (lf 2105597) (lf 2105597))) (node (node (lf 120407194837147) (lf 981874339568369694) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 7527109337371195686940) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 141300532297764) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 16509747220) (lf 3490079) (lf 3490079))) (node (node (lf 160531650773029) (lf 918833290969448500) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 9372080988917983051816) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574767) (lf 8559919828922833928200) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375445) (lf 130852219371546) (lf 3375445) (lf 3375445)))) (node (node (node (lf 42333143965709) (lf 107212584452112) (lf 9003083072441500418116) (lf 42333143965709)) (node (lf 16174686381) (lf 1117009266760155220) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 8043735281518988918842) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 8559982881516640485388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 47832447049751) (lf 1080947480969371672) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124059) (lf 1144052852273938448) (lf 4094124059) (lf 4094124059)) (node (lf 8120901705) (lf 76974471151628) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 135249460641806) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025429) (lf 900812289283219496) (lf 33537051025429) (lf 33537051025429)) (node (lf 499745) (lf 9298140883638609985564) (lf 499745) (lf 499745)) (node (lf 1810593) (lf 17247977510) (lf 1810593) (lf 1810593)) (node (lf 3195179) (lf 891795194289356822) (lf 3195179) (lf 3195179))) (node (node (lf 89464347826477860678582280) (lf 1135006073083625524) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485861384) (lf 7896026214343152943150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080995317913600174) (lf 74774978134024) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3490145) (lf 8187592740) (lf 3490145) (lf 3490145)))) (node (node (node (lf 918828892453707914) (lf 109962102112272) (lf 134154512400466) (lf 918828892453707914)) (node (lf 12617973941) (lf 1117012567442522202) (lf 12617973941) (lf 12617973941)) (node (lf 8929206034056095482002) (lf 9371909869724328706120) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827243630651) (lf 134149814779916) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 963870386017198226) (lf 837759151358033948) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12617998490) (lf 6346391615862070296604) (lf 12617998490) (lf 12617998490)) (node (lf 14765744338) (lf 141296774627342) (lf 14765744338) (lf 14765744338)) (node (lf 3375377) (lf 10334978068) (lf 3375377) (lf 3375377))) (node (node (lf 17044242358287) (lf 837764099630121004) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 8855274911780210950174) (lf 2105529) (lf 2105529)) (node (lf 66527500509225) (lf 17248600134) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 7748524306153106620438) (lf 3408193) (lf 3408193))) (node (node (lf 3959808011) (lf 1135007172595253302) (lf 3959808011) (lf 3959808011)) (node (lf 1679437) (lf 9298086850338686091310) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 891787497707962376) (lf 16577896691) (lf 16577896691)) (node (lf 3342703) (lf 16509747236) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 17314627594) (lf 3482023) (lf 1108013059601661988) (lf 17314627594)) (node (lf 1342130966965370924) (lf 918836589504331834) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12249052440094493409292) (lf 9371909855430677545006) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727597867093) (lf 1098953083654012936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43432789811215) (lf 116553870237712) (lf 135255500439656) (lf 43432789811215)) (node (lf 134153036562613) (lf 1144046255204073539) (lf 134153036562613) (lf 134153036562613)) (node (lf 46734814781461) (lf 9372062992111659581512) (lf 46734814781461) (lf 46734814781461)) (node (lf 13946306040904549089338) (lf 1071933685316304908) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 31337759301653) (lf 918823944650850332) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124061) (lf 7379409283991684235292) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 2105364) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 107756703219732) (lf 3522833) (lf 3522833))) (node (node (lf 52231030431771) (lf 981879287706239020) (lf 52231030431771) (lf 52231030431771)) (node (lf 1597507) (lf 8043699237328807100446) (lf 1597507) (lf 1597507)) (node (lf 132506789159081) (lf 14093918290) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 134150485868566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 1107994367903711270) (lf 40133852274697)) (node (lf 3154436111) (lf 981894680869027912) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 9372026952319524274228) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135041812513849524) (lf 8560181037701221892104) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 927837191354310794) (lf 702645109250031640) (lf 1108019656939978868) (lf 927837191354310794)) (node (lf 135252279746710) (lf 963853888912556048) (lf 135252279746710) (lf 135252279746710)) (node (lf 1761367) (lf 9298276025712291807322) (lf 1761367) (lf 1761367)) (node (lf 140204310388927) (lf 78067876003854) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738724379) (lf 810734798842003486) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 7527055294175667142684) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1157560354231730198) (lf 16980353237) (lf 16980353237)) (node (lf 3490073) (lf 13153894420) (lf 3490073) (lf 3490073))) (node (node (lf 855771900802154638) (lf 981891932828155950) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 117111747289221) (lf 9371765736944066543656) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980517037) (lf 1157560358258262098) (lf 16980517037) (lf 16980517037)) (node (lf 3440973) (lf 1107970178647638042) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1812045835) (lf 3359103) (lf 108864805060676) (lf 1812045835)) (node (lf 3288719377) (lf 1144026466477916236) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 7600959380553625829434) (lf 7583965257) (lf 7583965257)) (node (lf 135805995245751) (lf 1098953084057321480) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29139004497941) (lf 900809545872900120) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 963857187447488528) (lf 12416639129) (lf 12416639129)) (node (lf 118211594469526) (lf 10805641224) (lf 118211594469526) (lf 118211594469526)) (node (lf 3195139) (lf 9076680867865308987406) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776331) (lf 1134993975838007326) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325179) (lf 9150422815860589019164) (lf 17114325179) (lf 17114325179)) (node (lf 778333) (lf 134151224066084) (lf 778333) (lf 778333)) (node (lf 3260709) (lf 1099005860212703252) (lf 3260709) (lf 3260709))) (node (node (lf 161631833489447) (lf 954862082686738484) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 9371765739143089799212) (lf 1646665) (lf 1646665)) (node (lf 13503584176538449985582) (lf 78074452492296) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3211609) (lf 945840592331096090) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9887797121271134789642) (lf 92369915805712) (lf 130855172161606) (lf 9887797121271134789642)) (node (lf 20535787572) (lf 1080981569252753494) (lf 20535787572) (lf 20535787572)) (node (lf 133605092925651) (lf 9298239979323086733370) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775554745) (lf 9395552268) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 87421443301523) (lf 734173611149213724) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228341787) (lf 6862900447727854010392) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978131) (lf 1157540562351046668) (lf 67626206978131) (lf 67626206978131)) (node (lf 3178761) (lf 9076870019049658892302) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 954855490918711336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564861) (lf 6862963501421172195358) (lf 1564861) (lf 1564861)) (node (lf 23757406274) (lf 17248583748) (lf 23757406274) (lf 23757406274)) (node (lf 3359023) (lf 1107967979624366102) (lf 3359023) (lf 3359023))) (node (node (lf 127555698294953) (lf 918834390481076278) (lf 127555698294953) (lf 127555698294953)) (node (lf 114912455614601) (lf 7896044228741662457902) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577380161132323012656) (lf 82472499068936) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3228003) (lf 1098986069003108388) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 135248118464548) (lf 1597573)) (node (lf 1417261) (lf 981886984287633466) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 9371927869829187059758) (lf 14832738501) (lf 14832738501)) (node (lf 1675405039931916340) (lf 891787497707978760) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 43433863667727) (lf 117660831105040) (lf 15972909166) (lf 43433863667727)) (node (lf 4228309015) (lf 1144050655733727352) (lf 4228309015) (lf 4228309015)) (node (lf 102762974726248130400632900) (lf 9372062994310682837068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 114852675792889672658288700) (lf 9529622542) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210760) (lf 981874339434151964) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 7895918118056491204636) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 134148203487252) (lf 6241869853) (lf 6241869853)) (node (lf 3293461) (lf 127550328438804) (lf 3293461) (lf 3293461))) (node (node (lf 86441664234464075638292494) (lf 810743594935025710) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1614019) (lf 9371927861033094037534) (lf 1614019) (lf 1614019)) (node (lf 131957033337000) (lf 15973228654) (lf 131957033337000) (lf 131957033337000)) (node (lf 3293509) (lf 945838393307840534) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188989886728962057) (lf 3187075) (lf 15972810790) (lf 1188989886728962057)) (node (lf 91277957943850287122137102) (lf 1117002666804314179) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114363102445710) (lf 9297996782744185028662) (lf 114363102445710) (lf 114363102445710)) (node (lf 69827109511223) (lf 130851011411976) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 26939175854089) (lf 756688304778575896) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655861) (lf 783712100156669968) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 9372081028500401651824) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708850118846) (lf 1071934784022020110) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 50031738707979) (lf 878304192522305566) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341807) (lf 6862999529118679597084) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 10335035418) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 1071965570347876372) (lf 3391773) (lf 3391773))) (node (node (lf 270361) (lf 1135002774548742190) (lf 270361) (lf 270361)) (node (lf 954873085387358340) (lf 8043681228427855724584) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 138554573144236) (lf 1157560359734657128) (lf 138554573144236) (lf 138554573144236)) (node (lf 3440975) (lf 9002893898167406329882) (lf 3440975) (lf 3440975)))) (node (node (node (lf 221195) (lf 3506559) (lf 127556503011396) (lf 221195)) (node (lf 3288670225) (lf 1080977171206242382) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 9371846811632964010042) (lf 14027448521) (lf 14027448521)) (node (lf 1117028513516011702) (lf 8559928838321111941132) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1243039678521868309) (lf 954852741401444376) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622837) (lf 927836086473162768) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 1098966828892192776) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 8781541969884674048014) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 783718698635870248) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819226783) (lf 8043699236229295472668) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 1318950) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 693636808403271702) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174565) (lf 963877534721294388) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 9372026947921477763116) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735727) (lf 74769206771720) (lf 140203907735727) (lf 140203907735727)) (node (lf 3440987) (lf 107756703236132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 95118293049477) (lf 95668450738192) (lf 9076743949046417866822) (lf 95118293049477)) (node (lf 4094074901) (lf 1135024764781297750) (lf 4094074901) (lf 4094074901)) (node (lf 133605361377491) (lf 9372080998813587701818) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315186360) (lf 108861046964236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 118208171548823) (lf 774708756574732316) (lf 118208171548823) (lf 118208171548823)) (node (lf 1007675) (lf 9371765728147973521432) (lf 1007675) (lf 1007675)) (node (lf 67626341195803) (lf 88520082276364) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326217) (lf 10066509844) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 1080956277062393896) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105535) (lf 6863008537417445982238) (lf 2105535) (lf 2105535)) (node (lf 1990851) (lf 1157559257807093828) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 945838390623125526) (lf 3227955) (lf 3227955))) (node (node (lf 1044936280432255112) (lf 963870386754863158) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128106595131529) (lf 7600959373956556062766) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194321) (lf 675614719083724808) (lf 16175194321) (lf 16175194321)) (node (lf 3178857) (lf 1098987168514752548) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335443) (lf 3211639) (lf 1044942872669356070) (lf 1335443)) (node (lf 3020201997) (lf 1116994973108994106) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989720716) (lf 9298276001523035996206) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 134706483601589) (lf 1107960283042988040) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96217938911371) (lf 131948912074768) (lf 1044950570459005010) (lf 96217938911371)) (node (lf 7986405399) (lf 702645106632753168) (lf 7986405399) (lf 7986405399)) (node (lf 134705007206611) (lf 9372026966613175435342) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664395965) (lf 675618011981463566) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101165808427158) (lf 1116982328255512604) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685107381) (lf 9297870667660967264284) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 82465788272662) (lf 8389369933) (lf 8389369933)) (node (lf 3227927) (lf 108856349081620) (lf 3227927) (lf 3227927))) (node (node (lf 87421577519247) (lf 918829992434565166) (lf 87421577519247) (lf 87421577519247)) (node (lf 46734412161093) (lf 8043564134837543878696) (lf 46734412161093) (lf 46734412161093)) (node (lf 8255299691) (lf 17248993398) (lf 8255299691) (lf 8255299691)) (node (lf 3293511) (lf 1071939182874443798) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261243017) (lf 3309947) (lf 1098993765584617510) (lf 110512261243017)) (node (lf 130854635831471) (lf 954875282128011340) (lf 130854635831471) (lf 130854635831471)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 1684412239320891446) (lf 8560235080896750436360) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907356971112272592904) (lf 783709902542848024) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825639465) (lf 756691601501437968) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 141303619682337) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056889) (lf 1044913185855160334) (lf 1056889) (lf 1056889))) (node (node (lf 87421711769747) (lf 954849988058832926) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309023) (lf 8043600157037493141532) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 1157560354500165658) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 15570108436) (lf 3359007) (lf 3359007))) (node (node (lf 1319065) (lf 837768497676632116) (lf 1319065) (lf 1319065)) (node (lf 1468216364308684866) (lf 9298140890235679752232) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1957999) (lf 141303619731572) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 891797396802551834) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1155085) (lf 98966985793588) (lf 13154336836) (lf 1155085)) (node (lf 11879702697) (lf 981901277938794580) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 8855364999165921312826) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393833) (lf 9395404812) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30238650343447) (lf 981868287690825752) (lf 30238650343447) (lf 30238650343447)) (node (lf 9150418326558640242840) (lf 927853678659469328) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385289) (lf 88519813840904) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 127552879132686) (lf 3326211) (lf 3326211))) (node (node (lf 8043618172539877081226) (lf 819747502097350696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516145) (lf 8043744272225569259548) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 141303216980006) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506473) (lf 9076491721079005593622) (lf 3506473) (lf 3506473))) (node (node (lf 26940786647049) (lf 1080962877555081268) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877828) (lf 7379517380278345973806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773255855) (lf 1044909887320129544) (lf 140203773255855) (lf 140203773255855)) (node (lf 3408225) (lf 130849265991716) (lf 3408225) (lf 3408225)))) (node (node (node (lf 774704907278172292) (lf 100060054863888) (lf 1107994368172539974) (lf 774704907278172292)) (node (lf 7852171285) (lf 1080983770423492698) (lf 7852171285) (lf 7852171285)) (node (lf 8043744303020015894674) (lf 9150539933640156676168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827377979451) (lf 115458116829196) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782210711) (lf 810737553593761820) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752224443) (lf 9372026936926361485336) (lf 12752224443) (lf 12752224443)) (node (lf 104576584825608357357961242) (lf 17248141326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 82471559544852) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615939724) (lf 783720904101576748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 7822257243650597011486) (lf 2105533) (lf 2105533)) (node (lf 66528037642313) (lf 13288128545) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 107762206408726) (lf 3359031) (lf 3359031))) (node (node (lf 3959791627) (lf 1080963977066709046) (lf 3959791627) (lf 3959791627)) (node (lf 1044945627757707400) (lf 9371846805035894243374) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145169) (lf 693629117593239560) (lf 16175145169) (lf 16175145169)) (node (lf 3342697) (lf 15570108452) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 13221568645) (lf 3342711) (lf 13288128550) (lf 13221568645)) (node (lf 103365905588364) (lf 918844286085726280) (lf 103365905588364) (lf 103365905588364)) (node (lf 12322848423588720590862) (lf 7822257255745224917044) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104664330421) (lf 8781532959386884407304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95668115988618) (lf 138546787147792) (lf 1108013059870212200) (lf 95668115988618)) (node (lf 135802505322647) (lf 783709901133381648) (lf 135802505322647) (lf 135802505322647)) (node (lf 120960574963908) (lf 9372026971011221946454) (lf 120960574963908) (lf 120960574963908)) (node (lf 69827243729007) (lf 8781325797102559870990) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 17044376608779) (lf 756694358199435294) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685058221) (lf 6862963500321660567580) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 1157540563022135318) (lf 14832853197) (lf 14832853197)) (node (lf 3375385) (lf 130849265991700) (lf 3375385) (lf 3375385))) (node (node (lf 7010483411371519295630) (lf 954858784151855150) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463857246274) (lf 9371729708147047514152) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 16175161549) (lf 2105466) (lf 16175161549) (lf 16175161549)) (node (lf 3457353) (lf 945840589646364698) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900812294652502148) (lf 3441021) (lf 1108013059601661990) (lf 900812294652502148)) (node (lf 130854635823246) (lf 1117004868713644108) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436465169) (lf 9150666024534118629430) (lf 5436465169) (lf 5436465169)) (node (lf 136905775538359) (lf 1044909888528777224) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10403111059) (lf 819744752580083736) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 837756396002066448) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 141296371138568) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105593) (lf 78073513164814) (lf 2105593) (lf 2105593))) (node (node (lf 102814874558611) (lf 981891931754414110) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341855) (lf 7600896313666168111132) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 1318948) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 999444) (lf 3522847) (lf 3522847))) (node (node (lf 160532187643941) (lf 918833285130903604) (lf 160532187643941) (lf 160532187643941)) (node (lf 963883583378350274) (lf 7527055302971760164908) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 62129856700463) (lf 5534662808028219293704) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391829) (lf 134150754304026) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217707533) (lf 89620666875920) (lf 9076870048736472842308) (lf 42334217707533)) (node (lf 16174686377) (lf 1117009263874179139) (lf 16174686377) (lf 16174686377)) (node (lf 1522263958689046594) (lf 8855419042361449857082) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 113643749955258445950812216) (lf 693631316616495116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252030385236410391) (lf 1116976278525206552) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8254890043) (lf 5829873772398985314328) (lf 8254890043) (lf 8254890043)) (node (lf 5973286937) (lf 141296639574028) (lf 5973286937) (lf 5973286937)) (node (lf 3482023) (lf 9530458126) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069845) (lf 918826693899681832) (lf 51129237069845) (lf 51129237069845)) (node (lf 466993) (lf 9371927859933582409756) (lf 466993) (lf 466993)) (node (lf 2105553) (lf 1157533969039278148) (lf 2105553) (lf 2105553)) (node (lf 3244331) (lf 10066624534) (lf 3244331) (lf 3244331))) (node (node (lf 89464347826477860678565896) (lf 1144013272338382900) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455614661) (lf 8855256906177794457646) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144046262788145326) (lf 675614713312362504) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3514795) (lf 891820483057057828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7527046286980775231620) (lf 112161125400592) (lf 135254024044626) (lf 7527046286980775231620)) (node (lf 134153036562613) (lf 1135026963804553306) (lf 134153036562613) (lf 134153036562613)) (node (lf 1744981) (lf 9298140907827865796680) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 135249326424076) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419859607) (lf 837755297094647836) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12752216218) (lf 6420178592157042720796) (lf 12752216218) (lf 12752216218)) (node (lf 120960977617050) (lf 141297310679060) (lf 120960977617050) (lf 120960977617050)) (node (lf 3408145) (lf 945840589646282772) (lf 3408145) (lf 3408145))) (node (node (lf 34636696870935) (lf 918828892922937388) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 9150422816960100646942) (lf 1450145) (lf 1450145)) (node (lf 1621357445551554600) (lf 1157552660871446598) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440961) (lf 891795197779296278) (lf 3440961) (lf 3440961))) (node (node (lf 7181131823) (lf 1144014371850010678) (lf 7181131823) (lf 7181131823)) (node (lf 1495245659191222340) (lf 9371873826633658515502) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 16443662547) (lf 9127100424) (lf 16443662547) (lf 16443662547)) (node (lf 3375473) (lf 999460) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 1138821) (lf 3506545) (lf 127551536955428) (lf 1138821)) (node (lf 1342130966160048138) (lf 927843788759089210) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14027432133) (lf 8855419035764380090414) (lf 14027432133) (lf 14027432133)) (node (lf 68727597867061) (lf 1107960283042971656) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43433863553039) (lf 116561319460880) (lf 15570255976) (lf 43433863553039)) (node (lf 1499191) (lf 1144046259834699888) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 9372081006510169096264) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 1098955283080577036) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 918820090991370268) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107771) (lf 7526983236581629083676) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 115454224113684) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 108856349065236) (lf 3178773) (lf 3178773))) (node (node (lf 34636696838159) (lf 1116987276527599660) (lf 34636696838159) (lf 34636696838159)) (node (lf 565315) (lf 8855419026968287068190) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 17248698450) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 135249997512726) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 108859839004710) (lf 40134926016521)) (node (lf 7449468967) (lf 981894675969933379) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967695) (lf 9372080995515052818484) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135043461982617780) (lf 891787501197901832) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 9346855575561) (lf 734173610880778264) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287310998) (lf 981868287690473488) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106587207) (lf 9372063002007264231514) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754603131118) (lf 882783596853886990) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 32437673615371) (lf 819744752982736926) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091037) (lf 7600842270470639566876) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 88520753365014) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 1098986069003108372) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 1080959579020197934) (lf 1318945) (lf 1318945)) (node (lf 954875284611965122) (lf 8043618178033072422952) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16174915757) (lf 115456908869665) (lf 16174915757) (lf 16174915757)) (node (lf 3457357) (lf 84670582931482) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106507) (lf 3383707) (lf 8560181070686570725444) (lf 106507)) (node (lf 7583703087) (lf 1144026463994478659) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 8043681238323460374586) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 1107960283312078856) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190542357) (lf 918817891968114712) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 981871586225405968) (lf 16711622839) (lf 16711622839)) (node (lf 135254360342678) (lf 1157540562082611208) (lf 135254360342678) (lf 135254360342678)) (node (lf 3219847) (lf 882783600478027790) (lf 3219847) (lf 3219847))) (node (node (lf 120407194820747) (lf 774711505823563816) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819292335) (lf 9297996768450533867548) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 141303619682340) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 127551536955412) (lf 3309861) (lf 3309861))) (node (node (lf 161631833538599) (lf 954870335466537012) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535120453701) (lf 8043618180232095678508) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735787) (lf 8559928836122088685576) (lf 140203907735787) (lf 140203907735787)) (node (lf 3293529) (lf 1044919784133427226) (lf 3293529) (lf 3293529)))) (node (node (node (lf 95118293049483) (lf 92363473354768) (lf 134153707094086) (lf 95118293049483)) (node (lf 20535787574) (lf 1080981571400237142) (lf 20535787574) (lf 20535787574)) (node (lf 118211795902611) (lf 9372026955618059157562) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641238713) (lf 107761535320076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100615582834835) (lf 711654507528044572) (lf 100615582834835) (lf 100615582834835)) (node (lf 8254906427) (lf 7895918115857467949080) (lf 8254906427) (lf 8254906427)) (node (lf 67626206978075) (lf 1157552656979132428) (lf 67626206978075) (lf 67626206978075)) (node (lf 3211529) (lf 1071934784827932686) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 963862690173468712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 8043555122140730982430) (lf 1564857) (lf 1564857)) (node (lf 1990891) (lf 945863679390810145) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 82471559659542) (lf 3522863) (lf 3522863))) (node (node (lf 127555161366664) (lf 927841589735833654) (lf 127555161366664) (lf 127555161366664)) (node (lf 128106595147913) (lf 8043618181331607306286) (lf 128106595147913) (lf 128106595147913)) (node (lf 111225898279995991730552880) (lf 8559964864919107715080) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3260771) (lf 13288128548) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 891820483057057830) (lf 1204363)) (node (lf 3288703013) (lf 981886979388497978) (lf 3288703013) (lf 3288703013)) (node (lf 121509793800333) (lf 9150666020136072118318) (lf 121509793800333) (lf 121509793800333)) (node (lf 1675407238955171892) (lf 9127116808) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 9961593097067841052682) (lf 119852807774224) (lf 135256305746036) (lf 9961593097067841052682)) (node (lf 7986470967) (lf 1144050653250650179) (lf 7986470967) (lf 7986470967)) (node (lf 102762089264516544363790356) (lf 9372081008709192351820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14020102025499227422780) (lf 1098956382188765198) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84628054252200188107194376) (lf 981870486714081308) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 8043492070646436053020) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 134149076582420) (lf 6241820749) (lf 6241820749)) (node (lf 3326229) (lf 134148203511828) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614550798358) (lf 819750800632234030) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 9372026940224896368670) (lf 1630403) (lf 1630403)) (node (lf 136355079848104) (lf 17248927854) (lf 136355079848104) (lf 136355079848104)) (node (lf 3342661) (lf 8781695096670051434518) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 16375513126) (lf 92919001325701)) (node (lf 131403519221903) (lf 1135017068199903304) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855844044942) (lf 9371783759039157452854) (lf 130855844044942) (lf 130855844044942)) (node (lf 66528440148023) (lf 134149546344456) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44531361898505) (lf 774708756306296856) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655849) (lf 837755296490422288) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003799) (lf 9372081032898448162936) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105473) (lf 882783596853903374) (lf 2105473) (lf 2105473))) (node (node (lf 10404224882845128286218) (lf 900809546275553310) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341791) (lf 8043591149838238384156) (lf 4228341791) (lf 4228341791)) (node (lf 9298154428528259072156) (lf 10805788698) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3440925) (lf 1098987168514752532) (lf 3440925) (lf 3440925))) (node (node (lf 270353) (lf 1144009973803499566) (lf 270353) (lf 270353)) (node (lf 954875284410613892) (lf 9371846801737359360040) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957100478636) (lf 141302814425192) (lf 131957100478636) (lf 131957100478636)) (node (lf 3457359) (lf 882790197547794458) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597722763) (lf 3539327) (lf 130855037943876) (lf 9597722763)) (node (lf 7583703081) (lf 1117005965339246659) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 8043699252721969889338) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371592886) (lf 8781289767206029213708) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1243039680132481045) (lf 954846689523949592) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416524441) (lf 918829986595848208) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 1157559253780561928) (lf 5973401673) (lf 5973401673)) (node (lf 3285391) (lf 9076689875064563744782) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539944263826) (lf 878297596123529256) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325167) (lf 9371864809538799108124) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 2105382) (lf 761937) (lf 761937)) (node (lf 3260711) (lf 693636808537489430) (lf 3260711) (lf 3260711))) (node (node (lf 22542605918217) (lf 981883685752750132) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 9372080991117006307372) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507191861423) (lf 74769340989448) (lf 132507191861423) (lf 132507191861423)) (node (lf 3539291) (lf 108856349081636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112710479093893) (lf 98966985670672) (lf 8781695123058330501190) (lf 112710479093893)) (node (lf 7852236853) (lf 1144031964036055126) (lf 7852236853) (lf 7852236853)) (node (lf 120410953375891) (lf 9371864833728054919240) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410180968632) (lf 8560181039900245147660) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 118209782161559) (lf 774704902311346204) (lf 118209782161559) (lf 118209782161559)) (node (lf 8254873627) (lf 8043618169236979400728) (lf 8254873627) (lf 8254873627)) (node (lf 67626072694811) (lf 141296773791758) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195149) (lf 945838390622994452) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413228684) (lf 1116985077504344104) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548473) (lf 7379535385880762466334) (lf 1548473) (lf 1548473)) (node (lf 1990819) (lf 1157560357318737988) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 1044917583901671446) (lf 3277107) (lf 3277107))) (node (node (lf 3959808045) (lf 963877534855512118) (lf 3959808045) (lf 3959808045)) (node (lf 128107132035209) (lf 8855337970971087274030) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194289) (lf 7305604282303086018568) (lf 16175194289) (lf 16175194289)) (node (lf 3211625) (lf 1107994367903711268) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1071964470836232230) (lf 1597587)) (node (lf 4094009357) (lf 1116994970222878778) (lf 4094009357) (lf 4094009357)) (node (lf 1695823) (lf 9372062977818008420398) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 74774978281480) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113810124955787) (lf 136350381572112) (lf 9076870056433054236754) (lf 113810124955787)) (node (lf 65424633159703) (lf 711652306021711888) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 9372081009808703979598) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980353213) (lf 7231799294908138962958) (lf 16980353213) (lf 16980353213))) (node (node (lf 828750302635278472) (lf 1134996726765027356) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107373) (lf 9371657643955939688476) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 141297310810134) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 311316) (lf 3277079) (lf 3277079))) (node (node (lf 105014032031895) (lf 927837191689322542) (lf 105014032031895) (lf 105014032031895)) (node (lf 11953868503918762827842) (lf 8855220874082240544808) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 909419) (lf 999457) (lf 909419) (lf 909419)) (node (lf 3342663) (lf 1107967979893473302) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92369178402948) (lf 3375485) (lf 1108000964973576230) (lf 92369178402948)) (node (lf 130853696299150) (lf 981896879892283468) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465229) (lf 8855392018564662329398) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537855774774) (lf 945830696726446088) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849072140) (lf 878297595049787416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 774706000279355408) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 134151224172660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056881) (lf 1071934784022036494) (lf 1056881) (lf 1056881))) (node (node (lf 87421711769739) (lf 963859941058854942) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341879) (lf 9371765730346996776988) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 141297579933722) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 15972810772) (lf 3408159) (lf 3408159))) (node (node (lf 29140078370853) (lf 900818892459933748) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762355195970) (lf 9371927866530652176424) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 69826572574827) (lf 141303753949302) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293523) (lf 115459056353306) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42334217674763) (lf 89620398407696) (lf 8781695121958818873412) (lf 42334217674763)) (node (lf 16174686383) (lf 981901280086278228) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823360118984) (lf 9298086856935755857978) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 66528440393817) (lf 82472767504396) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 47830836387863) (lf 981891931351760920) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 1144026463994478608) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 725157614727577612) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 130851414065166) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 837761900606865448) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 8855419025868775440412) (lf 499769) (lf 499769)) (node (lf 1810641) (lf 141303619682342) (lf 1810641) (lf 1810641)) (node (lf 3522857) (lf 693636814174634006) (lf 3522857) (lf 3522857))) (node (node (lf 57727112224777) (lf 1116991674574110772) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 7600878309163263246382) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1144046262788374734) (lf 1098953083653881864) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3440993) (lf 134148203528228) (lf 3440993) (lf 3440993)))) (node (node (node (lf 918820095354028164) (lf 102265520603152) (lf 127557442535506) (lf 918820095354028164)) (node (lf 33538661720085) (lf 1117012565295038554) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929188018558074372242) (lf 8043744296414825070664) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727731871803) (lf 127552744914956) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 819742003801809042) (lf 810733699330375708) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 104466222637210) (lf 9372080980121890029592) (lf 104466222637210) (lf 104466222637210)) (node (lf 12765696389844770185242) (lf 1157552657113350158) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3244303) (lf 84664945688596) (lf 3244303) (lf 3244303))) (node (node (lf 990895282853224588) (lf 810742501865848876) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 7896044219945569435678) (lf 1515697) (lf 1515697)) (node (lf 66528037642281) (lf 13288874054) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 882787998524538902) (lf 3350935) (lf 3350935))) (node (node (lf 7181131821) (lf 1116992774085738550) (lf 7181131821) (lf 7181131821)) (node (lf 1044949476249747592) (lf 9371864819434403758126) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16174948529) (lf 74769341120520) (lf 16174948529) (lf 16174948529)) (node (lf 3211631) (lf 15972810788) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 13221601413) (lf 3375481) (lf 945864778902454310) (lf 13221601413)) (node (lf 1433647) (lf 918844280247222339) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407095822) (lf 8043618184630142189620) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1135043461982863572) (lf 9076680864566774104072) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 113260302033034) (lf 139648916504592) (lf 9076897093423981297774) (lf 113260302033034)) (node (lf 104465954168982) (lf 810731499300257808) (lf 104465954168982) (lf 104465954168982)) (node (lf 134155184283858) (lf 9372081014206750490710) (lf 134155184283858) (lf 134155184283858)) (node (lf 115457138711704186634616894) (lf 84671925010446) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 774708756708950046) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 8043555121041219354652) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 1157552657650221078) (lf 16980353243) (lf 16980353243)) (node (lf 3408153) (lf 134148203528212) (lf 3408153) (lf 3408153))) (node (node (lf 720663361889681550) (lf 954870335063883822) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 117111747322053) (lf 7379517376979811090472) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980467885) (lf 1157552661676752978) (lf 16980467885) (lf 16980467885)) (node (lf 3490121) (lf 84670582915098) (lf 3490121) (lf 3490121)))) (node (node (node (lf 109962438312073) (lf 3473789) (lf 127551536955430) (lf 109962438312073)) (node (lf 1450033) (lf 1117004865827602499) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 9372026953419035902006) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672215) (lf 9076870015751124008968) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14161207443) (lf 837759151089598488) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 900806791724777488) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 725162012505718792) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105585) (lf 7305793436785970806798) (lf 2105585) (lf 2105585))) (node (node (lf 120407060603027) (lf 1080953531370700830) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 7822257242551085383708) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 2105380) (lf 8523604047) (lf 8523604047)) (node (lf 3178789) (lf 1044950569250865172) (lf 3178789) (lf 3178789))) (node (node (lf 160532187676709) (lf 927840490224205876) (lf 160532187676709) (lf 160532187676709)) (node (lf 113263121064130) (lf 7600842279266732589100) (lf 113263121064130) (lf 113263121064130)) (node (lf 69826438324303) (lf 639585916293333000) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424597) (lf 135250265948186) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42334217805837) (lf 85766403489808) (lf 1071964471641882692) (lf 42334217805837)) (node (lf 3959873589) (lf 1135023665269669972) (lf 3959873589) (lf 3959873589)) (node (lf 1522266157712302146) (lf 9150566947541339553850) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 113643749955258445145505848) (lf 9395535884) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1252047977422454807) (lf 1134996726496591896) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124059) (lf 6862891440528599253016) (lf 4094124059) (lf 4094124059)) (node (lf 8120901657) (lf 1157507577001721868) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 8781695092272004923406) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025421) (lf 918826688061136936) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056825) (lf 9372026939125384740892) (lf 1056825) (lf 1056825)) (node (lf 1712289) (lf 13153894433) (lf 1712289) (lf 1712289)) (node (lf 3260715) (lf 945838390623109142) (lf 3260715) (lf 3260715))) (node (node (lf 128104984289417) (lf 1144013269854871604) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 9150404811357684154414) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696787118) (lf 675614713446580232) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3539297) (lf 13153894436) (lf 3539297) (lf 3539297)))) (node (node (node (lf 918828892453707908) (lf 112155286855696) (lf 14093860946) (lf 918828892453707908)) (node (lf 134153036562613) (lf 1117024659922944112) (lf 134153036562613) (lf 134153036562613)) (node (lf 48933972369477) (lf 9371927884122838220872) (lf 48933972369477) (lf 48933972369477)) (node (lf 67627146502203) (lf 9396240396) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 963870386419851410) (lf 878304192388087836) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548349) (lf 6641539521041959993372) (lf 1548349) (lf 1548349)) (node (lf 120960977617050) (lf 17247272980) (lf 120960977617050) (lf 120960977617050)) (node (lf 3440913) (lf 1071941381091704852) (lf 3440913) (lf 3440913))) (node (node (lf 52228882915351) (lf 918828887084392492) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 9297996769550045495326) (lf 2105521) (lf 2105521)) (node (lf 1621361843598065704) (lf 1157559257941311558) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473729) (lf 115458787917846) (lf 3473729) (lf 3473729))) (node (node (lf 7181033483) (lf 1144014369366499382) (lf 7181033483) (lf 7181033483)) (node (lf 12249052440094493409292) (lf 9150539919346505515054) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577880275) (lf 945830694041714696) (lf 16577880275) (lf 16577880275)) (node (lf 3408241) (lf 1098993765584617508) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 1204357) (lf 3539313) (lf 1108016358136594468) (lf 1204357)) (node (lf 1342130966965354506) (lf 954865386523361338) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 114912724033677) (lf 9150566940944269787182) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528305913909) (lf 74774978265096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 25840603750411) (lf 117658683621392) (lf 134156391448686) (lf 25840603750411)) (node (lf 3825655847) (lf 1135043456478969976) (lf 3825655847) (lf 3825655847)) (node (lf 64327672045589) (lf 9371873843126332932172) (lf 64327672045589) (lf 64327672045589)) (node (lf 14020102025499227619420) (lf 675618010907705358) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84626873552489231146975240) (lf 927827290380328988) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094074925) (lf 7600770212876601507868) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 141301337702420) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 294932) (lf 3195157) (lf 3195157))) (node (node (lf 52228882882575) (lf 1135001675037114412) (lf 52228882882575) (lf 52228882882575)) (node (lf 581699) (lf 9150566932148176764958) (lf 581699) (lf 581699)) (node (lf 136355549880520) (lf 15570575464) (lf 136355549880520) (lf 136355549880520)) (node (lf 3195205) (lf 10067329046) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 14093533222) (lf 40134926082057)) (node (lf 7449468943) (lf 1080973872671359048) (lf 7449468943) (lf 7449468943)) (node (lf 131405532684431) (lf 8043618185729653817398) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 115457848393736) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854093) (lf 711652308504789016) (lf 26939175854093) (lf 26939175854093)) (node (lf 135252682399894) (lf 1134990677302771728) (lf 135252682399894) (lf 135252682399894)) (node (lf 65427317907539) (lf 9372081016405773746266) (lf 65427317907539) (lf 65427317907539)) (node (lf 140754603131070) (lf 9529753614) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 50029859659787) (lf 837759151492251678) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564735) (lf 8043564128240474112028) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 141297311498262) (lf 16980353229) (lf 16980353229)) (node (lf 3293467) (lf 13288128532) (lf 3293467) (lf 3293467))) (node (node (lf 270367) (lf 1116988376039227438) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 9297996775047603634216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980222125) (lf 141301338030162) (lf 16980222125) (lf 16980222125)) (node (lf 3490125) (lf 107762474844186) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1812062219) (lf 3441023) (lf 891820486546735172) (lf 1812062219)) (node (lf 3288702993) (lf 1144026468625399884) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 8855337977568157040698) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371822294) (lf 7231763265011608305676) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 46732801155093) (lf 927831143637172248) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 1134993975837704208) (lf 12416622761) (lf 12416622761)) (node (lf 135254360244374) (lf 1157552656710696968) (lf 135254360244374) (lf 135254360244374)) (node (lf 3227907) (lf 108861181181966) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868939) (lf 774711499381112872) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819292319) (lf 9371783744745506291740) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 8187576353) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 134148606820372) (lf 3326245) (lf 3326245))) (node (node (lf 1384489) (lf 963869287243235380) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 8855364991469339918380) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090831) (lf 8781289765007005958152) (lf 132507192090831) (lf 132507192090831)) (node (lf 3359067) (lf 9076870025646728658970) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112710479093899) (lf 94568939094032) (lf 135253218738246) (lf 112710479093899)) (node (lf 1482805) (lf 1117010366271782998) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 9298276008120105762874) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410315284712) (lf 7748515293456293724172) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118207768879251) (lf 878288799225069596) (lf 118207768879251) (lf 118207768879251)) (node (lf 67624193450011) (lf 7895981166252251250712) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195859) (lf 1098966829160628236) (lf 67626341195859) (lf 67626341195859)) (node (lf 3227913) (lf 82465922400276) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 963862685005930536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564849) (lf 6862972508620426952734) (lf 1564849) (lf 1564849)) (node (lf 1925315) (lf 1157552660737228868) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 891795194289373206) (lf 3162419) (lf 3162419))) (node (node (lf 127555698237576) (lf 954863187500105782) (lf 127555698237576) (lf 127555698237576)) (node (lf 128107132035269) (lf 8855274920576303972398) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577380161131920359472) (lf 8781325793804024987656) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3309923) (lf 1044943972181000228) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335435) (lf 3342709) (lf 13153894438) (lf 1335435)) (node (lf 3288702989) (lf 981891933633462330) (lf 3288702989) (lf 3288702989)) (node (lf 13758931085) (lf 9298239972726016966702) (lf 13758931085) (lf 13758931085)) (node (lf 139104664576213) (lf 1044909887320277000) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9961593105863934074890) (lf 119859854393360) (lf 16375562356) (lf 9961593105863934074890)) (node (lf 3691307031) (lf 1144052854756982908) (lf 3691307031) (lf 3691307031)) (node (lf 102762974726248130400518164) (lf 9298140911126400680014) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020102025498824769596) (lf 1107963581577723918) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 101715094462601) (lf 981891931620196380) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 8855148809891132719132) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 141303619682324) (lf 8389369941) (lf 8389369941)) (node (lf 3162391) (lf 8187576340) (lf 3162391) (lf 3162391))) (node (node (lf 86441664369572614550798350) (lf 837765199141748782) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 9372080983420424912926) (lf 1728707) (lf 1728707)) (node (lf 1117024664621220008) (lf 17248977012) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3211591) (lf 1044917585110171670) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187370117) (lf 3244411) (lf 16509747238) (lf 110511187370117)) (node (lf 131404458745999) (lf 1144024267454660680) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416623758) (lf 8855337975369133785142) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826975031351) (lf 135249057988616) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44531361882121) (lf 878296495538143256) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 927827290380009488) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907479) (lf 88519813898248) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056895) (lf 891790796242862094) (lf 1056895) (lf 1056895))) (node (node (lf 10404369013426366930954) (lf 918823944785068062) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341883) (lf 9371756723147742019612) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 17248239642) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 108859839004692) (lf 3473693) (lf 3473693))) (node (node (lf 1319071) (lf 819754099167117364) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 9371864816135868874792) (lf 1630279) (lf 1630279)) (node (lf 138554170245292) (lf 1157559260625666158) (lf 138554170245292) (lf 138554170245292)) (node (lf 3162451) (lf 108861986488346) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10403029131) (lf 89620398759960) (lf 134153572876356) (lf 10403029131)) (node (lf 7583703057) (lf 1144027565989544014) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 9371864826031473524794) (lf 14027432137) (lf 14027432137)) (node (lf 1144050111280234678) (lf 76968230027276) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1243039680132513813) (lf 963859940656201752) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622825) (lf 963872580610506768) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 1107974028146950152) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 891790799732785166) (lf 3293443) (lf 3293443))) (node (node (lf 8043618172539944263818) (lf 810740302842593320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 8043708243428550230044) (lf 17114325151) (lf 17114325151)) (node (lf 761889) (lf 141301337702438) (lf 761889) (lf 761889)) (node (lf 3309863) (lf 84672461881366) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241189) (lf 981883680853614644) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 7822230230848925761582) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773485263) (lf 882780298318872584) (lf 140203773485263) (lf 140203773485263)) (node (lf 3318163) (lf 311332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552835717) (lf 98960543219728) (lf 9076843028238220197958) (lf 112711552835717)) (node (lf 3557072917) (lf 1144031966183538774) (lf 3557072917) (lf 3557072917)) (node (lf 133605092909203) (lf 8855365006862502707272) (lf 133605092909203) (lf 133605092909203)) (node (lf 69827377979499) (lf 9076689873965052117004) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 100615985488019) (lf 783715955829489692) (lf 100615985488019) (lf 100615985488019)) (node (lf 8254873627) (lf 9371864807339775852568) (lf 8254873627) (lf 8254873627)) (node (lf 12765696389844770185298) (lf 1157507577135939598) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3244301) (lf 1071939182068416532) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 1134999476013858856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1548465) (lf 7527109338470707314718) (lf 1548465) (lf 1548465)) (node (lf 133056612024482) (lf 107762945048644) (lf 133056612024482) (lf 133056612024482)) (node (lf 3309875) (lf 1071939182068547606) (lf 3309875) (lf 3309875))) (node (node (lf 3154485259) (lf 981884785264377910) (lf 3154485259) (lf 3154485259)) (node (lf 1044949476249747652) (lf 9150485876150976970798) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192074449) (lf 84671522357256) (lf 132507192074449) (lf 132507192074449)) (node (lf 3228009) (lf 108859839004708) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 873787397950750852) (lf 3277175) (lf 1098986069003108390) (lf 873787397950750852)) (node (lf 11879686285) (lf 1135009371618508858) (lf 11879686285) (lf 11879686285)) (node (lf 61028197523471) (lf 9372080992216517935150) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028021) (lf 107761266884616) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198697611) (lf 136347495456784) (lf 1098993765987549266) (lf 113811198697611)) (node (lf 93696104730989123407757334) (lf 756688302966505488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 9372026969911710318676) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153060609204125884) (lf 82472901722126) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 101165808427144) (lf 1134992876326379548) (lf 101165808427144) (lf 101165808427144)) (node (lf 12685107357) (lf 6862945485923151052828) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 1157533965952270358) (lf 8389369885) (lf 8389369885)) (node (lf 3293463) (lf 115454224154644) (lf 3293463) (lf 3293463))) (node (node (lf 105014032031887) (lf 927848737299611694) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459208065542299714) (lf 9150368779262130241576) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1007723) (lf 1319034) (lf 1007723) (lf 1007723)) (node (lf 3408201) (lf 882790193923653658) (lf 3408201) (lf 3408201)))) (node (node (node (lf 109961364447364) (lf 3391869) (lf 115456908869670) (lf 109961364447364)) (node (lf 1071961176731410574) (lf 981896874993221699) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 9371900852629469298742) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672243) (lf 8781695088973470040072) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 82209907429036952849072136) (lf 810737553325326360) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 783713199668314128) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 10805583994) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105599) (lf 1098956382188912654) (lf 2105599) (lf 2105599))) (node (node (lf 102815008792731) (lf 963877533244899358) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 7379535384781250838556) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 17247289380) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 16375513108) (lf 3473695) (lf 3473695))) (node (node (lf 1315079681447624741) (lf 900818886352986164) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757849154) (lf 9372026945722454507560) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 69826572574799) (lf 76974940848136) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342675) (lf 127553684439066) (lf 3342675) (lf 3342675)))) (node (node (node (lf 24740957921293) (lf 83567380201488) (lf 9076843027138708570180) (lf 24740957921293)) (node (lf 11879686313) (lf 1080980469741125716) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 9371873833230728282170) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 84671790792716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 47832447000599) (lf 1080953530968047640) (lf 47832447000599) (lf 47832447000599)) (node (lf 499771) (lf 1144046255204073488) (lf 499771) (lf 499771)) (node (lf 5973385241) (lf 1157503178955145228) (lf 5973385241) (lf 5973385241)) (node (lf 3416479) (lf 134149948997646) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 900812295390167080) (lf 15944730714125) (lf 15944730714125)) (node (lf 499761) (lf 9150566931048665137180) (lf 499761) (lf 499761)) (node (lf 2105565) (lf 141303753916454) (lf 2105565) (lf 2105565)) (node (lf 3162411) (lf 82465922514966) (lf 3162411) (lf 3162411))) (node (node (lf 57727649128457) (lf 1116991671687995444) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 7822239238048180518958) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1144046262788374702) (lf 1107960283042840584) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3473761) (lf 135247849373732) (lf 3473761) (lf 3473761)))) (node (node (node (lf 918828891447050372) (lf 102259078152208) (lf 130855977467986) (lf 918828891447050372)) (node (lf 64324987297813) (lf 1117012562409111619) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206032956583854226) (lf 9298122893429356281928) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827243630683) (lf 130851279847436) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 963857191877664914) (lf 819744752848519196) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 104466222637210) (lf 6198817663272125448220) (lf 104466222637210) (lf 104466222637210)) (node (lf 121510733439131) (lf 1157555955648282638) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293455) (lf 882790193923571732) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 819749701120606252) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 8043618172535514284062) (lf 1515681) (lf 1515681)) (node (lf 62129453998121) (lf 13288611910) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 108861718052886) (lf 3375425) (lf 3375425))) (node (node (lf 7181017099) (lf 1116992771199623222) (lf 7181017099) (lf 7181017099)) (node (lf 1044949476249731208) (lf 8043708253324154880046) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9445818464106941382832) (lf 882780298319003656) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3285391) (lf 16375513124) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1122313) (lf 3408249) (lf 1044943972181000230) (lf 1122313)) (node (lf 3288719399) (lf 954873083104755784) (lf 3288719399) (lf 3288719399)) (node (lf 100949364644900102929432590) (lf 9371864822732938641460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982863540) (lf 882780301943144456) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 113261375774858) (lf 139646432993296) (lf 1099009159150338158) (lf 113261375774858)) (node (lf 135252682408119) (lf 837753097467133968) (lf 135252682408119) (lf 135252682408119)) (node (lf 134154714497220) (lf 9298239996915272777818) (lf 134154714497220) (lf 134154714497220)) (node (lf 115457138711704186097745982) (lf 8559982882616152113166) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50029859676187) (lf 783715955963707422) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 9297933718055750565916) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 1157555956185153558) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 135247849373716) (lf 3424537) (lf 3424537))) (node (node (lf 855771900802187414) (lf 963865988708352046) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 112713432342661) (lf 8855256902879259574312) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772262573) (lf 1098993765584617505) (lf 15772262573) (lf 15772262573)) (node (lf 3375437) (lf 10335076378) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1138699) (lf 3506557) (lf 1108016358136594470) (lf 1138699)) (node (lf 3288719405) (lf 1135019267223158860) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 9372062982216054931510) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672183) (lf 1071931486293049352) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161240211) (lf 837753098071392280) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 918821190502694928) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1157507576733286408) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 107761669537806) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558603) (lf 1116979577060089886) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325103) (lf 8043618171436002656284) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 141302814277668) (lf 6375989279) (lf 6375989279)) (node (lf 3195173) (lf 115456908869652) (lf 3195173) (lf 3195173))) (node (node (lf 30239724216359) (lf 927840484519862324) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661167575234) (lf 8855220876281263800364) (lf 117661167575234) (lf 117661167575234)) (node (lf 69826438094895) (lf 639585916427550728) (lf 69826438094895) (lf 69826438094895)) (node (lf 3359063) (lf 10335764506) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9887797112474236461066) (lf 89620801110032) (lf 115462009143366) (lf 9887797112474236461066)) (node (lf 168229171806260) (lf 1144030862041055299) (lf 168229171806260) (lf 168229171806260)) (node (lf 1522266157846519874) (lf 9298140900131284402234) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 113643749955257345633878072) (lf 1098955282677268492) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1252047979033067543) (lf 1144003925751349272) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624059232283) (lf 7895909108658213191704) (lf 67624059232283) (lf 67624059232283)) (node (lf 103972048106303450790821912) (lf 10805673996) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3547567) (lf 1044913187063660558) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069837) (lf 927833893154439208) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056817) (lf 9372080982320913285148) (lf 1056817) (lf 1056817)) (node (lf 140752254009504) (lf 13154656324) (lf 140752254009504) (lf 140752254009504)) (node (lf 3309867) (lf 1044917583901655062) (lf 3309867) (lf 3309867))) (node (node (lf 128105521160329) (lf 837769597188259894) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 9297978763947629002798) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 7231799291609604079624) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 945863679390810148) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1171471) (lf 113260637044752) (lf 130857453863016) (lf 1171471)) (node (lf 16376070325) (lf 1117024657037197379) (lf 16376070325) (lf 16376070325)) (node (lf 51132995625029) (lf 9372026963314640552008) (lf 51132995625029) (lf 51132995625029)) (node (lf 13946306041455445884986) (lf 9003056020057410568204) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1253401) (lf 900809546141335580) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 6715326497336932417564) (lf 4094124085) (lf 4094124085)) (node (lf 14765744282) (lf 107756703195156) (lf 14765744282) (lf 14765744282)) (node (lf 3457297) (lf 84670582833172) (lf 3457297) (lf 3457297))) (node (node (lf 34636696870927) (lf 954857689941966892) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 9371783745845017919518) (lf 2105505) (lf 2105505)) (node (lf 136905372803273) (lf 14093533217) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 127553416003606) (lf 3506497) (lf 3506497))) (node (node (lf 7181131787) (lf 1144021519950659638) (lf 7181131787) (lf 7181131787)) (node (lf 1495239061920055308) (lf 9371900848231422787630) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 135256306770130) (lf 1044909887320260616) (lf 135256306770130) (lf 135256306770130)) (node (lf 3441009) (lf 115456908869668) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p31609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c43d98ad5035a093c22385e7100a1b7438080b500fe08dc2168bf5010a321a8cbc6db10012bbe35d86b719161af46448575049a0aec356837f06f22b5422385e70ffe1b64410865f09ba045c577518f86f20dcc8cb4c6d8d721af42d886bb0d6e322c64686ad06fe0de41b98c3f00d62d346368019022e463c5778c1f09ba0af46d091978c020a0a636c6bb0d6e322c35e8c890ae215cc8c38c6ca31f1aec35b8c8b056e1ae464686050d5a0dfc1bc8c3f00d62d3408b8da109ba2bba61fc37d06e6086a61ec6bd0d7616240198586986f1aec35b86488f37197c1ec882510061e6a597c0c7018a2cba619c3d9072212825e1c6df0ea92e8e05d801693ff0e74250475ba32e1adc35d8c3f0d7a1ae42ab85a913fe1d6c26a84d9186e30cc1ce849a966b093c22385e695d70c2c347475b93fe1af435c91970b5216ac35b855706fe0dcc3ad8aeb166a01c40ba4aeb97861adc35d8c3f0d7a30f435c8c410d5a0dfc1bc851706221a3c6d0883706b60aec15e86d717462bac3fe81170bce00cc2218c328eb71adc35d8c3f0d7231042ab86010c061d6a6d0c3110a2e197c3478d45903e30b641c883698331d143c5c7cf0f1527fe35e86b9232e16ac35b86bb187e31044fd89ff06f20dcc1b58da1228e3064302918f18592f0e8cb86b713f627fc5e18d451b4317ec2b74bc38d6e1af461e86bb187e15cc61991970d72466c2d48da1081e0e7435c86b718821aec5e18c3e9b430de41b982831b411c9636f87249b431adc35d8c3f0d72310460c86051b42155c24c8d6b186e120c687519ba336155c24d919d8d761ae41bc83732331466e35e86b9232e16a435b8c3d0d7630fc2b98c3306f20dcc1ce919984f218928cbc6bb0d720de41b985651a8a09e430f5195881e01d28c9c2eb1b5930b61798c2ca323048c33a8d34a31f0bac6d94d458d6e1aec61f86b918820de41b98283183218146a2826f1a1d1e162b1878519d320ac3ef4bc3986e180c67486b706fa0dcc6a2821b04262f0a8c6c37306d60bca881c2eb2205462e02881528f671af435c85990b511b2e00187b30fee1b2a8c4c1930295461e2ad801d00320fda371c82b0dc51e3e3a581c48ea31d443c783b4a30b0a3c890518389760f028c0c0bf00a2005a8bfc277037945f635b855e82870d040a181a0a2f71604336517984ae078258fd179060a0c0458f517996360c3c5a251778d66133c2978552a2eb454c3bd43c1871a0f020a7c44f029d45468a88166827f0dac0d0413b827e04ec00b5173809e01da8b8c1b102e145be2a9913f10861f428b5c1b122d545b61c784c2a2d7147c2af5169a2b213ea8b3c37522cb0d94118414f873a0fc20a6c14f001a05328b1c38b22be456a8b0c39d0a42104a8afc5190a360eb28aec77906c142d62b190b50409456e225855ea2b313fc23943ab87160eaa8abc04f00e5455636f87dca2a71b6441051518aa61cac41c87d28f7720e43dd47d98dba1f642a947a78fb61e9a8a7c2ab0c5e45361b0913f0eee210e42288428e2320b4388514b8b0a19b28a4c2570636086a8a3c31b04f5451618d82570701066e0d7819aa2870cf417851418fee1d7208ac1b302291bd640a86f487770e341dd46a18d5e14f4350513f8d5e1a8289ec8390e5544ee35a85e522730d8440088030ef920be40a882e8f7f21143df47a9908a1ea289bc74b03811f863f08562a26b036c899c74d0e2b1fdc38a50f98bfa43e2898d11d076544be3e78792a25b01241118208a25743943a44c738d76155c30084a1091231ca87dc04d21f51d8610585aa8dab1b543b051298d9e1d7a893c6d50ea144963a883b70f1f1b543ca46c58d8a0e1c3c783b68de720b43795123897603f2890d0f7038943ce14890f321d1447e1c386bd0d76161c2c483c3038e0ecc0e0911d8f261f3c3a746cd8eda1b3488dc6cb000530ee35e86bb0aee15e461d51198f1e20b43d846c187361afe3c286c10d7e000a88bc78510561d9a3adc49d186d1b263ad81b90d921d023a3c6d50e8d44562ca90bca227086c2d5445d87121172888c1bd221f43943ab50a98b2a42a2886d0d50f5d442e1bc837304f9432600190c903791c164158704825f010c0ab812ea2130e24302860304c6440422e47b58f9e1ed2883c7f70f6544161ee85868e97158c3a5882d0fc1440e1c4845f04ca44063da87cf0edd43fe11481c4a1fb0a4486fc56321be099287dc01d002d43e635d86b706f20dac3238649097a0a7287bc74b0d8a1da413250f582ae033a12fc25f21e70714878d0af0ed143be3b490ed8d8a1d2c0e150eb851e348a874c29104c91f963f28562a1cf1d9c872c82b0e79438e87090df0ac543861388262a1bf1f9486ec7f70ed9436e026809ea1b318bc60a50d786e60dac17846c78d8e000a86ac82b0f09434e35d86b70972191a04ac55b06fe0de405e84bb077e0f0407c80fd085a025400b802f022d43460e290c3a1861d2a867c5630fce1b3e36886cf000543360dd90cb8006432639e882b0d7d431e0268016a18b0edc3c790c38d8a1b0e3618002a1831f8485fc82d0f1d42f62b190b5041142ee40a875a8fc71f8c2b150b9897611e2854d0a9216f158c85ac75b102a1f8a859c1c521631d64857c82d0e9542b61128d1ea157012c1128595041142a602582250411429e1c38d78a14b110c12685770bc9) (ReplayFast.packedGroup 6 0x1af435d8ca90e3a33e457986fb03520dfc1bc84a70192045c64b801f01522b5c0c581890171062e07886bd0d6e110422282e518fe0e748e24189803e1af435b837d06d6092c1218bb7182200cc63f8445016601fc11840a986fe0de435b86bd0d7632a438e8cf915e6129c08982b70d7232ac30286ad103e196c3bc8735062206a40ab80a9193603ac0768b8d0eb60ccc0c48361014e2b5a054c7d30e6a1ae435b86bd1956145c0d486bb19521ab4316875b01d22e3429d8553031602a456b40e78d6e1aec35e80e71951129e35b86bb0d7a32a415b86b919561814356881f0cb61c7467c8af304ce345c2538d0e81cf039c0728c9b0c5a1d6a3cbc02f005a2eb2253c6b90d7618941bf8379022e007c31387d30f2e1adc35e8cab0a2e06a43568aef072212546838d33073a31fc56b84450aa60f5425383af0982326a699c6b70d7a0b9402c8ad69a2f03c466d4cf9856e06a426e80c3021133be0d58517018646da60fc1ab23512cbe35d86b9092a17ec30e4a8381761dee02780168e570d84085877b0e3f208c38f46e184f22bba36cd1bd1af91b463bd83608b1f33340808d0e854b155c1bf8373026605c2078c6bd0d6e2a0454286bb1952163c15286d9002e02ec3688b8d01de03c43ad8c9b0c9a18b469990d71b6a0bb463246d18d721adc35e8cab06e60a942c78a8515021b6400b80bb0aae0dfc0b88b5d06221b8457986d10c02034435d8ca9057a13740d586ad06fa0de41b5872b0dae1c743bc881f0216197c32d801f0ae2189c0f4829f176e1d6c0eb91b88e571ae435b86bd19560dcc152858f150a2a0436c80170176155c1bf817116ba0c4428b86e115e602f40d580530e56059408f84fd19411b6635e86b706fe0df41b5804d009e2a0c118813f18222e340408ad68da31ae435b86bd19561aec654855706fe0de41b980bd017609f424e81711846325c59786051a1d0a962c786b70d7a1b845798a81150a0de41b986d10db22a0c00b8c1f04fa1af435d86b90d6e0de41b582a5053a18743ad80d71936119461b84c4983f1af435d86b90d6e308c67786b90d6e1af465586bb1952181460f4cef8c3e0a9635e86b706f20dac2fc85fb054a13148e4458f8d7a1b8435d837d06f200640f0858f0b12461a541c6b90d6e1af4655855706e60dac026804f05ee13fc67c8c650cea328236cc6d10d6e1af43708af306fe0de41b5807f03462e34069829d0eb51b463688d150d7a1adc36c8cef1506304485684270bb52a0e68a86d919de1adc35e837d06d608cc3c9c42723b51b6635e86b706fa0dac03f91d28da3345435e86b706fa0dac36891d319dd1b4668a8d170dc2476410e91cb00fe1adc35d86bd19521b8457982bd09ba06ac0298a83003e00640858ad7006a00dc38f81c707861b640e086fd0e9e02cc368843b0f260eca8e5c36b06fa08cc10e8d151a2e1af435b91cb223e10548edc5990ba9476668a86b70d7a304485691d58b32175a8bad17506c1474e1188223182147460d5810d0172473e38f88230df9472e2ad837d06f207a41fa858ea393326c06b875a8dc3471c37086bd0d6e1aec65480e32392039c07280bb171a2d7464d875b0c9a18b48e98d328dc3472c8e380d100a61af435b8a81150a0dfc1b9836b002e01340278ad5027e2d745c691d50eb603b464d853b23a21ae435b86bd19560c4428b81a906e60dac0b287290dc21ccc0c6832d239d475635c86b70d7a32ac18885170352155c19991d502ca1ca43708733031a14d48ebc4ff1941475635b86bd23a70dcc1b591d1823a473e1788c648ee721143b951cd8c0a09f461151cb86fe0de400c8116a393155c1bf8373238e02ec0b84ad58aae0dfc1b98ad4a38f0dfc1bc8112a38b156c8e1c5570825470641391bf8fb61c8a8decccd079635aa8ddc0ed022946e61998360a36f0c440b34aeb8c0a2baa60fcd5506f20dac690829d183d32ce35e86bb0d7218742b285aa975b1af435b8bad0ae632ca5d6c6bd0d6e2eb463f51b58aa602d436d87d6a36746ac3e851b18aa646be38f88230fa91b6e36d86fea35b1fec8d5c8450e6546a60868c8702cd469e3b48813905a204a8d2c6bb0d721adc2fc86470c92187c251828504ce116c8d1d10104c1468635d86b706f20dac14e829f0bf212fc32351938d761ae42b6861ea1d7161c0f14cb38af22eda5d6c5751759322e35d86b90d6e32b43168c9c8b1f1af435d858f0d6e32a45798bb718fe15e40138cc6991343ac6ab4c6d87d60ea2627cc190375307e147875a97eb1b7c3814bafa182158a5a6c28504c12bbe35d86b90aae187c31285fb09352b560278170948f0a443ad46dd8fbe158a172c6bb0d6e322c35e8c890d720dcc1b585b105ca1b748a48589175e0bcc2ba9193189d1b7635c86b70d76322c6468c1f233e18143d98daf0d6e0df41b582331aaa08945fa42e598da1ae435e86b7148e290c35d8c8b191a3224356855706fe0dcc02986dd003e2bbc8cd8c1f06160adc8cf8cb315aa093c22380b90df61bfc36b86db106e1df4347868906c2145c1728b4d02e204ec627519f8d7a1aec35c861f0aca16a28cdc37906e609e2577c6bb0d6e322c35c8aef1919321e39588390e391b7635d86b719161ae464686dd15df18148c78c1e8dbb1adc1be83790dba07ac5778bae8dbb1af402986b719121ab42ad837d06d6)) (q (ReplayFast.packedGroup 6 0x12243cd45db8ab60df41b585da906f029c35c86b70d7632b42ab837906e60a0c2508821984a181c64c479b894232622edc42f04721ae435b8c95012e305c2dd86b90d6e325435e8c170bb6021467b4779900a1cc63ed87008e47093c22380b4814f1e6c2b886010d721adc35d8cad0d5a029c57a82bd09ba197c41088230ffe15c404b86b90d6e1ab459a8ad8814f1e6c61e80a68dc3131c64e43fd8d7620da053c37906e61b8435c86b70d7632b41bf8379022e2bd426e82bd0c021e6c2b886ad0cbe209c3ed872303562bcc068810b15ae207c41c87a10aae0dcc1c88b470e620e7464683fd02ea2d7c56c8cf9004230945dc9149014d0ff604b843f0d721adc5478a9106fe155c1b98053150605c45af851507f91cc635c86b715222b5c5a386ad0c021e6c2b8837f06f2045c57a86bb195a2bcc06887310aae0dcc64c83ad018a2d7c0b8817500ce02ec3bc4b4787424672579cad70f362bcc1ee8aefa3362bba579cad70d721adc1bf8379022e2bd42ad83f1165e2bca594c6bb0d6e191a579c4c30d761adc25385f90c8d129e35c86b706f20dac2534ad78d761e6c41bc6bd0b0d1e6e35c86b70d7632b404b837f06f21e6c08b8af5106e32142b98cc700462b6241bc6b90d6e1aec656837f06f21e6c08b8af509ba0af41b9855715ae05d40298171009e18045478a91012e1ab42ad83f7230e0e445978017054a04f405d8b8f194e20dc31385f90cb6187440f839d107232343d0843f103b141c1fe479b86e6155c1bf8ad702ea05c402781190c021ae435b86bb195a2a3c54880970d5a0de400f8019002e04ec05f82a5027a02ec6358b8f194e044c41b832d034e14d457a86270bf20af426e865b0c3a207424d884507221ccc3cd818d190a03541ef8af295af1ae435b8ad72336309258ac2bb057a2ee40198af495e7130c64e4ad78d721adc5af86010d7632b404b86ad06fe0de413382b715de18941c88af315ea045c00f8ad70f37110c2b984d90f352bce35d86b904ce2bbc31286b7195a025c0618d090ae62b5e642839d233d129e15084a6950b34246b384831b39129e2538c40906f1ae435b86bb195a0de41b584c5054232743ad862d01b2348a3cbc517236e1b5c34747798d761ae41bc83730e76005c1d191988e770de41b9827923251cd61c6801b07be0ea2253c6b90d6e322c2538c9c8e6306ac15e84dd0212470432f46df8a2e0c4434781630daf20fc2c7c7db0e6115162fc856e895f1af435d8588894f035c69140f181e22d6c5a38129162903c60788b7f023e3182172c38d017a17ec85c418985d206220c5c6df0e7506261758d34828b44e42f3414387be00e209fc0970d761adc6348575175103c6091811d1715039e35b8b290d721adc60b8c0b23222fa2057cd51052236aa04bc6bd0d6e155c1bf837301e2025c0ba8b5c81530f7c01b409781e21adc35e8379012e0344054811515ae2bcc05782e500b232e40808cda815f1adc35d86bd19520dcc1bc86b9195602bc8e680af0d6e1af41bc809701a202a408a858f15e502be2ad80f10aae104c35b86bb0d7a32a41bc809701a202a408a8af3057a137456b86b919560c4428b81a90d5a1804597868f106e1b5c3e9881f0cb6189c2628c9b095a12bc6718cc5015e154a054c6b70d7a1ae46558517062202a457986bb1952137415e80e70c02025c06886ad06f20dac34788370dae207c32d862705420a4c3ad40e78d721adc35e8cab0a2e0c4400f80e701522bcc35d8ca909ba0af407180c32216308a071c1a901c5039e04b80d10d7a1adc2ab837f06d604640cf8b8d023e475a071c10d190e058a054c09701a2471a053c6bd0d7216c204bc0970dae20dc35c86b70d7a32ac28b86bb19521ab405480a6815701445d140a9a31e1af435b80970dae20dc35c8cab0622145c356868e814f2bac61140978d6e1af40d486bb19521c7440f80a71846025c57984dd057a042c00f8ad700422edc356837d06f20dcc14181eb0c0215c432f409786fe0de408986b70d7a2b5c35b86bb0d7a32a40558c9b014e308c05480970576038c5db40978d6e1af40538c230156326c3bc81a90d721adc35e8cab06221ab440f86bb1952133c05483610fa60dfc1bc8373022e038c04b87970506180432f409786fe0de408b86b70d761af465484cf15022a1435683730072025c00b80e704fa180432d40978d6e1aec35e8ca9099e1ae46558517035203c4356855b027e2e3429d83370aa63044220843b05ca324c8e2809707be10aa09fc6bd0d6e0dfc074875b06520cc46328c110126050a071c37f06f2045c00f86b70d761af465484cf0fa61bec35c8cab0a2e06a45408a850d5a00cc0168c7f088a154c8bb80b70a76328403f8b8d01c604fc0a2801681571adc35e87790d7232ac18881a90d7632a435680eb01da2e343ad82b106660d8435b86bd014e308c56b80a981e21af435b824b048e2edc8a48bca814f1de439a871d0d721adc35e8cab062206a435d8ca90d5a0adc67c8af30152151426784d9193631fc8e380eb01da2e343ad833306c22b5c05586bd0d6e0de41a9824b014e2edc0c88033171a03ac08a40ab8d6e1af435d8ca90152136463f84cf1936151438e8cf915e60adc3bc87350d7232ac18881a901e21ab466e80eb01da2e343ad833306c2064412580ab176e00cc65c40a98d6e) (ReplayFast.packedGroup 6 0x12be35c82cb0c2e19a20bac1b102e9129e188868c88d3006c63643d581da0b0c089437f8afe160401c4303872610f420142bb8aa646cc0c842a589a60e4c1ea418583520c0c091816282e306b402c851502cd05860d4830d00ae059a09ec6b10a1e182434740a7857a13742a991af021100c623484a70062013403f86b90d6e2a3c548809706fe155c1b980a7003e005c56c8185035a093c22380b716be1be40b8813b054a04f4422811918d62e3c6538733065a14d40c740a7814e0de41b986b70d7205842ab84a119321aec65682bb0d6e1ae41bf8379022e2bd405381610aae128464c84a7151e2a441b98ccd1a1e03140808b5f1a422a0c0b844a782c20064400418582c2029c35c86b70aae0de41b984a119321e6c064818488d31adc35c846906fa0dac3d98233182e35341128d8c88d3156c8e18161806201fc35c86b7012e1af435d86ad06fe155c1bc83730bb615c4370846902c20134028817316be06a42578ad9049e111c59a88050fb61c0405b872300b23234253811715ea008c0628c85029e3262257c3eb0b0d129e018846902c2013466d80a71a1e1ae435b855700a20dcc1bf817316be176c37086bb195a0de408b8cbb15b22bd4010802300b2015c5dc8c85191a2f340a79149104111a605386b90d6e1aec656837f0aae0de41b9801b003a05d4141811716be2b646128af50186343c65d8607004632641d08c8482c31ae435b8a8f1522058400b44658ea2070a0b0c1610bb6029c35c86b70d7632b41bf837906e61b6468783eb022e2bd423284ae82c3176c35c86b706fe155c1bc83730db20fac08b8af508ca32640628b5f02c205d2232c0a70aae12742348465017a2ca425346d987fa176e018807f014e1ae435b86bb195a025c2ad837906e620dc36c8c9909aa176c2b98575190a2ee41fa8033003e2bcc56c8af5035a111c05b82bd0dfe200c390810d018e06122edc6b70d721b6464c86bb195a029c2ed8da88db31b643aa8837006201fc05386b90d6e1aec6568a8f1522025c2ad85570ae632141fa839d0742007c5798c8d002e2b6421f81ad016e1c0c3c187dd093a11942338c9d194e141c8bb4755906e00c403f86b90d6e1aec656809706fe156c2ab8373009a01440b98b5f03522b542b98575190a2ee41fa801f15e600cc56c8af5088e0af426e80b70dfe200c3908755021920de04b86b90d6e1aec6568837190a15cc36c483787be20da56ac0310d721adc1b9836b00a20bc469882e918d520de35c86b70d7632b404b837d06f207ac5dc85750db11b8635e86bb220900c601886e115aa0f941ee8801814e1ae435b837f0aae0de41b98283022e20dc2508c2515ea20046874ad58dc200c405386b90d6e1aec65680970aae0df41bc837305061b646128575177207ac1ef80330f36128457a8801818e3262370c6b90d6e1aec6568097190a15cc1fe86d9814e36a469f86b90d6e0de41b98b468bb70de41b982ba895f326415dc607030901b62fe90d280631ae435b837f0aae0de41b9803115b201b408b817515ea2d7c15d80c5193212bc0a787b30bb512be03686b70d7200c456c86bb195a025c642857307fa33d466380a519c90aee66d8cbb014a33b2036c0310d721adc5478a9106fe0dac0368b8f0346068415d8a8280db1ae435b806d0ab60dfc0188ad906f2045c57a84af19da020c37042bb814e1ae435b855b003a0fc441b86d9190901b635c86b7151e2a4415d8ad5002e01b40358b5b17990aee35c86b7057632140188ad9000e029c35c86b7151e2a441bf855706f20dcc08b817115ea2a0c05f813d004612742618ca7198a326422c8c9c857700c42ad83f1003a058435b86b906fe2a3c548855706f20dcc1b5811702e22bd454181a319f62e3c069829d1881058605386b90d6e2a3c548837f0aae0de41b9811702e22bd40278017017e127413e8c99018e3092018c6b90d6e1aec6568a8f1522025c1bf855706e60dac00f82bb0ae615d46428bb915e600cc0188af515b206ac15e84dd088e200405c91d10e021c0c37f87db0f06200c3bf87dd0e42042c06881a3171e035464e84c302c212bc0b88b15817e1dea257c0a70d721adc1bc8373095d06161418c2482c31ae435b836b06fe03440d18b8f0d5a155c1b98cd702ea06140c38b5f06c205842a9480180a6025c35b86b90d7632b415d8573190a15d45dc803315ea1d543cdc0a70d721adc1bc83731a1e0a0c67e827118491d5605386b90d6e0dfc2ab837906e605d4257c28316be030c61242bb8d721adc35d8cad0f362c543cd8af305760fac3aa86b70d722d744008803104a1aec65686ad095e2ee40198af509ba20dc32f4b5d812e1ab42f344af838e12ba5adc6b90d7a082c2d84ad7818a144460f47558d721adc04b844715b10aee57980970d721adc356855b19ea35ec56b82bb0bca10e4370c42b19290aee3cd80a71b522bcc00f86b90d6e1aec656837906e6200440388030f061d543708af500662ee415d81db168f3424141827718491b863908825196235ec35c86b70d7632b435682bd09ba19740858627096203443704af3812e1ae435b8af28f37007c05386b90d6e1aec65680970d5a321422184d907fa36a467a8d7b1a121e6c1ec879d0fb6201456b85e515e7093c56c4ad78d721adc2ad85b3082e10bc64a479b814e1ae435b85570722))) (q (q (ReplayFast.packedGroup 6 0x33ee15e878099ef0f6c1de4cf587ba0ef2676c1cd037133a611390b499cb006c1d54ce3852a071266ec2910ed9336e39c836099af088c0e247ad8f5a1f42666c3dd077d33165d783b49977162c2c38cb9859e19a2658c38b0add32b6138826099570a7c16180f699530f0c23d83aa994f18cc2bc81c299230f0c64883aa972f2e5c34f4ca5879a0ed2650c3d11bd9327e329860a95d72bac2b14c9d876a326e88c845a9933037c64bc71522353256367876f04c1324e0c9809a992311ec22d4c8f84c2031c22d4c8d84e60982645c52b064a05d2206c40d075932263b88260990f099c3104c8587960ed263fc481090a3c0a63ccfe309063c3263bc1d5037131d60e381b898e31ed43a24c6f84de3152636c48504e631ae8d1845a98cb08742ef85d895af120c56b4c5784e231561308c53a1ce06f2620c04f003a0e2c00b4c3d84de432261dc48108b52e5e3ec884a95d71ed422d4ad788b644341cd4845871a2a0a318c6990c6120e61c490ce905b178c415d1970fa1208e19a914e812b0e3c04a481583524542053c1ab014d1e5e0d4879690171ac46d0480987124692401c38f22b11fde2d98b968fdb135c56b46df83521b7a399c4d70e65186e35a861a854b10f415241438036050a181c50d0605129e35884a68fd71acc57547e7835246da3edc6bb22f51f3e16391448f3b0b0414e47838d76452a1cdc3850735197e359865e8cbb1acc32e4165835205920b1c1a902c5059e0d481668d3b1abc34e469f8d5e1a7a058c1ad016102ce0d680b2872b0e141ca4399870a0e621cbc385072d196e359865a8d131ac434443b5870e0ed205cc1ad017102d60d680b48bc31ad42f045e78d6a179a086c1ab021904260d58108820f06ac083410b8356042a345c6b10d151a3e358868e8d0f1ac4343468d8d621a322f1c6b50bc51d963c187648eeb1f6c3ce47398fb61ce2001c77500051dc63ba87708e331dd438c470d8eea1c32375c7750dd5137e3e784de8e4f1f3c39347178f9e1c5a385c7cf0e151ba63e786e88f5b200c3d647a590061e923dec8230f791e6641187988f9320e43e447a190721e823e3c8450f8d1f763fb880a8e131fdc38446ef902a1bba3bec82d0ef91f5e41687ec8dcb20b437247d5905620223e9c82b0fd5158e3f385628aa71f742a947d18fae154a3e2c7d50aa51f0e3e985528eff1f442a944df8f8a137a3bec7c309bd0d863bf83608da71df41b040038da6000a22dc38908b5117e1c4845e98730e2c87d418d834e06320c7c1a7031d02de0d680b6876f0e1c1db4191834e064236cc1b10db101ae03587028bb71ae42ed413d861604f2391c1ad0e4506162858184966b1ad459a4c318716457a617c44f22c130ae163914687530e2c1d4416f836205ba0b6c1b102d905ce0d88172834706bc0d1419f835e067a2fbc6bd0bed0e9e1c583a6875b0e2c1d64475871e11d2239c38f08e511c61c78470984b1ad485243a587160e921dfc38d077d0ef61c683bc88ef0e3c23b4479871e11e208bc1b3022d04460d98110822706cc089466d8d7619b2355c6b70d5519ae35d866a8cd31aec33446678d76199a0cec1af033906860d781a08d531adc35446a78d6e1a9a352c6b70d491a5e35c869688d30e2c23443d583660f523c0c3610aa645543c047df8ac62edc3ef47778eee0d82611c3610f061e023b6c265041245043b64c1783260272608c42707813036026807695e702ec0c9918a847701445794235846a0d9c11d4af58b262bd2232c38708c91d8e4228762981742fc39f4c039b2612a46c24c0180360fd25cbcb9719e52b362c98d8c95232a4456986b90d6e2b325ffc2911b612fbe00c8a828def1f3c37b4beb8d721adc5f08bfb17f22f543398ba3974635625ecc6530c651f063d688030f812e663018bfe902f1fdc40b48318fee20c25c8c6bb17212e5e5ec8d8c972b42dc8964b91972a2e645cb857317212fa61c383b7217e1d625ecc4171af10ece1c383b28e7b06f42b18ce90e792f366c284ed1a5d2ed635d86b7012e32942ba8bb49797155c27f80bf09f12b5656a8ad30d721d6c56a867318712efe35e86b9012e327c3398c5a95b30e1c56c47518d7a1adc3a84bbd8d721adc63c8c750ce231da5dcc387226207125dbc82b0e7a06e25d6d0af0f0d2e5635e86bb17292ea66a9828f1a3d2e8e1478d26974319cc8904b8d89562e325afcb5f1a2a0a4c6444b998aea15dc5f74b938d721adc5cd8b990ce22e4a5cacc0d172a15e45f64b9f8176064c07e4b9d90421af435b8c530b72315a5c7c28521bd2e361c390c496bb1af435d8b5d187630bc2ba8c3096bf0a446444b5d8d7a1aec5cf8ba10ae62e725adc74b03852d1e175918496530a3c86f4af58d36170a380c6bb0d6e1c0457a862b0c522f6257ac6b70d761c043ad862d18052bce0c980a28feb20b43fa40af86f20dac14f80af0eb52b6689281c48fd31fa42b14ad58d721d6c613867118552b4e33d867500612b365488c910ce6323a548c6b90d6e314462b867118a920de5df85b7177920862df85bb012d20065668ad301162afa3cdc56321820eca3aac40f0b511d465f58c710b7231ba399c1a9018a0ae4086460f8c1e15ba381c32102e91c065ee90d918011bfe224842a8db300640b746ad889e146c2af45e58d6a179230dc2450bc5176e30d85230d2d) (ReplayFast.packedGroup 6 0x51e4b489710b72252204bc9ad0b6e2692018c0311b3502563648206806345840188d8c80e330b43e14069966a1de43914031a2c22b3404b80690062364c61b82851ac60bac1c290de80630dcc1b582f3012e051c8b086b70ab60de4313869b15de363c13d80710eb62d7c0188095230612ec50c842d173e0622038c37906d60a7a018c03106e60dac17986bb0d6e156c2ab849909f201c44108a91085a2bcc0c48bcd18c1025e1bc836b05ee189c14f809681cf103c2d840979b360bdc17a814706e60dac17991610d76155c04b8ba915aa0bac27c8c29165e194c6d7409785ee366c17a81470d36039c04b42f79b36364c0a3838d00d20bdc2b7859100d2051c61b828500da3614175838921bd0bd60a386e11b11039e1128d4c815f08940e240699a9a2f1c112806880e301c40738bfc80e3180c3048bd080d301a40a386bb0d6e155c0388031182a02bc03685f907e2051c3708d89012f1b8435d86b7182a025c1be837908dd02be35d86b700e2305404b8069028e0df41bc80af1ada1b842378daa815f1aec35b8071182a025c034814706fa0de417a86e1015e11be2ba85731736434c5f943f19ad612645cc42f59a920de41b5829f148d01c6034814706f20dac03891a108de0a7c14e806d07820efc6cd8d630d721af42b285a90ada051c1c691610ab6155c1b9836b073e10b427c80ab05ea2f345f28673181101c60348bc7028e1af435d86b907e21c0425184bf097617fc5ee8bdb17be16dc0388bd51ae20ee4370864317a51c060a380690d721af42b285a90ada0e348b086bb0d6e156c2ab837d06f20f04380864d077e35b46da8d5707be0e7c3708cd103d210b46d581d1015613fc5c945ff978e051c25f85ff0d36364a2ffcd59052236d2038cbc700e20e2435e85570ce213e422f87f718090fc60348bc70d721af40a386bb0d6e155c1f8806d0bf219342ff8a8517461d54607867109f230123aacba30d7a1aec35c85b70eaa304c5fc83b90b0e2fc42b98d51051e34723aac6bb0aae19c43aa84f9180d2a16690828f1aa91fde3da85b48eab19c43fb8d1b051e353a2ffc6bd0d761ae45ee8bdb17be16dc5ea83b90b0e2f4c2b98dad1b3a36a433887f687e31af435d86b916be2f745ef87550d361c046b884c508c62cbc1f885fe8eab2d7c6da8ba11aad190e2b98dac8bff30d42dc8bd688df190c3aa84bb0bfd039e3028bce80e3368c34d8da680d345840a383910d721af42b285a90ab6155c20985ab00de01a4237838d0ada005c0388bc704160fe41b9836b179213e41798bc1150a10b40d183c1029a190c0c48b9d17d6039c2db8be6950b0e342b68017178211bc1c886bd0d760df41bc90db02262f2c32183b90b0e00dc0f18cc7172206e43a2878b07360e5c54283d116ba33041478cbe97971aec35b864d050a34f46378d0297831aec35b855b097e19341e080ef17812f268b0814707221ae435e85650b52156c2ab84130b5601bc034846f179617fa58ac113006911be1c6856d002e156c1b58b1508de02f45e44bcb87222bba5e4c19f07822f0604d842c8b6b16d42b14ba99aa60a1435d86b717fe2ea425f864c906f440422e47f78ce644223aac37906d60a823a8d0ed0e7d051e8b081471b190fc63018db2828f156c8b0842906fa0dcc0a3821b07e2089c86d8cf287e30dcc3a8837d028e086c6bc855b22c210a46a6911f21b61fda0a3c7511a7a1aec35e85870ab6458421486b90b6216ac2b38d9b0eaa084c670840f07e2353486d8019044a1fdc0a347558d7a1adc5e04751a14e458435e86b91b1a16543a88ce1008a1d542d5820b1a9a089485a47558ab645842148d8d0ea233843aa859f0d7a1adc6a68d3d044a084c41b47558ea21af435c837d06e6086c2d84751a2c21d446c6838b0ab610a400e8d9b21b633cc3fb8227028d0bde35e86b90ad21d5417b4849a32e212217bc6bd0d720df41b985692225051e35c8bf90d6e2fec4ca837306d619cc3388be117ee0bdc5e58147002d1d462ad916108520fbc5e387511b1235e41e48d62978f45846c64bc1978e20de41b8bc0978f208435e86b7178e16e45e447518d7a1adc3a8882117da16dc5f94d3f808a08123efc2130fbd331e5c8915f198d2e4669b8d3f1a8208945c84cc7a2ee331c0e78cc0a2ef07340ea8d50a2c31af435b91d4a2bf006401c51598ba61aaa8aac2c50cd5454628c84fea29f0d2c0d0514b80660b3408b51498786162a859d0b32155451e1a2914585860a7a8a0c4a9076d33761748cdca2730f0c1df5131985a4572892c2910385446614a81c2a22f0dbc1ba827ca2170a4c1324b15871e2c5287dc38f2301439e329857ca1b3120430650d785220982869c3df03d143162408f1c9be30f2c6f84d07895a341a860c4a9076942e622683bca16f116c1e184a3077d33961f58ce480fb445c131407980fa001403c50ad884233da852d0cb03713f8e282839a9e1b0b143344f03884237b61f083bc9b630e5c60ccc19037136863a090bb040d0a9e1ef83be85470a9c1b282a29afb0ba48744d7b892a0eaa6b3c1d1038534d624a83ac83bf077c3344d339a3e11da698c01d075134be8728cec9a4f1254691c4751a3f001c1d646bf8d7e0e5a68bd12f076934560a581b102d6157a687c48508b51bde37b875e9a13006c01c4d07852a038267ec2ff0f01)) (q (ReplayFast.packedGroup 6 0x1ae635c8208874f006c1d34cb38fae1cfa651c0cf0246098a641c007000a4622206c01d0819320630e82cb0c4531f6241845c98f712e41e04c69842643d40de87090e85312600c90c695ab13842ac8c4908ae13ec6238c6915a931d61ee858a98d3007401f81b123292b560d781b1007e2b54039800702920b5469d8d5f18d2340256ac20b1a76357c56a8d0098e7001c03a46c58d8a1ec256ac48304de2b52634c26f090619ba633c019006d318e0e3858c98c307346d84c53809233c2627cc5304c5312601f81af06d231240d883711b02312e05f8bc09893012c6964c47808a337a621c5410676063a345c3110d1530fe330858c986f1b341324c35870a1b3a614c05103262bcc05d8c198292305e28f8174982b0f941de4c13849e111c2f24c0f871a17245df4c0d857a137408591cf016d30261c5838d0aaa0fba603c38f071a1302602c38d089610aa601c4410a1a1f125ffc2bd0cb52ff61a081a097f715542164bf988b644341cc45db863e176a5fbcbd7217217da5f9c4ab08b52fc6386878c97db0fdc1df4beb869e06825f3c34d22b12f863e384f097bf0d243534bdd8a5205d25edc40f07ed2f5e22985f697ab148417d4bd3897e03e2378c44908591b8e01486e30de12f46080802a979f455431d856e979b0d1c07981a29797095c18a82f8979312241cc4bc78092000a5e0c2f302912bc60e681c11a5e1d22572c1af03662bc4551808315c92efe2268428977b11342e682550bed1bb689787f087fb165c1fe406180c200a437286ec976b013400c875b176701d45d4c32122e12e9e3208f0c974711842624ba1817a12f42fe84748f070b3c3c14b9d81d2044a5cdc2b70c0a196a5ccc3490c8a1a9a5c9c2d1022d155e0e8857d0aae070a5c8c01902e92e3e25f83c09713103c6984b83869a17525bfc5e90bb12d9628d852108ed2d8e2f485ac806300c468a46ad80621ab25afc03122c51f3e018916a8abf00c43e743818062456a17dc0310abd0be6018838085030be41b182fa84ff0a041b6827e96bb007403b47618ec22e225a2c11f16892cbe02086ce95df1ed44064ad5837a31c422e4ad38ee2098a566cc4f07312a4620a83b295130e148674a8586761a7a523c2730e7528965a58b83023a313250acaf916ca048c5b14825857a137432e85e5232e209241bc1d1038120862f28779016d202614782608fef45c403a47b38daa081a3cdd0cb19d91e4e0288c168f0b0e143f4476198be04745ac475d897611e23adc01918191d5624083988e771f94380d0dd04c11bde60c83988dc3012404746bd8e9643fa35dc387219d1ae637b80908d6f2dd45b580d715c519363388b7e8bff311c62185b718950ff617590de86e7189c34e436b861e1e02073c24307f901b63ea86dc8063366c01885970fd21dc43f190bb0b2e0bac0738aef1a7a43846c740318062362435d837306d60e241c290a71b0a358c03685ff05e60bac50a43fd831e02dc1f8c6db0e6d0e560e781c086fb044c01b403180620f0c1fe413fa25234fa018c03106fa0e5409f86e106d608cc1f88415043a353488f8d7888df09dc0dd413f827e36221cac13f1b1200c410e86bd0d761ae41be836b0b12071c23782330b320fc43d985ab082a0fe410583951b6234dc88f8d38872b356c88f8d48827f04fc1ca8701231a363c32690f91b0919366cd859705d600c410e86bd0d761ae435b873b0c9a128c2d5820b04061d7c3ae87b521ba116c13186090c0e319a39dc389171d1c06018837d06d61c021cac03106fa0dac1ca87018b3208ca364c46109f10e5635d86b90bf2187423d839510123612337c83704c5190e0e781b90ab744ac0e04557a24e1fca1f8c6bd0d6e476a1cac38f0e7615ba09fcd9b06e60dac1ca83f105e604fa073c031043a1af435c82090406011410580e719c112662cc856e827f165c018821d0d7a1aec35c813f1b26194c24c869b1b1a16643d985ab081e082c6708d3f21761f8c50a8673151104fe09f83891b0a2cbc6c7413f8b2e155c3f487471b1e2cbc2ad84f9041604fc63a8d3c8bff0e246c28d93165e194c6c7455b8d7a1ae42d8839d1965126635d86b705d631a21f8c3950ae2156c23783ee827f0fc409f446f80621af435b837d06d608cc3c98230827f04fc5698bb487e31af435d86b907e22b4c3388c6318ce15d45d343f18d722efc1f88575176619cc5d243f18d761ae4651867318b90e561f883951ac6364c3298c731a050fc635e86b908de16641f885aa88df0e5435d86b71b263634329869b19050fc61f8840f187d0fc635e86b906fa0dcc2d883a9003a086a1cacd8f06e60dac23783f1093217ec1df86bb0d7218742308b2f144a0e5224cc55706e60dac27c85ff05e612622ffc37306d611be1798ad30d721adc23744998d721adc6228c7d0ce631ea237cc4b0ce231221f8c3f108de429c018821d0d7a1aec35c86b70b2e1fa46c986d50ca63204641869b0ce6363410185990ec111be2ab8d8f165e13e42608bbd180635e21f8c3f1214e0e562cb8031043a1b743f490d50daa358c6c7839504160bac10143958d7a1ae42d88cb307f211ec1ca43f19b26429c018821d0d7a1aec35c86b70ca63204641866f0ce61b743f490d50daa080c10585b105ea358a1cbc8490bc50de664d83b685ef0f243cd42f587f20e5a0c4c7850731) (ReplayFast.packedGroup 6 0x6c42ae837b06d206cc5078a0b16ee2bb4568811b036e05741998b6b0d6613740388c5d01e20cec2a0810918b6152c2b885f70b32029c6288bbd17ca1514121808119ba0a7c59840a7834a05340d78b7715a206cc576833316d61acc26e815d023606c40388a0b141e3174078833b0212316c2a081b70876020c0538247178a168c3b085170fb220fc34740a78da61e0436d815f016901c60d98aed06662dac3598ad1035e2ddc0a681a506e215640388c5b014e0d52038c1af16ee05340d8836900e20cec19b80f117ca172c354407183662bb41998b6b09ba1acc0ae81b702362b440d281b10aba0dec2a585710bee01c4611827d10822f1402b8ce700f216843b081598a2e1a3a038c1b315da0ccc5b584dd0d6606dc08d8ad1035e2ddc0a681a50362091c1218bc517ca05642d285cb0ec2313407885170d1e11042a080708a971acc405865f18be20a42d18c23048e2f12199c15d036e046c56881b315da05341bb81a50666152c65a866d0ae2051462d87db0afe2e9401e80211995152e0a6833302ba06dc08d8ad103662bb40d78b771416283c0d281b118ba03c4357861118b6093c0848c230a96135c4208c590d1e185462f4611835e06c40a68a0b141e317466980f082bb06dc08d8ad103662bb40d78b77029a06940d8835d055e0af415a8b3116d630746a080f10a82057430b86190ec2316428b84d7018a1a3c3cb883f00ae01643ec8bc5144a111c2d28c5a82bb06cc57682bd16d60ae45d2835b06ee0dc42ac87db18b61a5c0ae8760836f0dc42ac8601036e0d5634b8c5e836f0d540db8b6a86ab18045688355178a091c0ae8c5b0d62046c0d98aed029a0ddc0d2866d06661f6c2bf8ba5188a0ae46a78360836f18041bb8371036d0d563008ad106ee0dc40ac876104fa092c1278ba518b61f6c5b581b78c0a06da13ec1590ec22b440d78b770aba057462d85a5189a110402c827d0db602d403f808101062f9462885cd085909f656881590ec2057462d85a5189a01640d98aed06ee0dc43978cef036f09f460e415d8a2e1ac408d8ad103662bb40d78b77029a0ddc0d281b1014e111c5b5866d066615c459a8805100e465c3988c231ac60abc5d28b310f06350462280f109b615043e8415982362b440d98aed0b46169c62d8c4d00b214540ac872f02ce05740618c1c82bb0ddc1b8827c82b32b4422387a50801046e0a681af16ee046c56881b315da0d541ab830d02ba0c240ac8311178a307462f85a318b6184401081b7174a1804615461195a2111c0d98aed0172474439884d709ba201462c8b6b0bce15c467041b7978a167460e8ad103662bb45058a0f141a00843678745036e15bc3088d429b0b1a3c2208070828b093c22381449b0306c45588b3f029a091c1278b1d0b462d526bcc5a116f920ae223882b166935c622080591adb1f0c3d08400999f06bc0a68d6b0d0e047c56e861516e603146804687829a35ac56e8601035e06c447c88fd18ba03c434386150c2e2cf459580c71a011a1e0d781b116020cec29a8aad15ba0ddc0d98b4516fa14243438835107a210c8cb869d0d3e189c2d9866b0ae22cd45a085810afe333c58b4d6b8c0205341bb81af036206cc09181291552238c4738adb18ba03c433d8533065e35ac58983050d1220d441e8843232e1a7434f86270b6619ac2b88b35161e16042bf8ccf15ed35ae0d781b303622b6c30a861716122bf45c2c0c71a212d560d781b116aa04745c24cd39ab6334a6b1c021057202e40ae8c2299a70ddc3358ad103662bb42f485810afe2e94667c03d0042334c667869b1991356e2ae837b0bf2198424c85f698bb0da435486a7184f16642a24b6b829a2dac62e4761829a06bc0d88760970f0cbc34e4b6b835e06c45c34b31829a06bc0d88c2716d6047c5984d598b3217a42eb4d578bfa12e423c4d55849e178a6a9c68f0dae0592416c24f088e20b267dc4dd19f534b634d8634829b06bc0d8814d1a5935463308586971719842c4464d8c9a19d43398b8a8c9b19345bb4d39836206bc0d98adb09a213745858d4d16212a163928bf51a710b9e0d783b916da15cc6c341838aba10a425c8d8082b7150454241098306111c127878106c2056c0af8731237e1c8c0bc81088307093c0c140a7849e137415e8311014e060e0c1818102fa0d8439891bf05cd029e1888517088e093c26e82bd0f02154c0bf817b17ea1c8c0ab80a6866706bc5bb81b106760ccc0788d41184d353e8df873109b634f26a6c3690c7a1a9a6a4c0f11a830da431f86a69a7f0dec1b482329a7b008c2228d39821a055c05c4d3780a602e2698c01f07e934be30c8b509a4306bc0d88129024619d45894d1d835e2aec1278b7896b306bc0d88b7b023e2d0a5a2c1af03622d125abc1af1576111c21d8b790b922dc256ec1af036206cc56e811f15c50b9e391815702110b7e0d281b103662cfc5ac8b5715622b845aa82df05ce1ac415e824f088e308c40385e2970f2d5c08e8b8699bb034c1578cdb03212df60d781b10ce22d165a28b7c98ff089466e4c7998fe31e268dc21303712fb66638bec9a2b06a40d681a71551340e0d581a709560372662c38707923312679c2c9022d05ce09c851f02e533b6079819e99c30b2c30c866c892f125c17d4cd18096000a663c3bf08960f02660c31b04f132fe19182510435)))) (q (q (q (ReplayFast.packedGroup 6 0x2cda0aec1b1155a2c5c010824b02ba02da083c1b1155a2c5c010824b057206bc58083770cda15c40d2837100fe05e4041817f167606045a086b5166a05144028807237e2f0c08381db04ea06de1418b2a830315740d9857f0bd200f42178cbd02bf12fc1df415d83622ab458b8021049606bc580853506ee19b42b881a50ab206cc37e873117ea1e6440285e7168215fc01e8b37195e136c1ec8553072214142508b3c80c70ddc03886870cda15c40928627029a06bc0d88371036604a45548adb02ba2bdc15c824b0042018c587857f0bd200f45818cc91996136c222815f0ea6076c0ec8181016e1bf438f810d04ee0a0c57e4181835e06c41bd836900fe08a411c8afa82bf06c40d78aa9088a06cc56d84db0aba1cc43ba80b707ae01fc1d78417085e2c1a031c1af036606c40a6807102522b6c554802104960ae4472812b034a1ad42238b350ff6201440388430e622f0c05c81db22361b1c38486ef00c634e4078867b170d018e8df82b90fb20434283850521ea06d403140a7829a01c40ad83770d0e19b42b880a70f06057c0d781a503622b7455688fb16022d0459b81270a6a1ad42238b3509b6008c40287750fb20f6428385050d81057e1bb80710d0e19b42b8814d035e06940d881b3025604a455488e515b62c3c58186b5088e2cd426d8023100a465c3ba83d900061e340ae87d10a0e3f8a0aec071029a06bc0d885330a5e03c46a68b0a82b706bc0d88b5902522c42092c07106ee1a1c33440a780e20ddc0d880a716861a1c3ed40a780e205341bb81af036204a45888d6b0fb501c60a68377036201c4487890b167e2ac4053824b049e2c645aa812516d61f6c2c08d5b0cd5049603880a7029a06c459f8ab1049e2d54092824b16320d6c0d78b0d03662b841b484dd02b6042c06880d30f3a2cca0adc071014e36043b081b11562091c58e814d167e093c5aa85a51696144c220835706be06bc58681a50e3a1c7c61687c50d1a14fc0ae8b4e829f05e40c091b1021504960d88ab104962c640d98ae106ee0dec00f80231692160c0f440a7836201c459f814d05b206bc0d8814d00e2053c053807f161a2ac40408b2701062d3c0af80f10d5e06dc0c08179167e0cb40d98ae106ee0694092817d16d6056c3bb86d110861c7c34e810b0c4e135c334861516a105f626e82bd0e55057e1bd83690ba608da092c1b7036201c40d78b0d156205340a78b3f024a0cb40d98ae1121a0694010802316322d24367815f16d61acc15e817c836f06c403881af161a05340a78b3f024a2434485890f06e215640db40a7829e06c40388b3f029a06bc5868125121a242c48783710ab2029c0dbc69718ba03c433c90ce814f06c40388b3f029a0b740d981b100e22b840a78ab1014e008458c80231692057c5b582bd0d662cfc0a681af161a049448686cf065a06940bec7770da2210c8a981b3036201c45708b191692057c5b582bd09ba1fc459f81af161a0cb4486890b121e05341b885590d2e180462e865f01e2150434f85b50af5057e0d981b100e22b843c186170c2a2cb45c28b50814f053c0af81b100e22cfc0d78b0d065a2ac40d280b70e62029c0be8b6b02b612bc5968cb705fe0d820bec1b100e22ac40af81af161a06cc570837706d2303406880d305422cca053c1b100e22ac40af80b70df2210c3988b3f035e2c3419681b315c2053431380a716d6303406980d502fa2ccc5a9869d0c8a03c2053c14f036201c459f81af161a0cb40d2815b196e0d8417f80a682b706cc0d8807115c20ad4053c0a71659053e0af81b100e22cfc0a681af161a04941968ab10ec206dc2a185130a1e28945a8827d029e03c40ad8355016e1be416f884306e50d560d981b115c22ac4486802316921afc199c39d1add0b7e13e81b100e22cfc3b083050d6206bc586832d03662b841bb81a50df61cc461683610d120af4300866916d5056e0d781b100e22c34558855d00fe020c5a7842d00e206c40d78b0d1562020c5a78081164e05340a780f104fa057c59f85b30b9a056c1cb8b54829f06c40d78071161a2ac416f8b4f029e020459385d31a7d053e03881b105be2d3c3b081b70a1e2d440d7814d0a2628942a18b3f060a1ac40af8b0d065a06cc5708ab1034a33745998d4116d60af436983610db61ce405b8191003e008c06a8b4916a60ee40a742df836201c43b081b70a1e2d440d7814d0a2628942a18b3f060a1ac40af8b0d065a06cc5708ab1034a020c66e8b331a822dac15e86d30db602dc05a802300a630bc5a4427d836201c459f82ef029906de0d88071167e1d8418286b102be06bc586832d03662b84558814d034a06dc33980f102ba2d3c041853f19ba33ec5998d4116d505761b481af036205343b08071167e19cc07886a70d5216cc485890f02ba173c16f86370add06de0d88071167e0c14358815f035e2c3419681b315c205341bb81a50d1a20d441f88411086308c15782bd056a2ccc5b58b2d1a8203c42a0869d0fb2189c26b8d2f0cd1057e0d88071167e06bc586832d03662b84558890b121e05340d285510a9a1104223843b144a2d545a785a50b3616843b08b1f02ba1a344208c2305720abc15e8b1916662dac2c08bce82bb05340d781b106d219cc08dc0f1021317243544071829a0ba403840a786e2156430b869680e305341bb81af034a) (ReplayFast.packedGroup 6 0x3c42998107004611140c1811b0fb20d5c123883f0d1e28542d18b44820f01c40d781b1029a029c07d811f124e24ac62e80f10a662aec285806315ba137435981a51ae201c40a680fb023e06bc0d880a7124e24ac62e80f10a662aec090850b0c02018c56e82bd09ba1acc5b78107023616942cd8a15061a015c60f80c316d21fb42b7861316e5046e0d78abb034a2de468e844702fd041e0d78b6f16da24a455d84dd0d66157400f802116c21b3c35f818102360fdc40f839d0f762dcc062848e81f705340388add035e06c455688fb1602049c07d8023166e041c283850509ca2ce435f83331679041e038814d035e06c45808aad15ba03ec09388fb0d9e008c01080a711f223f462e80f1067614d43008063057a137435981a5020e046c41388290fb2308c220844716722d042d285a1163d046e3f882bd09ba1acc0d2865f0af616d4416410783622ab40a6807115ba03ec0118b3700422c5c1278b410b06056a07dc1af0362053405388f911fa31740788071160214d4556860100c62b7415e84dd0d66069407d811b1682041c1ab8247163616942d18b391b0a2d12083c1b1034a2b7455681af160214d408d8b410676049422081071af22ce208dc24f088e049207dc14d00e213946cb40a780e205341b8855901f6142405340fb836201c40a680fb023e2ab408d8b41088e093c29a806315ba0af426e86b3034a076c4158553162e15c45fa815b029e02da0adc37706f6057208dc1b100e2053407d811f155a14d40318add057a137435981af034a0da40f4811b162e056c2a987d10fb22fd43d2883f036e2c6c12381d9167216840bd8b45163e19c43c080f1066e1aa42e58b20836f07a40d8837706e2168c5a287eb036d07660d88aad0aba091c02d80b90806007c0118391166e160c1fb417b83d206c42d285a1163e1a345a2415b80e2053407d811f0362046c58b8aad00c62b7415e86b3035e110421d844516722cec59b85a50b062c6c0ad824701e20cec0ec810682370534038811f03d206c4556853500c62b7415e84dd0d6606bc0d2836903b6110421d8b39167616845a2817b0ce2046a0bdc11f03622ab40d28add0a6a07a40ed8441167216845a285a5163e008412581070d1a05ec41d871f021507a60d885090a0e2d142d08b3883b700841258125829e154c5fa80b6820f06c455681a50a9a110459c85a50b422c7c5a28c2310821a3207dc063029a01c456e82bd035e06c42ac8abb1602041c5b0802101f603c40ed81d90882111c5b78b790b4a2854186805719d61fb420784a116e503ee0d7810716c2018c038814d06d203ec5ab86a881f72b740d78abb0042092c0d88b010a160af426e86b3034a0dc42ac8a851082154c27580fa820f06bc55d814d036215741bd81071a3a091c1218a1516ce16945b7844103b604942e585f6820f01c40d781b11602142c55d8063029a2b7415e84dd0d66069408380f10a66060c5b6818103b2076c220844708762dbc5bc8b710b4a16845de8a15168a2d9c186868d067244c20edc14d00e206bc0d880f103b214cc580850b00c62b7426e86b3034a0dc42ac87d9107e03ea0ecc3710ab21a5c5be4181835e2aec0d285710b0606020c1c023088a05fe5428552820f01c40d781b11602142c55d8063029a2b7415e84dd0d660694083817f0ae204940c0c82b16f104961b4812482ff06bc0d88b01157606942ae837b02fe2de42fb815b0b662d5c2e58b710efe154c5b387a917ea1c945428085083e34f400f83af07ea2db20bfc377034a0dec2238553150a057600f81ea820f06bc0a6807115ba018c1b4854709d214c42978b7116ea041c0ad8b7902ba060c355415d835e06c45808abb057a13742ae85b305ce355440288071a9e2a146988b6c82b715741bd85c90bed041e0d7854706d215c408385e716f204962f486a8820f06bc27581b11602142c1b885590ffa30b407dc4a7014f1a5c5a2406380e205341bb81af034a06c40d98063023e142c0918abb15c62dec07d81070f0619b43ed8b6d0ae2029c5bc8d1d09b61ad459a88051a9e1f6415785331a922cc2083c0fb00e20534031811f035e048c5bd892b124e142c0d8855d06f6180462e8ccf01e22d142998b7d06221a3c41a8843020e0d4c68e869f0b0216cc2fb41078c02018c0a680710246047c0d78b7b199e2d14188850b0d1e20f48cb8835108606c4493892b18ba03c45be853301f62aec1bb810706a21a74313866b0ae2160405385e716f1041e3008063029a01c4091811f035e2dec6678b450622142c3478841107e06c4493892b18ba03c407d86af035e24ac0d98ae3124e2aec1bb81a506f60da46a78c2316da0ce42c28b670cd617e424c823281f701c40a68063023e06bc0918b7b125606cc57189271576142c0d88b61004203ec3008c5d199e03c45a28b7d06221a3c41d871f0e662dcc30c8b690186344207dc14d00e2018c09181b3035e047c5718abb0042092c5bd892b124e0ddc0d886690cda029c08380b900ae016450a8b6f0b4e167c2b78b450c6e18ec31c864d0d6e03ec6924107835e2aec1bb866d014e15c40d98ae30042092c2ac86fd0e621c7c3cc88050e66179c5b98b790afe2db426d8c32814f111c2228b790afe2db2031c071029a0ddc0d8815b0d0e049433680a700c62b74556810702ba111c2228b410afe)) (q (ReplayFast.packedGroup 6 0xe142a88188966f0a3c87f4b358446448247dc38511f52cce112912096630d243544b2d852634b2595c25b00712c9e162866c9643073c8524b1f963e02fc05e8f4a963f3e6c05d8f5c963b3d6c05d8f9896371e943e84a25944a1fa258cc11901810f661ec8b178f321e8a589c1ff04c52c467f880bd1eb506262418188961f41d405f8fb68ec71d8c1154b0d961a02fc05e8f4e961b3ed405d8f7c96173cc405e8eea96133cc405f8ef8960b454c0384b039df202ec7754a919522436a580c0450426432257fc82b039e1d2457ed0e514292bee0e78d1a95ef084c8bf4aef84ee31a23c0c3870f012bb602286ba95d71c143b34ae385d2084c627404380861b3a570c50f21e220aa56ec1310e4e1dba56dc76f04c519e6139867895a307cc0014ab184464612556c1cd0ea31d4450a4a858fa615f2512c747142b09bc0dd4a0d851e24a60e6890f8ea206ea47ec2bf04f123ee02390ce91cf012486748e385d22b4a416c2e91f5920ae0e7828f038520a606e80e1055e0432411c0ff019920761e48dfe901700dc01a83c3038e36c2404c2730199201e0ea90cc8ffb0f2c1d947ed89021f9e2418f368fb7057401c47d98aaa10a23e2c277091203345f8839a8f771bac237479d89560eda285c04b0a151b1625586c517e51e5e1a5819e8f031b2c5f9477589560ed23b9ccd10fd11d8603980770a5245c23aec41105f51d4e85b83988e5f12ec1df472b84b201da38dc3d10e351c762cb8eda8e3707545664701836201ca375c6e90e891b7e1c281888da30f2c56646bf881201da35cc5950fd11ade8d38bd886e7012c1b9468b87da00e2344c31722e11a1e0d18bc08cf30ba4131467384c219be06b80cc8cbb1b34131464d80ea0c8403b44a188ea128423c46458696068a31dc27104de3a32250c519094118de18a80788c3306ec309c7010e8518461a686a88bcb052427f42198432085c17c45bd859e19b22dacbb300ed16861e583988aa30f0c2a883be8b3f1bac3f945478aa2151a1cac1cf070a0e542cf81f103fa42922cfc7e9219e1d1c0f781b8872b073c1ca91370e9e1d2436790e503ee06e22a8c4a306ad152e872876721c1151e89c83988a2f0f941df450f84e22022285c2df0fd114262558cc48a0b012c17484eb8d9a4382274c1cf07922b32272c285095f194432544a787960734566448f84e20e5a217caef0c150e5e17684ed0cdd0dce2cb90ce86bf0954118435787122baa1aac6af104505f60d5817c86a306b4416433380921ae2018c04f00610c160258c7e85cf06b460142e386221e5a0a7c449029d05362fd814c8253093c0944107848a041a16fc38700050b7635886de85b310d440e407189ba01c215ec4471aa9079e28b868a83cb079c1ba81e4854313745ff4297817a1d72141c59916fd09f61618b9c84eb145c25342478a2e1f9a11cc2cf0fb507ae1a2879c83d30d1c67641db869e1a9a0ecc34f034506de168866c83070b44089418186861a9a035c52500d505fe86084a9193505ee1e8839882bb0b34089415b8bd216220a7c44b0751053624a8475028b001c1d5412b86ce0dd414e4129888e02d43bc8d54824f12c41da4125859619b2090c51d0d2d046e1288230820f16ec2f240fb84a603c61a28230814f042c14b87730e3501c615e865c80c706bc0d88369029a01c40538123025203ec078811b00c6150c2a38531160e041c58983050d1a20f48cb86a9036206bc55485b30b9235545874107835e06c40a680fb01e201c405381290246238c47383710ab2041a08dc1af0362048c09488e311ce0dc42ac8d21020f317434b4063829a029c17181af0362053407d80f100c601c40538123036604a456d84dd15521acc1b4811b100e048450a8301048e041c2a685090a0e2c4c58285a1161e04942f14107908206bc0d281b10aa61a340838b12824306c40d78aa9034a04842a98441088e2c142d28b0e824306bc0d881268237018c0a68071014e048c0d781b3036204a456d82bd15521acc0d28121142a046c093c5090a0e2c4c2d38b04823705340d881af00e2029c09481a500c61acc0918aa903662b6c15e8121142a03ec07884dd06d2046c58985a3161e20b4092c5b30d51048618082471845046e031814d00e2029c09181af036606c40948adb057a137455486b3034a0c143468c23107e093c12387d9161e285422085a5160903ee031814d00e2029c09181af036606c40948adb057a137455486b3034a19ec299832f01f62c4c28483050d1a20fc42087d9184611042238247160a2c3c2d28a1481f7029c19780710a6619ec031814d024606bc0d981b102522b6c15e8aa90d6606942ae80fb0a0e14145828b090b42169c5878a15049e0c040a28c230ae215cc4268b030d3e1a741ce85b70c520fbc58383b9161503ee0a68071014e048c0948107065e14cc33d8063035e06cc0d88adb09ba04ac35981a501f62c0c3bf88430f8e1a7c34e86270c522c2c08d845709dd046e0d781b111ca13041dc8b070b7a433a083c1b1035e2aa42208447160a168458740fb814e0cbc03885330cf6018c0a68123035e06cc0d8812915b60af426e8aa90d660ddc0d28369004611143bf855310861c9434e810b0c4e18ac06882a115fd029e03186b300e205340d781a503622b7426e82bd014e180407d811f0a162aec493892b18ba) (ReplayFast.packedGroup 6 0x2d3c818466f82f224ea2e0c5c10cdd1c962f485868d9b012c3668d7c8cdf42fc85783b311c60702285c481193911f614787e1219e437c85781f90389062e311861d04ce194413091a70c650226285818b01123e1c05d8fbe811311f433784830f0202240c590308d8b0f0c33fc6510b1919be0c58f3a88fb2df40c58fef070a2df40c58f2f090609bc5e086dd06ae1cec382866e83170bac2cb847d0316142c3c2877104c609bc58e408989062fcc3db87710f6242bc38890bf0956001c006828f076a07140e180df04c2038436283c30796087404481c701fe09bc0bb84150076028c6de447f834e06ac06d447d8316120c23e84ab0b2e0d5a23ec47d16fa406a23ec385051e0ff20c5c50b16062d5c25585970a160e1417583fd0ac61f8c3f48357051644bc38b87b5105e2f1c23f847d0eea340c22f83cb078a139c33f85530e4a062c0c788288cff1abc358867e98fb0f0c3ba4b5796fa3c9a285c2e918fe012c63e801500260e1479d84830a1616545ab908b211e0b7c61387b72122321e254845a98ff31f45be9068906330b434746858bf2198430e4681a1ba20c413186850d0131f6025859715112f062cb9068970f13b48344b7d88ae021a5b9cffb0b263fd2584c5950b2e422a135c5f90313198459841038bd2162a043c26b010e06246158103070a2c241378c6f04c21dbc3b886cf03ee1fa2584c0871fe11dce0ff81fd224109ae584808703120e141358b730ee62df25b9c29107fa1dcc5e04b09810e409a471c1c7229109ae0438b7680870e14021410396e6040c0438b0900960ba45a5910a8207021c58540c19f0a02ec7de4087970e120c4718189070a31f4068828f018204640438c3718fd021e14784ad08b61ec43db8711215e204c3b880031a0e037c67181c30c6a435c88581a7065a040c04382410d5e310c1358cda98ff31f414787530ee20994175900a98fb0e1463e8ff9163a1d4c3b88d7c98d309e4165861c98bf0b0414f46ab869e1aaa5c3c8e316e60a441c283fd1e752dce0c48f3896e316545c348e38312238c5b88483070a31f47eb84ad08b61edc3b88b731fb12dc64718189070a3c7c5b88f208b83177c2e04bcfa1ba16543f248e39e2a19744718fce966b0ba459a43058b2a0c125e2d0c321fd2cd61488b349623165481546738202037a32ecf9f01763da22a3c2eb0cb90e5e2fc8bce831306245bb8189072e0e1483e82eb162106262a38397002a004c0c485910ade17e43398bc51f9d30762cb90308ce7120c13787530ce61c343a383f9019e06f402e8c1c978b2f147fb4c59851e30de13782610ee21d4a610c0451c9106260c4854696ef165c83e4b298a3a16a22a3c39701a22c642a34b119652409a2a3c54716111e2611382088a8f2c343c48013002a15bc2fc83850ac61e2c79b84810a8d2c362cb8f3a8f130e5c2cc8f351e763c54247c28f05d62cca1cbc48f18be057c1cb8b11002a004c3c4856f0bf231641e190371e7e425c1378489159a073c0e6909307ca38d23c4cb77091f2c341cbcb11002a004c61b856f0bf21e24610848f072e3cda471c26f11c5308613f8391093e04642808f3b04de120c3a98c210e1a1dc4651448f8902123a3c4c013002a30dc2b785f9162231fc05d815f07861e2463483c31f9212041388acd039e07347e283e51be51e2677a8fa10f123e9263fcc7f18d331a45814c7f870a3bcc63ec26f0ea62b463a38771037a2b441314c6984de326a61bcc37023231a21cbc26f09060e5a5cac5971729316662c8b0a98a309cc03ec48907320bac03e4b1198a22c4262cc2ed00962d5c83c4c5198be00540098c7f0ade17e46284789890609cc3a983990ee21e2413191070fba31f433a90d898a30e4424f80bb0a0231446438c5909060e5c1398ff698b313b41768f3709020a0462c4c879e76423c13988e391c61d4a628c0bb1f7e321c6288fba99370bac569cad30ea5321e05d8ef898ff317c05d8c698b220e140c487731df1317e7be8b1918bd2e561758b9498bf3e1c581859703113176292849a98b7165c7c34c518ea609cc626c77105d6098a622c5951f0130de2c88189160530ce0e38a14985f45d432d4b6f85262dba5becb7d1f1130ae147829320692f3e3308bcf0c3e148c24d46138c26285260ec26f000e003438687470ee2033c0de826102aa082c147807b1cc5300e3288c8697ff17e45e74bf185da09925f2c18b10992f3e3308620978b0a3c3a9877119192f0e330864697833f0c05d8f8a97671b348854ba5884e30525c3c7e1052a42bc0574b8585d63e92598c64b1662191a5bfc3430d552df605d8fc096f7188c30e8b79859619aa5bbc3850b221dca5b9c2eb22152dbe7a9828f1f451a163428b6e96e30a4c1fe42f587860bd25b7c2670c452db6174828f044a42ca5b5c28f21a12da61398fea96cf12fc6084b618e8e1d4a5acc34d0ba61aa25abc273070a19725aac3850ee51d4e241875296a70a3c64a4b51818a036a5a7c04b05d22d361478c3696970e143664b498b2a2a223aec27316991026204875c968b04040664b43817e3eba57ec1c715f92d060ea8a14967f108c17d4add95ba09923a5c74b19ad2cf635486488d830e143604ad785d60992339cad707361e3438687710ce52cee17490aa9673099c39d47538f6e1e343a945518f161ed43a941898906))) (q (q (ReplayFast.packedGroup 6 0x23f4541805d156a022c5644a83835e06c4555808b155123f60d781b100b6020c02c8af88ddb23f402c86ec91fb06c4565805d155d230600687c8916b17f436c48af9986040468048618bfa126242cc6530aad21266ba84171b15202e8588cd68f93153c2a486d88ddb06bc0d88b2501022c1a36cc3710ab20da417984f900c515260d781b106e20da4625406f86e20dec10d806f0a9206c40068c728a9301bc1bd8371043606c42a48075009e153a2a4c37b06e2086c00285488d13088c321454f8ab213fc2a7406f80de0dc41bd821b081e357a312c25d038917961488c5680df0e442ae855900de104a2a7c06309eb0dc41b482f280df01bc1fc85a509e915260d781b106e215641b4854905e617922a4c1af06e215741b4806300620bc227ac20b1a7613d40d9880a89eb330c69d837706f607846a58c6107860f442c58d8689e7148424e447f879a15f437683b4883f006c1d643d788960e041dc83ef07ea006c61843d58cda309c2fb43a7809e13fa1acc36304f107b61a380f9033905ce29e86af049e16dc8a6416d8c961a9a0a0c2c9022504ee1d4849a826b3ebc5c3905e80cf1f0c3e484f4805b019c1618b9d005904ce1d883d681e70ec420f40ef90921a7a016c02d1a29024e1a380e90345019e0d481ab005a06b4549402d805a0d1c07788fd026600b41a38359026a019c0b681930539019e09a8359028204ec0168347035606b418b8325053a03cc0c9885910aa07b40498d07002e1b642928066826b050409d81ab035a04d41b7831701e207b209ac02d179a0d640a0813b02660d1c0d581a502e60f540b682f9026a0e9c5c885250a56019e23981ab035a2a9454f8aa31542019c55343a7863a0e9c129803486b3050409d8133005a06ac0d6828506da0b14160817306b22f3401a801b17221494295862486b305b41ea819306b10f5609b816c874f0e9c1ea801686b306ac0d68857153a2a5c54c8a9f036a07cc23f41ed95362a640f68a9e828304ec099802d068e069419084f31a0600b41a3813302760c842798173035606b4552854f06b201ac5c8816d154214ac08c8137154e0a7454f86750d1a03cc41a8aa30f8e0502279c375043504ee13e802c826700b41a38133058603a414e4133803200b41a381ab035a04ec026885910aa005c077c0ef0266067a1eac8ad03da22c21d3c8af03da22d218ec8bd1182005a09dc019005a0d1c0d581a5035a349c01a8a9901f62a6c0f68a9f026e0682016c1ab005a34ba072c3210435019612b821a805b1a241618065035a069c0728ab702760dbc1908317063a2ad455d8ab902260e9c0168ab3036a0bac6a343a7834e06b41a2886110be02ac11841418a9e152433a845909e504ee1a281a502ea2f7466482f90a5609442d840e58d120f541618065035a069c541811301ca050455e802f027505060ba852517ba0f0c1d3814095070c8418b8ab503da2aea0a0c1a7035a2b0c0ba8c170a4a2b042398d208277069c0d683d51586218442f82c30232153c1ac85490276044c55d80e503da2afc55a814106422b140ba85250a562b0456384590cea13cc3e388350d191a2603282c3003206b40d3885f10c22a0c089406580ca06ac0d681a70d12006454a8abf0586039408946898d1205ba55fc1ad034e217c43080168d13149469882c300ca06b40d383d51a0a044c072885f10c22b045618017003600bc6908abc80cb06ac0d681a7152a069c0d68065009a1a22495c9271256005a23fc47f1a25019669881ad034e0194344c3d502da05bc5618317064a149428f8abb158e2b046828ac500cf116433a8da480cb06b40d38c97157e019c294801900ca2ad43b0868906c60dbc55d81ed04622ada64bc1ad034e347464b8aba9a3b019469881a7035a2ad40f68ab701f62acc1618d1d063a34a455c4d1d87f2069466491710a5616c2032cd31058606b40d3832110be21840b6801900ca34740894d31835634be0d681a7152934a60da82e91a51341e1a381390a3e067c36c8d069a4f00d41608d028c4b18942398cff154134966a2865e9a4306b40d385290a3e2afc562839308b2359268ec0e5002d34161ea82c302de147c08980e508e533fe67f8d651a0a12246cf4cff9a3a33fc2428d689a3b12042418d0a9a230c7413c4d0781de005a681c32105f2095c01a4cfb8a4a127264bc317228511fe64b847e99df0c740ba4ced8926332a675c2c32375329e40990af217e12a41488ca72181156e0e6855b037533a67d38ce7a09213b48294ce39f323fec2768ff099bb409c81884ed1f3d336e28d84fe95eb1fd457a4cd399a6404480b84851e21334e66990c51e2d334e24484832065333e0cf809a8ecb1d944264ccb8bf611da664c34504aa0be2662c5e9197b16b42d483230a461a5a65bc5fb092a11d265ac51905f52f565ea83aa995f114c2d44ca384b6078264dc347053d23f618e88fc98ff0a04179834102952f561d686ad08ed2df616081e096d726d44de83b1138d2d5e1d58bd5075111f60208bc483f70a3c0fd877308f911961e581cd08c90d5629c835486a31ad41a84b1d80321afa171c6b105c5041e21c81068153006c0544b038bf6349a3c7c2250b2a1e3a49dc2c904f5238e111804916d520be2ca8ce883f7433c5a681fb16d520a61c690c68f030e141b987808f0b087420a82828f03) (ReplayFast.packedGroup 6 0xc6c171811905d2014c1098955128a0c541788367043513be18a815082cb061478a816504ee276447986d70a3217b44e68119024613ba36bc601030a270430180c513aa22dc0c18b9305a206dc3348ce51742334a2f6c18513b2004c00785210a32273455c86d70a3213d6009800f062a31fa0b2cf1509ea17b4290851904de06142818013001e276447989cd06221a3c41f858f02ca014c1098975154a0c5436bc9b302a219d47d245ed830a15b400986231f4209bc4e085ed16ca102c66945ed830a15b43118009075a14b427b8cd289eb3c540c2811904de0ba4277c2811365139e18a85ae898b082c0c282e904e2139c4d980530989139e0c2850304e22764479831102ce163c41f827505d6313a262c31515490d665e78262863725bc16e88e8861f088c0e68948830b0c6c1ac82ef0309079e2f685d8830b2aec28d8aa3061e0c6c1ac867514a62ad448581e7001e004c4288151030a15b45b2827f0c0213d420582dd0906084c7cb4359956a2aec28d818510a2079c007801302a215b45b28358863706140f3800f00262ad455d851b10a205442b68b6506360ba41acca8314150c3e0f3800f00262ad455d851b10a205440c28aaf122a285c53d8123061e2a3c33d831b84263e72187caaf1546297455d851b14f6003c0098ab510a205442b68b65142e245409184f508b229ac13f861d059618f41ac86a683cf003c0098ab51576146c4288151030a15b45b28aaf154609fc30e850303ce245452e8a1714f60c34091816509ea0c3c39484e708b219ec8d58a6b151e18f426286a703b60344193818d1281079e55a8abb0a362144551831b03ce281c52981230cea0c3a18dc00f00262ad455d851b10a2054447c8381156d0c3e0078013156a2aec28d885102a20e0472d41e7956a09fc0c2830f0c020c6c28186d71aa615b40f38013156a2aec28d885116ca0bac50584ed1ce5079e0c2830f001e004c55a8abb0a3621440a8856d155e2a8c13f861d0c020c6c28181e7106a20fc3e3858f02ca059c06284ef14162adc36bc009001e01ca277c0130012003c091811f063a24ac0c180eb141214bc22c84ee830b2aec28d856d00262d9455a827f0c022abc18d8aa30a06261c475898312fe0c440c2885112f2048c33a81650dae079a428c013001e21420c2c2670026003c0c2897910a30c4c63f4185930623ac4288013001e0b54091867502a2079c7d28fc3106a20fc1708459008a46ac2c7898116a606147aa80c5115a03ac48e853503192aee557831b157315a42d74ab785d60ba472d4ab58ada2abc551827f0c3a0b2c6884ab382462acc24084f49567048c1758fc8955f1a4413f403380660782555c05700b225ea18dc27f0d220c6c551856d18d12aa63de87a2954b15a42d4825904352a8e29285230a4215a400780090b5e16a418d8259153301d410d48d18026002400788d111ba0c44347883f0b1e059408c812305e20c72123ca75150e091c2c7883f04ea19d41798a12952f19d417988f89507084c67148c19c1e0a4471c48b5849e02da457ccc7042902a607b80a901f921260c980f69067052c18b82f2905f0a5c25d88018aba331c27b82148f93011473147138e261c5485d87e5000208223bdc1c52266038235ec5930d791c063b487b1191d1bb625480070ed21dbc85f87b5155d1b66295832522e11b1e3638e0304e6372a363c27104de3752356c4490d070f9c1d4455f87521124209455d88ea454423c45598d22188a2a7c5fb0a93125402744f585d63f0a24bc2230665119e0e0911d076d002e004800b0add013e0278bd48827013c5ab4409809e33221ebc04f07ad0e9e0278cb48703013c204437b809e2cfa10cc04f04310dde027849686e3013c5e54369809e1ab21aac04f16bd0bee027917c85f3013c2af4237809e0e0210ac04f05f506ce02782f8836300643bd412783262e7c07b80a98586045a037c3df0e5d013e2a7804f03620e9c2a787c900a201bc66f804f155606cc67881271aea02a41b88cc2824f153c3e4805119e2013c2ae800f19be08541c581b106f60da41c383af0d8e10ac37a8127116a126411b8d8b1092089c4178aa90dc1049e2a787c900a208541c380030f2a15741d7842b00de001455583770366364426384b1024e0d541e18037115d08566298215188d0e9e00e8aa486e322bc0528a99042634ea1aac1b103662b7c5518ae715ca015c66a4215809e00740268700835f001c54b4063800e119c1d6404f8ab2157403184130a9e013c10a81af036213d40a442158362001c552420f808a084c6d08d1a80c7018c36c41a58aca16ba031c37106d20bcc03181af03621564460854f029215241d38cdf00de365c5418cf10b2e0bac555806315aa13840d2855d0d9e1d7c3b78833040e082456b910b04c61a0c1078215043a089c1aa86ed1002364425c842a8087010c3af4aaf99224302555c3771a311c0603787009553015c5924aa7818a22e2552c06f22ad2a860e681ba953f0e1c54ed0c3038120060d78be316ea020456746ed835e06c43768801153a2eec02b8b22953b02040428b809017202c896454980a2152254dc2310bb9184e137861286ef1b6405e8377035e0da40d980f701ea12f414f4a97874611da54ac1cd21991b4624086d095270f741d54a83870a357a47ec6490b8a161a376c1af0dda)) (q (ReplayFast.packedGroup 6 0x6142b68558806706142b68013001200cc29285290a3e14ac31183ad08ee010c4e080e320f21f9c82740e3806614a40c285030a4a147c295856d0c4615a42d785a904b203940298043137221b42208009075a004c23b89c119a6276430189d50472253c0e481cd039e02e437d87a10606100c4da8481091215fc79e404384e209bc79b403384fa072c2b480430a4214642d784f5030a00cc13e81cb008614644e6800f13b2004c4d98151024619d47df404384fa072c0c2803313b2010c2b685690c4608844e0816304ae04f410d816706c60db40f180e30b5226e411c85830bd227544da82330c060e4c4c49017044a4162071c1850ada004c5b2851b01c504f61c0813c82c7061401989c10ada09f40e5862313b2010c2b485ab12ea058c11c8213116e2754062860305c5059e12b816082c706140198043229626d4166811710da111400f89c10ada09f40e5862313b20c4428185690b5625d411c8213041a275405c860310621bea0b0c3150435038e4e68013001e26cc0a88ab319d100ce13e81cb008606142b68569006616a4290862304de038a09ec009001e01d2071c56d0026003c2b485a90b5614845b2851b0702095c10d831502a21214175831b142e281c3048fba806709f40e5804304b604f407182cd0066078c51685710b022a1c26c826f056e2264184850304e2197c40f913d02e2058451f85a5130d038e13e81cb027a010c12d83090a06237415a80c302c607840f1801f0ae2160454384dd01c6043460f91bf0426209c4c3865f0b4a13120b1c27d027a072c46e80c3056a0614021856d05820b3c4fc8a870c3e13741388f1d051e0a4467c91c10cb504f6021825b04fa072c2b4813d0ae2078c1b2836d059e0b340b382b30c0a182452c85210a3216bc0b1824685670b8c16e805304260464174821b05e225e20b3c5030ad209dc06180c91196148428c85af11a2058e0298aa4827b010c12d827d039606142b6813d03c60b3c30f826f04e23d0a09ec04304fa0c240e585030b02160c1598a29027a20f441f87a50b1e058c51d852114b2169406489850426059a0b1c503087a100402c8894827b15a409e827514b2148428c8a750cea058c50942b38612140c3f582b3107e136426a858f143e148450d887904de05c213ec043030a140c479827d09ce245417f85710b02160c48988ff09b20aca17fc04304fa139c282851912160614479891506160bfc12d850303c607941b282a905820b3c166801f152e23dc48988a10d1a137441d91530e3e2e6c149810a8a0b245412d818511e6140c2b68623121208e409e891310760adc26a871f056615c40f181e5059a007c45080c70219139e021827d05fe004c004800f0a3a149c2d1807b11d6084c0b28151156e23e217fc25b030a23cc281836d03c615c42c08583122623fc26c82b30d2a2452159c2b70fd61814692427d830a23cc021856d0026003c2b4827d122a16a42d585210a360e0412b86231212086c304831502a223e41748fba84fb010c00485270ad2003c34a85ad04ae2a62021c1850ada004c004800f00861474291852708ee0eb40e588f3121223a4481890b036a0acc475832302ca054447c8cdd05fe07240e782e10b46244435a827d232e1b4c3488cfe84fb10fc2f341cb84fa14740e580130a3a003c0a880090a46149c1d6851d0ada004c23b869104de1214175831b140e3eec77b84811df512161388f4686370bac50584ed1e6109f600485230a4e0eb40c28013001e14742b684771382273413e8151136633a43488ab284fb14740e5c31902c9058e27381648087058c02181a98a4215a42d78009001e060e18a807515490596009800f18fd058e0218165030a058c4a7826f04e20c6a0b1c1cb0392061428181830352276447989b306220b840b141a9830614840d48a1711f2280c13882e300b221d20d4c00f002614640a882e905d63bfa0b1c6b103524574616913d04ea0bbc0b14183830a060c0e581c90a32061435886d703520c4413789b3139a19d413a884105c2308a12fc4350839060e13789d880870614021818304e22702110c00908160eb20c1c183008606142b6862302ca140c13889d910a623cc4a786b10622180c0e481cb039a275411089af174e3c3431f89c713b6132c28281a9030a140c0b180e30b1e22dc1b0827d06762482110c1cb039206a418886b105120d842c7850502c5060e02181850ada188c13b89d910a623cc4e08603018a121424489d5116e2e4c0db818305a233943348ba1044245fc3a1874721ba1fa458990c8844315a410582130b5e0e04733404382ca06140218221129e23a40648962844306140e481cb0dae08844ec80c914b908860d485030d620c44347884118460884137828905c2097a394c25104651b5e0c2826f11e517b62f485a880870614004856d0c4605940078d0b1a1a0c6c0e481cb008623cc48a8909036a09a409e88eb1082308c11082e111de23e4128831504360e0403a4043830a15b431181cd1baa073c7a18ce51e4a072c0e48d0d1a16140c02189d914ba06d413489870bda058c396858f0e3e0d8439983270512088417088dd13f226ac50b82c304a20c5410c821a8bdb04641748a17062a0bc48a1833f13f206fc4d540439a1a342c16e82e30622012c17482130d1e210461182210086080218dc96f11d2) (q (ReplayFast.packedGroup 6 0x8cc03f85b30a5a02dc33386f90dfa1cc431388430e3e20140858c250516274c35085cb13b520c616882cb059e207c34988b7058a26bc21985050302004c2b4837506ca114c43689d30496209c11988210baa15c4333863d01f2271c06b8694904f21b44de800f1312027c0df80851b7d20861ba836522ce08cc03f85b31041207e0048034903b0b4416285050fd6004c004800f06da0d9412e82f310ea008418e452d8bde162a0b2c52d02ca230a3f3c7e71161205681c81d51fa51fae45d802110e11f9e010886a8e6715a42f785d88e5b00ec36347219f0609c47ad469383021b1a2d2c863001200d44af88a912a6004c00780f51236027406980831b75141616782cb129e0b144a9836d06ca0bcc282430b8cca22a20c0c033059e0b440c0830b1152169410a844b0ccb218c01189568b4b0b3c168830b1152060401982150866169422584db12ad169618582cf10c60b2c4a782d1115206042b482a906da0dd4226844912d2093c220821b0b52014c30a91d1018e258a220c5690b590c2e0c084410cc6199416582c505a20aa41b6837506160c6c219844b089a169429686930a5a21c44f089f30496136c2bb8dff036a09bc4bb91d100a6086a36bc26f1bfd1ac6149828f1c251a566f28ddb039e3772289c1d51ed90c2e01989af116e0854225844d0a5a26d44e985771181060633182cf06ca0c2c0c0895f0a7a1a9c4b841818616198c1658365030226f429e86a713b5060616882c50596198c220830b0a260604358853d0d291ac634989e48d2b0c2c162866306ca0b4416584410a26060434986a713f50606010887f0a7a21c444e825d030221d2289c0130012003c45d88b7118e14f446f81810a250c2e18585a48c133c040e88f0a8b4b0b4416588b7058a22ec1b683650026002400782f30a27097418e430b8882199430082cf05960db41ba85a50a26253c4af88630876182410d8945060e1a544ad805b0d62185418546b1929e00cc4b1817509ae031c28688e919b2205234ac0330d1f113c10a4609859e144c4af88630876169422086650c121ac44ad460980a60b3c43182cb129e0b144a981ab088219943008009001e0aa41b6836507f201dc18586150b46258c179896909ae14344aa86b5049e1b5a185c3f90ad216a4185896e8a27182416582c506da0d94010869510e10c2e185851308a61a3c1fb883d07221e9420146d7865233f2358c44f17b51a56436825d05e621d2304c6090b491a360e78dfa8c1311043318665059e0b2c16282a906da1a5430a860912a61a4c4a746098d1a1a4c30489e7018e374c0e78dca8d1b00cc4d7886d137a1a344e0843b0496384c6e684d70526031408588f30e4205d436d8d368d2b15a418d844f195d1a4e30482910d263812304cdf504de37322d2c4410cc6199416782cb058a0ef42d285190d2a255c29686088d2b1a54013802310c51a561de86098c121a3434a869304de254c0e78dd28d2b372c6fc8e051bfe37f414884a9194e1c02346c9af129e230414881cf1c0918261de8e0b1bea373413784c116d516961de84410cc6199416782cb058a1694346860912a6218c01185ab04de3734349c26f0522375a346c9af129e14b42d588c10cb7073c70483c91c15182629685ab04de374c302c1cf1b9916ae6fc881d1bed169616582c513c226d42c7825d1401163e1b6836505e515664af895707622592296c021004e21e2295c2eb1c2914660048d7a8a0b09744aa44f5929206d44b944e792a6009c4f044d589aa27ac069893489ab035406b8924898b031c061890888830024200c2cf05a200d21afcf671ee212a47b5431b80660852171c8a9037e22c2170c2e10a820b8a184c44d04290bfe12d8033059a08542f781e285c70ba4175818d17ca1a7216ec013001e0a0419f8832856b0a3c4c642b386be175213ec03306f5091e4f583b113c108e621082148443103c1d6420d802603dc8a380fc83db073454f413f842604fa0e5c01f004600844da894f0b0a07920e4c0330012003c16681e3042a095c0d4c44900ed061606480c71141060e0098009001e282c08f892a82e3113c228858682cf25a44b6857312ad0596012885481c707b40d0404386320bca019c56900861484291803301c616ba019c0330026010c28c8ced02c9058e7878273201104f650c85bf131d03960ed834f097a067a071c00f0086149429185210012060a019c00f0086149428c803300260544071813d1415010e019856d002600240b885270a3a14ac1d684770086059c52980e512fe0c8c009800f02c503960b88527006600241d680130a5615b428e84770086059c5198909001e082c02e807b1cbe039401982731c9d05c62b681850c46059607280331fee09cc78340e581ca00cc0c2856d0026002400785270a3a148c29583ad139a11dc4e081670d26058e671816502a1039601981850ada004c00480e50c4627040b185290a3e0eb423b816682c703940b18185002627042b6862300660a040b884770a5a102c0b341718066002461884f702cd058e0c2800901ca27042b68623006626cc0b18c3102ce13dc09e416798f23f7c7fe84891e11058e0c289b311e627640198013001e27340a881230cea3e72072c033030a004c00785190a4a03944d98151027b0ba41758f9c81cb14940d440e38026003c0a88ce28087) (ReplayFast.packedGroup 6 0x2e762c38b9c82170a3c08548f389ba14c412f4185848a093c43540c3830a030c479497b869608ca465c1e103ca096c2c348b793ca26342df89fa8c3f330430f44c5835a06ac42a430b801e094404f40c3830a030c45b416582ca0c2a0c2c185098a232a30bc8150c2e3f4c0e8900090cf0dbc119485b90b6219c4bd4bdf8ad2175c2ea8425069611245c84a67889e16b24f5c099046924e61a391448c5b18b449c8a668c5b18b4536862b13d52f761a38c5e96af0d2c5ab4a2997ba29f42bb8a2897bb15d42bc8a2697b70594346ce290d1a383230bce010c2e38425eac44908812aae8bc85ac9207008460648eb84ae16b2433c85b10ce23aa42dc85b00ae2aaa42dc85b00b6240a5e7c87104ba21d25e6c9f3142209744e94aab90f6219e555805d10cd04ce2668132979709541194bbb813e07625d8c05302512ebe02d8128973b0024166803703c92e6e00980f9110e21c4431885501ae144a5c8c11b0b591eb68cb82bc84bf097c28387ac970f007c36d4b81884a2dd6007809e96d31094007822d013d2d7e0078253013a08c25abc25304652b7e56f8e9290bf2d5c48f808510bd2d5e045808310d52c960c08b24967f06040048b2306fe2a5a592c581152d2c8e0048b1388a600e2583c7290b592be62b48449089a16a2575c3cb12ad0d7e1af8aeb095a12c480e4aeb95d641ea57ac4ab20cd2bae255902295cf0a447c44adf844a3a6a452c00f013a08d234ac009006d144e34a851315bd036606c84d51149144e0e6851295cb247c06a88b095bf1a547ab81d11ebd2b562c684530b112b3e56781d103aa3a8a567cea9039a3aca565cf4d05223d4a314ca190c52284a545ca8b04de09c47964a8b96d23c12316c6290c5a27ea49cca8b0c5e27d2349c00f0135025e34980970b7e16ec5404183884a085208ec1830246047449c4a8f8d6a1acc53e465b951e196c0ea81cd2025196e70c85ab8cb616aa564c24d0bcd2b1e19e829e95330d3c051460982ca1a520c5c293031518163028a990c112b160408edc81b305dc25184d501b222ea12cc2590bed2b0e19e829c89f7146c27d4ac18a36085252ccd1714b12afe00c8828957b18fc5ef4abb800e104a55cc237077d1d662c98789044e2bd43ac4ab58bfa11e2559c1c717152abe0268cce954b094c1a282328d5b0f743564aa3807e1aea3cbc09d0f2e027a430c38f10c12a660e681d51e31274677489d11de12146286885093a312a47764851887a21424e0c1d50cb519964e88a0f04ba27c213dc31f04f5030e06180c51381169607f86650b492a5e12d81e2951f2a3c2d583d107963f9a547cdf71fc207447e546059ba618146e54a878a6e14e45d847d185a219aa3d2c50d09a61f443d2830295073a940e68dc0902b185c40a8e108c2f07340e78e3685971abc29c862f22dd09ee165861704f529ee21183db077529d61e48956921f073c4874a6b8cc23544651858c905f17f44174a5d892a332a52cc3870ac5294e3248a3f86861aa251dc4771467124410a4a2d8896027250fc3ab1aa211441bb46ad877a1ab4209482f817a20ba0d7c4950bf60e940d783aa943720d4579831702e927e65c9864a93b314a410a49d5806622ba4e6c6c30e2203724e3cbd901c21c6638c881a938b0cf41a38148937301e42d791730db126d60bb84a301f91dfe00383f18972200423c418f8b26158a05ac0b507e2063a259c77f0f7e12ca4d7c449042926ae00d8ce50e6a305429086ad0429261e1ee84b9077d26161c6856e8d971b2c22d498384c22bac5a24981881e11a24bfc36306de08c23c4c0490f1125de138821318a925d6129916503c125be1488d66928325044b2c3c91be125066508fb0926b0a44232492187da00da48ec1cf0522243a48ac14b107a0542489c5eb0842176447f85d4922332cc2be485985222162036c06d0c151d962a68f850976419a2a6c4b9097a3dda2a1c34f033d039e04083370a86153407340f3886e03ca282c3b90a0908ae89f87650455242e16681e0921317ec69948ff869a1a9a474c491074a23442aa83b9081a0eb469988b5000a15942fe87d911d2173447bc5a9197e16b2477cc43235a304a474c55507721f64215809b03b6356246fc1cd11bb0a443a848d19a3e11ca460d105197231d22f6c5990d2217b245ac3ad18020e92456c27709122712450c38f09f11b6e6098779088d0d7637e86db0e3e1f441ae810a86230b3c0d941598622056244cc25b0b062f5a32fc57f0cd50ade15b865e90a7001c1d4485187260fea0c7c32d031d210630a866885cf0b4408a42a585ce1e64152483d8682068a41dc0e9033d20d664180aa90631484347475b803201343ad832100e918de18b8636904f0b443344821887e178a079c53701e5111e22388b48e5b11243e746c78bd2476a282c44b07e9139e1c38baf2181072e317899e8303072c01982cf058a0b4428288bb046e139c16582c50a0a26bc168818100120b3c3964505839614140c08033059e0b2c16882150866112c226881f0b160594363886d13a620842bb89b49043092c7078821037e262240ec6b1052237a2349c995149616e452742e384ba04f2145c2e31175072e18d82cb05a20a2c40e88b7039621b2145c2d105960b3c40f8693116e20c44da84db137a0b144d784330a0a0604154837506ca21b4413824b22ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac1c38f27070a410c23688b519ca3f940888e2101a21d94184901b15163312236c385070e410c091c40b042900ae1c38f2700560e141c39043024617ec24a90690612101428689091c4211b408087651eee15342f68b9903b603d22f6c387070a410c20283ad003a00242aa83830bda1a6c24c90628bdb297c06380c513ba33bc48c4309870e0e148219069092a0854206840b0d2239ac45a89090d0a17b428f84f720ce418c3528faf0d36055c48c412380560e141c390430706419418486ab042a00cc2059069116a0e941d68ce50246001c7f28e2104ee04043b2854d0e0a2e6435b4705870e0e148218ce51c4204047bb90651fca09dc83480f503b61ade36390630d3609fc4ee46ab870a0e1c82184050a1a0e9471083c307ce3f94080906103aa09dc60987650c37194c4884309870e00ac1c290430922118410a8433080a14347108101020a1d942a6830907ce15fe2f98cba86130e1c8328d731aee0e1483086530cce29dc51e850707f61e9c3d088050f8614cc29a8531151a24fc5268be706121aac4d48a7f0b66186a286c40507d2006c1d4441b8d6e3232015c3871e4e0e141c390430056104e20580dd880a0852065c0df0e3218ca015c0dd0ca2213c1c2838720860e0c46280cb119a0e941d6850d0786006c7f28e210246232421a83fb0f4e2014209906103aa15f42cf802a882715c42c2857f11562b2446c4123846e1f64474846b0931032e46280dd0ca20e1c6b98d77070a410c24880cb119208dc68e83a91712085462088a280d701ac64585b0819710d41c28389070e128c23d849108c2234c283853107f61e7c3d087a90f8e1f0c20d84f100fe046409180cb11461c1c0b78c8f0ef9048e08c811f0246229c5fe88be81bb0e1c6b98d77070a410c46d8ac120ca2d0c23d849108c2234c20988c51a32347446480dd0e1e1c144044d1d870a0e1c8218237171239ac02c88569a33231423088d3092211ec06588a30e0e1c4406e88c9046e0ea45c48215188301ac645844d0b610376283838507120e1c2518531086a0fec3cf87a10f521f1c3e1841b09e219543b2817901b9104e46d8ac116860e1c1c2904307470e8c202839d08252d0e1c390651a322332560c84f070a0e1c82185fb092a18743488ac11a66018c46284ff188239ac645885700b2228a560c385070e410c20784051cd6322c56088a314ba055c5a14d198c0e32a613f88b889cf0d5c65484e68d0710143414d178b320a0c2f488f69a2b07646504bb7a26e1b740f78bb698cb20dc6328d0e95371a9c54d4d13a21e31da416c2eb105934461758ab08d83120c3604d0f83a215ea279c26f16010c461d584f30751075e12981e2821b095c188407189ba454c38f807103ae04325f9c77519522fca3bdc17904461dea686c389209130ee074809a885f12042178c3a9a17155427f4d078b2e39f2682cc131816329223fc1d508fd08ee0e28415043a08ea2e2c3c302bd06262fe847508f20e3c2a28bc3031219842e283a707da161a681c4a3173d2fa620b8be90f1134062cb829110170bac4054cff85d6448267ec4ab01c12b461c28ad096c32d8450a4cf981d6067a165c4cd059525364a68949002d33c61c6916c96c714fc0c644b38a6e0ec426684b2906316645b1454b8a9620c2674c04916a52a7602482231539337e02290ce99b305240a9851f09f11c0638080de99af0bbc3ac49cd82f2011c08089cc98e311bc6388d0e99ab0a9c0884ccf8a622c6c16c4c4f80021fa40ffc1ff03ee313a664c1cf1991332e2cb90529993432c50a4cad8522073c8778cac998b0a444944ca3851e328a661c0492229314e6618c531d59330e1118227202920c61388c12900717c42c443d586da0dbc32f857f07a904ee230813a81df03bc15e44fb906213ec28d88028ec309443b0414f80360f7c209814f19ed304e0ea81ba84570ce4115413f808a04fa1aec1ab06b9029e15780a682e706b40b94bd59826307a5b7c44d17a92b2e5b78aca997f02ec0934cb98b3233125b7c0d116dd064619d8190978717e45e14909892a24223c4c5950f1120ee1a3883a909302ec4244cb5884e0ef23bfc5fd0efd26be28d89ae996719842fc861d063e2ffa657c0bb01ed1b2e1c486ca994f001c3564ca385264062650c4c30c9d325e0228e52992304047914c8f87862e2263fc0891e4531e61a5834501e931d613c862098af089c62b430792e60c1c4c44c73822e31a6004803885a7060416949bd937a16fc4c441918a820642630c25303c20d941194c5784463f4a62ac033135d0ad610982b498a7089476042b59d46307c15a8e90982709c46094c1f983e3aaa609cc131dc1312e12e898e988f0a441498f6e988707948bc81810b0d30c61128eae985b08946df4c25844637120b3ca2902cd15e64c889a70af2252260fc2251d45304e1128eb6854b134c1524bcf979e21b23fbc4490fed2f960c1809c958b003c04e82350c2e2f945678ac51b7a073c6df491b9236002401c8589001e026c5f28c01129225a42dd895e980328a4562493186ea045a42fc85f126221fc0408994924f249c43a8081131d2f9642f822713292b165678dc49237162c0048039123628a440a90009237162c007809b1236218c4a4816715891bee0048039022101a605980690df6289c52b8a390f420c0a5f1c63d098d) (ReplayFast.packedGroup 6 0x414c08282150a0600cc065904b00ba261424c8cbb209a1a942cd869b148a28c4470843d07f6209c3d18a8d0f3219541e940cb894600ac00583851a1a12ec7b984b920a20384050904f0ca60a4c06540a1870a002c68685fb005612e482884bb1ee6128c09280a081c3002c1c2802b1a1a12e482884bb1ee6128c05080e10bf6049624986910315038605080330a06015c00583850056343425c905107060e1c070904b20a601744c2849919764134352859b0d362914518843d09b60fec58b83d280bb002c1c29053209e015c0158d0d0972414425d8f73052604945d3866906ca0b3c353810300b904961c2800b0056343425d8f7309724144149846320a6015c2518725209a1a9434d8b2d151a297c40d8607191103861c2800b209e028428180570056343425c905109763dcc1c484a30ae2194c3338a2b09b6038465a8ebf024a118c2358a5b14ee0a4c20d89c7091a05e40c38be10f710496050803307061262082c00b070a00ac68684b900ae15fc82580e10b32244a070c00b070a414c827802b1a1a12e4828904d0d4a1a6c2b886530cce2a32050c00b070a414c05083850016343401582150972414420a837b08423afc82682eb0eb10286015805707790176826869b13f9015e00583850056343425c905109763dcc251829300ae08541f180a11c2e19cc7914057894600ac00583851a1a12ec7b984b920a20a4c02b80e10bf6124c348861d0c462de41f2805c81c30e1468685fb0196037c32880a1042a124c348861c81431c543a6838507c20f8c8258e171ace403a02ecc911c2d015e015800b070a343425d8f730972414414983b90786128c82780571c2e305482586670ca6271c5ec8a4d019605dc40880ff0fa615f40e38897006a020c002809d1d7d016600c803480af0e14005904f0056343425d8f730972414414983b91aba3584251801f00ba08541fb80590a060e04791811100ae040446488c5114e032c21a83fb0a7e195458d405d870a413c1e1905107c2412c333865317b2032c44b881100422a1202cc3850016399400f802b1a1a12ec7b984b920a20a4c1dc84a307ee015c00583851a1a00ac82983b909763dcc2b084a300b2029475f809d0142014410e8fa71e460bbc389867280b3002c1c290530056343425c905110e62e64363889f0d36413202bc38520a641440bb81db01c21b1c38b904d103234b2005c41300561cd40058057074a0f741ed8059097612e410a805d0bf61a445bd405d8a0604441c283890cce017479b8f391e66194c5268a3d14b6236c21a84d707f62aa4246405d874a199c08883ad003a0f0c02e8105024a07548408f7f04ee040465441059bf638bc7168e2904ee194c13f89d680bb01746fd8e2f1c5a0414714405d80ba04967fb8ff31eb63fe4035c6530202236a02ec05d00d63e0c7bf81058c3611ba035c10117a22314372873f10ae06e4237805b1cf101761c38765211a1eec5e8405980560e2439a8e2700ae0e941ee90751fe207541d6801d1ce63cc41e1805900560e2425f8f7d17a21bac68d4059a0f60e247f888dd204d015e015805707520f6c519837700b2014c015805707520f6c1d383dd00161cd41c183890946389c83a907900ba01ac0db8ba70cce049433687831fe218e41b2837505a6075424c9027046641dc112894a80d70e241ee90750e6a389c6c18d7f00a60f0c23d838514ee293451e85070a6210d416c87a10f863fc40ea857d0fe2137c0828f3080bb00ac02b83a907ba0e2483a87351c4e360c6bf83db074e002c1c286570ca641ec25f8f7d042a140c79881110202232446288d3086a333a02cc02b00ae0ea41ed83dd07861cd423d83830712085401984911ce63fc47138f3120ea41e40ea827708de1cfc3a286e50e1600a45e890f506d63df40558fb480af002c01583a10779002e01583b9074a052c2aa86c900560ee41d48b89074a052c226806b0866155439a83850712056402b887d10ba14541fd87a7107e002c7398e531b6e12ec0888e550202215a005c00900ba074c434849d0b3a118c005405782b200ac1dc83a917120e940a5844d00d6108c2108007000a105439a836b097612e423189150016167413a828d00ae01644be428d920a016c476415980560ee41d48b89074a052c226806b084610842198555000e001420a873502b20dac25d84b90612044435289011232243448b828d11450dae1c48e731c4e02947684309897612e408889150d4a09d402c8a45146e287452088c5051b19c40118e3084eb395c73e8e7b1cee335c724415980560e1443e888d10ba226c28383fb0f4e20fc0ac82750c0219c433a849d113e21dc25c8b7e83a718041c1805d02b221a444d859d0c1d052e01583b9074a11ec5c483a9082a1cd41c483a706ee085424885251ce63fc47138f3120f209dc57b8007000a00041c4873f0e8a1bcc3858b4521ea3df47da814b190605dc76880a5011900ae1c4838720be0e141c3904300560c2421984050a1a388467581d3074a0eb4088844b07ce452c002801d1fca03ac830809d1cd6075476380a510c9074e1c38e2101fe35cc6bb8385208611ec2308495022233cc08b90651e4e2e4c06880eb05520b343b2880904e63f94384870b139e26c44a8892313ae26ec3a1880d051a074c29a86550a0e45fc1b5860c86130e141c390431466)) (q (ReplayFast.packedGroup 6 0x16cc226842d01c2018402f80db074a12441bd40e181ba001402d85b3043a0e1c80d82291d8e2efc04f40dd80c2017c1d4806100be114c1d68a3301b7049402d40a180b60e1c112901a80c30e1402d8225201d016e1c2805b209a018475f8223201d01861c2838700c2410a047c0bd224501ae0058b0280b701ac02d83870712417c04784910a1a0852047c05f083d016e035838720c6017c710805b1fca023c83083a503aa0e241c3905f08f61254793906504ee11bc3a287430e161f745a28c9f0c16419c3b286510bfa192c142890f2035023e1c3805f0712417c1d284951971016e03583870712417c02f800b160641940478d23075a3f9413f82710bfa00744dd90671cd621bc02d85e52035023e0358389070e417c831808f00be002c5818cb8811f01ac1fa838720c6114c225821d0b321762035c06b08da023c1ed8a3300be002c4688d230aca2ca410a408f811e018424e805f001629ec12c85f704b61cd47fa8815128e2574432805b1cee0074026872a811f01ac24e808f0016017c581908720fe2fdc153825b1c563fd40ea911704e22542047d0ad08da0f7c047805f042a12440058b03078223442e484f70a3a036c05080bd015206840718365022d0286270819d0141036e3bf83ac8143199c15182d901b63eec847908d05da028206dc10501020382047c46d1da642b402f83df1b8610d42828215160623a476b84f71d4e3b6c74e82ed0a9502366e182231c1901ae1c4907700c20e247688223204d01860058c1080bf0e241c3806b20be017c24e814c80bf002c1c4806b070e417c0a682a7029a103c1c4806b1c4e41d4005838720be03741b58061038e017c2ef9139005315ec2cf802880c30e2403580da80bf0374005806b06d622240a6816f073a220c265839f0786224c1c48e731c4e41d47688d831afe0e1c82f83f9070a00040e3802900c21b9c37482490dde1bd43f8805f0afa144418683c1082a0d54046808f111a14d419b811f09e21f343e58c230f7a1964245416f80d6055e1c4800b070e0efc82f40db84ea2192035c00b01b601ac1df812f817e106c34740db80160e1c0a6806b017e036c52e906501ba3b1c2398ab520d23c9c23d839d20ce09cc17582630ece1dac3ea90bb0c16327c32890610e4a1e2483140db870e01ac05f814d01b641940058cb681b7002c30080db00d6037437f83871aee35cc05f815708ea17f4833829306d23c9c139812e81b7002c1c3806b01ba1bfc6bb8d73017e053465b906502de05dc09c83691e4e323413987690e22055c0978fe504fe036c07f81d282df0e1c0a6806b017e32dc83280dd0dfe3b1c793827304fe26fc491808310dd055e1d1814c825f0e2413f89bf139226dc4e18437090e12ca096c28501f90286000817905262b72035c38700d6002c0a68f270142419466d838081430e1c035800b029a02841ce8faf20d20bb406e8ec7000209cc0c382630ed21dbc3888727025e13842398471017a17f47bb906702f20a4c5a8812c825f05341c3812f02dd0286050800b029a055c24682d2830f09cc0a6838705da098c3b7870b21ea05be2078e6a82af053400580a10706146c246814522d102860358387029a101c73584490aaa3ebc06e8ec71e4e05bc0ab890710ba020c04280a1229e23c2035c00b029a0f0403581870a362ae20c3c5fd0892355c238839d157501ae0a68ccd029a0fec66a814d07f6061c1df82a706d20e04333806a830f0534153818685b33e1420982d8830f0f0406e814d07f60efc1e1839d073e0d54239819d0702199c26f818708163e147bf8de310b23da2205c4fb0816194c206440b881629a227dce2902023cca26fc38911b6229c20981791f7a2c3c3298fba88273e147bf86531f05103671781011e7101ae06e8e8b1b863b4c76c8e9700d63b5a1fdc0bd09760efc1ce84fb08e505361c2838720860e24824800b082605347b983bf135e02f420d82e513fe11ca0a6c38501ba3afc80783851a22414a091c3fb10ad0376005814d01ba02f41c28123029a0e1c821841b115d03760a680dd09be103420d8236881b0e14091814d01ba0e1c8218f73201e109c82680bf0819137e1c2838702460efc82144d7817a02a224ec00b1999048e06e844902451236290821488db002c1df440b81aa24fa0a6c38901ba0e1c82f83851a1a102c1bd40dd87120e1c06e843520bd037620980dd086a05342078387092a41947bb8e6b070e11b4147901a88db0e1c4bb8fe4829b03741c384351eee002c209846d028a053423a90651fca17f41d59067003a0a4c4bb8e6a88db104c2278122886b002c1e040dd8826002c05e80dd0837146c29084728827002c1c283870782410a206cb6d1f4d101600d90fa87f7229c04188c887ef1e643d543d380160eea1dcc2e905d63eca1c0c4950bf611c2184c28f13050b665468a690c5e27da169c14508e50a3622783ee84eb074481341d384ee23d455389c2835f14a448a40e181c224ca082c1051105062e2fd8b7b0a4e147448441879f0638b40808f3682b30854248840c82970e14686801d00360daa092c389044a409a082c8970c06226a070c93f0c06250a065c3db074a112467b40a1870e3ebc7938e6b02de055c472405d87ba06ba02bc2950ef500ae0e788dc8017002c015838507060e1c68684b920a2015c07080a1209e) (ReplayFast.packedGroup 6 0xea41de8a010b563712092c013001e00244958a05046a172c47f834d0b66284431e8b5f14262b541028874823f04841408a0b140a004c0078009036e24ac29f8a1902de0cec11a9167030e16cc4ef812510961ce408f8112824b0a04505856d00261a7c89f86710c4e0a443158a1719ba284c4208476823f03444bf833b050200cc5b1811f02ad038e009800f050200240db892b0ada11e407180fd024a061c0b7412583a60a0450280130ada11e409081b701c603f4161800f001224ac31f8a13024a08d44bf80f1081203ec2d9887510062844102c95501062b3c2ba86da824b0a045028a09002615b423c8a0b078204d41d88a0101c200cc2b4898f044a070409285d883a7048400981b70ada11e407180fd0586003c14080091256083414f834902dd06de0ce828100b6282c09081b717d628642b680eb01d2282432789df0c5e3ef484884ed20f506de2b68013033a03ac23c4121850215a409080f7036e17740a18a05131e04f481581c184463b520dbc0130ad208d463c82b281ef004c5f580f7034b2e6407a41878ad208d44bf9167081217520b7c281140a15a44c785dd027a022c76a4121850200cc0098009001e04840a1831d02de13fc505416f85022814009800f033a0024495816f131e022c270818713be034c74b418785022814009800f033a0024495898f011615b423c85691732177409e8ed482df1384009800f05020674004892b006625fc09189df01a63d3c08e8157a2e223e20aac2e905d63d520a6c2eb1f25052e572899e82870ba4096c2eb1f7d048e09580f082430674071c0e10a020a040098009001e038c505892b020204842768f7d1a223b42090cedb02f23e1a080c0e11e9e2ac474e40e38002038417482eb1eaa238c75040e18a020a0466e8a0b05d22e12067c4d5051e036457440cd812e217c6e340c98c0a374c6e88a751b9d02b612389e4814b29b41d88a2e80f300242c3858d0b9a00dc630406b932626641c9899080bf26544cf83b11321016e01984fe807b038c07b40298b2a002e8678001870a002c807805b0ac200041c2800b007a1db4148828f20a200a47b9403d870a002c1759052805300a41c28387001620bc821400b815a0e1c83485610002016c05280c9041601ac01e80ad070e002c793847b00be1d7c38580cf02aa01e2064c03d015a0e1c02d80010ac208143ab90e5037a3f92035c0ad070e00a40058f27092a4194735806b15ee3f92035c0ad070e016c00085610e8242ec10282131fc900f605683870052002c24a8a8a801702b41c38fe5007a419c014806b20ca09c406481c700161864149827f1eee272405e812d0c5e076c4ee40c9870e02b47f2806b20ca09c413f895120360734064801b1c4101ae02f806b0051032602f83ac807b002c01480ad00be0e1c58190651e4e00f405e8f772036016c14781c521e23232062c647164e193a01ec029007a17f45198474807b00a42fe80c908ea031401e40c9815a0e1c793802900be003442980bd017e112c1f48f7702221e5c0ce8e210202048c76340c5815a0e1c02f80291e4e2c0c832805b07ce3f9406281c708de1cfc85781c1203503162f9858a807b02b41c39061007a0fa471080ad070e017c0148f271606419402d901b03a220dc3a490e508de3f9201ec0ad070e418423d805f00523c9c58190650bfa3f9413b80c5007a071c237874321ba1d74325403d815a0e1c7f2803d01fe0334384874318263424710403d870e00f471081d510ca256401188aa818b0e1c830847b20ca189c32885bd0cda06dc67082c50c1622e44e489b712a226c440784d1004e073c06b877104c60ca405340ad80160f04056802900be03142aa849111d214740058ccd1a46159406482590b5d032602f80290016031424883ad02420e92062c00b042a0f6c1df40ad815a08e421a40ad80be00a42488555086a23a428e87cf015a17342e885a8811f045c08882c3011d02b602f80ad0e6a016c24e894b133623c430280c9018a262c67988b2815b002c07040a585d60822014c389070a34341c3905f00be00a400582a7199a389c83a8ff1014a082c1098e73009a2d72052c05b00021584689820480530e241c28d0d070e417c01481431c4e3b4402f800b199a41d413a895d12ce21940a580ad014a0ea41ff83db0f3e1e9c3d48805029a10b41e0414d80b6252c1c385b3057a25ac5de85cb12c22a1c20c402987120e14686838720be016c02f80010ac2071c0058157054e33341e18e2720ea05342ef8899005215ec0a5836b0fde166485d8205041626e20a6c38900be0e1c82f83851a1a002c6669075054e389c0ab83c3038e3b447f883c1082a05340a5836b02de1d5c8728c77041616c48b986d900f105be1c4805b00be00042b08209040a082c8b9907d05de3ed20a6c05b0dc61b82092c4530429037624a82370749036e1768262814309bc793405b80b60282030c44b05f5016e06d80610016037402d805f024a04841d68491020a0dec1e0412196060e8469188d10aca16b42d483230241049602f80610016016c1d2849107760dec082c227044a3ac2070c2a7199a079206ec0dd000a0384229810500b616cc10e8387203608a47638429013d041603080dd01c20e84229805b0b66017c1ee8bd704b2002c06d836f1606348c46881210349038607083d300b6))) (q (q (ReplayFast.packedGroup 6 0x10ec0d6853d01a615a42ea86af0b6601fc22984511402280c02d8a0b0a0e097c16584db141203ac45e4101801e034c067803317c9034e067811d02aa0a0408986a51432034c50481010c5218bc0c08c9b13bd0406000817702261a9408e8281140a033c08f8199024a3f1c85090070096165c544856321c6416c393909d020204c42769094824b286409e85b71796284208fc1130d4a0a0408e8a05024a3e440cf834b0279044e140811d140a034c067807f0ada004c004800f023e28643278155068e055c074831d02fa2a945e5887512aa00d4089417d819e04745ba411f801e1aa43088a98823b034c067856d02fa04743278b590d520d3c349411d8502034c504817d13be1a9450c862f0a721abc067807f006608dc50084cd042a016c08e8433089a1124505898f10ea2844501811f035a093c28391b4823b034c2b680130aba0474070418d8d6609c41348c2e82fb049414080d31412033c0098009001e063404c834702ae263c43a86a901d2090c50c831d0d5e0ce40d5829f18be060415f8955006a284c31489b3004205f41348e0483570a040698a090012003c009818d02ae03a418e84d1019e02644c783470d52286419c853910ea090c092807f0066189c11b8a01088a008c05b86f906ba210c3df869d096a115c27184fd1415063614281250502034c50480cf00fe15b40098009001e24ac29d818d0d52286419d81910e72212c0d58627227e157459980e08357004c65582a2831b033c0c3c3450d25049614080d31412033c019856d00260344092828f13be055c06a81550586016c2ae829d14160d141bd898f026a0894255907682af0a8c2b68543068e191c0c0829c82ab003c45280a2824b034c019856d0026038407bc4ff08f1034e14080f7140a034c4c786111432033c03f80130012003c3cb809d10ea06645ab80eb179600d44aa831d0227284401085b70db615c430b40f780660854219828101a6263c3088a190d5e033c03f80130012003c11b844d089227ac27f8a0110ea2844501892b141606b412785070a8203dc45e811f236a1c8c26c86f9142646ac0c0819101a2044a08fc569024903de0d684db0046154c5fa844681a7034c067821d03d21a4a069c21d019e0a0401980d3117a03dc3498cf9042a0d3c08f40f78502034c45e89df043a033c007828f01ee03ac04d40d38502277c19880cf006615b400980ff03560abc06980f503321aa450c86af042a047c27f8291037e282c4aa8533023a12f43248ce3044a087c89f884d18460bf4108810d12f10476112908881a70a044ef803300260024007811d01a60a3c4958543042a047e1408a19043a40ac09e85b9140a1134508411d81ee3dbc08e8f5704de3b9a08ec00106b103de11280f6820315b400980090a9103de0008f9306e63d42077c393140d03560098009001e035418e40e3888615cc41240d989aa036446740cf81de038c07b831b023a038c077831b0896002401b80f712ea0594706914f0246055408084a3019d04760098c7902362dba080c0e301ee08d418d84210896087407784150502048c0aa828f13be2b641dc40f781ee0c6a06aca0901aa24aa07bc0e301de00cc2b680130896047408080f7023e08e40ab8abd02aa2f8c2ae80cf01c1055600480370502004c00781551bc60c74500802310e9055e07780e30012112c01b844d16de161c6218165025b059c090cde31c1e37146888e3a823f0404071805b002610c40908d570d49040608e80e3089a016c140856d002615a42eb843102420a5c6ab82a3023e2b2c4ef898d02022e12090c0e1023a0a0408f812d131e08940e0411f85020ba4090411d81de038c004844b006e1134009856917d606740d085d706ca0d9c1a3843103c22f4c2c581650cd6059c71440ef81c615a40778beb229e067407589d5063610c422685d681df047474e80ef0502249c08e812c82030bac1118ea081df047407182350202047c18d8b85046a16cc07185cd16b2016c224815710f628d44978a4314720bac19680ee82af00041fc800901c6112c1d4882d08660ee411a85b30b9a2d6410e84150026055c0c38329051e055407e84a3076e119c85f81c70a5a00e44a087e1144624b45138879145e19f4077c53501dd061e49289fb13de2ee40d3832d0a6a1abc33d8507078e2e5a0abc0e3089608d410e8415050a03ec5dc8c690a5a259208fc4210635040611a85b301c6173402d82810ad2282c5088101023e0fe4283843f10ea0af440287a70806049602988f6823f0a0408f80e282030a040718013001e00244958101023f31545014101850221d4140823501c61734508805b1416141c1fc8b5914320cec29a85b322ce0474019856d0026093c0808477047208dc500835101de0f1c1e784d90ce23ec45098a171972354442041018502016c5058535020203440c68737232e208208ec28100660ba402d811f023a23e4092892712fe45c2092c28105d2038c02d831b089a28442248a03023e04842d9811d11f221d40198baf175225e2090c235131e249c0b7411f81c60c6c226856917d6453c0ce85d701d6275421840e38286038a052c0a50b7e017a071c03309fe004c0078281001206dc4958a05024200cc071811f042a04944c7808b02ae05be0828ed482af00cc10a80090ad2176417f873308a2114c4aa8b23159e) (ReplayFast.packedGroup 6 0xa741a3814b01aa047429541258ada193c0ec80d8823f0594004803b0c12378453a8dde80e300cc0388214823b000411181fb1b75044e0b2800900761634096407180e2002402d8013001e1124089807516de2be4191821b06ce1a1a089c1130012157c038844d08921bec0b280390b1610cc02d800f023a014c32691730416049457c8033023e1a5a092cdc11c3238243448df6823f059400480390b16049408f8512824b18040b28957115225a44ad886309b6093c1c980b912c61bf42ed861522a6253c0b382b712d9047e0008605023e049414781cf07fa381a092c0011b7e37d40248c3c823f00046e28e0f0dae33a208ec0330e062dba089c15d00e2002402d80330026003c10a844d089200dc0f28c430b0e01dc0c081e106ce0dbc0d182f31832054a011c9911162008c4354071801201c4151812b0c82044c08e82c1006e078208ec07105461904095811301c300cc03cc2150b1a002401d8425089a059c0b280e280e301c408e800906f901c6092811d00f200242af80330ad2047c038863d042a0dec212844d08922aac2c5816501c60424706858b01c608740df80e112ae051c1e48e1a821327844a9857713e5038e7078e3b1bca123c71b4071823e0494313811d00f208742b6864911961634098807102ce383c71d8de5043e0a2c147848f13c227d407189f280e301c42e485f706ce0422098c11d1196047c0b2411d823a049601982150846131a08ec18106ca01e410e80330ada1924080c11d0d51039640e86b11bb901e603c899101ca040408f88b1024a263409a8131058e163c6258988826b264401980130012003c4a68027042a11344d2858b0aee383a098c1e106ce0dbc179886b131e008c2954125854604ac3208b7d1322004c004800f129a16342bc80271c1d042e2c78ac281cb039425184150012119c0e3803909461054072846715b201e44c8811f1162009c26d82ad00fe21ac222824b016e1bf438f810a80f3039425184150066002403c8ad908ce071c01c8215089a162c147851280f3040408f807902ca383203cc1e504a601e40c081e0823f33ac08f40e581ca00cc1bd901a823f00cc2b682e7022a08541bd84c706ca109459e40e581ca040600480f78fb600da072c0e50ada002407b831b084a11342248423098e0ea408f8b5918c21924173810102ca038208fc56d131e26444c6886b14a603841738023116103de1518ceb0c820c6c226842301ed039613e80e5054604ac3208113023e0c6c22680f796de161c621816501ed047e09582a30c821a54089c033001233ac1618215089a43ac01c40e585aa09f402d80330ada004c08982150986131c226844901ca26344f089f313c621c45ac80990d6a19244fd918b124a0b9c2a08461003e0a944f340e5851e0392089c27d01ca00cc0048215084a113422483a9051e04060048037131a278445d887118c2008c4a9858b0b56388a07bc1671c4503961758f7a81c30a3c6f040d392d225c42db895e80b7050c02d40cf937a276a038c00f089a027a02dc0cf0066034c08e811301a603dc351828100e2277c2d980cf00fe15b400985cb045a284435a80e502da06040d982fd026221d40d68101023e255415686d30512016c23c80e0823f078c0f08571170d0406140887501a603dc2e58a110b661eb2072c0d301ee174c067800f013a0a0403889df022603dc31e8a130562034c2e98a050b96284421c821d0d46189c067807f0066004c004800f0a8603940988cf901a213f443a84c5063a303450580e109ba338c144818d0ab503de140807113be044c31380d30b66033c2b680130012003c2b48a190c9e1924357811f066a06044c7822d045e06cc17e810119f2026443a831d140a17543508b2512aa1314157884d0496308a038c1130c4e034c2d980cf00fe0a040098009001e04941a9835b01ee284c09a8b9903d22864495811f0a82263c89f822f108e212c8a987390322034414e81eb05860afc4aa831d136601c413982a081ef044c140863f01ee286209ac1250226034c140856d0ca2191c09a8b590b92263c1228a10826b044c069856d0ca2191c3518125019e0a04007813502ae0a7405182c10b9625541268a10826b0a04502811301a615b432886471412133c09286270b66033c03f80d1053204d45008131047a15a44c785d9048225542c181e28263034c14085cb1422093c43a41258226189c06985b30502004c004800f024a286431f8a13026220ec2a1831d053204f42e985cb140a284421c88250ae215d40eb8954827b034c0678033023904d629b83b101e61f0425b41318502049450c80cf01a600cc08e80d3019e003c2e9809c824b044c31380d30b66033c03f82810ada004c004800f0d321abc08f898f045e03dc509864703d224ac0d38541067644fc423884b1086454c39c819101a20a7415482c3057e1ddc18e89b304da0a8207bc1130c8200cc2b6801301ee033c0698c110502282434c8033001e13f45058135042a10945f28bdf140a114c1d88a00823f034c0678033043a0472089c0d3019e00cc089811d97020852089c1010696044c068819e82270a0408080cf0132281443a843b00fe004c004800f022624e464d8bdd063a06044aa8a130496240a089c2810202033c04c8033001e277c3cb8215050204040ed8a19066a033c04c8a0510ea)) (q (ReplayFast.packedGroup 6 0x41fc20b906080cb048418d404f80be016c0198013001e03540278065097a13e4064406b805a003c04e800907520ef4562811300f2314a032c31b08a2039c2298ceb0bd6003c016809d00120ea41de84a3046a1a9442f8ea700ca00b411a8009075222dc0b7806b1d620a4476140e780661b2402d8013001e0322027c05f00b6004c007804f0193054c2c78116809f0324073823501aa128c02f802d006615b4009800909f2460c23084bd009e1a9404b885f1d4e019675a8dc71d96019477140e7805a1e4c02d40c981aa017c016805b0066004c00785690baa17641a686a7097a13e406440d580be004c05440ad805a217c007809d0782004c0048ac5129a156461880ec814b059c01683c118021564764405f815a24c405680eb01d215b44fc805b032a064c11880ad121600b407583c101d20c6c0ed80d501ce017c75c8eb51d763abc34d8097149e114c052405f80b6064c07480eb015a242c0ca823103b60354073805f0259039e073805f021a088c4d681cb1319043671e830f200d017e01683c10636025c45b822708a626b44cf805f0c5e419a073c02d07820c6c0738097116e114c1488ecd044a017a073cdc71dc63aac0e6829112a502b601680eb0782016c0ca80e903260c6c2b6810f01ce193c08e823101aa043431687d1167e0fb404b858b038e04b40988ecb052202b2098c02d078204c47f488dd1e5504c6016822300bd04b60008f1b1d6a3f4c820804904de151a086c02d0636043404b8121964617cc54b410d8002043208ec0010ada193c18d802d0ad217d42ea8235012e03d43e8862d021b40fc8508b951dc503d618d800903ba1a2a073c02d063615b42b4816d0d522cfc2ec82310236094c5338c6881c30a441478f8481ab00b402d8569032a2a6a064c2dd02a5030e08f802d12f6229203cc96312ae0e4c4ad4071935a269c315898c80d3025c76a4065926a3b02016c033042a2dbc06a802d0012019403c806904f6060403880330b460c8c2d386970752185406180371886162c0b2866b02be0322034caf9063501960328033042a1124226856900d1019606a802d001200cc0328079042a00dc224844d030201c402d8013001e05d403b8c430b1619ac32080f5032a0862032c07903020354016807100b632bc00980f9193618fc42483bf085610c42268bde805b01c402d8033002600240078569005a03ac10a844d0892019403a814915f216b418c811c80cb00cc10a8449089a15a40328069864216b2032c03302ea15a40198079005a085422684490b5a048403880eb086600240c08053042e045c00f803903c615c40328879110221ec26980e080cb06b40328b5900d2093c2f380818ef202e2034ca571502289c49e8a390d5e15043d2406580d204c449e8081134900b6019821500ca0024096803908920ea4226843300e2007c03c80d100b60464019856d002615a457c85ad02420c94645827b08ea1a5c086805303920e5c19381950ae2083407e8349005a04c45318a81144e24f44d28891099a1abc29c808101ce0aea098c1850bce201439887a7017221e4440830310f50196004812d00721124226800f0ad201d457c85ad06460192096cb9300f10486224844d00f215a457c8615197903b6629861701da371c1e88956822700241d58013001e26444a6806b0cb503be419815281db185c71b905515d641b203cc0d500e2105402d80330ada002403c8177032a064c10a844d08920ea407680eb01d20efc0b6864b0c5a03bc166807101aa00cc02d8079042a11342c3841502ee064c076800908920ea407583bf0ada03a4325819502da18b407781e30ad223aa077c5870012059c01c90032076415c8378e39039a2baa076c587001200dc0f2816702ca383c71d8dc5184a165c175833280f30354038805b006615b40098009001e03b41b6858f0292054c10a872d089a01e407782c3059203f409d86210d2e2be2076c0d500e2016c01980130012003c076814902a60854396844d0b0e044c01c811701df002401c81670b0e0ea4009805b001e054c2708caf01ea059425182851c76386488182eb1c662804501846101dd044e06a80331196078c34a836f039205d2076c0d500e200cc0098113042a1134224858701da03d463981e3023f0d9c1b782f2823b05841b382f281db161c00480ed067a00dc17981e5062e0c5431b816702ca216c6dc411380e200cc2b6801301fa0cf456382f30c8e0c6457c82fa82030c4c17940e5800244da06ac44b063501c6019823700e2057406a40e190a20e4c1ec40d58df601c203cc18101c101c6038807901aa0c6c070c44d1739035603c80710d2a232a03cc071001215a40c08b250636112401b8aaa80e301c406a807901c206040c3829c81c3038406a407980e2035402d8033032e0a740c0807881b313e40a9407180e2044c2c5407182ca035403f8009007601c402d80330ada003c5cd80d90136065c07281010c9d03960b284c5001200ec07281db12a626344f089fb1176090415c84450d5e0ce405b873106c20bf417982d713bd036606a8009007601c42b68b5901322ef432780d901ca04246f240d5801200ec038856d02ca035411a8b5902461734327858b01ca042409040d581aa044e226831a81ab002401d816500e20efc2c581130242060418d84490cd60ea408f81250216) (ReplayFast.packedGroup 6 0x5942278079005a15a401285d50bb20d340118513011a0a3c04a82eb0042010c2d4408d80461fac085808d00420bac04ad03d03aa3f62010c875004222f2046c04f039a074467f9004810b00cc18d8071089e1a3418d802516d200b42b485d90baa0d34004800f00f316240c081b30c9a345a038c02d0ad200942ea804f0046162c28980711c762d1c7074071805a0ef40118a2900e22f8c55e88d713e6035c5314071805a0ef40118a290aee2f8c55e88c313c2035c51040338636009403f802d0ad217642d9843312d2218c1278033016e1cc440285e28067218c4b4831b0ad205942278bb111ed009618d802d00b6003c2b4802500e201e42c5844f006608d404e8197160d00ce007802d06360094038807915aa0204056804f0046252404f87e70066025c02f86a517c62af442f81251b7501e60388025010215c4630804f134a008c016805b0232003c052886b013e068c354891f10be025c47789ac80e300942f9831a804b013c18d802d0012003c0f2807108a611441de83a9010a265443589491322027c01285ab00f10216016805b001e08d45e58197013901c60f2804f004600b402d80130012003c0388617129a218c4af8969046a030c308809d032e25544b8897b0e520cbc1ba812b128a04544a9830111520abc623817280e30794027802d002600240078071129a1844069407183ca008c18d802d0ada2b14289805f12f6030c308837502560454038844f077a05940718167021219ac336828f194237d42958519138217fa038c02d00be08d44bd830b0881017e011802d001e2eec04b404f805a003c10e809f043a008c18d802d009e1ccc0388081012a00cc0468c5700be217c0e6883d20820bac042405f804600b442f81a3014a017a056c31b005a37b204ac227011b00b410e831b009e1ccc0b7408180460c6c08a82e7059a2b52038c31b009e17cc027831b07da162c0e38587005a305410e87330046002401b80ff00e2025c1138c310d4a1aa45f1866106c624ec5ea8b6a80e300b410e831b009e1ccc011807110be05dc41e8085029a02041759040810b00b4502808510e902061479135038501c6016821d0636013c399802315be3ad4772828f05d601a687b81c2809f08740168569009e01ac2ec806880d70c6c0048453164600dc1668a9680d301ac016821d0046076404b807100d22b7a038c223205501ae016821d00d501a600081fb1d69013e10e802d011a013c034806b90be05ba034c31b00e2113c10e808d00d6013c011802d0ad2068c0ec8365012e045403485ac80e30874046806b009e0794011802d02ca045417383650346246a035c04f03ca008c18d805b0ada004c004800f08a611440b283a9022a0b9c1b2858f0586068c35481530c9202b45d1806a809f0794011831b005a15a42ec845302220592019c0231b8e384471f8d111bcd008e18d80230bd600b418d802300b61e4c019800908a600dc11a8071009e059404089490be62f6a040c2271859013e038802d00b60c6c011879308a608d40278033001200dc12d81e105820b1c2c788b7019e09741718a0480e30c6c01184530066002401b80710be60792038c31b004600cc0048453006e0594715405f812a218a011c05f009e00cc18d8433005a016c2628793046a025c01180690ae202041f680711daa217c04a819510fe218c435889d10aa224408382410a7a0ce415c87fb2276210c17e869f05e60b6c43a4095812a25243f38e2a812b00b404288c712be00841118e1080e3017c016805b0f260c6c0198235009e025c011806901020fb42b69179014a0be412b858506da163c160821b179a19245e78053211204a40968071052202144f24081801200dc621858a80d300041058235005a004c004800f00d2079430b886312be25340428c1f1d6a3b9438e82eb176e0252034c31b0866007c40f80a505f2095c0f1836d0b1e0b0410d8bcd179e014c12780810bc5008e016805f00b61e4c11a804f012e00cc18d80090ad201a401180cd03ca299c01b40cd846a002406680370b0e371c7088e3f0302088c17581e1023e263a066c31b019315a453340a5863600241b2836703c224840f1404f8d520d3c027402380d2071c02f802d00b61e4c11a809700463b94755859705d602941078e4c814b0c6c004800f0d7d008e016805f00b61e4c11a80970066008c111812c804708d418d856914ce008a034c033063615a40348a6702c901a6019881f00be00b402d8793046a01a40ca804f019901a611a802d0d52025c6e38e111c0238fc1758223131e13d4080898880bf00b402d85690baa17641a6804f00be064c5c8405f805a0c6c2b485d50bb200cc02d80130012113c3c9803712ea162c0b2805f01f20a1455e8167014a383c71d80658b2e202a02fc001063600cc227802d00b61e4c2b485d9001200dc4ba81650b16175447f863d02ce37147078b951c75013e019805b002606946574033863600b4004856900be013c032844f08a200e401985d50bb20d345af40338636019402f802d001e027411a885f08a200ca032c05f009e043c032800f005a0c6c0648a2d01aa08d442f803380d2017c02d80330026003c35286a9147e0a6c0a980fd097a13e206ac02d00b6004c004800f0ad217542ec897f069a0bcc08d8153029245cc60b40c9805a115418d40799da6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc57e858c81873e9c01280891df209bc2418c59186e1d4c7a782850e1a208c5e9408187860202042cf99010a3e9c7de8f9f052200947d784a901863be2052c0010149030e137848318d502167d38f991f7a3e7c1488025186e3be2040c02504ee31c421781c70cfd016e01280811bde3e9c7cf8f99039a016c7dd848104e21b445068acd1f5e17147a7405b80023e9c7cc8f9f1bde073404080851f6e079402d8d6701721d3c3b986ce80b737bc7d380851f6e0f442fc81cd004a189c22b8d2b051e0a241438f4f01863ebc1f9805b08f6027c22c85011755016e1e881cd094e05ec02d8bf90dee1e1c252823f0fae06342be40c3897e2fb2042cdef039a021430c826717fe11ec0618faf03862eb42d040c38bf201b42c880b980022d6a042c6610bf20094142828f0c963d3c25184bf1f5e0f2c0428bf904ce11ec5ff40819f7a3e7c6f78f990002073414891250e9e42bc36787730fc101b60048984806700242b7402d807e005a012cfb5004a02f40194025805a3ed405685fd1f3202040128faf156a11d423d806d1f6e3be413780b51f4e14341d340b589d23e7a036c00901023ed405685fd08ea11ec0168f99016a3eec13880b91f4e32c42c8809509ca01b205ccfb5010202b401680b50bfa0e4425040b7800207ea016cdef1f6a02dc05e8f4f1f3e3e64147802c816f00240568def1f6a17f47cc8081004a3ebc23a847b1df209bc05b8fa7196216447cf8001039a289205bc4a71f3d02d60048188815b3ef47cc8f9f0522000477c826f014b098464a8769215e0714130876721ca07bc0de402d839a00b202ac0191df2395c13780550379027e23f8c031a09025e000873a812732cc13c8bfe81033e7c0408fb701263e640e7802c8127024c7cf40819f3e02047dd80931f32025600082711df2291c63781f71929024e7da8291051e3ef425e8f4e811b00043c7406d800201b2042cc8518162a82040cf991f6a128c0408fbd097a3d3c14780851f4e12546728ef9155a37ba042c0090cc23ed42fd838f0ade16440128faf08ca37bc04284931df208543a883ed18c502160008b3917fd020600480011f6a17ec1c7856f0b2200947d784a305221fa43f287e1224e205c85f81c30c660ed40e386c480f30e0458189af078101c625c84950316032c10a406b80022f1202fc00107f9010e2fd80bd10020b92012cf99004a3edc7da8f9f0086000400481cf071e017c7dd827103761cfc87283bf0fae1b741e185910afa15bc32985fd1f79017e0e785fb1df2237457f8fbd1e9e2e8466383a7052d016e0bd8bad106d013e1bd83bc804b3e647da8025008712ec019cf9f000207ec7a740259f6a145c6f7802504e200cc7de882f1e9e28347cf4033804a145c6f78271198a3e7a016c7511df100967da8fbb004a3e9c6538cb6804b00240008fb51f7617ec77c826f071e12647dc8ad10d71008e2fe83f080431c9436386510c61004e20a8c64801f089c0008cc28013008418d800f089e002401b80230fb5003e021807104ba15a4019806b005a013c2ec85a90ada016c00785d5069a046c04e800911ee01d409c80130636008422a83e3004608640c0805f02da130c23b85db00fe16cc01289d3025221b2038c02d006615a402785d900d623dc2ea834d0432017c08d807f0b6600944f9812910e1017e0108023058607ac40f4043805a00cc2b4804f0bb217541a6806b0b52010c08d807f0b660094508812910e9013e019802d001e15a40278235013a0d2c583404f80660094010801f009e0c6c21989a510d6061405c8731100a178c02789a5030a21ac0168995004a0c6c219805b0232025c02f8a3f123e217c4c7853f016901ae220803380420c6c2f9806a804b0c6c03880250be600ca012c021063601c41f680f5015a15c400f8023086600b4007856908a205c4012807f013e02744bd85b30baa2f8c04086db10f221fc03c88868103008418d83ed0ae2007c219802d144e292c531807981e60fdc099402586361144010807101ea00b42b4802500420c6c03883ed001200dc0b8845101ea15c4029804f004600b42b489a50bb201e41938363043625cc0a08989060e020404b805f157a217c15a4081809e21ac0d681850042007c18d8433005a1b6c89d885f0556024c4c64079805a0c6c22885690bb2013c43589a50042007c01181a30d52217c04b86da80e300840278023063600b4004800f0ad201ac019844f006e00e416681e306ce047c129898f013e17640d186a910be025c1758ee4806700cc029804f0ad223dc4c9403380a6013c011802d001e15a41fc80330b5223dc191809f0bb2086c1b3811f0256068c354898f131a217c04b814d051e3ad2019c3f90881009611a8b830461008618d80250bd600942d9831b086600b402d8009001e15a42ec85d511fe189c01081e512ea094c2b8808100fe07840c081710b0e28b4262803300a601d409c807100f2178409487ff10aa2c1444a4079951e0c6c219802d11ae292c53e88f314e101c651c812910f500ce18d856902e223da010c023022200b42b480250baa17641a68023063600843228123023601c401988a901921692038c02d0ad21764011831b0c8a059422780d4806700b42b480250baa17641a6802102360c6c5338070804300cc016800f063600945b485690bb217541a68009010a) (ReplayFast.packedGroup 6 0x3b540a3804104be3e02150c02b1e690106020877f028e4224035908a828f051c75381470542097c74b42a1828e01043bf8ed905263b6c2c9809704de3a2a0b9c29102e50a5e02382ed0285077e1318175a1ba04020aac5fd006501ae175804902e9010602080bf017a00940358e97188a23ec7b9406b855201ac7fa8fcf052e3fea035c0470216042485790dd00d60bb40a1814d854e098a035d031166e422a020c06b00823fd472e8ea71f9e008c0a68ff8808301ac0208eb11daa0814724404180d60554020902b004634048444041804601040b9825f01c101062c98e630082077a0aad031211639f4011814d2121039e14a817280d70a840358eb11d2e3b6c76a80e70b26008c01281071db20bb40aa406b80460a9403541dfa05604140ef406ba062422c8488f870522039c035802485430a84154ceb11db6123c76a42a784de3c52150c2a1054b165c01642a1816e40c214bc28f02e5074e056876f03a6442c13782ed1e750a2e7538ffb05130bac00742878e3a002a13ec2731fa909de78082711e3901e62fe84b9071a261c03c8cc7078200cc13b80c4849f0bb406a412f8522017a02ec5fb00ba01c2086c8c1021a0f742e383bc822f12e413e8bc280bb093c02e408fa3061cbc05e84bb00de04bc01e8117011d09f62fe84b9071a00cc1e08cc704ed09ee4608a930bde28ca127d0ad049d09de2e7842c84eb0dbc3b0418988a60622127c0bf049d09b63408108809f09640274269930e0372130cca7130e230402e85fb1e06093e10a84f7147504be25d812f049d097e25d8cc7085a460a0f0c1e1130e03742f488c084b302fc12c425b84de12120d7c4f7017e1ab44748005035d096627b8cec849f08dc27b88e881bb33d45fd86f1085a113406e88c0847342b405f83dd19ea1ab45198239000a0e9427b81ae849b0e3405584bf02be21240178cbe8497103c5c483ad078611ec0bf41558ee243a2088c791217e1c5438040c7895a0a3c0aa8111018e1b2a124c47b1045091e13781c8848b09bc06441fd839e00040fb81fd0c8504ce022813284830e34090423f80322c5211ec04b0049088e0288190830315443a2416582ca42320b8c1710a4a06020d3c1a703eb073400081fd03ee2bc2098c1f1151202b409881f515b507c65688c4e834f069c00540b5800602d20f2cc110eca3df45b3907a834f069c0f881ec804305fc64384a907861ec41bc8813082a0082033c78b0f6a0e6c1cc845b08ba14bc28384cd087a019a0c8c38b03c902d609881910f1a02d20d0c6ed21ad045e0d08116843f3e144c38f72843742ec59d421785d20292108cf7f195a3e0a05ac1c701690806251884882c30114109816104461d3c3af81c504020974098420d879a343a105c595082e2fa44da849683430d940d0416f852205ba102c2250b2a04fa099c213026507060e0845c828f04540a3417b80960ba40bd406b808e01aa0a6c291029907ee2448aee83df012c00541eb852209c40b7418f8522063a0f2c01b002d078602e807083ab07540c641df85d605b20ebc0ad0edd074e149816e809f08541f0804e823f0e2c08f41cb807e002a0e4c0ad15b501b633085f9039217e40368b8f097e173c5e141c9897e2cc20e0d107021106ee137826081a7034c075417b844a05ea000c001176d00260048404836f000427941b180020bda0d6c0010fbd06ae0008cde834f00043cd41a5800227320d1c0011991067e0008a9c83230004866418f80021d2a0c6c0011449062e0008806831300241ea418780122afa0c2c00910c106060048a1a82fb00040c7417b800244520bac001176505ce00086bc827f000409f4171801220d20b7c001192905b600090bc82cf00240d84165800213aa0b0c001165d057600086cc82af0024414415580022d4a0a6c00108f9052e00088e2828f000435c414380022d320a0c001169d04f600090a8827700045b8413980022e5209ac001148d04ce0008b2082630004864412d80022c02095c00119a104960048c268247002462441218012126208fc0090a8904760048bee822b00045e34113801243ea088c001193104360048cb081570024055410b80021b0a084c0012235041e00087e8820300043f240f580021b72079c0010fc503b6000856281d700043f040038002000a073c0091089038e000873c81af002461c40178012005a06ac00121f9034e3fa85c0819f02f465b405d87ba125402e8cdb07490336004838b0931032e24a8a5d031613fa064c0011529030e08181df0e4901c60388078816b082c08182f5106102b600086ce814b000487140438976010a046c291011902560e780b8810b073405c408180020bac02484ea80ab12a4273402d8002239a012c0011f3e3e640128fb7039e3be41378a25142a1d140ff86ce804b02040128055005a0fac22b801b0621020602a802d015a0fac234801b143d016e004838b0bf219842a28a6b0b1a0d94160864911fa1aa202ac0011f323be41378def1f3e073451290cd03fa156a016cf9f00b602140128fa708ae3e640618faf014a3eec77c849f0102128c04a80010012009477c8fbb09023e64044828504fe0a3c4568f4f01f203fc40487c50e121d0c88d805500590206012848104ee13a47db80810a15029601285f91df209bc24180a5016a0a147db86610c96128c64e845b0786)) (q (ReplayFast.packedGroup 6 0x39740628ea71e0e120c02286270522031c7ad80e30946116c3db877115ae3fea062c1391ff500be020802500ae0394002838d005e021c0b380e701e6031408c813b0a2e12fc0a0859705d6052c1378ad2829706ac72941419e7631647c3413b9e6606dc73a41199cf63b648418205174a4222062c0f3039e07f405b80c5023209345b08eea823339ec8488597035903ce148805f186e3cea073c161027239f2062c1cf033e0a1a017c057008200940729053018a414409c8ebf00a200ba062c0570082009406280e5800a0e348248ff1010e059c83e8b771ce60bac1078205008a073c83b814320ea2e947be85171da212fc0c7907a805f3c8c017904b0a2e0f9425184bf1ee60a3c3098c6d038e30fc827402f9e460e340e78aff0c263dcc142815f01762f4c0178016818b3c8c137805720a6189c14890d702761da43b7851710261ed4251863508be19ec33b80d480af03140208025000a0e348078fcf010e059c73182131e2a015c241818103790316002902680fb084c1034041829e07bc020806f8b2e3fea020c04103de01bc6658005010e0464584828104820ba42cb807d212217e412d827f093e1fb460d407d8b2e2c2459a8d7d0e3a1d9c5d2818721ca421457d8e7c80df30740f7405d8b2e423a027c55109063c1a020c041000a2dda020c0050082409c002907d05da035400283af028204e40f28ed08083001483b8595000a41dc813821b01e5008e026851b0a3e01d2002c00500460092002c041009e12ec65f8004804701040378005009e02f401184bb1822031406880e51ff24224846807d00b903960728b73049e3fea072cb090522035404282ed1c6101be02080c5000a013c25d8c1120622c447e7814b20590106002804f017a008c25d80e3004a001402780bd0046039c25d8c110a2e061c037813b029a03940208b7302ca164c150907e82cb3cec0b1c02b21090106148804101a9039e002804f097602f401180e301cd05368188b1105da015c0ef413ba0a2403c8258fdd00563c8a09ac16302dd049e0158e0681cf17ec172915108e9038e0c9805110922e7c087829f068a026a062c04f017a12ec00285fb05ca11d4093915080d7084c071404f800a013c25c83bf18f617f46088b31046e1dfc0898025071a008c3138457026a01ac062821f16163e0c33c823d16950316002804f097217f46088c7b16620efc1c6877f022608dc09a806b0a2e0094062804b015903163a2876f018a0a3c5f88ffb1e7638c40e68a14818b40c407380da80d70314035866c826b17f433184930d2211c43118cdb04f233040c485b0821b33042d840e59ff2423479c81fb1cf502361ba823280f31f2400540658f66041a02bc2a71f9d01061768040809f00140278079084e0a0c47f86c6809f013c0728f84809f01e403280e5188a0a44046804f00ad02360468f8081cf09dc137827c80f301e403280e5000a115c1d781e50522017c7c340e5816e019206ec597212101967b48065205d023e1488d7d15ae3d52046c30500490206119801904e901e603c80811ede3e447c68eef00563d82040c0791f0a02347b4807980f202dc815407980f240bc247909080f304ec032c29300c9013e027800480e3011473d406b86ca1aa2032c05f206101767c3882f2121015e7c181351dd5010684781351e7500160208005011e261c06e823903c100160028ea700823b4c7588057011e017474b8ae11dad015e0028edb008201e476c8ea71da63ac40e78ed50b26041c8939119011e3a5a002c0570082020402b80051a023fea02bc0050082015c03c80651356023c71780e100d5019603c90912106073c0729089011e01747c28ae12119015e002804100ca023c038826100ba33342f784a3042a33d40d78025008e015c390816e80e301041348065800a0104038808f00ba084402e829500ca0432038c0050082023c03880e71f0205cc7c340e7821a039c83f8ae1210d04368428ae1211d020603c8ff8800b3f3c0028041075e01e404089ab07ba03746668e2f0e5e128c3b28f39047206940124081808201e484880710102423203ec5930295001600280bf017a009402381d31ed10016313804100fa05341ee80dd00ba1cbc13d810d199a0984002846b08c617bc48a82150a520e920a6c04100e240c481682eb0b2e029203ec02500fa40c20a5c2ed014901f602380438b2e002a020c0411d7e3a9c76d814b09760efc02183c31dae3a2c31d807c82973ac474b8117851e017a020c041022e3d6c7ee84bb077e010c1e18ffb1fee31447834117829602fc0118041022e053409c902e829b053425d83bf0786052c05f80430082045c175804903ad0536020814b017e045c09c8f68822f40c47c38117097609c40119091123a331484285171c61052e0208025008e052c176814d097602f41df804300460f0c0b281d783d6075c81690e10ede1e2c5e48f1483af075c87441eba09e07ac807414d815a1dbc131826f1dd5052e0208025008e3e1c08b9031017a09c4011816f2121045e7c38043211d01060a5804080d707343098f388083010405f9031004601ac8174041804a01047e782971ff501060128041052e011c056874f0ede20ac2879085211e045c0e9909080830094023804105da02b43b7814c8083011c02081d3028f061484840e58452164c0724041828e) (ReplayFast.packedGroup 6 0x15ac0868cf10c950436084804681df0e3c2b5838d01c204240c040e1859e0b4402c40d9816e03641c782a301c204bc7c540e180060e3c1c684c902663d6414889ed012e09bc4e840d99f0a0e3c151838d09920a3c06c89ec808f000c1c7838d008e132415180e101de3e140a3906b051e04320a3c38d20ce12ac14789ec81df0e3c02382a3071a132405b80ef1eee04ce254829113d903be00180e1071e011c1c68f7915ce0432070c38f008e0a8c1c684c901c227b41c680d901de04cc2548f7682670e3c74c8d011f1503be1c7838d096212b482f40d9871e3e1483d838d15e9011e0238133071e00542b5838d0022006406c90db0136065c14e815f1942051c35484250032057c00a801105e605440b582fa81b3011c1c78015002203bc14e89c5067a0d1c0b580d881df011c1c780150ad60e3400880191a2a06bc077815f802222840b5815e835f0e3c2b5838d1a2a011c00a801119b20d0c65040478266011c0cfc38f0ad60e340088aaf0136040c2a18ca0808f0e3c2808025008e0a0417481b1141d061e1c78015071a00440cf81ae808f0e2c02381868363000c1c7838b1512339a099c133035f08d400c81af0462094c58a41af871e15ac1c683450d463282099c21d071e00541c680110266067e0cf81a3035e065c04e8161231506be107823283470cfc43382f2833f0e3c00a8011003208b411781190366051e0b484ef03dd04ce0018025047a0ba4104875f004a0e3c1c585010502283c61a8ce68227004461d8aae82130b0c1608058820700441a28347013503b60d8805c81d7000c54440dd800606f2064c00303f5030e00180ea816b0114019408f8006072a037c00301d9019e0018aa280bb000c35d404b809600ce0058003983a2c3400180b700663d6a001c00304de07fc0644033961a000c60e8033047a09140374033983a000c0378033034e2f02019c00300de073458481e1033e1c72010c8df2135000e0018597183a2c24718806f0042332c00d8f3b030a040c06e8109015a43743a28033211e030c23781cf044100ce2a780bd017e02dc04740218b220084019805c804301bc0028bc11612165c0108d070032040c16f8067016a0882081c049047a044c38e40b58fe6073c1e490e7028d019e58482710169008603782710259000e2cb8c1d161238c40378b770346414c0018d07008a084c0178bc1035e04cc05687950f1a08843a281b9038e040c1e190c10eaa4244102805c8007000c0178bc08007014c2cb81a320a62c3403785971b2a366458484830006012c0fb81fd00ce08843a285e9004245fc0dc909115660172001c48300061b040e087b70f1a141c22d83990a5e12941e28d6c834701bc2cb8f3b036e341c4c0822103fa068a11bc02f2035013602681930f2600c65f28425004600c2061c3eb018508a60e781cd1c75089e46f90908443165c842404383fa010a10fd0db04371f64108c42908922ed2107c37504a608fa103c1ab1ed1081600187950bd235445c583c3038e0ecc3c28a9e83f700b47634119804613e2086c0eb017242fc85781c7038a457c10e83c3152103ce32f810c8153088c0288119032613dc0548461042a03cc51683a480b7125402d868507ce1a4410a40e7974212f407384d7032645420ebc0e3008a07f473a40c59f0e316c0624111a17e075c0888c8483df01340394013820e03d407591270fa6004a0f5c0451cd5004e85f801283cb02fc0a441c984e607220adcb930e4a452c0ad41e1884e1e4a0efc4bd04d5075e85f90af04761ff20e9c0451cc905561c78154837b063c0054069851e01a20d8c049008a391a0d7c04505bd06b60228e7880af09c402b41ab81d606ac08041a583a20f346528013034a15f20d5d107217e2fca0d2c4a30aca12ba08cc0bb023106560268074831f012461040238032008a0c4c1950365042e0858ea6815702ac7b04115800a3dda085c06f005902461378ad080fb165c175826c80af165c03e400f8092042c37981150ff21e5420b8595044e003c02b8b8d0b860b8404841879d2e1e0475f41818986192a03ec07d042644420bec597018905be0b780da82e700741104171800a3cba0b7d0dd0b2e0402019c38f0bf600ca0b3c4ab01da0d5c897816682db02247ee416788f631f40a2416585d6165c032407d85d601f20b0c7d909f1057e28d807480cb0114032414f81563fd203ec04500f901961098064829b017c79f40ab8b6602aa0a5c0050281039e05e80e68287050c7ac41498036153a055c0d3015600147f2414181a63f92055c28b01563fc47838fdd0906034c7f28ffb0aa205f2055cb731ff63f3c1758225091e02ac7ad413b817e0e3c09184bd0326135a069cff501a63d6c7fd848f1f9d04661c7817108ed039611290f281a7034c11e80e516923f72069c1190b2a2d2401f80491d4e064c04e809b082a08740d88ff301a63f3a08cc0e51fb904461428d0281e726bc3c940e581ca3fd2073c4bd156903967e780e51eb6123c7fd40e59f9e0a2c11285950156031e1758ffa81570e2c07280ab018d039600e816d01c7011472e40c7847a05b2062cc4d020d021e14787750956044202bc4172281004e1e680130765010627c851f029100be0a78041004a015c01780c51d4e021c7fc824d016e3d6a043c02f1fba0104012805701ca0014043838d02ce))) (q (q (ReplayFast.packedGroup 6 0x2e2400e8e0d07ba055c8148eb10092062a023c0031e2a01047e78e0d008e329c0ea9028809b12540b94047a036000c083801d008e409c0d5812b0cb9010611b80411f9d011e69a840f0061010602381e50081011e78a800304de409c023806b1cc5011e001803500360e2c08e82068083011c24a81730081011e0018025042e40b2020ce63054e04b2008c011023900f6001817480730a9c09840378006041a01ac23d006500c600180788033004409140178032004400b402d9d62008e02480328023159c016808d006200d403f80230bba17544bf8255046203c41b2834b067e09e41c78015002200dc0208500806f0e3c00a801102a633743324023806e02342b380310046176400c8b2b00ea00e42f481e2806f02342b38031004617641c5838d08a617a41f74023811a008c351803500fe004400c823104a6094401c807300ee113c4ec403580620234016838f00a63ac486d80370f2600d401e850119ba223a01ac037011a00c486d822d002202742b380190baa011c08480e900b200d40f140478ace023401885d5006e1e4c86d822f00220274011856b0032193c3248cf901c20dfc54b8058807b16cc1c785cb0a0233740684037811a00c486d822f00220274011838f0ad60e34077829d1942061c2a14023806202342d9802d071e0e2c1c68053003e00dc03f90db00463da426482a306be29244f6888b087602cc37c87a9007a29bc2e58a650db6011c1499022808f000c6158509194500f629e841c80470234018803721b608bc116802d071e0e2c2b380190f26040c08781b30eb600f42ea80b108a201ec086821519a6008c66e8a54807b00dc018801103b6027201bc38f002a0e3401e804d006e0d3c1a48180806f011c01b8081006202342b38019046217645898060808f013401b808103c60b040234061807a013401b8019071e0e2c1c684c100c20fbc0a3810f00750206018808d0ace079c12980d8806f00c404680110ace006401b81dd0be200e42ec83ed04ea0944039816b042900de01e8031011a159c01b85d9069a08c2030c38f071a130400a829f03b603f201bc5e9011900d601b85830069013601e802d071e3ac4018838d09920d7c0ec8a49126e020c445403d805a00c404685670bba17544bf825501e208c41b2838f02160e3413c803d09920d7c15389ca807b0d2c0cb403180c2024c02680990062004404d81990d4e01340308099007a0234212821500460e341c784c10062004404d8199022601fc05385b3005a0e2c2b380190bae02c403d815f19a602044ce8a51110a29844f4852f048618bc11540b186fe19aa04cc04d00c200c4046802d0ad600442b38053013201fc212809b033203dc2eb80b119f207a410a805918ce19242c08c0881ef16cc1c78c0f0a02337444780d1825229ca058c01101360e2c2b5838d0ace00642eb864f0c8e03a41bf83ef18cd02660308093871a004400c842b0aaa11242da404d814e01840128031011a00b404c819f012633c40264093871a159c14e8349012501361c7856b0c9e140466e86a3009902660308025006202342d9802d071e0e34029801f09920a8c1af89a1016201fc04c40b1871a0e3c1af84c91ed23ac40bc819d126d029e0308025006200b41b280a7155e0e3c280838f19ba0132053c36500c20db41788031005a0e3c00c801f01a2043c01e8627053210042808cdd14f2268c50789f111aa137419580a6807b00540818c07007902661c7838d09920d7c44589ed048602c419887630df1024e07c85d680eb00e4166803680c300541c680110032018403a815302a205a4049842b180a112401c803701ee01dc16682570311024e00a8061002201d40a8816b0306023203ac38f02320e3c1c6842b0aaa13e2030c0310032023404c80110ace026c03a816b012601dc07d85d70686018401c8037059a0dc207dc38d01f311342154093871a0044049409980220d0409b8073062a0bca03ac38d002201d4049c09b0dfd00c600c8031071a00441a58099023606a42154031811a17341c7801507160e342b38019006230144bf842b007200dc07b855508920b3412980fb01fa126c0f18c070b52024c34b403181f2023400a8011006103e604685cd0022159c00c80f9082201d436c85a881f3023400c8011071a2f944bf842b0aaa1fda046c38d01f210c43ec8211071a03e4008808d163a10a2046c38d01f210c41c781050132023400a801104320cfc0b08152820b0e3421887d900220064214844908962ed464980f681f300b41c6810501f23ac2082c0110032436c04e834b046609d43c9820e81f308d407c8997020a40aa07cd01b082e40aa040c38f0716334c24f8a54809b3ac47b4819b0cdd011e087838f002a0e3426080f8805b00b4023838d009a06bc10f838d002202040cc821b013902060088080811b0d9404641af871e0e340088c930f2605840d18af2809b00b4023838f002a0e2c08c804d004a0a041748a0f19ce000c5aa4197871e00541c68181898203f2081c01500b2301c07c814702060a7a0afc56b021a31d203dc38f071615ac008849f18ba126c29085230c3e01ea0a3c015021e0b0407c413380062962016c10b0006041c1c5802d1d7e0244745410d8ad6188418f861c8173000c05c40d987160e34008801904a200e41468076808f006402380d90802) (ReplayFast.packedGroup 6 0x9bc005817d213e426400984e920b9012e00d80d3034e02d47a080431c7e0064741401b8082006c00780d300ba00dc025800103e202d489386d5012206d4138805500c63bf4030813b03be3a02031c225015e097401c4061a11204bc8454055801e034c00d805d03e209c401b8091224e008c0208ed703be3a3c148812f015e3b9200dc00f00aa034c00d8013002a015c1758053035a017202bc033008a39f200dd0530082015400d80d305d6012c029806500ae077c7d5813b1cd1015e1758053034e386c072806080ab006c069800f0046009c6e08c53150600040f6402780263b5c31d800b034e05f46ec401b801e015c020805518a6018c41680270bfa12f40ef801a804f448414282911d86009c82d406380ae0154020801101d90166047801c80af006402a81d300b90156033801c809b00147934049800a07aa020c00f016e010408a8de3001e069c7ad4047800200ca020c1150082004c39080c48083003c023810b00823dd409c8e94808f0064023404181d601240f8826f1d0d00f6832805720d1005e1488040800f001c00b403b800e02a2017c0070445009e003820a803b001c0c8401b800e128200cc0070031005606b8007800e003a006c02b02f9001e00d8015001a2bfc0038027022e3fba006c01b000e0034013801d1fcd009e00d803b009a009c017800d1c5100ee013800d1fe5009e017801b002a2bfc01381d11bf5009e00a806900362bfc063401b8036005414780b88037001c00686050036073c0178f288037001c0178f04800f003c0318006801b003c00d803d18fe0162003c015051e01540e281c300de071c10e801500b212ac1478089000e00348978717076a1e7467e80df078610540bb808b01fe009c051803b1b81015685780c2807b006c00a828f008200f2026c26f141a005201ec16d00b1006e01e801500aa006a01ec0070d5a016402680150036021c7f2401b809a001c356803d00363c1201ec059002a12ac099401b803611ec6728015000e1ab414780751ba1006e00386ad007a005400d8f2f051e2b5a026c3c3002a051423d801b000e1ab41478f271fca06ec137876f0ece0c2438590e51c4230cc026401b802a006c02c4063802a020402c40619c82004c70e405b847a017202cc059017e00d202cc05b00b20054147814c80b7005402c828f0082005402d80599fa23c5c137805880b7045c7ff405982fa40da02ac28f0081013600383eb19ca092401d401d84de00541478058802b005405d8034802b00547b98f5b01123df47c38b0b017e09bc0b78024802b3da400e801500b602aa00ec01501a6001c7c08f87001e0894175806b009a014c72a86831f060ddc0b94015803a00540858eeb00163e0a00ec013163200540858007003a01547b4401d8b32047c00980c1003a3df200acf5b002a3da402dc00700ab3ddc356804d9f0e010c7bf40159ed2011c0268055002a3d8a02ac0070496057458f404d809a00ca00ac173081e00540038185024a33ec0ca404d9dd608f41378015017e3df40d0800b1f0a04947c1404780fe3952020c26f00b10086176813c803b001c02a400381a6000c6fd401b89560132009c01d008e008424a805b003633940a483ab017a02fc1e1844f004a0104251800500261da485f90af076a3ddc830882b1fc9004e2fd80db04ce004c10a405b803a016c203815880b7007401085fb092a0bac02d80bd14ba2d944d784e109fe1e4c0c7808280b70084175805b00c2019402e87c91caa36dc0e6806880c317ec00280cd0281016e00281eb00b6050c7e6405b800a091c0328e50803b12541d289090bf6016c00e83e7042a1474640861d01e6188a00ec047121212541d2800500b6131c03183d701961e4c69a8495003a063c48484e1004217ec03e405b892a0e9448484e11a6a007401085fb00b6096410a83e700c2075c03e40618f9201f202dc495121213fc02d851d0d09011e65b80bf004212542fd8381004a13841748061008d016e24a80051212342c45a40218042003a015c26f1e25008600280211fde3cbc24a802b20e23394712805b11be41ca015c0051fde00ac57f907317423dea010c49500423fec04290911c623cec6728162810b3fec0108495010a38c4672908515fe3cea042c49517423e1a010cffb003e008402d82271e7500860e6801f0bf612540108ba1011a09bc3a88285051e3e3c04283cd16821e543f983b3041a156c39f85bb215e06947c9408d9e8a3bcc1e6828f0aae300c494402180423d247a2829100f5008624a801f011a1e540e688df0ea200841478ca51f2a128c067408d811a3d1484d900511be38ea046d1270bf6021405e8475094602346ec81271c8902364b7809f201502160428dd91c0e2bfc6f54085a24e1d1c6b3828f1de62d047b240138a42149c31140038006004a041c00304d9019600180648103000c0b3407f80062bb203dc003012901e6001883880ef000c36f407580060212000c00300010156001805480e7000c0c6406b800604fa030c0030d010166001809680a7000c052404d80060d5a023c003020100e600182028063000c06a400f8062403c78a8fcf001e40b4005c003014a03d400590e503e645fa018c0391f9d003e018804d204e01047e7817308f62e241e1838b054e011c029901b02fe40bc092902b001e035c75840539f9e)) (q (ReplayFast.packedGroup 5 0xcc00081a70daa0044175817d000a017a008c0031b9200546ec80911c3d002e0078003006600440008013039a002c6ec40138006003c00080b7039a08a46f5806d1c850046001800f006600261758037000205f402f86d5000b06d400440038006042c00a80e30065000e0078003000a3fc2001cfdd029e042c001801901c601e2001c035002200342cc80031fe637ec1e5810b02b63c1c2418087193a08047ad4011809e01ba006c00f001a3f9471081cd00e63c9a006c00f001a41847f2804320d10036008802d0022042c006801b006e0244009401ba08e04e475e401380463a22008c0191cd600ac7f2400d803e0044006802f004a3f940508ae28023260406e400d9cd600647104009837e00e2002c00900260014008800d208e41147ed8043201900360088009000a006c0108029001a4092014c031005241c2018c2eb008600c4837401b800a00440048fe50012001400d802b82ca41a200dc00900822e8423d8005003600ec812901f00563ac41448185204100ae00280191c1600ac38d403b800a002400d8041174211ec01d907100463b3c00c81711c4a09bc38d403b8012001402190608037398473880431cd900460048041000a004400d84bd030a09ac0a5803d1cd5006e00480050022006c010cfcd1fde04bc7f6401b800a002400d902502ca398200dc009000a02d4738812f1cdd00460048041000a004400c80e7001e419c0268e2111be3f92008c009000a0322004c0090026003c7ee80c30216010402e80e3047a00640888dfa80130024007801100360084013c03701d6449c56881f90c4900860099052803700c402980110b320e3c09081550bf6428a008c38f05d6014c0c281210bf600c48464009801e0044021800f00260044004839500463b12008c01b001200440118ede8023002400d8027044a01ac02080210272392c74f81a70022370a013cedd02724262009c059007601140138013000a008c76b800b1d11009e022803b001e008c0134045809200ec020801501ce003c02e8071008a325c46f8db6809300540248032807700ec00280131fde042c7828feb05d6005407181c88077004c01d85fd001e042c00a80e3015a1dbc02582eb21d23fe2025c135201500ee0858041002a00ec02d400980360024069804b052201ec09790848097034c841802983fa00ca004c01b0096003c069805100822e8423d84bd001205ec0144051808212f409d805103262e7c14d809b034608cc1b78c2880530014112806b005207f47d48e5900ee00644a040098082004c00a8009016a2adc0298e7f00863a12004c009197d012e0208ba1001e034c23d801b0096) (q (ReplayFast.packedGroup 2 0xc00b800e8017002c00380128017002c008800c800f00cc01f80068027000c0078047000b000c00780b5006e1b543b880330026009c0f8800504c9004e01f801d1cc9004605b800e801b003c001805705d6014c0328033002200340d38db68023003c0eb8e5500da06b2005c00b001a000c0078023006e) (ReplayFast.packedGroup 1 0x198003001e0024001800f0016000400380048017000c007800b03ea3762005c00b2122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31609 : (runProg 6 (evenMask 217) (s31609,get4 s31609 0) p31609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h37 h50 h51 h57 h67 h72 h74 h82 h83 h85 h89 h101 h108 h111 h114 h115 h118 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s31609 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R Z7553 u82 82),(R u1 Z14 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4514,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5574,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2946,(R Z6802 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z308,(R Z4022 u72 72),(R (R Z7805 u37 37) u101 101),Z308⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4718,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2144,Z5786,Z2144,Z2144⟩,⟨(R Z3130 u57 57),Z7031,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z567,Z4151,Z567,Z567⟩,⟨(R u32 Z1521 32),Z5062,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R (R Z2347 u101 101) u111 111) u125 125),(R (R (R Z6202 u37 37) u74 74) u101 101),(R (R (R Z2347 u101 101) u111 111) u125 125),(R (R (R Z2347 u101 101) u111 111) u125 125)⟩,⟨Z3397,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3397,Z3397⟩⟩,⟨⟨Z739,Z4346,Z739,Z739⟩,⟨(R u96 Z1658 96),Z5277,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2672,(R (R Z6602 u37 37) u101 101),Z2672,Z2672⟩,⟨Z3619,(R (R Z7373 u37 37) u101 101),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z158,Z3860,(R Z7601 u83 83),Z158⟩,⟨(R u21 Z1159 21),Z4566,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2009,Z5633,Z2009,Z2009⟩,⟨(R Z2996 u114 114),(R (R Z6848 u37 37) u101 101),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z351 u67 67) u72 72),Z4050,(R Z7851 u125 125),(R (R Z351 u67 67) u72 72)⟩,⟨(R Z1409 u89 89),(R Z4744 u72 72),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5865,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3236,(R Z7081 u125 125),Z3236,Z3236⟩⟩,⟨⟨Z627,Z4202,Z627,Z627⟩,⟨(R u96 Z1559 96),Z5104,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2385 112),Z6284,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3436,(R (R (R Z7226 u74 74) u83 83) u125 125),Z3436,Z3436⟩⟩,⟨⟨(R Z774 u111 111),Z4400,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1753,Z5360,Z1753,Z1753⟩,⟨(R u118 Z2774 118),Z6644,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3672,(R Z7420 u83 83),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3879,(R (R Z7629 u83 83) u125 125),(R u1 Z195 1)⟩,⟨(R u32 Z1206 32),Z4615,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5707,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3035,Z6881,Z3035,Z3035⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4080,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1444 96),(R Z4777 u72 72),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5980 u83 83),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3318,Z7133,Z3318,Z3318⟩⟩,⟨⟨Z653,Z4246,Z653,Z653⟩,⟨(R u96 Z1601 96),Z5144,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),(R Z6388 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3491,(R Z7279 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4442,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5430,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R Z2810 u51 51),Z6738,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3721,Z7472,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3984 u72 72),(R (R Z7770 u37 37) u101 101),(R Z270 u2 2)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4672,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2110,Z5746,Z2110,Z2110⟩,⟨Z3080,(R Z6962 u83 83),Z3080,Z3080⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4119,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u25 (R u21 Z1477 21) 25),Z4916,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨Z2295,(R (R Z6072 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3341,Z7167,Z3341,Z3341⟩⟩,⟨⟨Z690,Z4283,Z690,Z690⟩,⟨(R u32 Z1642 32),Z5197,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u49 Z2500 49),(R (R Z6539 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3525,(R Z7316 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4474,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1850,Z5534,Z1850,Z1850⟩,⟨(R Z2861 u54 54),Z6770,(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3767,(R Z7525 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R (R Z7565 u82 82) u125 125),(R u65 Z22 65)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4530,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u118 Z1966 118),Z5579,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2965,(R Z6808 u83 83),Z2965,Z2965⟩⟩,⟨⟨Z316,(R Z4027 u72 72),(R (R Z7813 u37 37) u101 101),Z316⟩,⟨(R u25 Z1371 25),Z4723,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2156,Z5813,Z2156,Z2156⟩,⟨(R Z3180 u54 54),(R Z7044 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z588,Z4162,Z588,Z588⟩,⟨(R u32 Z1531 32),Z5066,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),(R Z6212 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3417,(R (R Z7208 u74 74) u82 82),Z3417,Z3417⟩⟩,⟨⟨Z745,Z4370,Z745,Z745⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5305,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6608 u37 37) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3637,Z7381,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3864,(R (R (R Z7606 u37 37) u83 83) u101 101),(R (R Z164 u2 2) u3 3)⟩,⟨Z1167,Z4578,Z1167,Z1167⟩,⟨(R (R Z2024 u101 101) u111 111),Z5660,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3005,(R (R Z6857 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨Z357,Z4058,Z357,Z357⟩,⟨Z1413,(R Z4751 u72 72),Z1413,Z1413⟩,⟨Z2203,Z5870,Z2203,Z2203⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7089 u82 82),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z634,Z4211,Z634,Z634⟩,⟨(R u32 Z1573 32),Z5114,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),(R Z6293 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R Z7259 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4411,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1761 u114 114),Z5372,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6664,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3680,Z7447,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3884,(R (R Z7741 u37 37) u101 101),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1216 32),Z4628,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5715,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u115 115),(R (R Z6893 u37 37) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z478,Z4091,Z478,Z478⟩,⟨(R u96 Z1451 96),(R Z4799 u72 72),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2241 u111 111),Z6014,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩,⟨⟨Z665,Z4258,Z665,Z665⟩,⟨(R u96 Z1605 96),Z5152,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2460 48),(R Z6412 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3498,(R (R Z7292 u74 74) u125 125),Z3498,Z3498⟩⟩,⟨⟨Z990,Z4447,Z990,Z990⟩,⟨Z1821,Z5487,Z1821,Z1821⟩,⟨Z2821,(R Z6747 u125 125),Z2821,Z2821⟩,⟨Z3735,(R Z7487 u125 125),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z283,(R Z3991 u72 72),(R (R (R Z7775 u37 37) u101 101) u125 125),Z283⟩,⟨(R u25 Z1312 25),Z4683,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2119,Z5751,Z2119,Z2119⟩,⟨(R Z3101 u108 108),Z6998,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z544,Z4126,Z544,Z544⟩,⟨(R u25 (R u21 Z1483 21) 25),Z4996,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨Z2308,Z6092,Z2308,Z2308⟩,⟨Z3357,(R Z7179 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z705,Z4298,Z705,Z705⟩,⟨(R u96 Z1646 96),Z5236,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2517 113),Z6557,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3555,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3555,Z3555⟩⟩,⟨⟨(R Z1040 u83 83),Z4488,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1857,Z5541,Z1857,Z1857⟩,⟨(R u118 Z2867 118),Z6777,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3774,(R Z7535 u82 82),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3850,(R Z7590 u83 83),(R u65 Z30 65)⟩,⟨(R u21 Z1100 21),Z4538,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u118 Z1970 118),Z5583,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2979,(R Z6814 u83 83),Z2979,Z2979⟩⟩,⟨⟨(R Z326 u3 3),(R Z4034 u72 72),(R (R (R Z7817 u37 37) u101 101) u125 125),(R Z326 u3 3)⟩,⟨(R u25 Z1375 25),Z4732,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2167,Z5831,Z2167,Z2167⟩,⟨(R u118 Z3201 118),(R Z7054 u82 82),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4174,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u32 Z1535 32),Z5070,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),(R (R Z6230 u74 74) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,(R (R Z7217 u74 74) u83 83),Z3424,Z3424⟩⟩,⟨⟨Z749,Z4382,Z749,Z749⟩,⟨Z1712,Z5330,Z1712,Z1712⟩,⟨Z2681,(R (R Z6622 u37 37) u101 101),Z2681,Z2681⟩,⟨Z3647,Z7393,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z183,Z3870,(R (R (R (R Z7611 u37 37) u83 83) u101 101) u125 125),Z183⟩,⟨(R (R Z1195 u83 83) u85 85),Z4587,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2029 u101 101) u111 111),Z5669,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z6862 u37 37) u101 101) u125 125),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z374,Z4066,Z374,Z374⟩,⟨(R u32 Z1420 32),(R Z4763 u72 72),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,Z5930,Z2209,Z2209⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7099 u37 37) u83 83) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z644 u9 9),Z4222,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1577 32),Z5127,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),Z6328,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3456,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4423,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z5396,Z1770,Z1770⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6696,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3699,Z7455,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3915,(R (R Z7746 u37 37) u101 101),(R u65 Z231 65)⟩,⟨(R u96 Z1229 96),Z4652,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z5727,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,(R Z6908 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,⟨(R u96 Z1458 96),(R Z4854 u72 72),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z6024,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3326,(R (R Z7145 u37 37) u101 101),Z3326,Z3326⟩⟩,⟨⟨Z669,Z4263,Z669,Z669⟩,⟨(R u32 Z1628 32),Z5173,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2468 48),(R Z6428 u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3506,Z7303,Z3506,Z3506⟩⟩,⟨⟨Z999,Z4452,Z999,Z999⟩,⟨Z1834,Z5518,Z1834,Z1834⟩,⟨Z2829,(R Z6755 u74 74),Z2829,Z2829⟩,⟨Z3758,(R (R Z7494 u82 82) u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z293,(R Z4002 u72 72),(R Z7786 u125 125),Z293⟩,⟨(R u25 Z1316 25),Z4694,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2130,Z5767,Z2130,Z2130⟩,⟨Z3108,(R Z7008 u125 125),Z3108,Z3108⟩⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,⟨(R (R Z1513 u85 85) u89 89),Z5030,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2317 u37 37),(R (R Z6138 u37 37) u101 101),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3382,(R Z7186 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R Z720 u74 74),Z4310,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),Z5260,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2628,(R Z6568 u125 125),Z2628,Z2628⟩,⟨Z3561,(R Z7330 u83 83),Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1046 21),Z4496,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1866 u108 108),Z5549,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2873,Z6787,Z2873,Z2873⟩,⟨Z3799,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3856,(R Z7595 u83 83),(R u65 Z62 65)⟩,⟨(R u118 Z1141 118),Z4550,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1998 u37 37),Z5597,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2988,Z6842,Z2988,Z2988⟩⟩,⟨⟨Z346,(R Z4042 u72 72),(R Z7839 u125 125),Z346⟩,⟨Z1396,(R Z4736 u72 72),Z1396,Z1396⟩,⟨(R Z2183 u108 108),Z5852,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3211,Z7061,Z3211,Z3211⟩⟩,⟨⟨Z618,Z4187,Z618,Z618⟩,⟨(R u96 Z1549 96),Z5083,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),(R (R Z6262 u37 37) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3430,(R (R Z7221 u74 74) u83 83),Z3430,Z3430⟩⟩,⟨⟨Z767,Z4394,Z767,Z767⟩,⟨(R (R Z1736 u2 2) u50 50),Z5338,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R (R Z6627 u37 37) u101 101) u125 125),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3654,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z3875,(R Z7619 u83 83),(R (R Z190 u67 67) u72 72)⟩,⟨(R Z1199 u83 83),Z4606,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2038 48),Z5700,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3028,Z6872,Z3028,Z3028⟩⟩,⟨⟨Z379,Z4071,Z379,Z379⟩,⟨(R u32 Z1430 32),(R Z4771 u72 72),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,Z5956,Z2229,Z2229⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7105 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z648,Z4234,Z648,Z648⟩,⟨(R u32 Z1581 32),Z5139,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2407 48),(R Z6368 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4434,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5417,Z1796,Z1796⟩,⟨Z2796,Z6725,Z2796,Z2796⟩,⟨Z3707,(R (R Z7464 u37 37) u101 101),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z262,(R Z3976 u72 72),Z7763,Z262⟩,⟨(R u96 Z1242 96),Z4662,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,Z5733,Z2084,Z2084⟩,⟨Z3067,Z6940,Z3067,Z3067⟩⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,⟨(R u25 Z1472 25),(R Z4903 u72 72),(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2259 48),(R Z6035 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3333,(R (R Z7150 u37 37) u101 101),Z3333,Z3333⟩⟩,⟨⟨Z677,Z4275,Z677,Z677⟩,⟨(R u32 Z1634 32),Z5185,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2480 112),(R (R Z6448 u83 83) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3519,(R Z7311 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z1014,Z4462,Z1014,Z1014⟩,⟨Z1844,Z5526,Z1844,Z1844⟩,⟨(R Z2836 u115 115),(R (R Z6763 u74 74) u125 125),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3762,(R (R (R Z7500 u82 82) u83 83) u125 125),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z4010 u72 72),(R (R Z7800 u37 37) u101 101),(R Z297 u72 72)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4700,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2135,Z5778,Z2135,Z2135⟩,⟨Z3120,(R (R Z7013 u37 37) u101 101),Z3120,Z3120⟩⟩,⟨⟨(R Z562 u67 67),Z4146,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5058,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R (R (R Z2342 u101 101) u111 111) u125 125),(R Z6168 u125 125),(R (R (R Z2342 u101 101) u111 111) u125 125),(R (R (R Z2342 u101 101) u111 111) u125 125)⟩,⟨Z3392,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3392,Z3392⟩⟩,⟨⟨Z735,Z4326,Z735,Z735⟩,⟨(R u96 Z1654 96),Z5264,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2648,(R (R Z6572 u37 37) u101 101),Z2648,Z2648⟩,⟨Z3615,Z7363,Z3615,Z3615⟩⟩,⟨⟨(R u21 Z1056 21),Z4506,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1924,Z5564,Z1924,Z1924⟩,⟨(R u113 Z2921 113),(R Z6797 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3825,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3830,(R Z7555 u82 82),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4518,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z1950 u54 54),Z5576,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2958,(R Z6803 u82 82),Z2958,Z2958⟩⟩,⟨⟨Z309,(R Z4023 u72 72),(R (R Z7806 u37 37) u101 101),Z309⟩,⟨(R (R Z1359 u74 74) u82 82),Z4719,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2145,Z5787,Z2145,Z2145⟩,⟨(R Z3131 u57 57),(R Z7033 u125 125),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z568,Z4154,Z568,Z568⟩,⟨(R u32 Z1522 32),Z5063,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2348,(R (R (R Z6204 u37 37) u74 74) u101 101),Z2348,Z2348⟩,⟨Z3399,(R (R Z7205 u74 74) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z740,Z4350,Z740,Z740⟩,⟨Z1659,Z5280,Z1659,Z1659⟩,⟨Z2673,(R (R Z6603 u37 37) u101 101),Z2673,Z2673⟩,⟨Z3620,(R (R Z7374 u37 37) u101 101),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z159,Z3861,(R Z7603 u83 83),Z159⟩,⟨(R u21 Z1160 21),Z4570,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2010,Z5649,Z2010,Z2010⟩,⟨(R Z2997 u114 114),Z6850,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z352 u67 67),Z4051,(R Z7852 u125 125),(R Z352 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z4745 u72 72),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2189,Z5866,Z2189,Z2189⟩,⟨Z3255,(R (R Z7082 u82 82) u83 83),Z3255,Z3255⟩⟩,⟨⟨Z628,Z4203,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5106,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2386 112),Z6288,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3437,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3437,Z3437⟩⟩,⟨⟨(R Z775 u111 111),Z4404,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1756,Z5362,Z1756,Z1756⟩,⟨(R u118 Z2775 118),Z6648,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3674,(R Z7421 u83 83),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3880,(R (R Z7733 u37 37) u101 101),(R u1 Z199 1)⟩,⟨(R u32 Z1209 32),Z4618,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5709,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3041,(R Z6882 u125 125),Z3041,Z3041⟩⟩,⟨⟨Z471,Z4082,Z471,Z471⟩,⟨(R u96 Z1445 96),(R Z4778 u72 72),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z5998 u37 37) u101 101),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩,⟨⟨Z658,Z4247,Z658,Z658⟩,⟨(R u96 Z1602 96),Z5145,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2456 48),(R Z6390 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3493,(R Z7280 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4443,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5453,Z1818,Z1818⟩,⟨(R Z2813 u51 51),(R (R Z6740 u37 37) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3726,(R Z7473 u125 125),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z3986 u72 72),(R (R Z7772 u37 37) u101 101),(R Z272 u2 2)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4678,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2112,Z5748,Z2112,Z2112⟩,⟨Z3082,(R (R (R Z6963 u37 37) u83 83) u101 101),Z3082,Z3082⟩⟩,⟨⟨Z539,Z4122,Z539,Z539⟩,⟨(R u21 Z1480 21),Z4926,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2301,Z6076,Z2301,Z2301⟩,⟨Z3351,Z7168,Z3351,Z3351⟩⟩,⟨⟨Z694,Z4286,Z694,Z694⟩,⟨(R u96 Z1643 96),Z5211,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6540 u37 37) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3536,(R Z7318 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4478,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1851,Z5536,Z1851,Z1851⟩,⟨(R Z2864 u54 54),(R (R Z6771 u37 37) u101 101),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3769,(R Z7528 u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R (R Z7566 u82 82) u125 125),(R u65 Z23 65)⟩,⟨Z1095,Z4534,Z1095,Z1095⟩,⟨(R u118 Z1967 118),Z5580,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6809 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z320,(R Z4028 u72 72),(R (R (R Z7814 u37 37) u101 101) u125 125),Z320⟩,⟨(R u25 Z1372 25),Z4726,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨Z2157,Z5815,Z2157,Z2157⟩,⟨Z3181,(R (R (R Z7045 u37 37) u74 74) u101 101),Z3181,Z3181⟩⟩,⟨⟨Z590,Z4170,Z590,Z590⟩,⟨(R u32 Z1532 32),Z5067,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),(R Z6221 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3418,(R (R Z7209 u74 74) u82 82),Z3418,Z3418⟩⟩,⟨⟨Z746,Z4371,Z746,Z746⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5306,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6614 u37 37) u101 101),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3639,(R Z7382 u125 125),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3866,(R (R (R Z7608 u37 37) u83 83) u101 101),(R (R Z165 u2 2) u3 3)⟩,⟨Z1173,Z4579,Z1173,Z1173⟩,⟨(R (R Z2025 u101 101) u111 111),Z5661,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3006,(R (R Z6859 u37 37) u101 101),Z3006,Z3006⟩⟩,⟨⟨Z359,Z4059,Z359,Z359⟩,⟨(R u32 Z1414 32),(R Z4754 u72 72),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,Z5871,Z2204,Z2204⟩,⟨(R Z3262 u111 111),(R Z7091 u82 82),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z638,Z4212,Z638,Z638⟩,⟨(R u32 Z1574 32),Z5116,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),(R (R Z6317 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R Z7261 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4414,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1762 u114 114),Z5377,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6668,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3683,Z7450,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3885,(R (R Z7742 u37 37) u101 101),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1218 32),Z4634,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z5716,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3049 u115 115),Z6895,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4094,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),(R Z4805 u72 72),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z6018,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3323,Z7141,Z3323,Z3323⟩⟩,⟨⟨Z666,Z4259,Z666,Z666⟩,⟨(R u96 Z1606 96),Z5160,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z6418 u37 37) u83 83) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,(R Z7293 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z991,Z4448,Z991,Z991⟩,⟨Z1822,Z5505,Z1822,Z1822⟩,⟨Z2822,(R (R Z6750 u74 74) u82 82),Z2822,Z2822⟩,⟨Z3737,(R (R Z7491 u82 82) u83 83),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z290,(R Z3994 u72 72),Z7780,Z290⟩,⟨(R u25 Z1313 25),Z4686,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2121,Z5752,Z2121,Z2121⟩,⟨(R Z3103 u108 108),(R (R Z7001 u37 37) u101 101),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z545,Z4130,Z545,Z545⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5001,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨Z2311,(R Z6098 u125 125),Z2311,Z2311⟩,⟨Z3359,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3359,Z3359⟩⟩,⟨⟨Z706,Z4299,Z706,Z706⟩,⟨(R u96 Z1647 96),Z5247,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2518 113),Z6560,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3557,(R Z7325 u83 83),Z3557,Z3557⟩⟩,⟨⟨(R Z1041 u82 82),Z4490,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1860,Z5543,Z1860,Z1860⟩,⟨(R u118 Z2869 118),(R Z6778 u125 125),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3793,(R Z7536 u82 82),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3852,(R Z7591 u83 83),(R u65 Z31 65)⟩,⟨(R u21 Z1101 21),Z4542,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1972 u101 101),Z5584,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2982,(R Z6816 u83 83),Z2982,Z2982⟩⟩,⟨⟨Z340,(R Z4035 u72 72),(R Z7822 u125 125),Z340⟩,⟨(R u25 Z1376 25),(R Z4733 u72 72),(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2168,Z5834,Z2168,Z2168⟩,⟨Z3203,(R Z7055 u83 83),Z3203,Z3203⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4178,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u96 Z1546 96),Z5071,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),(R Z6237 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3425,(R (R Z7218 u74 74) u83 83),Z3425,Z3425⟩⟩,⟨⟨Z761,Z4386,Z761,Z761⟩,⟨Z1723,Z5335,Z1723,Z1723⟩,⟨(R u49 Z2692 49),(R (R Z6624 u37 37) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3649,(R Z7394 u125 125),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z187,Z3871,(R Z7615 u83 83),Z187⟩,⟨(R (R Z1196 u83 83) u85 85),Z4594,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨(R (R Z3023 u51 51) u57 57),Z6863,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z375,Z4067,Z375,Z375⟩,⟨(R u32 Z1424 32),(R Z4768 u72 72),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2211,Z5942,Z2211,Z2211⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7101 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z645,Z4227,Z645,Z645⟩,⟨(R u32 Z1578 32),Z5133,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),Z6344,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4426,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5410,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2787,(R Z6708 u125 125),Z2787,Z2787⟩,⟨Z3703,(R Z7460 u125 125),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z247,Z3923,(R (R (R Z7747 u37 37) u101 101) u125 125),Z247⟩,⟨(R u96 Z1232 96),Z4654,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z5728,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3054,(R (R (R Z6909 u37 37) u74 74) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z518,Z4103,Z518,Z518⟩,⟨Z1463,(R Z4868 u72 72),Z1463,Z1463⟩,⟨(R u48 Z2253 48),(R Z6026 u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3327,(R (R Z7146 u37 37) u101 101),Z3327,Z3327⟩⟩,⟨⟨Z670,Z4266,Z670,Z670⟩,⟨(R u32 Z1629 32),Z5178,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R Z6436 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3514,Z7305,Z3514,Z3514⟩⟩,⟨⟨Z1001,Z4454,Z1001,Z1001⟩,⟨Z1839,Z5522,Z1839,Z1839⟩,⟨Z2833,(R Z6758 u74 74),Z2833,Z2833⟩,⟨Z3759,(R (R Z7497 u82 82) u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4003 u72 72),(R Z7796 u125 125),(R Z294 u72 72)⟩,⟨(R u25 Z1317 25),Z4696,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2131,Z5771,Z2131,Z2131⟩,⟨Z3109,(R (R Z7009 u37 37) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z557,Z4138,Z557,Z557⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5053,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2318,(R (R Z6140 u37 37) u101 101),Z2318,Z2318⟩,⟨Z3384,(R (R Z7187 u74 74) u125 125),Z3384,Z3384⟩⟩,⟨⟨Z721,Z4314,Z721,Z721⟩,⟨(R u96 Z1651 96),Z5261,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2645,(R (R Z6569 u37 37) u101 101),Z2645,Z2645⟩,⟨Z3572,(R (R Z7354 u37 37) u101 101),Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1050 21),Z4498,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1868 u108 108),Z5550,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u118 Z2878 118),(R Z6792 u125 125),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3800,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3857,(R (R (R Z7597 u37 37) u83 83) u101 101),(R u65 Z65 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4554,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z1999 u37 37),Z5601,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2991,Z6844,Z2991,Z2991⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),(R Z4043 u72 72),(R Z7842 u125 125),(R (R Z347 u67 67) u72 72)⟩,⟨Z1405,(R Z4737 u72 72),Z1405,Z1405⟩,⟨(R (R Z2184 u74 74) u108 108),Z5859,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3222,Z7064,Z3222,Z3222⟩⟩,⟨⟨Z620,Z4190,Z620,Z620⟩,⟨(R u96 Z1556 96),Z5091,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),Z6268,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3432,(R (R Z7223 u74 74) u83 83),Z3432,Z3432⟩⟩,⟨⟨Z771,Z4395,Z771,Z771⟩,⟨(R (R Z1737 u2 2) u50 50),Z5339,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u118 Z2763 118),(R (R (R Z6628 u37 37) u101 101) u125 125),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3656,(R Z7404 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3876,(R Z7621 u83 83),(R Z191 u67 67)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4610,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),Z5702,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3029,(R Z6873 u125 125),Z3029,Z3029⟩⟩,⟨⟨(R u65 Z443 65),Z4074,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1431 32),(R Z4773 u72 72),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,(R Z5964 u74 74),Z2230,Z2230⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7106 u83 83) u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z650,Z4236,Z650,Z650⟩,⟨(R u32 Z1582 32),Z5140,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,(R (R (R (R Z7271 u37 37) u74 74) u101 101) u125 125),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4435,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z5422,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2797,Z6732,Z2797,Z2797⟩,⟨Z3708,(R (R Z7465 u37 37) u101 101),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z263,(R Z3978 u72 72),Z7764,Z263⟩,⟨(R u96 Z1245 96),Z4663,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5743,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3075,(R Z6945 u125 125),Z3075,Z3075⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4111,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u25 Z1473 25),Z4904,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2260 48),(R Z6036 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3335,(R (R (R Z7151 u37 37) u101 101) u125 125),Z3335,Z3335⟩⟩,⟨⟨Z678,Z4278,Z678,Z678⟩,⟨(R u32 Z1636 32),Z5186,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2484 112),Z6536,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3521,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3521,Z3521⟩⟩,⟨⟨Z1015,Z4466,Z1015,Z1015⟩,⟨Z1845,Z5528,Z1845,Z1845⟩,⟨(R Z2838 u115 115),(R Z6765 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3763,(R Z7522 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z298,(R Z4014 u72 72),(R (R Z7801 u37 37) u101 101),Z298⟩,⟨(R (R Z1355 u82 82) u89 89),Z4702,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨Z3121,(R (R Z7014 u37 37) u101 101),Z3121,Z3121⟩⟩,⟨⟨(R Z563 u67 67),Z4147,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5059,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R (R Z2343 u101 101) u111 111),(R Z6172 u74 74),(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3393,(R Z7195 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z736,Z4334,Z736,Z736⟩,⟨(R u96 Z1655 96),Z5265,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6580,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3616,(R Z7369 u125 125),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1057 21),Z4510,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5565,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u113 Z2927 113),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3826,(R (R (R (R Z7545 u37 37) u82 82) u101 101) u125 125),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R (R Z7556 u82 82) u125 125),(R u65 Z20 65)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4522,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u118 Z1962 118),Z5577,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2959,(R Z6804 u82 82),Z2959,Z2959⟩⟩,⟨⟨Z310,(R Z4024 u72 72),(R (R (R Z7807 u37 37) u101 101) u125 125),Z310⟩,⟨Z1360,Z4720,Z1360,Z1360⟩,⟨Z2146,Z5788,Z2146,Z2146⟩,⟨Z3158,(R Z7035 u125 125),Z3158,Z3158⟩⟩,⟨⟨Z580,Z4155,Z580,Z580⟩,⟨(R u32 Z1523 32),Z5064,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),(R Z6205 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3412,(R (R Z7206 u74 74) u82 82),Z3412,Z3412⟩⟩,⟨⟨Z741,Z4358,Z741,Z741⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5303,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2674,(R (R Z6604 u37 37) u101 101),Z2674,Z2674⟩,⟨Z3632,(R (R Z7375 u37 37) u101 101),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z160,Z3862,(R (R Z7604 u83 83) u125 125),Z160⟩,⟨(R u21 Z1161 21),Z4571,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2013,Z5652,Z2013,Z2013⟩,⟨(R Z2998 u114 114),(R Z6855 u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z354,Z4054,Z354,Z354⟩,⟨(R Z1411 u83 83),(R Z4746 u72 72),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2191,Z5867,Z2191,Z2191⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7085 u82 82),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z632,Z4206,Z632,Z632⟩,⟨(R u96 Z1561 96),Z5107,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2387 112),(R Z6290 u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3439,(R Z7254 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z777,Z4406,Z777,Z777⟩,⟨(R Z1759 u114 114),Z5368,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u118 Z2776 118),(R Z6649 u125 125),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3675,(R (R Z7422 u83 83) u125 125),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3881,Z7735,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1210 32),Z4619,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z5712,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,(R Z6883 u125 125),Z3044,Z3044⟩⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,⟨(R u96 Z1446 96),(R Z4779 u72 72),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6004,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3320,(R Z7136 u125 125),Z3320,Z3320⟩⟩,⟨⟨Z659,Z4254,Z659,Z659⟩,⟨(R u96 Z1603 96),Z5146,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),(R Z6392 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,(R (R Z7282 u74 74) u125 125),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4444,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z5459,Z1819,Z1819⟩,⟨Z2815,Z6742,Z2815,Z2815⟩,⟨Z3730,(R Z7478 u125 125),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z281,(R Z3987 u72 72),(R (R Z7773 u37 37) u101 101),Z281⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4680,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2113,Z5749,Z2113,Z2113⟩,⟨Z3093,(R (R Z6993 u37 37) u101 101),Z3093,Z3093⟩⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,⟨(R u21 Z1481 21),Z4931,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2305,Z6080,Z2305,Z2305⟩,⟨Z3352,(R Z7169 u125 125),Z3352,Z3352⟩⟩,⟨⟨Z695,Z4290,Z695,Z695⟩,⟨(R u96 Z1644 96),Z5217,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2515 113),Z6541,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3543,(R (R Z7319 u82 82) u125 125),Z3543,Z3543⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4482,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨Z2865,Z6773,Z2865,Z2865⟩,⟨Z3771,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R Z7588 u83 83),(R u65 Z28 65)⟩,⟨(R u21 Z1096 21),Z4535,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1968,Z5581,Z1968,Z1968⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6810 u37 37) u83 83) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z322 u3 3),(R Z4031 u72 72),(R (R Z7815 u37 37) u101 101),(R Z322 u3 3)⟩,⟨(R u25 Z1373 25),Z4727,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2158,Z5816,Z2158,Z2158⟩,⟨(R Z3182 u54 54),(R Z7050 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z591,Z4171,Z591,Z591⟩,⟨(R u32 Z1533 32),Z5068,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2359 48),(R Z6223 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3420,(R (R Z7212 u74 74) u82 82),Z3420,Z3420⟩⟩,⟨⟨Z747,Z4374,Z747,Z747⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5309,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6616 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3641,Z7384,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z181,Z3868,(R (R (R Z7609 u37 37) u83 83) u101 101),Z181⟩,⟨Z1184,Z4582,Z1184,Z1184⟩,⟨(R (R Z2027 u101 101) u111 111),Z5662,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3009,(R (R Z6860 u37 37) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z360,Z4062,Z360,Z360⟩,⟨(R u32 Z1418 32),(R Z4757 u72 72),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2205,Z5872,Z2205,Z2205⟩,⟨Z3264,(R Z7097 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R Z639 u9 9),Z4214,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1575 32),Z5122,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2399,(R (R Z6318 u37 37) u101 101),Z2399,Z2399⟩,⟨Z3454,(R Z7262 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4418,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1763 u114 114),Z5381,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6672 u125 125),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3684,(R Z7452 u125 125),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3886,(R (R Z7744 u37 37) u101 101),(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),Z4639,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z5720,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3050 u115 115),Z6897,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4095,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),(R Z4817 u72 72),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),Z6020,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3324,Z7143,Z3324,Z3324⟩⟩,⟨⟨Z667,Z4260,Z667,Z667⟩,⟨(R u96 Z1607 96),Z5164,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6420 u37 37) u83 83) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3503,(R Z7294 u83 83),Z3503,Z3503⟩⟩,⟨⟨Z992,Z4450,Z992,Z992⟩,⟨Z1828,Z5508,Z1828,Z1828⟩,⟨Z2823,(R (R Z6751 u74 74) u83 83),Z2823,Z2823⟩,⟨Z3741,(R (R Z7492 u82 82) u83 83),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z291,(R Z3998 u72 72),Z7783,Z291⟩,⟨(R u25 Z1314 25),Z4690,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2122,Z5760,Z2122,Z2122⟩,⟨(R Z3104 u108 108),Z7003,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,⟨(R u25 Z1485 25),Z5007,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2314,(R Z6104 u74 74),Z2314,Z2314⟩,⟨Z3373,(R Z7181 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R Z718 u74 74),Z4302,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1648 96),Z5258,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2519 113),Z6564,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,(R Z7326 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1044 21),Z4492,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1863,Z5547,Z1863,Z1863⟩,⟨(R u118 Z2870 118),Z6784,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3794,(R Z7537 u82 82),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7593 u83 83),(R u65 Z32 65)⟩,⟨(R u21 Z1103 21),Z4543,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1977,Z5585,Z1977,Z1977⟩,⟨Z2984,(R (R Z6817 u83 83) u125 125),Z2984,Z2984⟩⟩,⟨⟨Z341,(R Z4038 u72 72),Z7828,Z341⟩,⟨Z1380,(R Z4734 u72 72),Z1380,Z1380⟩,⟨Z2170,Z5837,Z2170,Z2170⟩,⟨(R u118 Z3204 118),Z7058,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z616 u108 108),Z4182,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 Z1547 96),Z5072,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),(R Z6244 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),Z3427,Z3427⟩⟩,⟨⟨Z762,Z4390,Z762,Z762⟩,⟨(R Z1734 u2 2),Z5336,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R (R Z6625 u37 37) u101 101) u125 125),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3651,(R Z7397 u125 125),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z3873,(R Z7616 u83 83),(R (R Z188 u67 67) u72 72)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4602,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z5689,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6868 u125 125),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4068,Z377,Z377⟩,⟨(R u32 Z1425 32),(R Z4769 u72 72),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,Z5943,Z2212,Z2212⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7103 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z646,Z4230,Z646,Z646⟩,⟨(R u32 Z1579 32),Z5137,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),(R Z6348 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3462,Z3462⟩⟩,⟨⟨Z894,Z4430,Z894,Z894⟩,⟨(R (R Z1789 u3 3) u51 51),Z5411,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2789,(R Z6712 u125 125),Z2789,Z2789⟩,⟨Z3704,(R (R Z7461 u37 37) u101 101),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z257,(R Z3974 u72 72),Z7755,Z257⟩,⟨(R u96 Z1236 96),Z4656,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2079 u72 72),Z5730,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨Z3055,(R (R Z6924 u37 37) u101 101),Z3055,Z3055⟩⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,⟨Z1466,(R Z4875 u72 72),Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6030,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3328,(R (R Z7148 u37 37) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z671,Z4270,Z671,Z671⟩,⟨(R u32 Z1632 32),Z5183,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2478 112),(R Z6440 u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3515,(R Z7306 u125 125),Z3515,Z3515⟩⟩,⟨⟨Z1005,Z4458,Z1005,Z1005⟩,⟨Z1840,Z5524,Z1840,Z1840⟩,⟨(R Z2834 u115 115),(R Z6761 u74 74),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3760,(R (R Z7498 u82 82) u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4006 u72 72),(R (R Z7797 u37 37) u101 101),(R Z295 u72 72)⟩,⟨Z1324,Z4698,Z1324,Z1324⟩,⟨Z2133,Z5774,Z2133,Z2133⟩,⟨Z3115,(R (R Z7010 u37 37) u101 101),Z3115,Z3115⟩⟩,⟨⟨(R Z559 u67 67),Z4139,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1515 u89 89) u125 125),Z5056,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R Z2319 u37 37),Z6148,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3385,(R (R Z7189 u74 74) u83 83),Z3385,Z3385⟩⟩,⟨⟨(R Z723 u74 74),Z4318,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z5262,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2646,(R (R Z6570 u37 37) u101 101),Z2646,Z2646⟩,⟨Z3613,(R Z7361 u125 125),Z3613,Z3613⟩⟩,⟨⟨(R u21 Z1051 21),Z4502,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1869 u108 108),Z5558,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u118 Z2882 118),(R (R Z6793 u82 82) u83 83),(R u118 Z2882 118),(R u118 Z2882 118)⟩,⟨Z3820,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7598 u83 83),(R u65 Z68 65)⟩,⟨Z1148,Z4555,Z1148,Z1148⟩,⟨(R Z2001 u37 37),Z5603,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z2993 u114 114),Z6846,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z348 u67 67) u72 72),(R Z4046 u72 72),Z7849,(R (R Z348 u67 67) u72 72)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z4738 u72 72),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5862,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3234,(R (R Z7074 u37 37) u101 101),Z3234,Z3234⟩⟩,⟨⟨Z621,Z4194,Z621,Z621⟩,⟨(R u96 Z1557 96),Z5097,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),Z6272,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3433,(R (R Z7224 u74 74) u83 83),Z3433,Z3433⟩⟩,⟨⟨(R Z772 u111 111),Z4396,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1749,Z5353,Z1749,Z1749⟩,⟨(R u118 Z2769 118),Z6632,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3658,(R (R Z7410 u82 82) u125 125),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u72 72),Z3877,(R (R Z7622 u83 83) u125 125),(R (R Z192 u67 67) u72 72)⟩,⟨Z1201,Z4611,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z5704,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3031,Z6879,Z3031,Z3031⟩⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1432 32),(R Z4774 u72 72),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,Z5966,Z2231,Z2231⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7128,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z651,Z4238,Z651,Z651⟩,⟨(R u96 Z1599 96),Z5141,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z6372 u37 37) u82 82) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3488,(R Z7272 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4438,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5423,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2801,(R Z6734 u82 82),Z2801,Z2801⟩,⟨Z3710,(R (R Z7466 u37 37) u101 101),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z267,(R Z3979 u72 72),(R Z7765 u125 125),Z267⟩,⟨(R u25 Z1255 25),Z4666,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5744,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3077,(R (R (R Z6951 u37 37) u82 82) u101 101),Z3077,Z3077⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4114,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1474 21),Z4910,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2261 48),Z6040,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3337,Z7159,Z3337,Z3337⟩⟩,⟨⟨Z679,Z4279,Z679,Z679⟩,⟨(R u32 Z1638 32),Z5189,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2485 112),(R (R Z6537 u37 37) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3522,(R Z7313 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z1034,Z4467,Z1034,Z1034⟩,⟨Z1847,Z5529,Z1847,Z1847⟩,⟨(R Z2839 u115 115),(R Z6766 u83 83),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3764,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z299 u72 72),(R Z4015 u72 72),(R (R (R Z7802 u37 37) u101 101) u125 125),(R Z299 u72 72)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4710,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2138,Z5782,Z2138,Z2138⟩,⟨Z3125,(R (R (R Z7015 u37 37) u101 101) u125 125),Z3125,Z3125⟩⟩,⟨⟨(R Z564 u67 67),Z4148,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1519,Z5060,Z1519,Z1519⟩,⟨(R (R Z2344 u111 111) u125 125),(R (R Z6180 u74 74) u82 82),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3394,(R Z7198 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z737,Z4335,Z737,Z737⟩,⟨(R u96 Z1656 96),Z5266,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6592,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3617,(R (R Z7370 u37 37) u101 101),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1058 21),Z4511,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R Z1946 u37 37),Z5569,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u113 Z2933 113),(R Z6799 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3827,(R Z7549 u82 82),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R Z7562 u82 82),(R u65 Z21 65)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4526,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1963,Z5578,Z1963,Z1963⟩,⟨Z2962,(R (R Z6805 u82 82) u125 125),Z2962,Z2962⟩⟩,⟨⟨Z314,(R Z4026 u72 72),(R (R Z7812 u37 37) u101 101),Z314⟩,⟨(R u25 Z1362 25),Z4722,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2155,Z5795,Z2155,Z2155⟩,⟨(R Z3179 u54 54),(R Z7037 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z586,Z4159,Z586,Z586⟩,⟨(R u32 Z1530 32),Z5065,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),(R Z6208 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3413,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z3413,Z3413⟩⟩,⟨⟨Z742,Z4362,Z742,Z742⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5304,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6606 u37 37) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3633,(R (R (R Z7376 u37 37) u101 101) u125 125),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,Z3863,(R (R (R Z7605 u37 37) u83 83) u101 101),Z161⟩,⟨(R u21 Z1164 21),Z4574,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2022,Z5658,Z2022,Z2022⟩,⟨Z2999,(R (R Z6856 u37 37) u101 101),Z2999,Z2999⟩⟩,⟨⟨Z356,Z4055,Z356,Z356⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z4749 u72 72),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2201,Z5868,Z2201,Z2201⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R (R Z7087 u37 37) u82 82) u101 101),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z633,Z4210,Z633,Z633⟩,⟨Z1572,Z5110,Z1572,Z1572⟩,⟨(R u112 Z2388 112),(R Z6292 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3447,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3447,Z3447⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4410,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1760,Z5371,Z1760,Z1760⟩,⟨(R u118 Z2780 118),(R Z6652 u125 125),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3677,(R (R Z7445 u37 37) u101 101),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3883,(R Z7740 u125 125),(R u1 Z205 1)⟩,⟨(R u32 Z1215 32),Z4620,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5713,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u115 115),Z6891,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z475,Z4090,Z475,Z475⟩,⟨(R u96 Z1450 96),(R Z4782 u72 72),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6008,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3321,(R (R Z7137 u37 37) u101 101),Z3321,Z3321⟩⟩,⟨⟨Z664,Z4255,Z664,Z664⟩,⟨(R u96 Z1604 96),Z5147,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),(R (R Z6397 u82 82) u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,(R (R Z7291 u74 74) u125 125),Z3496,Z3496⟩⟩,⟨⟨Z989,Z4446,Z989,Z989⟩,⟨Z1820,Z5484,Z1820,Z1820⟩,⟨Z2816,Z6744,Z2816,Z2816⟩,⟨Z3733,Z7484,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z282,(R Z3990 u72 72),(R (R Z7774 u37 37) u101 101),Z282⟩,⟨Z1307,Z4682,Z1307,Z1307⟩,⟨Z2116,Z5750,Z2116,Z2116⟩,⟨(R Z3099 u108 108),Z6994,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z542,Z4124,Z542,Z542⟩,⟨Z1482,Z4960,Z1482,Z1482⟩,⟨Z2307,Z6090,Z2307,Z2307⟩,⟨Z3353,(R (R Z7175 u74 74) u83 83),Z3353,Z3353⟩⟩,⟨⟨Z697,Z4291,Z697,Z697⟩,⟨(R u96 Z1645 96),Z5224,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2516 113),Z6548,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3553,(R Z7323 u83 83),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4486,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1856,Z5538,Z1856,Z1856⟩,⟨(R Z2866 u54 54),Z6775,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3773,(R Z7533 u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3849,(R (R (R Z7589 u37 37) u83 83) u101 101),(R u65 Z29 65)⟩,⟨(R u21 Z1098 21),Z4536,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u118 Z1969 118),Z5582,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2978,(R Z6812 u83 83),Z2978,Z2978⟩⟩,⟨⟨(R Z323 u3 3),(R Z4032 u72 72),(R (R (R Z7816 u37 37) u101 101) u125 125),(R Z323 u3 3)⟩,⟨(R u25 Z1374 25),Z4730,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2162,Z5830,Z2162,Z2162⟩,⟨(R Z3184 u54 54),(R Z7051 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z599,Z4172,Z599,Z599⟩,⟨(R u32 Z1534 32),Z5069,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),(R Z6224 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3422,(R (R (R Z7214 u74 74) u82 82) u125 125),Z3422,Z3422⟩⟩,⟨⟨Z748,Z4378,Z748,Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5312,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2679 u115 115),(R (R Z6620 u37 37) u101 101),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3644,(R Z7387 u125 125),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z182,Z3869,(R (R (R Z7610 u37 37) u83 83) u101 101),Z182⟩,⟨Z1194,Z4586,Z1194,Z1194⟩,⟨(R Z2028 u111 111),Z5668,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3018,(R (R Z6861 u37 37) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z366,Z4064,Z366,Z366⟩,⟨(R u32 Z1419 32),(R Z4760 u72 72),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2208,Z5875,Z2208,Z2208⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7098 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z643 u9 9),Z4218,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1576 32),Z5126,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),(R (R Z6320 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3455,(R (R Z7264 u74 74) u125 125),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4422,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5389,Z1765,Z1765⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6692,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3697,(R (R Z7453 u37 37) u101 101),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3899,(R (R Z7745 u37 37) u101 101),(R u65 Z225 65)⟩,⟨(R u32 Z1221 32),Z4646,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z5724,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3051 u115 115),(R (R Z6903 u74 74) u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4098,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),(R Z4853 u72 72),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z6022,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3325,(R Z7144 u125 125),Z3325,Z3325⟩⟩,⟨⟨Z668,Z4262,Z668,Z668⟩,⟨(R u96 Z1608 96),Z5167,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2464 48),(R Z6424 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3505,(R (R Z7299 u37 37) u101 101),Z3505,Z3505⟩⟩,⟨⟨Z993,Z4451,Z993,Z993⟩,⟨Z1832,Z5514,Z1832,Z1832⟩,⟨Z2827,(R Z6754 u74 74),Z2827,Z2827⟩,⟨Z3756,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z292,(R Z3999 u72 72),Z7785,Z292⟩,⟨(R u25 Z1315 25),Z4692,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2125,Z5764,Z2125,Z2125⟩,⟨Z3107,Z7007,Z3107,Z3107⟩⟩,⟨⟨Z550,Z4134,Z550,Z550⟩,⟨(R u21 Z1486 21),Z5028,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2316 u37 37),Z6108,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3375,(R Z7184 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R Z719 u74 74),Z4306,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1649 96),Z5259,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6566 u125 125),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3560,(R Z7328 u83 83),Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1045 21),Z4494,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z1865 u108 108),Z5548,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2872,(R (R Z6785 u37 37) u101 101),Z2872,Z2872⟩,⟨Z3795,(R (R Z7538 u82 82) u125 125),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3855,(R Z7594 u83 83),(R (R u65 Z34 65) u67 67)⟩,⟨(R u118 Z1137 118),Z4546,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1996,Z5586,Z1996,Z1996⟩,⟨Z2985,(R (R Z6840 u37 37) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z342,(R Z4039 u72 72),(R Z7831 u125 125),Z342⟩,⟨Z1385,(R Z4735 u72 72),Z1385,Z1385⟩,⟨Z2179,Z5849,Z2179,Z2179⟩,⟨(R Z3207 u125 125),(R (R Z7060 u37 37) u101 101),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4183,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u96 Z1548 96),Z5077,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),Z6260,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3428,(R (R Z7220 u74 74) u83 83),Z3428,Z3428⟩⟩,⟨⟨Z764,Z4392,Z764,Z764⟩,⟨(R (R Z1735 u2 2) u50 50),Z5337,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z6626 u37 37) u101 101) u125 125),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3653,(R Z7401 u82 82),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3874,(R (R Z7617 u83 83) u125 125),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1198 u85 85),Z4603,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),Z5692,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3026,Z6870,Z3026,Z3026⟩⟩,⟨⟨Z378,Z4070,Z378,Z378⟩,⟨(R u32 Z1426 32),(R Z4770 u72 72),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,(R Z5951 u125 125),Z2214,Z2214⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7104 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z647,Z4232,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5138,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2406 48),(R (R Z6352 u82 82) u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3464,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3464,Z3464⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4431,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5414,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2795,(R (R Z6723 u37 37) u101 101),Z2795,Z2795⟩,⟨Z3706,(R (R Z7462 u37 37) u101 101),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z261,(R Z3975 u72 72),Z7757,Z261⟩,⟨(R u96 Z1238 96),Z4658,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨Z3066,(R (R Z6938 u37 37) u101 101),Z3066,Z3066⟩⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,⟨(R u25 (R u21 Z1471 21) 25),(R Z4900 u72 72),(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,⟨(R u48 Z2255 48),Z6032,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3331,(R (R Z7149 u37 37) u101 101),Z3331,Z3331⟩⟩,⟨⟨Z676,Z4274,Z676,Z676⟩,⟨(R u32 Z1633 32),Z5184,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2479 112),(R Z6444 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3517,(R (R Z7307 u82 82) u83 83),Z3517,Z3517⟩⟩,⟨⟨Z1008,Z4459,Z1008,Z1008⟩,⟨Z1843,Z5525,Z1843,Z1843⟩,⟨(R Z2835 u115 115),(R Z6762 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3761,(R (R Z7499 u82 82) u83 83),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z4007 u72 72),(R (R Z7799 u37 37) u101 101),(R Z296 u72 72)⟩,⟨Z1327,Z4699,Z1327,Z1327⟩,⟨Z2134,Z5777,Z2134,Z2134⟩,⟨Z3119,(R (R Z7012 u37 37) u101 101),Z3119,Z3119⟩⟩,⟨⟨(R Z560 u67 67),Z4142,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1516 u85 85) u125 125),Z5057,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2328,Z6156,Z2328,Z2328⟩,⟨Z3388,(R Z7192 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z724,Z4322,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5263,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2647,(R (R Z6571 u37 37) u101 101),Z2647,Z2647⟩,⟨Z3614,(R (R Z7362 u37 37) u101 101),Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1052 21),Z4503,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R Z1870 u108 108),Z5561,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2891,(R Z6796 u82 82),Z2891,Z2891⟩,⟨Z3823,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3859,(R Z7599 u83 83),Z141⟩,⟨(R u21 Z1149 21),Z4562,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2002,Z5624,Z2002,Z2002⟩,⟨(R Z2994 u114 114),(R Z6847 u125 125),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z349 u67 67) u72 72),(R Z4047 u72 72),(R Z7850 u125 125),(R (R Z349 u67 67) u72 72)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z4740 u72 72),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R (R Z2186 u74 74) u108 108),Z5864,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3235,Z7076,Z3235,Z3235⟩⟩,⟨⟨Z622,Z4198,Z622,Z622⟩,⟨(R u96 Z1558 96),Z5100,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),Z6280,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3434,(R (R Z7225 u74 74) u83 83),Z3434,Z3434⟩⟩,⟨⟨(R Z773 u111 111),Z4398,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1751,Z5359,Z1751,Z1751⟩,⟨(R u118 Z2770 118),Z6641,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3671,(R (R (R Z7415 u37 37) u83 83) u101 101),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z194,Z3878,(R Z7628 u83 83),Z194⟩,⟨(R u32 Z1203 32),Z4614,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5706,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3032,(R Z6880 u125 125),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z450 65),Z4079,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),(R Z4775 u72 72),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z5968,Z2235,Z2235⟩,⟨Z3317,(R (R Z7129 u37 37) u101 101),Z3317,Z3317⟩⟩,⟨⟨Z652,Z4243,Z652,Z652⟩,⟨(R u96 Z1600 96),Z5143,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),(R Z6380 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3489,(R (R Z7277 u74 74) u125 125),Z3489,Z3489⟩⟩,⟨⟨Z941,Z4439,Z941,Z941⟩,⟨(R (R Z1815 u67 67) u115 115),Z5427,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2807,(R Z6735 u83 83),Z2807,Z2807⟩,⟨Z3716,(R (R (R Z7467 u37 37) u101 101) u125 125),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z3982 u72 72),(R (R Z7769 u37 37) u101 101),(R Z269 u2 2)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z4671,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5745,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3078,(R Z6956 u82 82),Z3078,Z3078⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4118,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1476,Z4915,Z1476,Z1476⟩,⟨Z2266,(R (R Z6070 u37 37) u101 101),Z2266,Z2266⟩,⟨Z3339,(R Z7162 u125 125),Z3339,Z3339⟩⟩,⟨⟨Z680,Z4282,Z680,Z680⟩,⟨(R u32 Z1640 32),Z5192,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 (R (R Z2487 u108 108) u111 111) 112),(R (R Z6538 u37 37) u101 101),(R u112 (R (R Z2487 u108 108) u111 111) 112),(R u112 (R (R Z2487 u108 108) u111 111) 112)⟩,⟨Z3524,(R Z7314 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z1035,Z4470,Z1035,Z1035⟩,⟨Z1848,Z5530,Z1848,Z1848⟩,⟨Z2840,Z6769,Z2840,Z2840⟩,⟨Z3765,(R Z7524 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z300,(R Z4018 u72 72),(R (R Z7804 u37 37) u101 101),Z300⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4711,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2141,Z5785,Z2141,Z2141⟩,⟨(R Z3127 u57 57),Z7024,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z565,Z4150,Z565,Z565⟩,⟨(R u32 Z1520 32),Z5061,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R (R Z2345 u101 101) u111 111) u125 125),(R Z6193 u74 74),(R (R (R Z2345 u101 101) u111 111) u125 125),(R (R (R Z2345 u101 101) u111 111) u125 125)⟩,⟨Z3395,(R (R Z7201 u74 74) u125 125),Z3395,Z3395⟩⟩,⟨⟨Z738,Z4342,Z738,Z738⟩,⟨(R u96 Z1657 96),Z5267,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2671,(R (R Z6601 u37 37) u101 101),Z2671,Z2671⟩,⟨Z3618,(R (R Z7371 u37 37) u101 101),Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1062 21),Z4512,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R (R Z1947 u37 37) u54 54),Z5571,(R (R Z1947 u37 37) u54 54),(R (R Z1947 u37 37) u54 54)⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z6800 u82 82),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,⟨Z3828,(R (R Z7551 u82 82) u125 125),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31609 ok31609)
