import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s30035 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 711654507528044572) (lf 548875) (lf 548875)) (node (lf 11812577420) (lf 8855256902879259574312) (lf 11812577420) (lf 11812577420)) (node (lf 1695943) (lf 17248698450) (lf 1695943) (lf 1695943)) (node (lf 9372063017957162926262) (lf 7305793441184017317910) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 17043571204107) (lf 927837191689322542) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258007) (lf 9372062984415078187066) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068499) (lf 8560036922513145774088) (lf 135804653068499) (lf 135804653068499)) (node (lf 3416479) (lf 11140382756) (lf 3416479) (lf 3416479))) (node (node (lf 118209782210711) (lf 1117024659922944112) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 88520215904270) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 882782497342373900) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 9076843010646034153510) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 7896017195049270280216) (lf 1319071) (lf 1319071)) (node (lf 1026937276964839556) (lf 115459526115364) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8855486620552901755048) (lf 882783596854001678) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375481) (lf 9224471024023693590598) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188989885655154697) (lf 756694358199435294) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3288719405) (lf 7896026213243641315372) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1126034058066739316) (lf 5436416017) (lf 5436416017)) (node (lf 69827377979451) (lf 9076897045045469675542) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1187857) (lf 1116991674574110772) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 1157502079175065608) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 8560181037701221892104) (lf 5973385289) (lf 5973385289)) (node (lf 3293461) (lf 1126007667169984548) (lf 3293461) (lf 3293461))) (node (node (lf 32437673631771) (lf 7379400270195359711248) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 1125988427059118094) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 108861046964236) (lf 1827025) (lf 1827025)) (node (lf 3293511) (lf 1098987168514752562) (lf 3293511) (lf 3293511))) (node (node (lf 100617059377319) (lf 6641584557038233780252) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 1157552658723962918) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657395039200477232) (lf 108861181181966) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3506557) (lf 9224480049914646020200) (lf 3506557) (lf 3506557)))) (node (node (node (lf 900812294652502148) (lf 774711505823563816) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686381) (lf 9372062977818008420398) (lf 16174686381) (lf 16174686381)) (node (lf 185823237136450) (lf 7748272096877392019464) (lf 185823237136450) (lf 185823237136450)) (node (lf 1153060609606779068) (lf 9076545766473557393434) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7674638256168252850316) (lf 927843788759089210) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9150418326558640242840) (lf 1157552656710696968) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1826971) (lf 8559928838321111941132) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 16375513124) (lf 3359007) (lf 3359007))) (node (node (lf 1286173) (lf 7822320286348798918672) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 1157560354231730198) (lf 1564833) (lf 1564833)) (node (lf 1990819) (lf 675618012786769934) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 7748524331441874059332) (lf 3424599) (lf 3424599))) (node (node (lf 89464347826477860678582280) (lf 7527172387765978988572) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147913) (lf 134151224066098) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528305913909) (lf 693636808403271702) (lf 66528305913909) (lf 66528305913909)) (lf 774708755769425936))) (node (node (node (lf 42334217707533) (lf 810742501865848876) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852171315) (lf 9371873831031705026614) (lf 7852171315) (lf 7852171315)) (node (lf 120960574963908) (lf 693629112761401352) (lf 120960574963908) (lf 120960574963908)) (node (lf 1056881) (lf 9002902905366661087258) (lf 1056881) (lf 1056881))) (node (node (lf 30238650343447) (lf 1117004868713644108) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 891789696731193356) (lf 4094124085) (lf 4094124085)) (node (lf 2072797) (lf 8559982881516640485388) (lf 2072797) (lf 2072797)) (node (lf 3326247) (lf 9002893904764476096550) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614550798358) (lf 7822131139562495524888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 1098966830100152346) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 9076491716680959082510) (lf 1908841) (lf 1908841)) (node (lf 3309929) (lf 9076897070334237114436) (lf 3309929) (lf 3309929))) (node (node (lf 3959808011) (lf 6715425577628246376478) (lf 3959808011) (lf 3959808011)) (node (lf 14832738501) (lf 1157560357318737988) (lf 14832738501) (lf 14832738501)) (node (lf 69827109511255) (lf 1107967979624366102) (lf 69827109511255) (lf 69827109511255)) (lf 774708756306296856)))) (node (node (node (node (lf 1335443) (lf 810737553593761820) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8855274917277769089064) (lf 1433647) (lf 1433647)) (node (lf 1695887) (lf 1157560358258262098) (lf 1695887) (lf 1695887)) (node (lf 113643749955258445950812216) (lf 7748524306153106620438) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 43432789794827) (lf 1116988376039227438) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107859607) (lf 9372026963314640552008) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 9224119709167897591816) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178761) (lf 108856349179940) (lf 3178761) (lf 3178761))) (node (node (lf 963870386419859607) (lf 1144050655733727352) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564735) (lf 891801246435426318) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 9395650572) (lf 14967038111) (lf 14967038111)) (node (lf 3473729) (lf 9076897053841562697766) (lf 3473729) (lf 3473729))) (node (node (lf 1368227) (lf 7896026202248525037592) (lf 1368227) (lf 1368227)) (node (lf 1468216364308684866) (lf 134151224066084) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1007723) (lf 9529868302) (lf 1007723) (lf 1007723)) (node (lf 3473785) (lf 9076843034835289964626) (lf 3473785) (lf 3473785)))) (node (node (node (lf 92918464454789) (lf 810737553727979550) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288703017) (lf 9372026947921477763116) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 630578717038575624) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140411) (lf 882790193923653658) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 26939175854089) (lf 900819991971561526) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 74769206878216) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 9076842994153359736840) (lf 5973286937) (lf 5973286937)) (node (lf 3293463) (lf 1098987168514752548) (lf 3293463) (lf 3293463))) (node (node (lf 1270046982634954762) (lf 6641539514444890226704) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 12819226783) (lf 88520752660502) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 115458116829196) (lf 2105565) (lf 2105565)) (node (lf 3391821) (lf 14093533234) (lf 3391821) (lf 3391821))) (node (node (lf 1035927981128999074) (lf 7379481341585722294300) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535120453641) (lf 1125991177113255974) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145137) (lf 8560235084195285319694) (lf 16175145137) (lf 16175145137)) (lf 3408255))) (node (node (node (lf 106507) (lf 819747495654899752) (lf 106507) (lf 106507)) (node (lf 32439284441139) (lf 7822257255745224917044) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134419) (lf 9076437670186895654920) (lf 14430134419) (lf 14430134419)) (node (lf 115457138711704186634616894) (lf 1044919782925025306) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14161207443) (lf 1135009371618508858) (lf 14161207443) (lf 14161207443)) (node (lf 8254873651) (lf 1157560353292206088) (lf 8254873651) (lf 8254873651)) (node (lf 16846053531) (lf 675616913275142156) (lf 16846053531) (lf 16846053531)) (node (lf 3490079) (lf 1126035154961088548) (lf 3490079) (lf 3490079))) (node (node (lf 103914386186381) (lf 6346382606463792283672) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548449) (lf 1157516374034399258) (lf 1548449) (lf 1548449)) (node (lf 16443547845) (lf 82472901722126) (lf 16443547845) (lf 16443547845)) (node (lf 3408225) (lf 9076689904751377694788) (lf 3408225) (lf 3408225))) (node (node (lf 828759099802173576) (lf 9298122869240100470812) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128107132035209) (lf 141304022384690) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104933028053) (lf 84672461881366) (lf 139104933028053) (lf 139104933028053)) (lf 837759150552727568))) (node (node (node (lf 86321394720901) (lf 918828892922937388) (lf 86321394720901) (lf 86321394720901)) (node (lf 134153036562613) (lf 9150548930943806783542) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 747672307484622856) (lf 1761367) (lf 1761367)) (node (lf 2105585) (lf 9076743924857162055706) (lf 2105585) (lf 2105585))) (node (node (lf 1252030385236410391) (lf 1080977171206242382) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094074925) (lf 1044923633632083980) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 9224065668171392303116) (lf 16980353229) (lf 16980353229)) (node (lf 3244331) (lf 8560181054193896308774) (lf 3244331) (lf 3244331))) (node (node (lf 105014032031895) (lf 6641584554839210524696) (lf 105014032031895) (lf 105014032031895)) (node (lf 1459212463588810818) (lf 1157562553523453978) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 66527500509225) (lf 891790796242845710) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441009) (lf 115462009143366) (lf 3441009) (lf 3441009))) (node (node (lf 1342104577880981514) (lf 7822230222052832739358) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 121509793800333) (lf 1044943976006484038) (lf 121509793800333) (lf 121509793800333)) (node (lf 1684412239320891446) (lf 7305658333195195957270) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 837759151089598488)))) (node (node (node (node (lf 13221601413) (lf 918823944650850332) (lf 13221601413) (lf 13221601413)) (node (lf 3154436111) (lf 7896107275837910876200) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 1108013059601661985) (lf 5436465229) (lf 5436465229)) (node (lf 136905775554745) (lf 115458787917846) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 96217938927759) (lf 837768497676632116) (lf 96217938927759) (lf 96217938927759)) (node (lf 1107989974287311014) (lf 9150666042126304673878) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568553951430) (lf 1044909887320375304) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3375377) (lf 135247849472036) (lf 3375377) (lf 3375377))) (node (node (lf 84628054252200188107210760) (lf 6198790635077291409424) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 1157552657113350158) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 7305793435686459179020) (lf 778333) (lf 778333)) (node (lf 3178821) (lf 1044942872669356082) (lf 3178821) (lf 3178821))) (node (node (lf 160532187643941) (lf 7822320290746845429784) (lf 160532187643941) (lf 160532187643941)) (node (lf 127007486189767) (lf 141298384650278) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114456239) (lf 7748515294555805351950) (lf 17114456239) (lf 17114456239)) (node (lf 3219847) (lf 137453047332946) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261111941) (lf 918823944785068062) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703081) (lf 7896026214343152943150) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 76974940848136) (lf 14027432081) (lf 14027432081)) (node (lf 2072701) (lf 10335059994) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849055752) (lf 963870386754863158) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 88519813251080) (lf 12416639129) (lf 12416639129)) (node (lf 14832787611) (lf 9076897037348888281096) (lf 14832787611) (lf 14832787611)) (node (lf 3473689) (lf 14093533220) (lf 3473689) (lf 3473689))) (node (node (lf 10671595675) (lf 7895918111459421437968) (lf 10671595675) (lf 10671595675)) (node (lf 516129) (lf 141297310908438) (lf 516129) (lf 516129)) (node (lf 1153043565163184288) (lf 9076842996352382992396) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3539279) (lf 15570108466) (lf 3539279) (lf 3539279))) (node (node (lf 31338833174565) (lf 7822230220953321111580) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 108862456250418) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846332147) (lf 9224317870850037137422) (lf 16846332147) (lf 16846332147)) (lf 3539327))) (node (node (node (lf 1155085) (lf 927833893154439208) (lf 1155085) (lf 1155085)) (node (lf 168229171806259) (lf 9372026952319524274228) (lf 168229171806259) (lf 168229171806259)) (node (lf 6241820755) (lf 6124994647185017716744) (lf 6241820755) (lf 6241820755)) (node (lf 17114816703) (lf 1125984577425653786) (lf 17114816703) (lf 17114816703))) (node (node (lf 5704491033) (lf 963880282359513160) (lf 5704491033) (lf 5704491033)) (node (lf 138001394393243) (lf 1157507577001721868) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241820749) (lf 9002686724887965515788) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 1044926379994791974) (lf 3227941) (lf 3227941))) (node (node (lf 990895282853224602) (lf 6198817661073102192664) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105529) (lf 141297579343898) (lf 2105529) (lf 2105529)) (node (lf 15638257863) (lf 6125012664882062114830) (lf 15638257863) (lf 15638257863)) (node (lf 3162467) (lf 9076743947946906239044) (lf 3162467) (lf 3162467))) (node (node (lf 8560118009301034123400) (lf 6715371534432717832222) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044949476249731208) (lf 1044942874347372612) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 134705544077493) (lf 747680004066017302) (lf 134705544077493) (lf 134705544077493)) (lf 963859940119330832))) (node (node (node (lf 112711552835717) (lf 1080958479508570156) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 945830694041714696) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 134150754304026) (lf 3219847) (lf 3219847))) (node (node (lf 87421443301523) (lf 963886879429279828) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107757) (lf 17248124940) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 945832893064970252) (lf 6376054863) (lf 6376054863)) (node (lf 3162419) (lf 9224263840848648126502) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627843104918) (lf 6420241640352802766872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 3355738145) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899561) (lf 1098956382188896270) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539313) (lf 127556637229126) (lf 3539313) (lf 3539313))) (node (node (lf 1342130966965370890) (lf 7379481348182792060968) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 12322848423588720590862) (lf 1098987171535028294) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905775308983) (lf 9076545764274534137878) (lf 136905775308983) (lf 136905775308983)) (lf 927831143637172248)))) (node (node (node (node (lf 40133852274697) (lf 1080953531236483100) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 9298239969427482083368) (lf 11745419407) (lf 11745419407)) (node (lf 5436448841) (lf 17248993398) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410315284664) (lf 9076843001849941131286) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 95668115996815) (lf 927840490224205876) (lf 95668115996815) (lf 95668115996815)) (node (lf 1515577) (lf 9372081028500401651824) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 7305793433487435923464) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3490065) (lf 1044942872669356068) (lf 3490065) (lf 3490065))) (node (node (lf 828750302635278472) (lf 7379382255796850196496) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341871) (lf 17248141326) (lf 8523341871) (lf 8523341871)) (node (lf 1056861) (lf 9002893890470824935436) (lf 1056861) (lf 1056861)) (node (lf 3342661) (lf 1126007667169984562) (lf 3342661) (lf 3342661))) (node (node (lf 1324087980348211239) (lf 6346391615862070296604) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 126457663258823) (lf 945847192018108454) (lf 126457663258823) (lf 126457663258823)) (node (lf 139654084542638) (lf 9076680867865308987406) (lf 139654084542638) (lf 139654084542638)) (node (lf 3375485) (lf 134155988795496) (lf 3375485) (lf 3375485)))) (node (node (node (lf 110512261243017) (lf 1080953531370700830) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702673) (lf 8855401021365870575662) (lf 11879702673) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 6124958618387998687240) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 14020102025499227422780) (lf 747682203894595610) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 114910844559503) (lf 1144014371850010678) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622837) (lf 945844441561317384) (lf 16711622837) (lf 16711622837)) (node (lf 1827027) (lf 639588115316588556) (lf 1827027) (lf 1827027)) (node (lf 3293467) (lf 15570108452) (lf 3293467) (lf 3293467))) (node (node (lf 10671579283) (lf 7379517363785671557136) (lf 10671579283) (lf 10671579283)) (node (lf 96718788214909369626001440) (lf 10805755926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990885) (lf 137448349712396) (lf 1990885) (lf 1990885)) (node (lf 3277139) (lf 16509747250) (lf 3277139) (lf 3277139))) (node (node (lf 57727112241161) (lf 7896026204447548293148) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 127554154201138) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846315731) (lf 134149948997646) (lf 16846315731) (lf 16846315731)) (lf 734170311808974864))) (node (node (node (lf 42333143932939) (lf 1116985077504344104) (lf 42333143932939) (lf 42333143932939)) (node (lf 4094074931) (lf 8855337975369133785142) (lf 4094074931) (lf 4094074931)) (node (lf 7852433477) (lf 82472499068936) (lf 7852433477) (lf 7852433477)) (node (lf 2105473) (lf 9002893898167406329882) (lf 2105473) (lf 2105473))) (node (node (lf 151738242007064) (lf 1144024267454660680) (lf 151738242007064) (lf 151738242007064)) (node (lf 1126004373065261210) (lf 747686058225090572) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241755165) (lf 693631311784656908) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407))) (node (node (lf 17044242358287) (lf 6862900447727854010392) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 945844442769276954) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1892519) (lf 7748326143371455447054) (lf 1892519) (lf 1892519)) (node (lf 3309923) (lf 9076843027138708570180) (lf 3309923) (lf 3309923))) (node (node (lf 7181033517) (lf 7895963155152276619294) (lf 7181033517) (lf 7181033517)) (node (lf 1495245659191222284) (lf 1098986072023400516) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9150688575524852891828) (lf 945838390623109142) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1144003925214478352))) (node (node (node (lf 918828891648401540) (lf 810743601377476654) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638307680279) (lf 9150485882748046737466) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 747672308289945608) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 882796790993436708) (lf 3293443) (lf 3293443))) (node (node (lf 118208171548823) (lf 1080981569252753494) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107357) (lf 725164211931660302) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 747674507313201164) (lf 6375989279) (lf 6375989279)) (node (lf 3326259) (lf 9076743931454231822374) (lf 3326259) (lf 3326259))) (node (node (lf 270367) (lf 6715425574329711493144) (lf 270367) (lf 270367)) (node (lf 1026937276964864197) (lf 107762944606244) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 132506789159081) (lf 7305658328797149446158) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342709) (lf 134153707094086) (lf 3342709) (lf 3342709))) (node (node (lf 4094009381) (lf 7822230227550390878248) (lf 4094009381) (lf 4094009381)) (node (lf 14027448519) (lf 1157562556476244038) (lf 14027448519) (lf 14027448519)) (node (lf 9372063017957968363734) (lf 10066739222) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1116982327987077144))))) (node (node (node (node (node (lf 17314627594) (lf 756694358065217564) (lf 17314627594) (lf 17314627594)) (node (lf 103365905588364) (lf 9150404808059149271080) (lf 103365905588364) (lf 103365905588364)) (node (lf 13893165199) (lf 1098993768604794962) (lf 13893165199) (lf 13893165199)) (node (lf 9372058511608756486326) (lf 107762206408726) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 25840603766799) (lf 954858789453594670) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 8855401035659521736776) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631447) (lf 91268592222216) (lf 122609976631447) (lf 122609976631447)) (node (lf 3449251) (lf 1107976775717404708) (lf 3449251) (lf 3449251))) (node (node (lf 819742003801809042) (lf 1135039058432458864) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091053) (lf 141296774037518) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 891789696731332620) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 134151559610406) (lf 3375425) (lf 3375425))) (node (node (lf 1319069) (lf 9150395792063801491480) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 127554154201124) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 891790796242960398) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408249) (lf 9224480031222948347974) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188989886728896521) (lf 774708756708950046) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288719401) (lf 9371765739143089799212) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 1126035157578367094) (lf 7583965201) (lf 7583965201)) (node (lf 1702428837122228282) (lf 9224480004834669281302) (lf 1702428837122228282) (lf 1702428837122228282))) (node (node (lf 9346855575561) (lf 1135006073083625524) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 725157614459142152) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 108860778528776) (lf 8120901717) (lf 8120901717)) (node (lf 3326229) (lf 945864778902454308) (lf 3326229) (lf 3326229))) (node (node (lf 32437673615371) (lf 6198817656675055681552) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819292335) (lf 1157562552718147598) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 9002902897670079692812) (lf 2105567) (lf 2105567)) (node (lf 3342663) (lf 1107994367903711282) (lf 3342663) (lf 3342663))) (node (node (lf 127005875314855) (lf 7379454319987958022172) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964805) (lf 11140382753) (lf 48933166964805) (lf 48933166964805)) (node (lf 13577380161131920359472) (lf 9002902898769591320590) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539325) (lf 135256305746036) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900812294652559497) (lf 783718705078321192) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879653521) (lf 7822239241346715402292) (lf 11879653521) (lf 11879653521)) (node (lf 14430150867) (lf 8559928836122088685576) (lf 14430150867) (lf 14430150867)) (node (lf 1153060609204125884) (lf 882790193923768346) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7674638256168252850312) (lf 963872585778118714) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 10805641224) (lf 1531963) (lf 1531963)) (node (lf 16846151835) (lf 78074720927756) (lf 16846151835) (lf 16846151835)) (node (lf 3408159) (lf 16509747236) (lf 3408159) (lf 3408159))) (node (node (lf 1946378253) (lf 7896107262643771342864) (lf 1946378253) (lf 1946378253)) (node (lf 2105535) (lf 84664811528218) (lf 2105535) (lf 2105535)) (node (lf 133056343867554) (lf 7231799294908138962958) (lf 133056343867554) (lf 133056343867554)) (node (lf 3473751) (lf 8560181070686570725444) (lf 3473751) (lf 3473751))) (node (node (lf 89464347826477860678565896) (lf 7822338307344378200092) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035269) (lf 135247849472033) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727329169461) (lf 6125012669280108625942) (lf 68727329169461) (lf 68727329169461)) (lf 783715955024183312))) (node (node (node (lf 42334217805837) (lf 819749701120606252) (lf 42334217805837) (lf 42334217805837)) (node (lf 7852171301) (lf 7896161326730020814902) (lf 7852171301) (lf 7852171301)) (node (lf 134155184283858) (lf 8559982879317617229832) (lf 134155184283858) (lf 134155184283858)) (node (lf 2105599) (lf 9076689881661633511450) (lf 2105599) (lf 2105599))) (node (node (lf 47830836387863) (lf 1135019267223158860) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 891801246301208588) (lf 4094124077) (lf 4094124077)) (node (lf 1810589) (lf 84671790792716) (lf 1810589) (lf 1810589)) (node (lf 3424553) (lf 9076680881059448520742) (lf 3424553) (lf 3424553))) (node (node (lf 86441664369572614550798350) (lf 7895918115857467949080) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 1107974029354909722) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 747675606019506190) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 9224471022924181962820) (lf 3285391) (lf 3285391))) (node (node (lf 7181131823) (lf 6862999530218191224862) (lf 7181131823) (lf 7181131823)) (node (lf 13758931085) (lf 1126007669787672644) (lf 13758931085) (lf 13758931085)) (node (lf 69827109511223) (lf 1125982378402283542) (lf 69827109511223) (lf 69827109511223)) (lf 783715955561054232)))) (node (node (node (node (lf 10872832132) (lf 819744752848519196) (lf 10872832132) (lf 10872832132)) (node (lf 3288719399) (lf 9150422822457658785832) (lf 3288719399) (lf 3288719399)) (node (lf 122609439662223) (lf 1126015366369067090) (lf 122609439662223) (lf 122609439662223)) (node (lf 113643749955258445145505848) (lf 108861718052886) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 43433863536651) (lf 1135002774548742190) (lf 43433863536651) (lf 43433863536651)) (node (lf 135802102669463) (lf 9372062992111659581512) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 882780298319118344) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 115454224252964) (lf 3211529) (lf 3211529))) (node (node (lf 963870386419851410) (lf 1144052854756982908) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341815) (lf 1157533965415399438) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 1098955282677383180) (lf 17114587343) (lf 17114587343)) (node (lf 3506497) (lf 9224480013630762303526) (lf 3506497) (lf 3506497))) (node (node (lf 29140078370853) (lf 9371765728147973521432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762355195970) (lf 141303753916452) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114734799) (lf 1098956382189010958) (lf 17114734799) (lf 17114734799)) (node (lf 3506553) (lf 9224416987425234813010) (lf 3506553) (lf 3506553)))) (node (node (node (lf 110510650499205) (lf 819744752982736926) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288702993) (lf 7379508373079091216430) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 6124949611188743929864) (lf 14027448465) (lf 14027448465)) (node (lf 16980598971) (lf 891797393312612378) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907356971112272592904) (lf 918834390481076278) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639513) (lf 88519813136392) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 9224416946743304585224) (lf 8120901657) (lf 8120901657)) (node (lf 3375385) (lf 1107994367903711268) (lf 3375385) (lf 3375385))) (node (node (lf 1270046982769172490) (lf 6862900443329807499280) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 17114325167) (lf 747686058896179222) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 9002956940865608237068) (lf 1810593) (lf 1810593)) (node (lf 3457357) (lf 1098993765584617522) (lf 3457357) (lf 3457357))) (node (node (lf 1035927981531652258) (lf 6715425576528734748700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745223) (lf 1157562554328760358) (lf 57730333745223) (lf 57730333745223)) (node (lf 16174948529) (lf 115458251046926) (lf 16174948529) (lf 16174948529)) (lf 3441023))) (node (node (node (lf 1812062219) (lf 837761900606865448) (lf 1812062219) (lf 1812062219)) (node (lf 1378133375436881971) (lf 7896044232040197341236) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1089988771796639890) (lf 9224011622776840503304) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 14093889002893577273406) (lf 10335174682) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 14161240211) (lf 1144016570873266234) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949019) (lf 1125988426656464904) (lf 67623924949019) (lf 67623924949019)) (node (lf 2056347) (lf 7231799293808627335180) (lf 2056347) (lf 2056347)) (node (lf 3522847) (lf 882796790993535014) (lf 3522847) (lf 3522847))) (node (node (lf 121506572230797) (lf 6641530511643681980440) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 84665751052314) (lf 2105533) (lf 2105533)) (node (lf 134155989721284) (lf 9076473702282449567758) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440993) (lf 9224263857341322543172) (lf 3440993) (lf 3440993))) (node (node (lf 1044936280432255142) (lf 9371909845535072895004) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1044949476249747652) (lf 891820489163980868) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104933028021) (lf 9002704744784033169430) (lf 139104933028021) (lf 139104933028021)) (lf 900809545336029200))) (node (node (node (lf 112709673787525) (lf 927836092177694764) (lf 112709673787525) (lf 112709673787525)) (node (lf 16376070325) (lf 9298122883533751631926) (lf 16376070325) (lf 16376070325)) (node (lf 48934106587207) (lf 74770146426888) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 9224317877447106904090) (lf 3162371) (lf 3162371))) (node (node (lf 1252047977422454807) (lf 1117005968225271886) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074909) (lf 1157552656979132428) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 747674506507878412) (lf 14832738461) (lf 14832738461)) (node (lf 3260715) (lf 108862791794726) (lf 3260715) (lf 3260715))) (node (node (lf 122606218076311) (lf 6715371531134182948888) (lf 122606218076311) (lf 122606218076311)) (node (lf 1459212463857246274) (lf 91262015537185) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1621357445551554600) (lf 945833992576598030) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457393) (lf 9002956972751445442630) (lf 3457393) (lf 3457393))) (node (node (lf 1342130966965370924) (lf 7896017198347805163550) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 990906280989720716) (lf 1157552660871446598) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1684415537855774774) (lf 7748380190965030502422) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 900809545872900120)))) (node (node (node (node (lf 107761535877253) (lf 927831143905607708) (lf 107761535877253) (lf 107761535877253)) (node (lf 11879702695) (lf 9371846801737359360040) (lf 11879702695) (lf 11879702695)) (node (lf 5436465225) (lf 1157560359734657128) (lf 5436465225) (lf 5436465225)) (node (lf 136905775456441) (lf 9076743922658138800150) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 113810124972175) (lf 900818892459933748) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974287310998) (lf 9372026971011221946454) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 999917328870719638) (lf 9127215112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408145) (lf 137447141163044) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462601) (lf 6346364587667236257808) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 9529729038) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 7748515293456293724172) (lf 778329) (lf 778329)) (node (lf 3195205) (lf 13153894450) (lf 3195205) (lf 3195205))) (node (node (lf 160532187676709) (lf 7896107267041817853976) (lf 160532187676709) (lf 160532187676709)) (node (lf 127008023060679) (lf 882796797234806822) (lf 127008023060679) (lf 127008023060679)) (node (lf 139654084739278) (lf 8560172033800502018062) (lf 139654084739278) (lf 139654084739278)) (node (lf 3277179) (lf 9076897078030818508882) (lf 3277179) (lf 3277179)))) (node (node (node (lf 92919001391241) (lf 927831144039825438) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703057) (lf 9150404811357684154414) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 5534662808028219293704) (lf 16174948553) (lf 16174948553)) (node (lf 14020102025499227619420) (lf 1098962979258662938) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 79724190736521) (lf 1080963977066709046) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 882794046778015752) (lf 16711622839) (lf 16711622839)) (node (lf 2056413) (lf 9224470989938833129480) (lf 2056413) (lf 2056413)) (node (lf 3490073) (lf 1098993765584617508) (lf 3490073) (lf 3490073))) (node (node (lf 102814874558611) (lf 7379472327789397770256) (lf 102814874558611) (lf 102814874558611)) (node (lf 499761) (lf 882794047717539862) (lf 499761) (lf 499761)) (node (lf 876611) (lf 9224416948942327840780) (lf 876611) (lf 876611)) (node (lf 3162451) (lf 1099005860212703282) (lf 3162451) (lf 3162451))) (node (node (lf 22542605918217) (lf 9150395794262824747036) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 141300532297778) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443662547) (lf 127552879132686) (lf 16443662547) (lf 16443662547)) (lf 98966985793588))) (node (node (node (lf 15944059559947) (lf 954855490918711336) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 8855274924974350483510) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 675614714251886600) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783967) (lf 7305793443383040573466) (lf 17114783967) (lf 17114783967))) (node (node (lf 5704687641) (lf 1080973872671359048) (lf 5704687641) (lf 5704687641)) (node (lf 138001528610971) (lf 725164211797442572) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369941) (lf 9076473701182937939980) (lf 8389369941) (lf 8389369941)) (node (lf 3260709) (lf 11140481062) (lf 3260709) (lf 3260709))) (node (node (lf 8117414157133615939724) (lf 6346391613663047041048) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 882794047985975322) (lf 1450145) (lf 1450145)) (node (lf 15638257831) (lf 693632411296284686) (lf 15638257831) (lf 15638257831)) (node (lf 3195235) (lf 9224317900536851087428) (lf 3195235) (lf 3195235))) (node (node (lf 1044936280432255112) (lf 6862945487022662680606) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1695949) (lf 13153894433) (lf 1695949) (lf 1695949)) (node (lf 9298276040563618513108) (lf 82466727821334) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1080953530431176720))) (node (node (node (lf 112711552966797) (lf 1116987276527599660) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 9372062982216054931510) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 1044909887320260616) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 135250265948186) (lf 3227907) (lf 3227907))) (node (node (lf 100615582834835) (lf 1080980469741125716) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107741) (lf 1098966829160628236) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 9395535884) (lf 8523604055) (lf 8523604055)) (node (lf 3195187) (lf 8560235097389424853030) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627843104910) (lf 6641602569237720039448) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 10804936740) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474212521) (lf 1107963581577854990) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178869) (lf 9003056051943247773766) (lf 3178869) (lf 3178869))) (node (node (lf 1417261) (lf 8855220874082240544808) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1107994370789785670) (lf 14027448519) (lf 14027448519)) (node (lf 135805995245751) (lf 882787994900512790) (lf 135805995245751) (lf 135805995245751)) (lf 954852741401444376)))) (node (node (node (node (lf 40134926016521) (lf 1116982328255512604) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226767) (lf 9372026945722454507560) (lf 12819226767) (lf 12819226767)) (node (lf 7583965261) (lf 16778535034) (lf 7583965261) (lf 7583965261)) (node (lf 1153058410315186360) (lf 9224416954439885979670) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 113260302041231) (lf 954862087988478004) (lf 113260302041231) (lf 113260302041231)) (node (lf 3825655861) (lf 2105377) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 7748515291257270468616) (lf 5973401673) (lf 5973401673)) (node (lf 3522833) (lf 13153894436) (lf 3522833) (lf 3522833))) (node (node (lf 101165808427144) (lf 7895891089861657165840) (lf 101165808427144) (lf 101165808427144)) (node (lf 8523341855) (lf 1098966829294845966) (lf 8523341855) (lf 8523341855)) (node (lf 663585) (lf 9076680866765797359628) (lf 663585) (lf 663585)) (node (lf 3162439) (lf 945864778902454322) (lf 3162439) (lf 3162439))) (node (node (lf 161631296618535) (lf 6862900449926877265948) (lf 161631296618535) (lf 161631296618535)) (node (lf 126458200129735) (lf 1157540564095877158) (lf 126458200129735) (lf 126458200129735)) (node (lf 139653413453998) (lf 9224254820455253835790) (lf 139653413453998) (lf 139653413453998)) (node (lf 3391869) (lf 135255500439656) (lf 3391869) (lf 3391869)))) (node (node (node (lf 756688309946753156) (lf 1116982328389730334) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686383) (lf 9150548926545760272430) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 639585917232857096) (lf 1728595) (lf 1728595)) (node (lf 14020102025498824769596) (lf 7305658335394219212826) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 97316510998665) (lf 1144014369366499382) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416524441) (lf 1157540562082611208) (lf 12416524441) (lf 12416524441)) (node (lf 16846151891) (lf 639588116256112652) (lf 16846151891) (lf 16846151891)) (node (lf 3391773) (lf 1099005860212703268) (lf 3391773) (lf 3391773))) (node (node (lf 12550660251) (lf 9371765723749927010320) (lf 12550660251) (lf 12550660251)) (node (lf 1564861) (lf 17248206870) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 9224479999337111142412) (lf 1876131) (lf 1876131)) (node (lf 3293523) (lf 16778215474) (lf 3293523) (lf 3293523))) (node (node (lf 57727112224777) (lf 9371765730346996776988) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 141302814277682) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007157) (lf 135249460641806) (lf 2007157) (lf 2007157)) (lf 734172510832263184))) (node (node (node (lf 42334217674763) (lf 1134999476013858856) (lf 42334217674763) (lf 42334217674763)) (node (lf 64325524299827) (lf 9150485880549023481910) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470319301) (lf 9076473698983914684424) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056895) (lf 9224254827052323602458) (lf 1056895) (lf 1056895))) (node (node (lf 151738242203672) (lf 927853684363739212) (lf 151738242203672) (lf 151738242203672)) (node (lf 137451571470490) (lf 88520081686540) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369885) (lf 7231817308207136849932) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 7748515307749944885286) (lf 3211559) (lf 3211559))) (node (node (lf 52231030431767) (lf 7379409281792660979736) (lf 52231030431767) (lf 52231030431767)) (node (lf 565315) (lf 1157540563290570778) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 8559982882616152113166) (lf 16577781959) (lf 16577781959)) (node (lf 3342691) (lf 9224416979728653418564) (lf 3342691) (lf 3342691))) (node (node (lf 3959791627) (lf 7527046288075924013086) (lf 3959791627) (lf 3959791627)) (node (lf 12249052440094493409292) (lf 1098986069875916868) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9298262528114529304756) (lf 1044917583901655062) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 734172511369134104))) (node (node (node (lf 918828892453732493) (lf 819750800632234030) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65425170161715) (lf 7822338323837052616762) (lf 65425170161715) (lf 65425170161715)) (node (lf 103367511432038939215151126) (lf 7231871349203642138632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 891803990382395428) (lf 3318163) (lf 3318163))) (node (node (lf 118209782161559) (lf 1117010366271782998) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 88520215789582) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 91268860657676) (lf 8523603999) (lf 8523603999)) (node (lf 3359031) (lf 9224317884044176670758) (lf 3359031) (lf 3359031))) (node (node (lf 270365) (lf 6862999526919656341528) (lf 270365) (lf 270365)) (node (lf 954875284611965060) (lf 108856349065249) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136904835670185) (lf 7748380186566983991310) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211639) (lf 135253218738246) (lf 3211639) (lf 3211639))) (node (node (lf 3020201997) (lf 6863008542915004121128) (lf 3020201997) (lf 3020201997)) (node (lf 114912858267791) (lf 1044950573076250706) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372063017957968363702) (lf 1098960780235522070) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1134996726496591896))))) (node (node (node (node (node (lf 1204357) (lf 774708756574732316) (lf 1204357) (lf 1204357)) (node (lf 12617883788) (lf 9371765736944066543656) (lf 12617883788) (lf 12617883788)) (node (lf 1827023) (lf 1157559258746617938) (lf 1827023) (lf 1827023)) (node (lf 2039929) (lf 9002893895968383074326) (lf 2039929) (lf 2039929))) (node (node (lf 43432789811215) (lf 963865988708352046) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407855638) (lf 9150548940839411433544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 9002758780282980319240) (lf 135804116164807) (lf 135804116164807)) (node (lf 3482023) (lf 1125991174495322148) (lf 3482023) (lf 3482023))) (node (node (lf 963857191877664914) (lf 1144046257687216240) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091037) (lf 882794047180668942) (lf 16980091037) (lf 16980091037)) (node (lf 14967038159) (lf 945832893065084940) (lf 14967038159) (lf 14967038159)) (node (lf 3408193) (lf 135251071254566) (lf 3408193) (lf 3408193))) (node (node (lf 1319065) (lf 9297969744653746339864) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 294945) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579047833768) (lf 945833992576712718) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424633) (lf 127557442535506) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188989886728962057) (lf 783715955963707422) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288719377) (lf 7527172396562072010796) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 1157562559697469558) (lf 14027448525) (lf 14027448525)) (node (lf 1702429936633856058) (lf 747682203089272858) (lf 1702429936633856058) (lf 1702429936633856058))) (node (node (lf 26939175854093) (lf 1144013272338382900) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639449) (lf 725162012505718792) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 115457848393736) (lf 5973385241) (lf 5973385241)) (node (lf 3211543) (lf 1044943972181000228) (lf 3211543) (lf 3211543))) (node (node (lf 10404224882845128286218) (lf 6346391609265000529936) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819292319) (lf 725164212468531222) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 9224263826554996965388) (lf 1826977) (lf 1826977)) (node (lf 3457353) (lf 1126008766681628722) (lf 3457353) (lf 3457353))) (node (node (lf 127005875364007) (lf 6641602571436743295004) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 17248337958) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577380161131920359472) (lf 9076689875064563744782) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3359103) (lf 137455329034356) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1006739467) (lf 810740302842593320) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 7896026217641687826484) (lf 16174686377) (lf 16174686377)) (node (lf 118211795902611) (lf 78074452492296) (lf 118211795902611) (lf 118211795902611)) (node (lf 2089087) (lf 891797393312727066) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252833928) (lf 1080966176089964602) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341811) (lf 17248092168) (lf 4228341811) (lf 4228341811)) (node (lf 2056403) (lf 5682272791614206427148) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 16778215460) (lf 3440927) (lf 3440927))) (node (node (lf 6241361933) (lf 9372026932528314974224) (lf 6241361933) (lf 6241361933)) (node (lf 1548473) (lf 88521021095962) (lf 1548473) (lf 1548473)) (node (lf 16443580645) (lf 7305586271203111387150) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163))) (node (node (lf 128104447402121) (lf 9298077833243826683932) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 141303753916466) (lf 114912455598217) (lf 114912455598217)) (node (lf 1675405039931916340) (lf 693636809342795798) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 810737552788455440))) (node (node (node (lf 9887652997286160605194) (lf 837764099630121004) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12617973941) (lf 9371900852629469298742) (lf 12617973941) (lf 12617973941)) (node (lf 134154714497220) (lf 84671522357256) (lf 134154714497220) (lf 134154714497220)) (node (lf 2105597) (lf 9224263834251578359834) (lf 2105597) (lf 2105597))) (node (node (lf 47832447000599) (lf 1144026466477916236) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 945844441829752844) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 9002704739286475030540) (lf 14832804045) (lf 14832804045)) (node (lf 3522857) (lf 9224254833649393369126) (lf 3522857) (lf 3522857))) (node (node (lf 86441664369572614550765582) (lf 8855148807692109463576) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11953868503918762827842) (lf 1157560354500165658) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 66528037642281) (lf 78068681310222) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375473) (lf 9224480030123436720196) (lf 3375473) (lf 3375473))) (node (node (lf 7181033483) (lf 7379508364282998194206) (lf 7181033483) (lf 7181033483)) (node (lf 14832738445) (lf 945864784204152902) (lf 14832738445) (lf 14832738445)) (node (lf 66528440148023) (lf 747680004871340054) (lf 66528440148023) (lf 66528440148023)) (lf 810737553325326360)))) (node (node (node (node (lf 9463472261) (lf 837759151358033948) (lf 9463472261) (lf 9463472261)) (node (lf 3288719375) (lf 9371783751342576058408) (lf 3288719375) (lf 3288719375)) (node (lf 13893165199) (lf 1157562557281550418) (lf 13893165199) (lf 13893165199)) (node (lf 113643749955257345633878072) (lf 9076689879462610255894) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 43433863667727) (lf 1144009973803499566) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968320663) (lf 9298113888429124780108) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 891787497708077064) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 127550328553508) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 5756068777307456864272) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 945844441963970574) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 1107962482066341900) (lf 14966972575) (lf 14966972575)) (node (lf 3522881) (lf 891820483057057842) (lf 3522881) (lf 3522881))) (node (node (lf 1315079681447624741) (lf 7379535382582227583000) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757849154) (lf 137449758998564) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114734767) (lf 1107963581577969678) (lf 17114734767) (lf 17114734767)) (node (lf 3539321) (lf 134154512400466) (lf 3539321) (lf 3539321)))) (node (node (node (lf 92919001325701) (lf 837759151492251678) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583703085) (lf 7822230230848925761582) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 630578717978099720) (lf 14027432137) (lf 14027432137)) (node (lf 17114816699) (lf 945840589646364698) (lf 17114816699) (lf 17114816699))) (node (node (lf 82209907429036952849072140) (lf 927841589735833654) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 747672307484598280) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 134149546344456) (lf 1810643) (lf 1810643)) (node (lf 3408153) (lf 1126008766681628708) (lf 3408153) (lf 3408153))) (node (node (lf 87421711769747) (lf 7379409277394614468624) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325151) (lf 1157516373765963798) (lf 17114325151) (lf 17114325151)) (node (lf 2105553) (lf 9076743917160580661260) (lf 2105553) (lf 2105553)) (node (lf 3359055) (lf 1108000964973576242) (lf 3359055) (lf 3359055))) (node (node (lf 1384489) (lf 6862999529118679597084) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 107762944606258) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153054011328954544) (lf 9002956941965119864846) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3473791))) (node (node (node (lf 122891) (lf 900812295390167080) (lf 122891) (lf 122891)) (node (lf 168228903354419) (lf 7822338320538517733428) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 5682272789415183171592) (lf 1744981) (lf 1744981)) (node (lf 14093889002893308837950) (lf 1098962979258777626) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 115459056910483) (lf 927851485340483656) (lf 115459056910483) (lf 115459056910483)) (node (lf 8254873627) (lf 725157614727577612) (lf 8254873627) (lf 8254873627)) (node (lf 1126021967398977690) (lf 8559964867118130970636) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3178789) (lf 891803990382493734) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413228684) (lf 6862891440528599253016) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515697) (lf 88521021210650) (lf 1515697) (lf 1515697)) (node (lf 1908967) (lf 9224047654872394416142) (lf 1908967) (lf 1908967)) (node (lf 3473761) (lf 8560235113882099269700) (lf 3473761) (lf 3473761))) (node (node (lf 1044931881915957384) (lf 9372026939125384740892) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 936859236700815496) (lf 945863684692525124) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905641074869) (lf 9076491721079005593622) (lf 136905641074869) (lf 136905641074869)) (lf 918823943845543952))) (node (node (node (lf 95118293082253) (lf 954857689941966892) (lf 95118293082253) (lf 95118293082253)) (node (lf 16376103093) (lf 9371909859828724056118) (lf 16376103093) (lf 16376103093)) (node (lf 65426915254343) (lf 882780298319003656) (lf 65426915254343) (lf 65426915254343)) (node (lf 3187075) (lf 127553684439066) (lf 3187075) (lf 3187075))) (node (node (lf 1252047979033067543) (lf 1135020366734786638) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107765) (lf 9395511308) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 76969169682444) (lf 16980353181) (lf 16980353181)) (node (lf 3309867) (lf 9002902911963730853926) (lf 3309867) (lf 3309867))) (node (node (lf 122606218043535) (lf 7379454317788934766616) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 91270269943844) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598065704) (lf 1044913185855143950) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3482023) (lf 9076743949046417866822) (lf 3482023) (lf 3482023))) (node (node (lf 1342130966160048138) (lf 9371765731446508404766) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1695823) (lf 13288874054) (lf 1695823) (lf 1695823)) (node (lf 140204444672215) (lf 8560036930209727168534) (lf 140204444672215) (lf 140204444672215)) (lf 900803493190197272)))) (node (node (node (node (lf 1122313) (lf 954852741669879836) (lf 1122313) (lf 1122313)) (node (lf 11879702671) (lf 8855401018067335692328) (lf 11879702671) (lf 11879702671)) (node (lf 7583965263) (lf 1157562558757945448) (lf 7583965263) (lf 7583965263)) (node (lf 136905641238713) (lf 9224317875248083648534) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 113811198713999) (lf 900818886352986164) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107986675685179542) (lf 9298276037806919712880) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1108007568553951382) (lf 1098953083654127624) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3440913) (lf 891820483057057828) (lf 3440913) (lf 3440913))) (node (node (lf 87971199107208) (lf 6420151563962208682000) (lf 87971199107208) (lf 87971199107208)) (node (lf 8523341879) (lf 10805690382) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 8560172032700990390284) (lf 778321) (lf 778321)) (node (lf 3260741) (lf 1098986069003108402) (lf 3260741) (lf 3260741))) (node (node (lf 1368103) (lf 7822338305145354944536) (lf 1368103) (lf 1368103)) (node (lf 1035945575865450695) (lf 891803996489564198) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139654084739246) (lf 107761669537806) (lf 139654084739246) (lf 139654084739246)) (node (lf 3309947) (lf 9224471030620763357266) (lf 3309947) (lf 3309947)))) (node (node (node (lf 110511187435657) (lf 954852741804097566) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702701) (lf 8855337970971087274030) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 5682236760618164142088) (lf 14027399313) (lf 14027399313)) (node (lf 14020102025499227619388) (lf 1107970178647621658) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 114908697059469) (lf 1116992774085738550) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622761) (lf 1157532865501102088) (lf 12416622761) (lf 12416622761)) (node (lf 1810587) (lf 5534662810227242549260) (lf 1810587) (lf 1810587)) (node (lf 3244315) (lf 1108000964973576228) (lf 3244315) (lf 3244315))) (node (node (lf 10537361555) (lf 7379508356586416799760) (lf 10537361555) (lf 10537361555)) (node (lf 466977) (lf 1044923634303172630) (lf 466977) (lf 466977)) (node (lf 23757406274) (lf 134149814779916) (lf 23757406274) (lf 23757406274)) (node (lf 3195219) (lf 1108013059601662002) (lf 3195219) (lf 3195219))) (node (node (lf 57727112241189) (lf 9297969746852769595420) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 115459526115378) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846348531) (lf 9003056021156922195982) (lf 16846348531) (lf 16846348531)) (lf 100066497421366))) (node (node (node (lf 42332338626571) (lf 963862690173468712) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339638579237) (lf 9150422830154240180278) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933445) (lf 7231799291609604079624) (lf 5704933445) (lf 5704933445)) (node (lf 17114783935) (lf 8560172040397571784730) (lf 17114783935) (lf 17114783935))) (node (node (lf 5704687645) (lf 1117002669690388552) (lf 5704687645) (lf 5704687645)) (node (lf 104466222637210) (lf 88520081571852) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241820701) (lf 693631310845132812) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 1098969576328544294) (lf 3309861) (lf 3309861))) (node (node (lf 990895282853224588) (lf 6420178589958019465240) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105521) (lf 891801247240732698) (lf 2105521) (lf 2105521)) (node (lf 2023655) (lf 7231817309306648477710) (lf 2023655) (lf 2023655)) (node (lf 3228003) (lf 127556503011396) (lf 3228003) (lf 3228003))) (node (node (lf 3959808045) (lf 7379454321087469649950) (lf 3959808045) (lf 3959808045)) (node (lf 1687756) (lf 13154656324) (lf 1687756) (lf 1687756)) (node (lf 9298276040563618513076) (lf 882787994900398102) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1116982327450206224))) (node (node (node (lf 774704907479523460) (lf 1135001675037114412) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424767508519) (lf 9372080996614564446262) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003799) (lf 1098953083654012936) (lf 65426781003799) (lf 65426781003799)) (node (lf 3260675) (lf 137449289236506) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 1135023665269669972) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107381) (lf 1107974028415385612) (lf 12685107381) (lf 12685107381)) (node (lf 6376054815) (lf 1098955282677268492) (lf 6376054815) (lf 6376054815)) (node (lf 3277107) (lf 115459861659686) (lf 3277107) (lf 3277107))) (node (node (lf 8191210140627843072142) (lf 7379472332187444281368) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377247941) (lf 17247387684) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803273) (lf 1125977980355772430) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277173) (lf 9076843028238220197958) (lf 3277173) (lf 3277173))) (node (node (lf 3288703013) (lf 9150368779262130241576) (lf 3288703013) (lf 3288703013)) (node (lf 1712335) (lf 1157560357452955718) (lf 1712335) (lf 1712335)) (node (lf 140204310192311) (lf 891795194289471510) (lf 140204310192311) (lf 140204310192311)) (lf 963859940656201752)))) (node (node (node (node (lf 40134926082057) (lf 1134996726765027356) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969049742) (lf 9372062974519473537064) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448785) (lf 17249026170) (lf 5436448785) (lf 5436448785)) (node (lf 1153058410180968632) (lf 134150485868566) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 113261375783055) (lf 963869287243235380) (lf 113261375783055) (lf 113261375783055)) (node (lf 3825655849) (lf 725156514947497992) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 8560172030501967134728) (lf 8120901719) (lf 8120901719)) (node (lf 3178773) (lf 1098986069003108388) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 5829873768000938803216) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1107974028549603342) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 9224254819355742208012) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211591) (lf 1044943972181000242) (lf 3211591) (lf 3211591))) (node (node (lf 161631833489447) (lf 7379409283991684235292) (lf 161631833489447) (lf 161631833489447)) (node (lf 126458200178887) (lf 1044926379994693665) (lf 126458200178887) (lf 126458200178887)) (node (lf 1974385) (lf 7748524301755060109326) (lf 1974385) (lf 1974385)) (node (lf 3416479) (lf 137454523727976) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900803498022609028) (lf 1134996726899245086) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686313) (lf 9371909855430677545006) (lf 11879686313) (lf 11879686313)) (node (lf 1522263958689046594) (lf 7231763262812585050120) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139105067245789) (lf 91269800181786) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 114908697043081) (lf 900822190994817082) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622825) (lf 1044909887320236040) (lf 16711622825) (lf 16711622825)) (node (lf 14967005339) (lf 7231763265011608305676) (lf 14967005339) (lf 14967005339)) (node (lf 3473693) (lf 1108013059601661988) (lf 3473693) (lf 3473693))) (node (node (lf 12550627475) (lf 7822257235954015617040) (lf 12550627475) (lf 12550627475)) (node (lf 1564857) (lf 1107967979624341526) (lf 1564857) (lf 1564857)) (node (lf 1990887) (lf 5682272792713718054926) (lf 1990887) (lf 1990887)) (node (lf 3342675) (lf 1108019656671526962) (lf 3342675) (lf 3342675))) (node (node (lf 89462576903014139050622984) (lf 7822257242551085383708) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107132035271) (lf 1318962) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727597867093) (lf 137448483930126) (lf 68727597867093) (lf 68727597867093)) (lf 734173610343907344))) (node (node (node (lf 24740957921293) (lf 1144006675268616232) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557187621) (lf 9371846809433940754486) (lf 3557187621) (lf 3557187621)) (node (lf 134705007206597) (lf 693629111821877256) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056893) (lf 8560181047596826542106) (lf 1056893) (lf 1056893))) (node (node (lf 151738242203676) (lf 963882481382768716) (lf 151738242203676) (lf 151738242203676)) (node (lf 137451705688218) (lf 882782497342234636) (lf 137451705688218) (lf 137451705688218)) (node (lf 1810645) (lf 7305604284502109274124) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 8560172046994641551398) (lf 3260711) (lf 3260711))) (node (node (lf 86440483642843358226989070) (lf 7526983234382605828120) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 581699) (lf 1044923634571608090) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 84671925010446) (lf 16577781927) (lf 16577781927)) (node (lf 3178857) (lf 134153572876356) (lf 3178857) (lf 3178857))) (node (node (lf 7181131821) (lf 6641611579735509680158) (lf 7181131821) (lf 7181131821)) (node (lf 14027432133) (lf 1107993271278157892) (lf 14027432133) (lf 14027432133)) (node (lf 9298276040562678857908) (lf 10066624534) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 734173610880778264))) (node (node (node (lf 918828892453707908) (lf 837765199141748782) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 30239992635415) (lf 9150666026733141884986) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 7305658325498614562824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326211) (lf 945847186716147748) (lf 3326211) (lf 3326211))) (node (node (lf 100615985488019) (lf 1135024764781297750) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 747686058359308302) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 9076545758776975998988) (lf 1827031) (lf 1827031)) (node (lf 3522871) (lf 127554489745446) (lf 3522871) (lf 3522871))) (node (node (lf 270361) (lf 7379508360984463310872) (lf 270361) (lf 270361)) (node (lf 1026932878649892996) (lf 108862456250404) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052579048063176) (lf 8560036925811680657422) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3252619) (lf 137452242026566) (lf 3252619) (lf 3252619))) (node (node (lf 103365905588364) (lf 7379517376979811090472) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448463) (lf 1157552661676752978) (lf 14027448463) (lf 14027448463)) (node (lf 9372063017957968232630) (lf 1107967979624480790) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1144003925751349272))))) (node (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1335429) (lf 1335429)) (node (lf 103365905588364) (lf 7379535391378320605224) (lf 103365905588364) (lf 103365905588364)) (node (lf 14966972559) (lf 1108000967859552338) (lf 14966972559) (lf 14966972559)) (node (lf 66528440393833) (lf 9224254824853300346902) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 43433863553039) (lf 1080959579020197934) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407757334) (lf 9298239987019668127816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 9076545756577952743432) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 107756703334436) (lf 3547567) (lf 3547567))) (node (node (lf 963870386017198226) (lf 1144046255204073539) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9298010295745849426076) (lf 1157532865903755278) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17114587351) (lf 1044912086343630860) (lf 17114587351) (lf 17114587351)) (node (lf 3440961) (lf 137450094542886) (lf 3440961) (lf 3440961))) (node (node (lf 1319057) (lf 7379517368183718068248) (lf 1319057) (lf 1319057)) (node (lf 12027664488512367419458) (lf 2105380) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9150666052578913616040) (lf 1044913185855258638) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3449251) (lf 9003056058540317540434) (lf 3449251) (lf 3449251)))) (node (node (node (lf 84122371432581) (lf 783713201077731358) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583703087) (lf 9371864818334892130348) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 5682227753418909384712) (lf 14027448521) (lf 14027448521)) (node (lf 17114833147) (lf 84665751076890) (lf 17114833147) (lf 17114833147))) (node (node (lf 44531361898509) (lf 837769597188259894) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639541) (lf 725164211529007112) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 127552476479496) (lf 8120901705) (lf 8120901705)) (node (lf 3277079) (lf 13288128548) (lf 3277079) (lf 3277079))) (node (node (lf 1270031589472165898) (lf 6420178585559972954128) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 17114325175) (lf 82465788272662) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 8560235083095773691916) (lf 1810641) (lf 1810641)) (node (lf 3539273) (lf 1044950569250865202) (lf 3539273) (lf 3539273))) (node (node (lf 1035923583082487970) (lf 7379472334386467536924) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 40136939708425) (lf 1157560355305472038) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145169) (lf 9224263827654508593166) (lf 16175145169) (lf 16175145169)) (node (lf 3383707) (lf 137455463252086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1812045835) (lf 819747502097350696) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 9371765743541136310324) (lf 16174686353) (lf 16174686353)) (node (lf 14295916691) (lf 9002650693891923230728) (lf 14295916691) (lf 14295916691)) (node (lf 14093889002893577470014) (lf 945840589646479386) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 10403111059) (lf 1116994973108994106) (lf 10403111059) (lf 10403111059)) (node (lf 3959840795) (lf 1098966828892192776) (lf 3959840795) (lf 3959840795)) (node (lf 1728667) (lf 675616912335618060) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 1108019656671526948) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736280076) (lf 5829873772398985314328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 747686059164614682) (lf 1548465) (lf 1548465)) (node (lf 15638241477) (lf 7748308128972945932302) (lf 15638241477) (lf 15638241477)) (node (lf 3375457) (lf 9002902928456405270596) (lf 3375457) (lf 3375457))) (node (node (lf 128104984289417) (lf 9298113862040845713436) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 137449758998578) (lf 128106595131529) (lf 128106595131529)) (node (lf 1675407238955171892) (lf 7231817313704694988822) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 819744752043212816))) (node (node (node (lf 9887797121271134789642) (lf 900814494413422636) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134153036562613) (lf 8855401025763917086774) (lf 134153036562613) (lf 134153036562613)) (node (lf 134155184283844) (lf 9002704737087451774984) (lf 134155184283844) (lf 134155184283844)) (node (lf 2105593) (lf 115459056353306) (lf 2105593) (lf 2105593))) (node (node (lf 47832447049751) (lf 963883580894396494) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 1157540562351046668) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 9076491715581447454732) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 7748524314949199642662) (lf 3195179) (lf 3195179))) (node (node (lf 87421577519247) (lf 9371657641756916432920) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459208065542299714) (lf 1125988427864424474) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 62129453998121) (lf 882783596853886990) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408241) (lf 8560235114981610897478) (lf 3408241) (lf 3408241))) (node (node (lf 7181131787) (lf 7600869293167915466782) (lf 7181131787) (lf 7181131787)) (node (lf 114912724033677) (lf 1157540566243360838) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 7231871356900223533078) (lf 69826975031351) (lf 69826975031351)) (lf 819744752580083736)))) (node (node (node (node (lf 13221568645) (lf 900809546141335580) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 7822320299542938452008) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 17248878696) (lf 1712209) (lf 1712209)) (node (lf 136905775554793) (lf 9224263832052555104278) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9961593105864873598986) (lf 819754099167117364) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 855785096552431766) (lf 9372026969911710318676) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804116066455) (lf 945830694041829384) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244303) (lf 409636) (lf 3244303) (lf 3244303))) (node (node (lf 1677910025) (lf 5829855753602429288464) (lf 1677910025) (lf 1677910025)) (node (lf 8523341883) (lf 1044923633766301710) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 1125976880844259340) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 945863679390810162) (lf 3547567) (lf 3547567))) (node (node (lf 160531650773029) (lf 7527172385566955733016) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 141304022384676) (lf 118211393167559) (lf 118211393167559)) (node (lf 16174932143) (lf 7305793436785970806798) (lf 16174932143) (lf 16174932143)) (node (lf 3187075) (lf 135254024044626) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370117) (lf 900809546275553310) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288670225) (lf 6863008546213539004462) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 8559919828922833928200) (lf 16174948557) (lf 16174948557)) (node (lf 1144052860663513274) (lf 1044919782924910618) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 82209907429036952849072136) (lf 954863187500105782) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 747686057956655112) (lf 12416639145) (lf 12416639145)) (node (lf 16846135507) (lf 137448081276936) (lf 16846135507) (lf 16846135507)) (node (lf 3424537) (lf 1044950569250865188) (lf 3424537) (lf 3424537))) (node (node (lf 102815008792731) (lf 7526983229984559317008) (lf 102815008792731) (lf 102815008792731)) (node (lf 516145) (lf 88520752775190) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 127552744914956) (lf 1712289) (lf 1712289)) (node (lf 3457359) (lf 1126015363751493682) (lf 3457359) (lf 3457359))) (node (node (lf 26940786663461) (lf 7379508363183486566428) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 107760797122610) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577896691) (lf 9076743918260092289038) (lf 16577896691) (lf 16577896691)) (lf 3506559))) (node (node (node (lf 221195) (lf 918826693899681832) (lf 221195) (lf 221195)) (node (lf 168229171789875) (lf 9298113875234985246772) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973385299) (lf 675614713312362504) (lf 5973385299) (lf 5973385299)) (node (lf 17114816759) (lf 1107970178647736346) (lf 17114816759) (lf 17114816759))) (node (node (lf 3557007385) (lf 954873083104755784) (lf 3557007385) (lf 3557007385)) (node (lf 94905178124558541550665754) (lf 725162012774154252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 82472767504396) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 945847186716246054) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489084556) (lf 7379400274593406222360) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1515681) (lf 84671052791834) (lf 1515681) (lf 1515681)) (node (lf 16577798375) (lf 693632410356760590) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 115461874925636) (lf 3514795) (lf 3514795))) (node (node (lf 1044936279962468488) (lf 6420223629252828135454) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249747592) (lf 1044942876494856260) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104664330421) (lf 9224065673668950442006) (lf 139104664330421) (lf 139104664330421)) (lf 927831143100301328))) (node (node (node (lf 112710479126669) (lf 963864889196724268) (lf 112710479126669) (lf 112710479126669)) (node (lf 134153036562613) (lf 9150666024534118629430) (lf 134153036562613) (lf 134153036562613)) (node (lf 48934106488855) (lf 891787497707962376) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 9076843004048964386842) (lf 3195139) (lf 3195139))) (node (node (lf 1252047979033116695) (lf 1144027565989544014) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094009373) (lf 10805673996) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 891789696731217932) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 9076689888258703278118) (lf 3326251) (lf 3326251))) (node (node (lf 7010483411371519295630) (lf 7895963151853741735960) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 112713432342661) (lf 91268122460196) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608430249) (lf 9529753614) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506545) (lf 9224317901636362715206) (lf 3506545) (lf 3506545))) (node (node (lf 1342130966965354506) (lf 9372026940224896368670) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 1504253957957607438) (lf 17248600134) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 140204444672183) (lf 91269531746326) (lf 140204444672183) (lf 140204444672183)) (lf 918823944382414872)))) (node (node (node (node (lf 22541666230281) (lf 963859940924637212) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 9150548923247225389096) (lf 12819226791) (lf 12819226791)) (node (lf 5436465169) (lf 17248977012) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315284712) (lf 127553416003606) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 113811198828687) (lf 918833290969448500) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974220062870) (lf 9372063014101892137072) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108003719927611542) (lf 1107960283043086344) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3457297) (lf 945863679390810148) (lf 3457297) (lf 3457297))) (node (node (lf 101165808427158) (lf 6862873421732043227152) (lf 101165808427158) (lf 101165808427158)) (node (lf 4228243487) (lf 9530515470) (lf 4228243487) (lf 4228243487)) (node (lf 778273) (lf 107761535320076) (lf 778273) (lf 778273)) (node (lf 3293509) (lf 1107993268392067122) (lf 3293509) (lf 3293509))) (node (node (lf 30239724216359) (lf 9372026936926361485336) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661570236615) (lf 1157533967026012198) (lf 117661570236615) (lf 117661570236615)) (node (lf 131956832059566) (lf 9002893891570336563214) (lf 131956832059566) (lf 131956832059566)) (node (lf 3342715) (lf 9224480037820018114642) (lf 3342715) (lf 3342715)))) (node (node (node (lf 110512261177481) (lf 963859941058854942) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702697) (lf 9150485876150976970798) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 639585916293333000) (lf 16174948497) (lf 16174948497)) (node (lf 114852675792889672658288700) (lf 1125984577425539098) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114908697059465) (lf 1135007172595253302) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622745) (lf 891801246032773128) (lf 12416622745) (lf 12416622745)) (node (lf 16846135451) (lf 5682236762817187397644) (lf 16846135451) (lf 16846135451)) (node (lf 3277083) (lf 1126015363751493668) (lf 3277083) (lf 3277083))) (node (node (lf 12550643867) (lf 7822230214356251344912) (lf 12550643867) (lf 12550643867)) (node (lf 401441) (lf 1157552657650221078) (lf 401441) (lf 401441)) (node (lf 1892581) (lf 135249326424076) (lf 1892581) (lf 1892581)) (node (lf 3227987) (lf 16375513138) (lf 3227987) (lf 3227987))) (node (node (lf 26940786663433) (lf 7379517370382741323804) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 141301337702450) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880275) (lf 9076842997451894620174) (lf 16577880275) (lf 16577880275)) (lf 102265520676922))) (node (node (node (lf 24740957888523) (lf 1080956280485314600) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538661834789) (lf 9371783759039157452854) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852433491) (lf 8559964864919107715080) (lf 7852433491) (lf 7852433491)) (node (lf 9445881521099733975230) (lf 107762474844186) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 151736094523416) (lf 1135017068199903304) (lf 151736094523416) (lf 151736094523416)) (node (lf 137451705696443) (lf 141296639705100) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369933) (lf 6125012663782550487052) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 1107976775717503014) (lf 3326245) (lf 3326245))) (node (node (lf 1302559) (lf 6641539518842936737816) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 1157533966220705818) (lf 2105505) (lf 2105505)) (node (lf 1892551) (lf 7305604285601620901902) (lf 1892551) (lf 1892551)) (node (lf 3260771) (lf 9003056050843736145988) (lf 3260771) (lf 3260771))) (node (node (lf 3154485259) (lf 7600815249972386922526) (lf 3154485259) (lf 3154485259)) (node (lf 1679437) (lf 17248583748) (lf 1679437) (lf 1679437)) (node (lf 9298276040563618382004) (lf 891795194289356822) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1134996725959720976))) (node (node (node (lf 918820095555379332) (lf 1144008874291871788) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 34638307680295) (lf 8855337977568157040698) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907527) (lf 1107960283042971656) (lf 65427317907527) (lf 65427317907527)) (node (lf 3285391) (lf 91262820859940) (lf 3285391) (lf 3285391))) (node (node (lf 100615985504407) (lf 1144030864524427348) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107373) (lf 1125988426924900364) (lf 12685107373) (lf 12685107373)) (node (lf 8523604047) (lf 1107962482066227212) (lf 8523604047) (lf 8523604047)) (node (lf 3309875) (lf 9002956955159259398182) (lf 3309875) (lf 3309875))) (node (node (lf 1318945) (lf 7379481339386699038744) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 107756703219745) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803241) (lf 7231871352502177021966) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309941) (lf 9224416980828165046342) (lf 3309941) (lf 3309941))) (node (node (lf 3288702989) (lf 7379508369780556333096) (lf 3288702989) (lf 3288702989)) (node (lf 14027448463) (lf 1126008769299300422) (lf 14027448463) (lf 14027448463)) (node (lf 135805189939383) (lf 945838390623223830) (lf 135805189939383) (lf 135805189939383)) (lf 1080953530968047640)))) (node (node (node (node (lf 1188972293469110281) (lf 1144003926019784732) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1450033) (lf 7822230229749414133804) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 1108019659557224564) (lf 7583965257) (lf 7583965257)) (node (lf 2056315) (lf 135249997512726) (lf 2056315) (lf 2056315))) (node (node (lf 113261375897743) (lf 1080962877555081268) (lf 113261375897743) (lf 113261375897743)) (node (lf 3825655833) (lf 630578723279699976) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 9224254817156718952456) (lf 5973401625) (lf 5973401625)) (node (lf 3277077) (lf 1107993268392067108) (lf 3277077) (lf 3277077))) (node (node (lf 17044376608779) (lf 6641530507245635469328) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325103) (lf 1157560353694859278) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 8560181039900245147660) (lf 1827037) (lf 1827037)) (node (lf 3260743) (lf 13288128562) (lf 3260743) (lf 3260743))) (node (node (lf 161631833538599) (lf 7526983236581629083676) (lf 161631833538599) (lf 161631833538599)) (node (lf 1646665) (lf 1044926383820439590) (lf 1646665) (lf 1646665)) (node (lf 1657395039200673840) (lf 8560181040999756775438) (lf 1657395039200673840) (lf 1657395039200673840)) (node (lf 3473789) (lf 9076897090125446414440) (lf 3473789) (lf 3473789)))) (node (node (node (lf 900812294115631236) (lf 1144003926154002462) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879686289) (lf 9150666020136072118318) (lf 11879686289) (lf 11879686289)) (node (lf 185823102918722) (lf 7305550239107557474312) (lf 185823102918722) (lf 185823102918722)) (node (lf 139105067245757) (lf 9002758790178584969242) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 114910844559497) (lf 918836589504331834) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622809) (lf 1044923633363648520) (lf 16711622809) (lf 16711622809)) (node (lf 2056415) (lf 7748272099076415275020) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 1126027458379579428) (lf 3490077) (lf 3490077))) (node (node (lf 837756402579759250) (lf 7527172381168909221904) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564849) (lf 1107974029086474262) (lf 1564849) (lf 1564849)) (node (lf 1892515) (lf 675618011847245838) (lf 1892515) (lf 1892515)) (node (lf 3359063) (lf 1126035154961088562) (lf 3359063) (lf 3359063))) (node (node (lf 89464347826477860678582308) (lf 7896044218846057807900) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 114912455614601) (lf 2105394) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727597867061) (lf 9076897040647423164430) (lf 68727597867061) (lf 68727597867061)) (lf 756694357259911184))) (node (node (node (lf 42333143965709) (lf 783720904101576748) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 9371864823832450269238) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364932) (lf 6125012661583527231496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056889) (lf 108861986488346) (lf 1056889) (lf 1056889))) (node (node (lf 1237015) (lf 1080976071694614604) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 882794047046451212) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 7748326142271943819276) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 107763280150566) (lf 3309863) (lf 3309863))) (node (node (lf 86441664234464075638292494) (lf 7600770210677578252312) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 680003) (lf 10805788698) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 9002704740385986658318) (lf 15503777959) (lf 15503777959)) (node (lf 3211625) (lf 137452107808836) (lf 3211625) (lf 3211625))) (node (node (lf 7181017099) (lf 6862972508620426952734) (lf 7181017099) (lf 7181017099)) (node (lf 14027432077) (lf 1107993269130674244) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 1098960780235407382) (lf 2023543) (lf 2023543)) (lf 756694357796782104))) (node (node (node (lf 1171471) (lf 918829992434565166) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 9372026955618059157562) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976631495) (lf 7748380183268449107976) (lf 122609976631495) (lf 122609976631495)) (node (lf 3350935) (lf 1044926379994693668) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 1144031964036055126) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 1157516373229092878) (lf 16980091061) (lf 16980091061)) (node (lf 1827023) (lf 9224119711366920847372) (lf 1827023) (lf 1827023)) (node (lf 3391803) (lf 9003056034351061729318) (lf 3391803) (lf 3391803))) (node (node (lf 270353) (lf 7822230218754297856024) (lf 270353) (lf 270353)) (node (lf 1026937276696404100) (lf 115454224138273) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9150666052579048063144) (lf 91268994875406) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277175) (lf 9076897071433748742214) (lf 3277175) (lf 3277175))) (node (node (lf 12617908397) (lf 7896026211044618059816) (lf 12617908397) (lf 12617908397)) (node (lf 14966972615) (lf 14094180434) (lf 14966972615) (lf 14966972615)) (node (lf 9150697582724241866934) (lf 1125982378402398230) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 734173611149213724))))))
set_option maxRecDepth 524288 in
private def p30035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29cc2cf8565140a199453a9095007200dc4c5893b02fa108c0188a5f09ae01cc02880b10d2604ce340872907b101ce3318af100be056a018c6630cd229c43338a730b3e15945028037127600e44c58031213242540398af10266288c02e815b8ce226ea099c3550696081a039c6630cd229c4211866714e612ac0be866514ea22e432c852906ae0d2c02880b10d261a5434b86810d061a1435d879b0d5e1c243a6811102b626ec03981511446002c065813305e240745df8a57059218d20adc0df0cca198c53a86590a460d5c1a184db05e614740a3833902b604740b889ec8b3f198c3338a730cd229c43328a750cb22b1484a859f0ed21a0c3c29099212e29942de84a30c19425e331866714e62b1484c8c0f07820f1c5eb8bef073e22ec2269097093a0e2c1b4909b9f9e1c6a84cc2a90556281401c898aa12f2b1460783c70cc619a453890950b3e1da434187850cce29cc32c85290c1a16ec233459f8cc619a453886590b3d42561188233140a00dc49d50938466108c2d2509185da18ea80ec6630cce29cc3328a750a5216ec2de901ca11f1e0c846c79d0f35422e08d898aa1131b5438bc7450e2d291e1378a4694c3298427c89eca10f14d438890858f1e1d425c3caf103f62e1a338c52906ae0d2c0aa42d986960d0c33882d8a1070b248004739888219d600187390ec619d2840c5550b2541fe2ab839c8dc314b4008800d07a11a263c786888cf71b8433d838aa0fb09f45ab507b890e0e7283cc0cb001541de1318192a0eb198c2858530a0e715dc30e50578c02415a838c3390c16414c383506f8266002a836c18302a141ae28e86490f4a1d1a834c2fd030604d40a850638306138c831506783060be418e83589f5b0d3419e8faca0cb16c42a1506389fe14c2830c42709fe416c29845ad8cd210cc2d6505f8a4614941ac505d8cd216b282dc4dd09be0e0282cc7050671415e0e481d30aa606aa826d04d067118060c481c88bfb17f429e8600a0ab16d42fc4ffd83420a3a352cffd0d49414e3418784a0a3147435d879d0e91413e19c9037209b1c0c3d2c7a70f49412e3c886a48e6f04ac39b86b58efa1ad256bc54706fd2b5656b8ad506b1412611e82fb03f92e3e5c68b8f06b1411e2da854282df06040b75045830206144a85043858e3b2a820c31d05a940fe3b186ea8233061408c503d8aaa150a326c65b09e6193281dc64f0aaa180a81cc65b09ee193281bc65b0c9940d63ce86baa0671984818c5a3205f0ce43b5876d0e111cfe3d3873ea0531d94396c7a70e594016802819a8ea71d4c29a50278aaa17fa353c7630d4d282e294852306ae0d0c09c84cd019205c2504c52d0a52002c007800d07d5281e33486671416281c2b18a088e431d143905011809e30147e0467f8dc2110433f873ca007013410881f09fef3f8c36c4ff58ce61ad2548c6690cce2a42377c67f0ddd301633c86ec97cf19fc370471d8dc20e3433dc67f0e4519c60ca86690cce1994331867b0b6a15543178ff70b2617e42fd82c307da11a41388401180a094480086f317ce19c41ae871d071930165db8bb317c30d7c813467b8cca198c1a583430cf614e4801467b868619a43328663069619ec8084b579fea067a564c19b0db71c843a286de8cf70fb4814819506860d4414886690cce1314204840107a62d5c1ae867b16ca2c7c025866f0ce21c741c4839f0db6304c2a6857c8db70e7c1d283af17c22b24007837c8cf70d7433486650cc609fc36d86710de6094412682c30c5e14f42d885950412067c36f867b0e420e34238826118091b6e1ae86690cce1b6c38e819d071a0e240d68471073e29bc2c38bfc96af2f9c5fa8b571616012c163835f1fd219de37a8677205b19d4001502b801e002a537c6690cce159c2b48a6e9523159c2b48a90a0531994331834b068640a45db85b9200540a65e290290cd21994331834b068640468088592a0530d7c1f68401176611c4813c38d0882409638e87910e69408e1b590218e2219b4335c66b0005407e388878f0de140762318a64a0370d7c22987568daf19fc36b501980220f8c1c0501783fe01f280ac35f087d404e7e787329f87000c7e181928d3b1e3c34e50118a7a400a807c047028604a2806c27f201711c4800500986be16fc2de824f1ffe10fa39dc7450e751d5e29a843f0eae401e3b18738a00b14d436d87910ea5400e16a862ea0030d7c22082511fff1cec3a286f69ffb1e443794ffb84fe3f6629a8fd904a13fe6008800a9fef199c3318351068617e42fd8489051d3fd636d86710de609427f9c5370cd2199c2968551079a161a7f8c14301b93fbe125819f1fdb3ebc3794feb8ce21b6c0ce4b4184fa2d027f4c27f04a13f9e3ab85349fcb1bc47f1c78f0d993f867ef8fd90a693f7e12f824e9fbb09847edc535049e3f663ab8fd78ec61bd2339c77d0ce53f560f98fd39f6a07ba520c5e714813f4633980029f9f1e3c3884fcd816602727e5c19f1f773eec36d4fc98a6a1d6433cc67b0cf2000a7e3c1911f8b000c7e1c6cd0f1e19aa033c14300cd3f0602781f09f7f0e347dec71d1f7719c4337c66f00053ee63a98fb78f221c727d9c5351f6607c2374c77d0dd11d563aa85349f6b14d47d9c6e90efa1d527d8c6e71f5f1e4436d443d86be10f27d6c18904393eae20f82310ace168a7d4c1a10395) (ReplayFast.packedGroup 6 0x29454740a78be6150a017c6630cd200bc340879b0cca2a6417984db0cce2a5c32c87850c76161c52840a58cd2198c1ab835101a2046c4cb402f8cc619a40bd81510cce2a5c296835706aa1ab43c180a514a200bc4cb84ab0556044400a80c5128a005c50d865906aa0d441a5826f03a616ec2b0860c805f0d5c1a881170f06054433186670cd22a5c32c852d06ae0d540548a93093a00bc4a280c502be00cc01a8a1b0b0a0aa4575860b0286029a017c6630cce19a454b80a9152600bc154815d143500be3318669014a29440548a930cc619a432c87830cce2a5c24e835706a20d2c08d80f5005e09bc2dd860c81eb0d4433186670cd22a5c24e89050cb20d2c00580f504d216ec304415d86ae0d4408d86630cce19a454b849d0e92199454c84db02f6241432c8039005a2a24210851d09ea27bc078800a8153198c33487050cca2a64179817b0cce2a5c32c80f901f627bc01882a106260ce43318669014a2944361817b02a2199c54b852d06ae0d541a8811b01520b644a280330182057c2c2807f15d6050c0ae42d982a219a4331822f0456286c8248a28815319a43318035007225141178a1a814b1c1436186650cc619a454c82f302f605443338a970cb214b41ab8355054e033c4cb82d90a2612742538a93151222ec07c80fb13de00c4189833902ca01fc0608945015219a43318351065e08bc0528a1b02ca00e44f780f9023102a633186690cce2a5c16c84a7151212745498513019e265c15387050d86199454c82f302f6054432c8ad101f203ec4f7803106260ce40b2822f0152286c01c8aa085b3198c3348667152e033c4cb82a70cca2a642df8783120a19641ab83510c12183408d8117005e03d4005415f806600d434b40a78e921b0c33286630cd22a6426d817b02a2199c54b86590a5a0d5c1aa85e5006203dc4f784f50a3a057c03f80a70182251207ac6630cce19a454b80f501e62a4c2f28030805f00bc016869682a3198c33482d9132e1c945288a090a520d5c1a581510cc619a41b789050ed704d400546e18672044438386af8f0e1aba1b7c6630cd20b644cb835506a20d2c00680110ed61b840e9854504ca0dba3b5c6630cd214a41a8834b0f4d1b86008800d05b219a4333852d0ed61b841e685510a8a15fa2fec6630cd214a41a8834b04d2118c2fe4a09819e2732502c70706711e9e233826f0bfb2a3c0698a5085b322ec3d380df0cd2198c3328a990cce2a5c32c80f1140a03d407980c9018e27bc4e68a93006217f424e85e505420c4c5b28c09178a04848048a7f0c120b6437ec78d050e1a1c37e47a7941219a4331890500151bee3d386fa94130d5c1a8800d023528162948357069622ec063815091770d5c1a881168f1741440a346b38f161d3c35947858b7e424234bc6690cc61a5c2b188ba8d2f19a4331878515111a16342869693db1d94360c7a70d8126ee379877b8f221dea4c5cfff049924ee5f78c0108e2306245dc56914351e162b28a128ed719a433385850cc62a5c4cb8a1b151215a400e8ac08e532f145a08ba68e4b0d441a582648dcb0f1c1be46bba1120642349c3550cc60d2c1038b87144d1a0e7dc853486df199c33285290baa0dbc2d984608ce315342bf45dd84ee40ca2ebd08706d516963a885348b3f1a143b5458786a20d2c2dd826e8b0b161c29b85848adf1e2420fc76d0e490dbe2ee85390bad056e006800a80e70d541a881ca806f1a1c37240318062198c3338a730cca29d41a8834b0ade305a018c6630cd229c43338a73006229742b184a7083e199453a88b90cb214a41ab83510b7600dc2a2857d0a7a17540398a23045a0bc42d287670ed21a04341879b0f0a18ec30684db09ae0aac4dd8a5f131641a4504811a80e70d541a581fe806f198c3348a71006229743338a730ac6303a018c6630cce29cc3328a750a5a00c400a803714ca16f460b807307a22f5c2a285d30b66115460040738cce19941a8834b0a9209942ee40378a5a00c400a8037079e15841b783610cc619a4538815b14be106c3328a7509ae199c539865906a20d2c039805107b61ca439586810d0a1d9c3cf85a5066618ec2dd856f8b7e291a01bc36f06c2198c3348a710cca29d40ad8a5f1536106c26b8031002a199c53988b90cb20d541a883b9181e159450281d10abe06ac039805107b600dc39486810e921d9c28e856f127608cc2d0456f8cc614b41ab8355018602540488a6080e7198c0ad8a5f00620054296835706aa0314039893a86df00c400a852d079a198c294835706a2046c230898b021e2cec0648487020d056e01880150cd2199c296852902b60dbc1b683d11fe615fc2a2846686df19943318a750cce29cc53285bd0cd229c40ad8a050aca0f5c6078c170a8a15ba0adc031002a198c45c852d0a520d5c1a8834b02b615841e8836d06de299408d898b01a2043c4dd8b3b02a20f66063800a82b7056c60b83d7181e15cc1ec856f873e198c45d86670cca148c2ee85d304a616bc2d98c1918022efc12686f10cda1c441b38bd707722fbc248847114d90f6660785730ade056c60b8663117214a41b684610b66150a0adc6630cce29cc3328a750a5216ec2de8a6506da119a01bc031002a198c3338a7306ae0d44255908a8063198c3338a730cd229c41aa83510b3e15842b28a0503a6198c3348a710cce)) (q (ReplayFast.packedGroup 6 0x1a06128840d03dd19ee29a89ef0ea114b638183388a530ce4387870c8a4709440f8840da07e1bd21c4c16701350d562ab8351881a0e720aec0b300f105461ae867a814f3edc367408f8cca198c3404073801a0f62018cfbd071100be2ab855900621584039802e80d3012c047402f8ab200bc2ab803186aa0d0c018807f043a19a433183510a9a15542cc8069174228245f580a705220fb438e84690e2100be017806986aa0d0c018807f043a15545d38bc5141a1e0c1088c2505921a3a017c5570a461e0c01784c702b900be018807f0ac2177c3c18a0d0e520d0c1a8829106aa087433381510a5a14a40348a070f4e178c017856714f11ca62ef834306a20a44291853d0cd2199c332866306960324065872905aa18bc0ae87848f4f08445d547938c0e17a23a1c72f0eda1d0a3c1c4c50a451dfe3b1877e8d2f1d8c3c945238aae15642aa85228a53199c3d3452386860d441488523092200c403f853d0cca198c1aa821d141a18bc294878313e60844388868f05922f12294c6630a7a1994018807f141a18bc1aa8343043a15341a882910a4612444fa8a090a5201cc1a1835105221a5c4838729018e14b2483c6690cce241a294c5290a461332506c34b0686282e16b8a0189960b523c1cbf90f0630924f9c9f3174d27d62a686690cc61c442cc8bf5174e304c1f68a0a93e33ed480147a78f4e28044fa856313e1282e1ae86690cce28e451d838d0aca2b224f9cb9708e22e6a34bc6670d2e27ca504c21117411e0e2388c0c8d2f199c34b8a910f05280e1ae838893e71a5c542856514211b360c98535210a1b3238ec35d0e3927be3c786cd031d1e9e334866713e500c62aa855900611a5e33486968e4f11cc4a240318062155c2a686630a7a199431782c30a460d441a5834305220b5409d813d099214b403984910e4e01a4085872993de2cb4394828117211c9e5dd8beb1826029c8058bfc805f00bc33486670e4e18845038a7d0ad229da393c6690cce19943934697942a2a44541402f8cce198c01786970f4e159c5454a018aca159c51b49fb821e25b24f9ca3f13e615a451a49cd88f225124cbc2711fb125161ae8fbe8d1f0d0c1a882910d1e28ba33fd02907dd00c6018894480d319a4333899714de29642b28a5a806310242ac85570aaa15341a5834305ae27342638a0100d219fc5968bab174e2e5c5c88281006119fe2a685590aaa155c500834306a20a444f789fb0cfe2fe41648bb28cff15342ac85550aae280433486630b32082433f80318aaa155c29184910ab20d0c1a882910cca00c44fd82c90c422f145db847114d519fe1ae8c251792303413f84710cfe067a500cc1518262fac0538bbb17fa0b2480549cd8ab20d0c2aa835105220d2c16b86690cc6166410485570a9a14a429184cd02ba27344fd8a0117562d245cb85891f820d747da49fb8ab21534334866714a629542b2807313f528062ab85550ab215344f780c900e614b450381b5171609fc5ba49ef8e5209fc1418b30939b2e840538b57177525162ac85570aaa153458889451615265e33486671402280c2b189fc928b0d7457f8b1f164619a4333835106960d0c16b8b03052209fc1648a5314aa00c42b285630bc219ea483ca6713fe159453448bb859241f23d3c6670cc61a5c50e406982ce026c063853f0a520d2c005813f00d20552388c6670cc61c443d385e30bc228c23d3c6630cce1c4401885e514791e6e0b3809e8f0b294c52a856513f51c7638e819e8f07158c50b475b8eb614d2393ca95143215a4543452d8a7e14b41e5902b079d1a3e5d28c1904fe2efa339c53700220df2047c159011e000c339868e8e4b08fc06047119466290451d4705886e091c06146e5801a053a365c42d09be14c22d1c6610b451afe21a80c082ab060c0aa46ad85e618e234dc00f0a8e1b9234cc0fb0562045a349c505084e14c2343c5750aee00fa092c0031fea0492340c5b50c5d19ee33d819c8cdb0f8c03b46598d361c3c39345fd8ede17ce3a786988b0f08cc21180ac8a2716bc2a2854f0a8510fe243810486ef1e841b7c74f0d7d0d5e2d7854285b30eec020426f8a92150a0aec15d059a0b1c5e4415f8d0e1b2a0aecb6905922d420a8c02f0cce198c5408565141902a616681ee814f2e84609827f177500be33486630a520d5c1a58151005e05544e640a5877600f2017c02f01be198c334835706a2029454780d102bd0296052815d098e00bc29480a708c219a433189052055029e26384cb01be19a433189050a520d5c1a883431416045c230846313de029c4cb40a582ba19a433184c7099600bc06f89050a520d441a18119132e029454780a9141617f423089ef014f152407080e300622a4c149826f014d02a63348663014a2a3c3318669120a002c22686630cd20d541a8802f01be04644cb852d06ae0544062894502ba131c48382d9151200645508abb00be10fc3498733015219b455a871106d50b66294837308c109be1a88343051e1574149415d8cc619a40ae8a8f04de03444cb426f805e037c45d415d8cc619a401780df06ae0d440ae815f822e265a0aec6630cd20d0c291802f01be0d5c0b889ef0cca2a643338a970cb214a425582ab01c62a4c2218495099a177c30f815d0b7e1c94528415d85e6136c31b908f0c1103d62218460815319a4331800f06ee) (ReplayFast.packedGroup 6 0x18c49949a7934e01844904b19801a05524fcc11b0d36137423349a1891e0e724b4c96913f203444d0493b8a7e14ec2bf47078b6a40f2365c07d00ee08fc06144bb87ca0f52017c02f09750b4601782d08d2700bc3654669805e1a4a298c02f20c10d66017906285bb00bc83342db805e14c2136c02f06b109ae16d833b05b9023e136834504d500be017870707da13140478b5b0cd22fbc49d8be08cd300bc2628c008cc740841b4402f983a00bc1648bbe805f19a4331802f0b2a0824383840916b630745f78b190b120d745e24fbf86da0f52527c3d7136b0fb41ea4985949e261406889b49f7b011433c4fb98e2e1dda7dac73b0eed3eae0c9877520291aee35d836898a70e9422c8368984b0f8c34d4c1986b63f2260bc4fb063641aa60ac31b0c95304e2a0813b0c5d303e059803c8d7b1a1435e4c0d855612ac3058c098b46167c3c44bfd8372066a4ffc2cd03e127462d185fd015d25ae4e889ff01c625aa5fcc27d04992fd61cf8a0297d71bbc0f74bd79f8a291a5e4c48f05212f160268fb282bb00340ae46598cb20eca5ddc45306d12ede7f38bb39fae09325d5c71706d129fe53f8368974f0fb45f04ba586ba3f225d0c1ff00f52e6e7e7836a972f0f8c1ea4573807615cc01e4b9183fe01d25c5c2c91fb11d461408750970f08742ca478b82f60bbc031878a96eb06d40cd4b6984c606425b2cb37049d28060da818f1fee066a1a5cfcf06d10d0e50c838c811f0d2c1a18a01011d2d6e01786690cc610042c94b51809619e25a4d08706d12d0607e8170967742343854681859201243404b379ffe405259acfeb0d9d2cc67dd819c965b012433c47ad8b3e1eb233dc1fb0cf52c8e84d8a02963f0ca40b94b1180720aec08d4b07960a2c1c2984b0b873e1602581c32315ff0ac41484af1813e026c575c23901891e161048784932f08240ea899695cf2cdc59a835895af09c40d44523841209c42914ad184fe06724cbc99703552b262348ac5889a112a560c2f505a91ade1408250824f40b435b8126957705c404f4ab58aae0e62550cae715ca0d6254dcb5b16b20d6254cc27f04992a5e217905c952b12440824a939aaa0e9c61a4a919b020e9c61d4a8f88e20e2a545d04d0c952a2621e839f08d20e6a520c3c714812a1e80f824e950b3f140c74a8385661862540ca7700ed0ef61fc83bd073129fe844818e8da31b4437481ee852f10341274295852e0cf414a4a7d858e3fa253cc3a506cd11b61d1846d071529de18081fe94eb08240cf4a738ad217a23cec45b06fd17ae141819f0bd608243ce4a7183720672537c27f18a529b62c0857d057a1862535c1cb007529a60da8c2e897712bc25d853094cf15241be4a659fc6291a530d02106cd297e7eb825094bb08d40ff4a5b88ae10f252cc5b10a8a150a52bc281146d295600783bb06fd294e1db839894a315441dc8398948f06cc0c74a41801e2b5a51dc551147528fe1f68157013d28f6108819e94770ee41cd46838d060e2a51cc5470a8528de12f824c946b0ac40824a33873e11341bf4a318bd215a40ce4a11873e28441bf4a2f842207b2514c3a50715289e059803e94470ebc1c54a1d84e206b40d44a1b8c0e17123a6c74d0a692866812843c942f03b450ac6a72059284e33c86f704992846226843c940f167c2d142d185a2281a506c24d01a610f2504c2610499281e169835893eb17144f9c7110de1262e1bf839f0715241e1d3838a8f4f11c423a8dd68f1f10a43c7479d8c8a166a3c8c4551d391e3e122905c8f0f06ec0c7478584e206aa3c1c1ad031d1df61138a048eeb1cec36a47738432069a3b6c45704c21d8e4c5843c8ebf097c126875d9fca064a137c5b104dd1d6612e8fc28ea31d4c3bd85e88e9f114c21e474d8e7610f23a5c66f0e933edc1c54747a0260daa352c24d0d4a03b23a2c35f1f910b6600782d88d5b197435646678cce41ca380c2af1ff90dae1ad836a8c1b197c306460b8cbe182a0a3c17b028d192632d86488c97196c32546478cb6191a055c17f01550d961ad836486d30d6c1b4436786b60d9a304c65f0c1118d632e8634870f0d741c3438b86ba0e2a058c17f016102b60bf80ac822305f408846378cba18da31dc65d0c7518ce32e86328c73197431c45a18cc21682364c74f0d91000e38080028df31c0437c46a38e021a8a35cc7450d711aa63a286a88d431d14350472f8eda1cba395c76d0e551d063c387408dff1e7437f47298ec61dd235bc7630d6d1a7e3b1869e8d1b1df434647258f221d7a345c7910d151c463c787728e1f1e3c3ae45358eb214d228ec74d0a391c363a5851c8e171d2428e47098e8e147219cc70b067119f63848338800719f400147078cd200bc331859288830d7c220416182f205820b1c17902c502be0bf80ae871b0d741c6416582f20592372c1830dc91c160c387248d7f061c35f466d802219b22c3c17f0b0d1c0e3309092818b061c06240c3830e030a060c1870181053e0c1814e829b060c0a641538306054a0bac18102e905c60c081708ccb19847d5411b830a046a08ac1850229045e0c28116834f06240d346438cca190a30ec6670c3906a60c481a8835706240d5461b8cce186a30cc6670c31185e333861682e706040b946578cc6195a320c6650c811bd60c387048d33061434c46e386721c1c347c7870dc5))) (q (q (ReplayFast.packedGroup 6 0xd3c0c08349020a03d44c8889581aa1c6e132897c840b06140c0895b0306253c09f898d02422d4a0ccc123001a25b40028199040a2acc0878b330e36225412e8bac912b06140c0810304e20d3c1a48bad04ca2254509471b800a06140c0820512da048c0068ab3021e2ccc0818017033214941a78187069214bc2958a0f175a099412e89e513ee02040d08099160d08160918187030600140068199040a033c06883690e321b5c0c981f300f61c6c00b835b030e060480e8aa3133b0f4c04d49778a8a183c2c14205800a048c006871b002e06641a7818306920814558471b83320d3c0c0818306920d4c0c290d5133a268c0e4871b0342040c4db80e104ca060c4d7825d165d1c6e0c18181133a06641a78187069202644d4808316020816132825d135d06661a781870302060c1a981851556043c00b8b29020606644ce89a30392068404c8205135106660c281811556043c5948103002e0d3c0c38353019e06644fb89e50392068404c8a2b040b020c57d4199869e0d24132412392da0d3c0c3818103060d241a9834115be25dc091892d133a261c867412392ee25b456f835b000a0d3c0c3818103060d241a9834103320b0c86c813f12422b4c4c3812314be19aa0ccc97712da2b7c0c381830332248410280d115b6285c5d586f6833325dc4b68adf069e0d241a9834121a2261c38d8ad913fa432c138819914be1b6238dc977130e25b456f834f030e0d241a98341030a1c6c54e804315aa435486481a121951c6e38d897712da2b7c1ad800503020614866810f040a2b3c86d81050dee11a486b50dd8cee094238dc977030e060c38f8fd70e36261c490820521b2436a38dc71b12ee25b456f834f06920d4c1a08a5f94be2b5286dca1715b5297e7e78fe306d2034c0c84a17819e092a4c3c187030a06b400b8043153925de4b68adf06b600140c381810306061448c894f12b627f410290d1130e25dc0d28a5f051a2b3c50b846907362b8c2398ae50b6e112c22690db06970d2c38d50db9406061c0c083ed010a026c56650d387da026a50bca1701da02043538acd0e3e434a52fc1850306253c0c0895b21b208144c38adb000a0d3c1a08293020a11a48008ae5090e2b8c1c58a5f0e3d4366002818103060b0c090813f15a508164fe80050a4a061c0c0818504e2040c56790d9035a010c0d48a9d0aba157c57a849915c611e41028017132543660028185030209c40818acf12da2b7c1ad834f030e0d241a9834115aa435448c895b01ce264c07a899101aa064436786d51f6e435e33c808121a62b3286ac0d1019e1aea869c1870302026c1f6838708062b8a868c187030243524fec187030a4344021896d002503d629580f49273061c0c289fd130e005c49c50d195b200140c0818521a209c40818acf04fa2b6a868c1ad030e06040c290d11232256c86990d58412020c04c8acca1a725b456f834f06920d4c1a08ad503321b7c36c87171fc60da406a8190a1a306b44b68adf069e0d241a98341219f034406786bb15a9433600a834f030e060c1a981851242253c00b89a32192432c0d081c8a19706140c1894f030226740028103136e038456750c9830606044ce8187219224824b6c005069e061c0c0818306a606140078011153a25b4490899d129e043c00b8acf1346040c0e481a12193026486589a892db003c0088a9d219206b44b650c9801e004454e8005069e061c0c0834906a60614864810f019e2b3c0818265126a27944fb81c90342026451590cb81062b32864c011219525b6008896d2192432e1a08353069e0d2456a818504ca2b6c12e897ca1930d3c0c38349019e005c132893492db0d3c1a4818512d9283e1a7818306920d4c1a08185141e004456a81c9153a2b640d989a312db25b4067826513ed283e002834f0302060c2958353030a2e4c5598b79039206cc4d1896d021e03445998a0f01ea041202ac1870306015402c8920a18f0ec41d28ab6a14710ac85150b986b619e2498c3b10c0e0da485c856c9237138c0aa42059262038448d420184020d1c10250c581060c5c0b250c385561822860c50f02e919ce1f18672a17f114c85ec43d2177404c1b450b98e2e1d8285bc40307a91dce2ac8772a16b10dc01f50b38aba411a858c40907a942be3448022a15b11cc21e50ab88b20da406d90a98d461c621e8c3d10735429e196850f02e51e3e2ac878ea14b16fc6fd50a38472025406050a188a6402a84fc3270cad42762c990998b36425e11d905ca12b0e641ce909389fa1a4a848c509163d423e2ab8596a11713ac0aa5087a02a3ed67da8a1aa10b156410c81aaa0e73c741d38f10a0d7139416d50698c3a17ea833c3a706cd418e2af81aaa0c3043c0125059874a0da2371c6e30379414617c813720d941361f082daa0930c94080850902e940fe286850f0b3540f611e82f704d940a62a98582a043050c5a3500ba0160daa4d0c55b1341407e39e901d809a000a805d013202940262398be09ffb0b5c09f4a658366066c53286d89fef157c1cc4b8b8b122e2a7fac5550c9e17e23c7c5950b361e3c0d3415d816600340ae8ff380ee3fae180906c950717c45414c1d8a9a2962600c0c9091216dc2254bef806e14a413b81be978b0c2c14d9058977f03dc08b422d845a16825adc507064e17d432b49a7857e046a499c9a700be) (ReplayFast.packedGroup 6 0x43aa87ec3d721ee175a87dc1e5033d43e62c48fc8a1ef16246de50f587aa402e1eb900aa1e735a46b890f18802413682683d4928310044a050ef81ba41dc0a081f300f943b61eb839f14c143ae21e87350e663edc7e790a186d6293c1c6504d87ae42825f7c29d17dd1d361af874c94c30d6c53046e182fa1b825e4c17f17912cfe0be8b3e982f05e460b478b89b21e2a7f5c30b1fd50c6614e831897c305fc5f04bc585c22f121dbc3b7209943a61ad8fd0a1a3109486850cd8b664332864c2332191303e1ae800297eb003460745a189562fd20e7c4230b41066626d8198839b073c1a681cca18712ac8614bbf85622efa81dc5b520753fd62da8ff4877b155c1de4667857a199a380c3230e01283e1928a0ea1cf157c1ce49a3865a268a860c32d218143962af839aa1c70afc30e50e1857e045a86fc3d707a9436e2298a19951e11c450c50d98576045a86bc1890abe150a86ac25d03214346293842706fa0dec2a48462a19f04d433650cd88b6112c002837ea1970cfc1a6828ea193108c05685fd0b4141c622b8662a063157414681aaa053129c2b1860a9fe308d410e4feb85c20a6c33e41a1846e0c8c0d0821c9f570d341a382648df7056c06043198632127c07285e7032e0a1e08882870df61aaa60ac42707a92fd6155860a97c30b8c11585288dc312ac15586e0979308cc2119030826704cc3854bab9fe21a743354ba1830206140028104945f15742a147558eaa1ba45174a398a9a28e22d0c2330b411af65a9852f0d7a2e761e68024972311c41a14b3f855612ac8384b3384120262597c70b211a18e2595c4fb18291ab626d86ac965301441034b0780a202c250bc5250682144c50b42858a5a1bec1424b018d0a19f2573c34906a607fa56ac3e300222e5c298837c957b11c452d4aad89c641b23c8c4570f212a962718fea953b19d480a4a6b83f6063a1e8c9a507a128be0268a2e8d070d741d2868294bf297c55e81b51559297e0d981bb173928ae098814c942f307432b4a0f820214240b849fd8096000a22ec45d05b527de83f9093156926de0278002934b0e6c213839c8e6f1cdc22049a38a1e195a4c3c45520292506242907e8eaf07ec7f881930d3e1b4a2ebc35b0bad1c762a78a388cc70d7c3ab405b800a01da02ac663087614ac4be83ed07a6261c02d844d00aa405439a8fb708c611842a4837397ea0df202ac66312fa0f4c4c3805b0a5610ec22683ed069e0d241a98341000a001c4d1871d06e6003c2318055068611cc4a08aa50a260ebc573471d8cc614ac21d846100b7261c1c1897d07a60fb4331834f030e06040c1852f06a6061402d866d00921c741bd83810a8e0f3c5f0846908e611c45678af502120a34535471d80b6061c0c1866d1286001402481870306016c3368987070625f41f68663087614940c08185013208244d28105020611a42488271051a1c7456c49a58092061c0c1805b0cda261c4be83ed0cc6402456749a3830206144d1810480b7198c4be83d3130e01241f6834f030e060c1a4835306822f842348473134a01dc56a8adf15b6099422a805a934b0e0c0c0852f030a00140828acf166600341e68aa5074e01524d1c46917c1261e4db89f7128525ce0c1818512e603444d2405ba02a1ccc7e78fe3030e061412e836b13460da44bf89370322016c1cf898693ef1fb44c749b792fa0f4c4d4c18703060d241a98ba0934709747d5499d869e06041a0818502062f240824993932601140258ad293272b340238af89323193c840498f80922b8a4bec1870302026c4be498d801a00f24bec04d1629015602a802492eb061c0c1834906a62e4249ac18703060d241a9893492db060c0c084cb129f04fc1a4834105ad250e024804d159925062388473167d24d60028b90925b06040c280c7051a040a490c47304fa1db248cc47304fa400244ac1870302026a02ac1870306015449f805313811b6e36d8a028fdb061c0c0840301351c6e58684c715f11a8e1cf803c8cc70134331804f00921a8c1a7834906a60d0455084c715a51a8e1a4835303fe1a8a35ecb55074e2a9a351c1870302060c4ce807a8cc72c34263804f15f1174612e843f8eba093a20ec3a70049048e0c08185019210fa07ac60f0ba900960c381830a560614002896d024600340128921123203440678941126a119c2e685d101ea061c0c0892d030a24640c18921069e0d241a98341020a250c0718b29154a2ccc86a81ad037606cc57390291655081627d831b02c50666179863680e3102404d4025824625b40028525030e06040c1852f0a5606140cc894f12b60814040811f004a2c1c5a9897d01362ccc2638403179a2f2c2498473132500960c281810332256c0c1894f12da048c102811f004a2d14038899108aa131c5c040718a561072012c185030206644ad8183129e25b40918205023e00342958025154e01c44c8841d898e1182038c455098e2ae2012c185030206644ad8183129e25b40918205023e02041a78349112a0da438987190d161a8c01280db045e0bac0c5897500e2263c26c841d028e1af40564205800a003410281850306253c3f6871b01aa198a344c6890cd51c6e1a78349030a1c6a102c1850fda2acc5bc8205058619e437b866b0d1200940d681b303762e4c5e78553035209c45d6825d049525f60c28183129e)) (q (ReplayFast.packedGroup 6 0x10ac0c38d669b3b06b46c7cfe321a9359e27f82db095a36aa0aec0f10a8a15241ea834302ba359c6ca4343800a0d0c552c079154a01da6b3c18507aa13fc21582db096644021acc4550cc505766b3800502ba0d641e5807d008207cc0d68d95031e1b5439d89869acf359c6b6857388aa42ea0aec005017a109c01e40f181e20574059857306852bf613080da8ae70f4c09c809a8687001409a807682bb03c406380cb00a20d0c0ae8da31b3a44ec09983e31b1d057607880cb018e00140ae8b97219e43440c384ff096a0b6a0aec051229e04cc1a18d811b2e350c22b8473215a1db439d827d15fa35da078c05101e215cc6b48da3161204cc6c783e313ee44ec6ce40f182ba03c41e991368ae715cc8a289351b5627de5cb84ff000a27da8a7c051026636428a2c051026636523cbc6f90f2d27de25689f705b515ce028843b019a03c40998d6f0ae60f8c89d8db88ae710ec06680f106ba365c22b85731539355639e90148ae7013c6aa40f1816605742a58573030a03c404d840707c915ce002857282bb02cc002914502b91dd63ba8b68a29b11541b44d6b874e114c6b54bf5816600145fa514b874e280a855c3a721552fd65fa9149a1b200fa854c26308b2036c854836aa2831a2c8a050978a6e140c280809f212e164a8a3c04f0bd545162718076a28708e413650998a6e193c84c8990a2830ebc0dd9060a27f11cc1c6513da0ba165a2a5c3e30a9544ee22b90150e661a747f190ef800a098c877513988aa44c289bcfcd0166026c2818329865205c289ac45521e944ce2048b96a263102487a4ba788e62e9c5cb4d7188aa0e946b5c369213634fe239838a868701440998d711ace35ac6b48d3f07c611cc22b8342a25f08fc0ff512d88aa43fa03ac07500f213ac836505fa0be124a7dccfb90b8944ae120824700f1449e1ea84fd09be1332879c2fb03fd42861d881bb0d7541c60c1818700e93f4e37b8fde9a9314ec0054d3d85ea099a053c0a707152ece2c485a496930d6c5a443a18a7214dc88b41c5874e1aea099c1330742071257ecd490a6e1b5437b907117651d1e02782c71fa517ae1d38a608ae30c7413643a18e8e44541d043e587be0f921d0cafd0bd60d842a5844d06b614ec29c83a1089611a42628da121ee14d4390890702b6449a1d0d0f31a9217ac1ad80cb019215c485083a11fce2edc7eb82811a7a093a4fbc3df07aa10ac4fb457186b6131487b8bb704e215c2893c459188d1d463038750a2470be48364a45858e093a0e2d1230389085e29b821703560c9c2cd49e1948a278407189789497292c4f180e312f5350602782c70cee093a4c0d12713d603844c04d3d9a820b1c69e51298562045a893c0e701ca255a891c4ad0972448a892c11512fd448e8898b1505b5448619481748ae314e429b81a9035a15c40c885fb1fc6193c87b85a4a23f08e40614d4984c609746c54bb3832243541318d8a963706445d986d2838b04cc0e28d49163644527f9c6d70df241ea6a4cd4904c614dc88f87190dae1be40c881ad1fe6362288fc36b07ae10041ea41c59b5636e41b081c50a953f3e7f18fcf0e2206441b485690b8942ee4c383a5217507166d081331a9214dc1318d89038a06a4138911d966e093288dc73b202907160d681c50d760e9c62249f393e6171a88cc2c716c9445e32785faa2231b5437b907b832241c60d68ff395ae09326a4cd4915f72bec88a4d75838a01026a4cd6b1a9235a487f8d3f20e235cc7f985891ae941c68888d689fe714e429b828d0c9e06a42fd8571057a18726a4d0711ae12bf622c8d7093ef3fcc03c4585874e0da225dc4710e9904ce09984bb0b0a10041ea89f70e8f116458d45eb88b211546d6458588b2368a25dc1330b0a12ec2348da10a6e10041ce44bb95fa1d1c25d85371b42100483d83d507ae0dac3898faf0ef6352429b85ea8977444c58e8da5080212ec25c82da8e8f1d1c6ce8d79961a44523a3cd790e8e368a6bccda10a6e10041cc839f217d1d1e20083d507ae1d1c21e4afd95fa35e488ac40113ee0f52099cd6f0b0a04cc22c8db8a2270fd41ef83d4a14311646df4b23874a0da484d8a8e962f2c8c1b441339b72444c6dd8133074236aa236c53b02b50e8626290f682670d6c7f385350bae1ca43908717214211b41b484770742098c2e38b171626135c0995113a22236ea1a1c3d507da0d0a850c7210e2e4282888c47121d5443e26e82daa21b07640c7510b83ae063a884c1b516ea401436f86d90cf23f8c0ef818ea20b1b5c5b443c187820e6a881c25f17f143f6247839aa1e311a481d4585a1e216146d089411b551616878835b0b0a13146d68d6b1b0a132c6ac90fb809e0b1c7eec6771fbd16162c28db89acb06d41d286ba8b0b35941b0854b21ee362412f845906b643f42c283d49acb0d6c6b28d75059216247ee50f388b2362a2c2c3ed0a7214dc7f3875b0a6a1ca436b87210b8a06441c68a030c0a06b4234839f0bf2162c2c250f1a1f6441426590f3220643c480a87330e7a3f3c37c836b07ae0f542008da31aae441e1638fdea20b43dc331910388a636e2878cd8b21e2360a87dc35b220235fc26590fb08a6362c6af804f058e19e439c86f708d20944138903aa1f7198c875901508d21cd439e903b1f5e303c13890faa203115487b866287cb0f9416d50ff88e6) (ReplayFast.packedGroup 6 0x26d6078835d2322032c4da875906ba441c8868ce50a92336a883c6f7220e2a1e2a48d16936b26d41ae8759809207ec3ac49b5a322032c0789193150e0e9436f89b5228a451a8c9cd2f0a8a34d28c8c75723223e367a785491f1946463ab835d231e0124001917b22c23e128c7c75701e234a28c6cdf7018e391a6c7c50d02e11b668a281b51b1e1b628c0ce6d0a8a39c28bdc5451f190166131845901ba01641b5493599b2032c68247578eae24d47474757a2f6460449a80f11e26152479b8d091bf2031c13184570eae392a8c5c1b514d545ee239835d22f6012439c5189808a353a8c0c935225a45ec8c0854508aa45f47478757230f098c79b518583f641da8c1c2630ead46062b989351e6145ee49a917a9757011c1318baaa2fb392c0638df8a2f703c46845179808e000a8bac0491749409669f9025215924d68bc9175126a45ec8be517f8d3a1bc28bec0491ace37740638ec104c2115c88c8e30a2f7152474d5179a2ea01248bbc35d08aa2a728bac93501e233ca8b4c04f153945360268a9ca27700ec35f8040a20f338c8838d349fdb097c1638b2d83f610fa49ac35d1fda2cb449a4a7994f2437e20490de926b3fb48ab80f106ba24d42a28d35199e031c884d0fb19c524d67f6871701e224d4884510d809e19e2884c0f11a6a416622b911a926b152468b89351a5d3fb6078835d0daa1bdc29a90590a8a3fb469a8fdf03ba41da82cd059229a1b541ae853522760d7488481b52219453636a8feca27703c489d5147a2b6335a89dd15b19f5416636a80f11a5e3fb60fd825d03253d7622b90ac9acf11cc8a04ba78cca07044fbc0370ee124d61d2914c8687114c82c4135808e19e2078c0f1126a04d406589f682bb440c7f69144826b2e9c79480f107c615242a38343174e0d7402686790dee04d4163824f1f1a097c758413586ba19e437b80051f1a399c265813500fa09840f9824f1f860b2475b40f182ba03c4789454b82561ae437b415d81e20d742a5815d1ace013c16386790dee45c26b3c0cb1cad0576078815d1eb9152e0788ba71e9d0d0e1c1854b0685119637b824e81e345a489d80c9019611940ae838306ba03c41a183d7228e1164811804f1b8a389c6b38c60a28f39348a38c94a2d311940ae835d009a40b434f86790daa3cdc22c902307ae43bc747513b974e119479449b5809e0d744db89b4987b0d7429a8a87874a1c8438b913a88cb05741c18465068603c41eb9175019603248bb916908b2098461e836b058e2a1a8bbce71009e29841d38caca2eb05741c1846506860f5c5d38f8d1d6245a612f835d22d21c6436b86f903263f7c6e5c1db000511962328dcb019603248b7835d009a19e437b917522e62fe67128dc104c22fe28bac35d009a40b434f86790dee407438c8d7522e70b1c8b8c261049d35d6002845904c20da406d8c3d073e0e940868d751c5d45be1ae825f009a19e47e186f71fbe077429a4dcb88ca0324065815d06ba372c7198ddf22db013483ec2c71c7f05647e886b50255372e06480cb02ba41f41ae804d0cde19e47d786f7148a372c71f827d147941f61ae804d1fa719e48ad4a2d842241f2232cba702ba3e341ae916d04c2116404784650a723f4c73e804d203a084433c90231f921de451686f707ae16242e3824f07aa3adc31882c30b2218ba7e9cba702ba3e348b78e67058e407c7e9516f974e05747c6835d22da031c77a8e11009a19dc881516d84c245ac37b915b049e0b1c1648e2d09963ada8b5c35d009a19e259acb3521a930f66e08c3d18b945a622c836aa2cf1b5c86a516387ae43ba84bc5891d89410e1d28a6082bb0e0c821815d212e0d0a821d0430a8a2e9c75880cb1d723a6c1d291631c61410e5d3916922d6459c789825d1cae407c36a86f722b6064412781b5208545ae2a28e6d203e3cc437b8a4584ba29128b4c54501963e147a7916786ba40748b05165809a3f228b1c04b22aa26d6530872307ae26d45015161874a1c8c38c913b9406293c53c4d418c0a15b25d3cba7018e35042a4913b1d8238c4747845704c2446289dcba71a820f8c1c183430a92031c89d8f371ce2097480f86f71489407e1ae8b509a832e9c063901f06ba395c7898e9b04ba35028afc1b5032145767ae85451ea9396e72d82c71e312e9e8ae854907c62e9c6ee913b1c39457680f843b019a132c701901f06ba11cc220873b0a6a16247af515b84ba456629b9110a28b06d48a2515788e61cec2204fff9ffe11028aac35d13f9454e39e8986a2030fb489f501f87060d74880901f130d4546327859483df0b1c0f745238352148c0d3514584fa06728a0c35d0e71368e22a8b179b462c5a89cc73d0881440689c815ca1570e9463950978a8a0f7c2048895212e0f926d1c3ed21e9364674681b91ced359e1318c3d821e42aa1a1d0b102bb368488085490a8a05741a18d671ade368c6c08d93187a364412e81bb019206446a191410d9d368e880815d1b460d0a880c051026603c41a183e31b290d0e00283d5068610ac06186cb068e04d455650cf851a06a20aec0f10a923654078815d1b47359c1eb8d6f1b46433c53c87190dae1be4880825d0a6e064412681ad036a09c40d48d7ea20313146c24da387ae0d748678da314f1433e2a28db29b471c5c87b85349acf0f4c89a85491b2905760ae83d50686)))) (q (q (q (ReplayFast.packedGroup 6 0xb2412750f3847e43ca4ffc04f13fd453e1408fce9c7f012c71f51318ba60bfc1324777818e1dda88cc6a701dd38d671a80c71bc1378e6f180c71c6d43b62d790eca21b40dc881c16521df057c3d84dff9bfe031c72850ed8c1e1762365c7ed212642da0a5c14b0d9543a600485129513115454450dd8c1e17e24bec557080225f41cc90ed07a918f62ec85d50c7a118283ec251221a1bda4cbc2b90c3524d63ad86ef132d1dde3bb9031126a26842868b1ea0c316dc2a14fcf9b9a09f47204d798c6235e27e5c5b90a8535e612985da8dd31ba4874413384fa3f2a02cd1a701e201640994bab818e397a02cc0f100b2469c78f405980b203248d380f1175609747b4845522312eae8d380f11d4d2cfe1308ea8942711545094b118de22bee3888a1a94270d6c8b44059a34e01640788e0a926b26843bb809720611dde146848f21fa06a458881088b8f41847b4412b84fa284a02cc12b00b244c4078835b234e3a8c0658e2b1d1215be02782c7088b09f486e421787622982095c12b00b203c410b8d63236a39ea10bc05901e23a9c8d68afa8257085c026835b00b211147e886b50ade05640958b73222904ae163812a8adf032c5a29114888b0134065805906b603c4715907d1d110ece305856f0765085e10b805922622e0488a4217a26203c47518059842e0164222804f08b20d6c5d5845904c60d6c0028679000619ac81186d50e321a741eb8b6906d2036c87781ad073e043408780411859111602c82170b7644c406f80f10a6e098c22c808f0b8e2cfc0ca8777019624d424284451c9e0a541418a42926b0e6c1cf86bb036606d463083c123391dde49a80f10eee171a59fc0f1226201642e38b3f1af2032c02691c09af32cfc078913100b2171c767804d23492cfe8988059042e24d622c826306b619e43358fc320461b5434e83d701ba43bc03189348b8f39140658f1a80b3016410b835b21f5016610b914f0b7644c41b0835b0b8e440c37b86a10e2e19e402680591af1171e10b914f0b7644c41b085c7009a2cfc6bc80cb236a354259fc217229e171c026825f22b21a8438b8b3f00b3032c02c4b3f842e44c48a785c70eef01342dd83611af1171e10b825f06b619e43358fc30daa1bdc3bb869d0322093c1268a5704520b8c13c84591f9e036c2e385c50cba2cfa8a7c35b21f603c4099c13320c3032c72f4133a26246ea02cc5bb236a01640994d79a36a01246bc4d9d821e036a6bcd14f197d085e8d3821701e23c7a125c3b120c1085e6bc8217009e09f41ad86790dee0974163824a8a47093c2918d9d0de139866d985451b71085e8d3821692fb4454200897c842f35e406f8e6122b603c42b0811d1dd6368410c84090f1e085c04f91b78a0205c28adc35b01e214dc025866b205a3f8c7eb825d21aa06b4163824b04e206a47754e6181e238ee7b885451ef13846245840b073935e66bc8e111c7603c472ed1bd1c8938ee36c80f11c7646dc2a28b61222938ee73085450db23972708cd792262032c70886d91e5135e66bc80f122b6032c71d8b472229456e89880f11dce2e6488a4d799af246e41ad91bf009a456a8e0d1b51aa546fe8da8af92229456e33c915b237b2d3488a51b981e2397a6bcd131019646e40268d79019646ee0788f68a34b2ed48d28d849af346b46bc51b9a2620d6c33c91b9019646ec5da9114a3770d6c7e951b9819603c48ad8f1aa36f2d7488a514d867e07fa898d1a7229a115407891311b41453622a914c826704cc65b51b58a6e4252826c4092099454e1ad89fd22a5469e1b091a6a3670d6c81151b1859209428d7c3230439425685b84030fda42528d6c7ed23492a2639e8719151146ae38b873b15132a241b4514d86b645328d4c21116ad265e16381ef132e3f028d3c005080244541ea852b0a5e25d41f551a5a16e100c7fb909321cd468e74580c91ba546866f980c91e1d467e22b9014a33b39240658f26950b06d4542518da31a032c0648dc49b83467406580c91b81467671680c71bb1466e6ea80c71c51466639683ee936b1d6c5db86d71369465e8b3875aa2bb45742a485471f314656321862e881b0b1c0f7840d1fbd46466ed85451bbd1ace0278ba483df013c0f745a18b421acc0884e11a2f6032c8c0474786ba1d1a6e4ce11019603246e44bf997f2385a8c7cefd0a8a3c0a75ccec10a8a3ae28bdd17b1f092fe62a28e1c943b193c31749b5943a43523abc049009e3362078cbf90eae032c4da80f10092013c66a4bf9936a3a3c3ab835d0cf21bdc5fc80cb136a463c130824f058e38c28c7ce9b0a923b025fccbf9136a3a3a5fcc9b50eae032c8c7835d0cf21bdc335869d00061c640648eb90a8a2fe46bac2c722e23b025fcce331aea2fe23abc757136a3ac28c7c35d000645828a3c4592045337e0258cdea20f11647e749b5936a441c8a380c91bf1451e3ab91071e51174616385d0a20f26d43ab910703f6451c06580c904ba064c3698fd7049e0b1c6e4514783f609740c986d31fae093c1638e119c2245160638e66a20f26d4078918f0192333a4dac0f106ba26d48838d0904c63392883c9b5220e3c4c2a48f36a20f26d41ae91070092000c8b091099e62151479b5107936a1d5c078835d126a342c4db854522c2341a4dac0f106ba26d412f8ce5231e032c1ae825f2212339602481fb1f85) (ReplayFast.packedGroup 6 0x41bc013817902fa03cc039895302fe243c0bb895903aa255401682ad055e47dc4ab4073860207f2015c17902fa05fc487802912a200ac4ad800f02ee00540de81c305f20bf44ac895703aa062c4aa8073214625944af8437066a25848ec8963072e0e145bd433588aa131c5bf41c382fa05e40bf890f0056256c58c908b038503ce0bf817902fa009c4878347047e08e44a9895503aa2564079800f00562c640de908b12b6070e273895d06c62582079c0e902f205f401387dd20dd01ce19b83350ace19944fb81c2805b0c8c8a1402781e600b4013807301d205e427181550602208c3b540f3856247b40168035006601cc34c817901e60be449189e513d6278c0ea89dd2146279c1cb852681e700b403982b102aa422c273811701e60dea491c2f902f2248c8fa89d2924707548fa817913aa273c4ec90a3072e275c293c38515c207ec5bd402d80e603a40bf817912360c0417e892502f205fc3de876b02f205fc494802d23ea248a039c0e9056200340bf817900e61ef41ec811680e703a415889270a4e05240bb80bb05ba09b41918179001a0ac408b80f300e6209c495c1d51049149e0bc88230a4d249e07482b102fe05e403687bd0a4f01cc08b40e981d205f40bf817923de0034059890f0a4e1c1615891f08a4f05fc0bc87bd00150dee0bc8027006a0dec0de84eb0a4e0d8c418800a8a4f20d400544eb905e002a0decadd03f62dda074c1bd09d6009c38282b102f2149c05d82dd01d2045c079882703aa208c0054827905a002a074c4eb0a4e02ec0de80270e0a0ac40bc882705fa03a44118b1281d313ac29381bd004e02ec413833b05620b740bc80e9124e076c4ef4827856205dc0bc826d0646045c41291f281d306f42758033004e149c05d817904e20cec49389cf104a209c4ee800b031603cc0748b26924f0ac45b84527829a053c1a38527018113ae8f7817f02f22d0c49784eb001a1c1449281bd056201d4891833b068e24ac0ea892716e308748f88b909687003438283d700f11c160de82b102fe05e418087050f7a05340068b13a3e6045a4b3cba304222c4a0dec17d02fe05e448781bd0e0b0c0403687050a4e054a0dec17f02f205f4487851b066e0cd4198851702ee00544a9904112b207544aa81a1064608e410e8951032a2dc413682fd12ae062c0de868f16861eac3b482cd0c9608b44b3858d12c92dc60bc817d12a60ab44ab818b16860b1c5b8470580da1c128fbd1f512a1147e28f814e8df702cc05d86fa8dcb0c94098850309c605c437291ea942b00ec1578a148df70c940b7817301fa148437d51f583162e128f9c0f3001547c60798116a3df138c0a751ed85fa09928f5c0fd00152856180826d047a28528f4c12f20830be48204a15847e00ea074ca1501d115c60be817b02fe05e44a3802712390a5e156857083df0b1c14b81eea3cf0d7c33c517f88ae09848bf8a0894631dec7d78fb708e209fc5188a8e93c315442a14981930227823d3c7a708e63aaa8f2d1e51db6115c77051e588b2115477b51e3a0b613322ccc59b0b32153482e4d8f8132363c04e51e185c20a8c29651df864608ec13651dd8236040a8edcff50e0e40ec15985470c3900c61d78030a3b3137427e82daa3af0bd413251d5912622641c2889ca0d70dfc835837c94db14ec29f8a6ca38b0f8c1be4e0f86b6078e13e81e3238a383a8e9c35d0cf147461af8738979319845e451cf86ba00c260bc65b182d1a062c48680a16706248594a2f831228ba07ac54501e902a62c480a893ff16244ff50cd8a924332052c00f01490f062a883c0a1fb156c87e4a27801a289a8e6c211009a04ca0f1cfc9088a078c09951b984123eca8bbc2f705a9008e0308022a2a71fb488a512d8ab6100432791150b360d041a9821ca0ff100483f511b8aa6062452c50eb8a0a180a5c8c189001503d62d780f4937711c422a90ea86b3446c89a83ed08aa2e444dd8a1306b246e288dca13137625f45d550ff84fe28f233bc04f0cee29f2585cfb71f5e280c585819a9fb31cf4229901486b30164004870706b1383e13e87531f923f647d78dff83c2067a4ddc35901be10ec26580cc8bd326ec2f44de38a9e411a1acd153238e43fc6f19153238e43fc22a8dff04ba383c1ac8d550dae4732707c97d22a6471c87f91771cca031c70750ffa38e446c22a897d21fe3c9288dd12d223547360ef8192a23b0e940da8150a237471c4be8ead12fa471c22a911d1de2156488d91aca39705ec0be80d897572eac70540e982f205f4074511d84fa115412e911ca39311c421e5153a2a6013c8bb5153a39225f489a840922a6369a1abc55506ad45e61ad91789af305b404d46979fae1a5c1278d790c4528be2d78a2e8153013c05451c9809e162460c51c78b120d623cbc7970c4947160f381e516ad2c2e0d68b0a8a4709742914a1f88b2286a4b9c973143d148e02782c70a4504d61ad8134a387099415c85d2a3830abc1484763850211d43b15065801241928dfcddd018e38c2805c455201642da8dec2c704fe46a28ddc10f01d946e673980c71c3d46b612e9110a34f097412686f91511449606f8015021e44928bfd17f01b535061298d410bb1469600490468e7f1cfc23e4dcb8dae1be40c98dcb049d27c62c482c913e146760048706a2d314ac26647778ab61dda8adc6f922b3)) (q (ReplayFast.packedGroup 6 0x3fe06d838301e203fc88d81a50a9e46920d2c525069e06041a0818509220a4408440ff81b603c400285b1070614941a78187030214bc0c283cb007a1a8c38284910c36042431e827104a609343798fb701fe068e1ac8bfe81ff2f345478bdc81b70d3c1a980ff1246002406386dd0346036c2ad8701091e09bc0d281cb0c1e285c82a41a58ab600140c38185007643a41e840db8346036c4918359018e03fc1a78181068206140d2829102120d641af81a50abe11a40048005037a1c441c9837f089a10f439e8055000506f61ac81a5069e0d04148852b08c22f745c9891504fe0d3c1a482650379157e1a7834105220d24295854908c22f745c98265122a09fc0de41a58dba00242af826f17a9068e49180c70dba036c1ac8009000a03fc1af834f030e06042978341030a2d545e585490e2224a408489370522068c2a981a5007602641e78b0913fa0dfc39e844d202924de2a487069253152429287070921249e2928181030a2a52491c0db123f06040c2810508d2244a48ac25d16f124360c08185018e040c082827108d211040c081830e7a1be412882c3027d03fe07f87771219244e02a91d0921b031c06d8181030a040c082827108d23ffc12640ff81b603fc5aa8b6108ae0d7c3f68331153903fe06d80ff0eef098412e8b8881ff0d241a782690a56118c0c3818306a6061407f845508ae2f645f880a5158e1ddc4a5891f002e00644b489af0772074a3bbc1870306050c3368af281ff06040c189b113d204845b240db869e06041a4852b030a2f9406d80ff04e2040c063897d0dba2f343bb8c0308c609a4424c26116b2060c1a48341030a0b54163897b149203444d640ff81fe25f45e6476b979a0d3c0c38183069214ac0c28c0308be09a4504826108b21bdc4d8893712fe1c5c1b5836900be0e7c00c8ae5131a2ae207fc18501b61c040c080ff020a11a43b587770f5b1b740c08183129d1dde2af818904dd1dae603855f069e300c30c8a090de61bc43bd8fe30f262fec1dc85470b062e040d68b6881ff036c2af8189018e03fc388c26f0dbb14948b440ff81b61c04603834f03060d2429581851806118c1348619141209843788711037a03fc51d8bfb0c0e286c1c7c9b301a2260a0dec183030a0e3a06dc34f0302060c1a4852b068206144ce8b99000a031c4be8b59179a1dac603829104fe04240de80db1806118c1348261071f290c4bc80d11355036e5cc827f030a061c0528ab90a920dfc22680db035a067436e8fd714f9036e49c8755049a1bcc37b8faf0d42067400e80da837b2e640c28187014a2ae41a7818106a60ee40de838f17f6026c0dc8a71161a21245a886de8ed706140c3897d179a029455c8b99030243f424783b902122fec1388a710dba3f5c126875584ba2e0238dc34f03020d240c28103020a09c414685f108d2123c5cc8be503a22f345c08265223a18f42a28bfa82a3061c0c2803b007a06b41cf815083a3061c0c2800f007600f41e381d08e0b002407887068e0306040c28777091e041237ec47308f2301a351c6a305122f2a37dc52f079e06145d88ab117720ebc0dc89fa8d470a245e783af156507461a7818706a606140d681d10d460542374cfb114791b960c0818306920d0406584c91ff9016e0c3818300b519660e485808ae30844500452784c606ec4b4451f86b6451a28dc249033d145e0dd81b916d9139e37480a887e32b6c567916d15a50dee108819a866f015433c86ed066e2d1c0548ba8866f306c2c480a90eaa1c6a19acc0501510cc6027804d15f101c60c3818100e10a268638abf074e2fa20e1c6fd0c1506f61dd83b903a10686272846282ef1a746ce4175859a0b24713416f89ee196c119904e829b041c0b84149a04e195a07ec2b7022d03ce2308a6708c500ae253801b0ad21964057402780562efc01340e9870a0fc2013c17902f6009c01585710ffe1c14005402d8a360cdc19885170b461eb4325402b804e05f40bd8179128e0c94015802d0a0605d2016c02702f605f40bc8947005a1f6c8f5402d82f605f4006820101e62522015c17b02fa009c0bf890d0056252405980f2805705ec0be802702fe24340598200804f009c192802b005a03f40968148805b00b40c486e5004d00b60158027064a070c01680e9029a059c14740e9805a06840b7802b05f20a240d0816f004e05f404880e9000e1b92016c1a102de00ac013832502fa05fc016834705f246bc0de80c10a4204c40b9402d838606840b7802b02fa05dc144802d01e6259c4b8428982fa05fc0798912838700ac0138345145503a603980e9001506f648a891303aa245a0d0c02b040105be5df8026806f070401b878c8293147c0b840f3970a07ec57640bb83120a3a015c027177e0034013832502fa05fc01580b300761ee400580fd025a05c428687011f9900ae013832502ee00ac05d80f304da0524281817281e7009c01591e900da00340be80f3025a01cc0058fad01d103ce05d800d064a05f40b780fd051246bc03986fb01d31f840ea87e280e71fa4005402b801a009c192817d02ee05fc50a803b1226068448a81d523d2245a013c17d004e05e401580e9001a1f743b5402b82f205f401387dd01d203cc0398953005606f417c82fd12b2255c0ea895523ee0f6438041bd81d2009c0bc817d01e601cc4a9802b0fba) (ReplayFast.packedGroup 6 0x266402f892483472f943728b54824f43e45b34109971a0b345a240f582b2049a02dc34f069214ac1a082d701ea068c134846700b6042419a8183030a247c0f88b61028626f44a680d3135907c648f81f0866b060c5ec8b5304c2247c0a189ac8213016c0d180f5030e060c0848bd915be2d4c5f1807b0b1207cc2068b788213016c07a852b08ce0d241a7826903460d0416b8109066a2bca084c35b0a56119c02a8187030601ec0f986790daa1bb40848b6101523082084c26108b241dc0848a4887e3004c1f88acc80b7016c4b64335866a2bda1c8c1fb0819068e02d896d01ea14ac2338349069e09a45d68bc108b21dfc5e3834105ae2d3427382cd0e95016e07a834906820b5c1a7805b0346032c224844704d20e442fa8bc1178e2b6c5a68459059a1d2c53d45f58ed606040c2891f0eee292a1c8c349069e068c134834105ae1124065876b030206145d68bd9123e098452541a386920d0416b834f0a56117c0f7826907222f645f18bcd0592115c0d1439186b2300c6058335859207c622c81a384c2292207ac0f50f5a068c5ea41ef8bea2eb207ac1f112da0e442738055030e060c48f80f515a62d4c5b3807b06b616247ea40f5830e060c07a8adf17c601ec2c481f3122a07ba07ac76b030e060c1ad80f515ee003403b8acb01b62fdc71f87ed164103d63b585b3030e060c2c4833503e601ec3758fc10412244437b879523621adc12786250c4609c413e8af504a619143188ad90aba03d4831860315d22b8c23486829223015485c46eb86b60154602433586b6015419a44e780aa061c0c18bad178e2b6c5a6807b03e6139a1c8c05507222eb45e38b4d06b61a5e166812287232d7c5ea891f06b6015409141f183e201645ea41f1801216cc2a184470196016c00285b300aa004c0c3818107aa0e444888adb15a62bdc16385890d2e0fc43758acd166607c2488c5b3000a016c1ea839106920d0416b844901961dac0c08183030a248c5e38b4d02860b344884923888e032c2d980550ed6061c0c0891f1246162434b86eb03e2082404c8b151c7e2d7a491c91f00aa048c5b3491f858e0b245b3474b830e060c49e805f13790e463b58187030a0d741ad8bcb0fda0e4486b85510e3600f43a54911929a266c07189be921b00244b6484994222a3a006c00d12e91e4e00390708eff060c0c28a4d1386033c4ca476b80262ce2368d18503f61b421c7c183030a26142de838e840f061c0c1834906a619b4103474b830e06145598b05179e2e4c56f80a30372043c488471b869e0d4c0e5471180262c9423c8b628e0b3f8c5b4470180a214bc0088b9c8dd3115485e46b583660642351c35d0bef3eec0cd45f586b22ed22ccc1870306003403b43d1801e0f1c1e8455f96aa145e0a18ae2883b107428b8b9e891f1c7c3bf8792804b2e540128aae883b06cc0dc8b82831b06cc0c643cd8dd2400a06dc52f0706036a009c0131779048e80786b51fa1036e1e6841c8027036c009812317d90f460c3818500790e4e0c381831266270449f805d144906f626381bc870f08742cd41d186ba1d2a06dc0db002603240c08185020609c40dec1a50dee0d7402a8678834b093412884c504ba04261a7834906a60d045c782cb1689036e3728012804b0ebc5cf4013802606f4601826106920d3c134852b08c6036c0128109173206040c28387034a031c082810308d209c40e8876a834b06f4295801308c60d241a7826903490e1e5c083871571042649681090db90e1e1a7818306a606140ca81b3039225a2146c1b31f8d071622981c4837b009406d891f0012031c07887070db9054682386dc821306040c28189051a157408180f1208d009600980db070614940c0852b030a12445d0810904e2249c06380f108c605441f681bd06b20e4c60f8bd908e20dfc1cf83870e3e401c0124393837a282437b873b004906f61a4834f04d214ac23181a59092300a0a8c01301b60e0c0c281810a4a12440848927018e09c40c3809b02a22d645868c031412407c37b415181b60e0c0c281810a4a12440848927018e09c45d08013004a06940c3834902a22b9c03a41a58e7a1be412682c704c22d820a8c34f06920d4c1a082510dee1ae439d802516b2403c5504025888240542388457183d004e06d83830026031c4938013018e1eb40c081850026031c0818271125a16bc06d835d121a2e6438d8ab9170206cc02a8b3080271b740098025030a06040a881030a9246720a8c52f06a605440d2905d004a0a3400985490dba036c0c38181030614bc1a98341030a153c307826f234a06f4082821d073e17d433689930b320fb48e741a5830e060444a858f013105460388025051a1b741a983410aaa193c5c340ff95460ebc58740258026036c1c181a50312156438840138dba036c1c180ff124e14bc06d838302a20f2c36e80ff069e061c0c08353030a040c14683930396010c3518d49030e0614021802500a2004a1c9c181030a1b7407f8103020a17dc146852f01b60e0c0a883cb069e061c0c1834906a60d04823800705aa072c01e86a309d61fac45e880f0f96213400b8121154d054636e80ff03020614081828d030a060436e80ff020a11a408182710c1e153c2a285b101b60e0c2979047000e06f41e6871b02a240041638b46837b001c1a7818706a6061401e86010b05))) (q (q (ReplayFast.packedGroup 6 0x60c0c3866d06ba11e402781d1073e2bbc03d8025002614940348499001a14ac02d84cd219a19e436a8c2102464614084407b80b614ac1a486410a4a0d04012805b0cae004c03484990306050c09189cb0c422722038c00d0306061c3368ad3009201a45aa835d024e016e012805b00d22d54388835d001a060c0c3866d00f6131439c8b5880b7009402d84c50ed600340c181870cda01ec0c080710dfa434c4a2407180d22fb202dc00d0306061c336807b004a004c292806909321dac0c0813302b203fc02d80710a2e2002038c025002614940348499001a060c0c3866d00f604cc07f807100b71dac0ac8181030a0d748aa847901ea1cf44b184c50286034421e805a81ff00340c181870cda01ec012806917e60d7407f41338ed600340c181870cda01ec012806916122c741ae84790006131489c8b0c81ff2bd458e814301e901ee027833080e301a45aa855f01ea2c22034c025001a004c292807100d203fc51d40698aae06140068187014a0d3c1a981d300e20d040098025052614940d4807b00d203fe262849480e30d04012800d0a4a14bc1a986570aae10042c98a5120b901a603880690ed501ee20e8abf155606d455740718ed606040c2896a80d301a407380e5208901a63b58181030a25bc07089d880b700341a7818703060d241a983410cda2a82012c00d030e060c02d853b0a920154038802501e211248ed866d20fe2b8c5d88b7d17e22fdc2c4891f0da100960388025001a01a40078b9080e30d4c297800d00b6151c82e85490a76004c29286dd1322476c200849280d30094006805b0a8e0d3c1a981d30ee6152430e85390a6e1dac0c3818300aa01c422585ff06ea0dc4138866d040e4394034835d0cf20fc437b81f1072603fc0ac81a5169901c6012800d00b6151c1a7835303a60d2429585490c8614e429b8341090a110c03d82d500e204cc50e8b8e8267003402d85490a8e110c03d8539090a00941a7835303a60d2429586430c3a099c29b834105aa01c40998a1d184104ce12f876b071e4494561407b869e0d4c0e9834904ce060c0c28ab116e62ee42938bc080e300340c181870cda01c45be8bf116aa2b8c2c4839080e32b5c0de406997e22df45d88be9156e097c0dd8b1a804b015402d8537001a151c1a785490c3a14e40098341051e17fc2348353039614bc82e876b0a4a14ac1d084cd090a00945f88b7d17622e540ae8be8804b1dac0c3818506ba07444a2839f07da010c2cb8025041204cc37d405b801a004c1a7818703060d0402d828f0cda01a421d85b70aaa13142a181ef00e225042af407186a60d04038821d00260d0402a835d00061c8c1a7828f03de001c0068183030e19b40c0852f06a602641f8807b0b2e41741e8905702a20cda0f7c76b0302060c0c2880b0fb603843ff4151830e408402e87bf01b71f1c0cb87c280f70fb41e9837280d3004c1a7834100b60a3c36e8013069e0d241a983412076417c3f6912c80b706242ae906102a1015e2269024801b015c486800c80af015c03d8055001a1b9408e8bd500b60f5c1ac80690346410c5fd405780f6004c292800d0dca01a4249811d17aa1dac1a781830a560d040c2835903de068c230805705261bf46038281137226240688a6280af00345ea83590dca00144ba8ae50a5611840f7805b15ce0f5c1a781830692144c3aa8269180625cc28f845900ae26c203dc96d001901a64be8bd4801b01a403d805b17aa2b9c1ad83d70a5e14ac1f58793001a408c06d8aa70a3e115410b8b6116b22d742a285b313c1036e5ea805b00d201ec1eb8a6106b619bc82580db042e0e7c3b5810f081a0564144440d873e1dac0c38181030a03ac487846900360e6c87290450aa21c6a144c7ed00b62c3c2a883d30731036e02d83d700f62f54573852f0a560fac1ad800d00d21fb4811844d0cde412c83880050ed62a8c28f845502b203d45638ab901a216cc0758469089501a603d805b17aa2b9c1ad83d700261494297852b07d601443c9800d20e20014380828900d2036c811844d08aa116455c840d158d01a60028bd506b6016c1eb80130a4a2adc5be80692046113422a8be5081b16cc2258513093101ee027807b06630124569407b809e2b9c028800d20e21af43f6833080d32f5402d83d70ed6043c06d90a917e1016e3b5805b081a132c5a9807b03e6139c582804b0bea2b7c2cc84c507aa2de45598bcd07da479c1af86d500d241dc3c3821117b22f3c88d8b928beb01ec1a483531651139e206805b09ce1daa03dc40d00b6132c5a9876b00f6056458284e78fda22542628bcb07da40245e6407b881a061c0c1807b03e22b7a07ac0f50ed510363b5834906a6103402884e70bea056410181f08beb016c262805b0996139c206804506b60d3c1a4835306822a6c001873d0bea115421e45f58ed611a4239907f16a9139e206805b09961dac1a7834906a60d042738af90fda01242628b551ace2a6a273c05b098a139c8588b0c89cf0f54200876b09ce11cc8588b0889cf103402391d0881b016c4d484cb15a61dac1a7834906a60d04027840d159a1fb444a84c515c60fb43938aa0881b132c569835b069e0d241a9834113fa1cf42628987154107c60f881870302060c206899f00ba24ba206c1870302060c031806112390cd61ad800283e3061c0c0818313b6) (ReplayFast.packedGroup 6 0x214c3f9888302fa088c0cb8311019e2054036886d03160ba45b786e28adf185415f8007057a010401d84350a760ae4037838107960d3485b86be80df0d14037908b080101be003803b00de1006200889b0fe6033c40a44018ade1004404456f81a210043f2455f8a12040c24b4531858a13ec29844ed83120abc276454b83124702298c2c7059214be0b090ef0c9114ae27a84fb11fd149e2e082a70c11149618e8afe8a3f0b1c7344517856213b6193829089d322c41c288a889cf08dc10e44e382ea14fc1cd8ab50a0a0fe405244e1801206240828b030215133e2a08009096f13f422544af9bc2001c0f981fb00f2334a23fc53f08fe13fc1ce449583661a8a22ec189002a006400b8893108a15ec0e64449832642241b4441d831207340ba800700660aec0e580a5047a109403c440d831200540d981cd1089100606a80d30fb50fc600383df07aa10ac03b43e58a8214ec04782b722610f4629d853f085a10bc2be43b790ae21642b1884c874308f4300430391d60e1446a417589ba05d217dce8f04c23b020d8c9a3065a12240b8417589c20bec2a0853b0bb606c4760817503620984747417589c20bec26e889b0a8214ec2ed81b1000e05d4181905b095e0e52181c2fb1136150429d85db04d606c4003853b20b612c41ca417585f6001c26e889b0a8214ec2ed81b11122416c1ca84af096205d418143958f223a5c22c8eb286073a4c1638e3682531bb435c81288363138c17d81b106060e5426e889b076e080426f83a101a21f921dbc2fb072a137444d85410a7613842ed886103f6137c003853b070201f468b84591a690e8615d800700fa01dc11e80330c010e561c884e105f6150429d84dd0bb50e4e12e82631e650c0e17d880909c213742a0853b0bb60e420d8c4e103610906181824103fd0e4612e9186836313740d8438f800e0bdc100912f00ed0dce003807d1a11083e03b8200836306c417d85410a76176c13188a31012226c2de80d108ae116445087e5134e438c87082bf148218646008f4e83630dcc17d81b1108a200c06a885283630bec0d781b1071e083c45180d511e9083e0bd82fb099e1974179863b0f4614a4107839104ba09dc1628fee8723150429d85db1e6d0e3e17d85410a76176c404825d1e6d0dce17d837304c6228c40484dd0b760bec0c4889b0b7a034445087e521c2269c15f90e30c32290460091e486ef07ec67d437385f6150429d818909ba176c78143718072073217dc4df05f50d4e1bb819885f70bec1b9835310ca12cc1b88f3b059a12d4725437185920b1c25a8e7486cb0d9468782c719d10d9616682c919b10d4e1b982fb09c2001c1b8807d071e207447188c900c60d941ca84b706a50e3e1b982fb000e0dc403e8393117e0e3c1b28391059207ec747438f86e60e4c45f83711022133c12984e1011e16ec00382fb00fa0e3c25b8353024220c4853839500be1f3404881d510fd0e561638d08872712cc267808f0b76094c2708371000e0bec03e8373071e19141ca8393101a018c684824f0b121e5a1c9c4b5059a0d4a1c7c2f10a8218bc1c78157072618ec3d0836f072a0e8440f88cb00c60d921d0c2f10c42203403181471a12093c027854a872b0e4469c806310190e4e45f88e50c420e461b281fb1d890e3e004813f071e204445f88e5106218840908e74871f002409f82f106a618ec3cc87a50d820e3c40f87ff101a1884595438f8312018c1b28d0919f634e43db88cb105a15bc27d831b13e205921b9c2f509c213742a0853b2386023a1b8c54109c2137429d808f0ba60ae48f643659a720b2468443539c6207ec671405f80ba017c43442fb811e0bec27484ed06a50bee17d84dd0a8214ec8e143538402001c03b90f300f90c861908ac0869f3204654827f19210d262b08189004e297c5b581b915510d0615485650c150cde11980ae866313fc0524013820a004c08542db8de61cd450642d188e203c400286f30dee3edc39d8848852f13b4182906c85270a24635826118e90a2612e8263192909b621283c306f909a613891b0842f39ac1648e46840f0e941b241f1884e10cc4c841efa22612cc05241d3837224c2006c00d20d5074600691de837b00348ec41a5801a0a5a0d1c00d07c9061e0069114830b003422e4183801a2b520c0c00d21250546006903c827b00341db402f801a00ba099c00d05a1049e00686928213003433440ff801a14c207ac00d20e9029600682da80f700341364071801a14dc1ce84ff134a443c225406987ba0f5202dc00d23b20e5a02ac65b062a2812009c2b10235003600986e517fe00343b58473122500962a48a2e801b0154012805b1762009402d806900060032034c013023a0d7c0d1400d8e7a009402d8013023a068c80a802500b61dac009811d034611d45f9835f001a115c5f8854900d204ac5178b9480d3009402d825d16f9016e3f68469001a14bc1a983410aae10041ca90e70772087489e40258026047401281a3001a060c0c3866d131e4742012c025001a060c0c3866d0fda250c00986e500b500960068183030e19b43f68943030a029400986e50ed647444b68025161a2b94051810f099604f460582c9122d016e8e88bb4804b474455c401380b601a4012800d030e060c336801318462d8c5f98af506ba011c34b401380d22fb43b58071001a)) (q (ReplayFast.packedGroup 6 0x294215840c88ff1f7c42380090a1a141408182d910aa179c62d440d82820af4068806f068a0d3421281ff0817213c3df800700f221040308c3082831894068806f0c22185415e82b905660afc1a6840d081610ac21384290282190423f86410cda22a4459856704ba31ca35bc28104fa321a205c1750012029428685050206102c3f387dd0fea039c20d440b82ea0294282850d05b2106c35880170ade1f1c1e7840b01851ac60c486b118ad106e0c4841b069e1ac662781b518a1106e0c483190836374434bc1bb1bd9106e0d9841a881b05d40048189111e1f9434b80a50a1a14140818981113a179c6f88de1081a316a34bc42b084e10a432088930d62227a312c0d100de184430a82bd05720acc15f86250d6e10ac213842902821a5c3208893113e1ac444746b782ea0cc234bc0d1084e138c34b46b18ace0d3a34bc61500de0afc15982b9057a184406886250d2e0506068842508560afc0a087ee8d2f1844068853b084e001c212837d085601bc30a82b30c8211fc34b88a88c4b05d4003853b108e1f7c422885d01ea10ac21383f9084a1efc426837d0d6d157e22185da883706e413f8ebc863336440d981bb1da1034615f8345069a034420d8318894b006c3f5441b857a0afc06887df05721f942af87b902821fbc15987e700de184430a841b08ff1664336441b8316006c3f5842d08fe106a0a0c2bf057a1f7c15c87e50f720d141a68141063307fc3f0414187ae001c0f9818b00c201e467940d18abe01bc308861503120af41598345069a0c6406888470f7e05040fe88410c4a213c0308cfb1a1209fc69b4141857a03442af831900de185429f8141094a213a0a0c007068a0d341eb86b081a3034418c855f00de185400382b905660d141a6833d002e1f1c0a086250d6307fc03c46258a7e129621683cf08fe0e720a0c7c5031207f43e0818b1b22092450587c881a30c642af806f0c22185415e82b905660a641a281410b92034442280d381a6214a068c66d01a2166406988ae81a319b40ba8189111e1f1444c86bd1136105c1178c87094a0a04068811110121ac40aa8685160d05062a0853b0bb6189422d81410d7310b41ea462582ea3efc23045998b3209fc12e8c768b33062412e8c688633157c03786110c2a14fc15e82b905660e6418c858f0b3222a442686410d720d3c35f81b518d516662cc801d0beb00643df45998a7e0e6435c86bf0bea325c6468c8f0b3211c431288548d7f1af412e8c6f18ee31cc638827f08e228c416d46bd911e21141a7827f036a31da35cc53f0732062463c8c7d18d209748ea862589fa124218cc53f0732157c03786110c2a0af415c82b30632189434b88470f7e1ade00c8693069e097464583a519190d3e0c4834e8c4b062444788450c8218ec34986ab0c4a3202355c1b518f60e9463e46978c8218ec12e869398de42ac636431980de185415e82b9056622a442688930c820c6445e82490cdb166463543198572224c1a2833d05aa0b5c33685c9063119b60ba85410a76176c26484608cd32144426838510a9190600b801d0f9518ee2fa86230b31189613f8ca88b3306242cc4623a0e60ebc1d88f0c8beb31ac74483af1d19166663c81b51921163e003853b0f3915ee0908dc48adf211c00e88a88abf0f54218861502ea029428084310a1714fc84e447f82ea029429f857a88371fc43f380090a7e0e7408387f5079e1fac1c28eab1bae0a0474444118a1212421edc84701ca21521aac86b070a21ba18cc0d3119d0b6616c88b101c220da16cc0e301ca20aa059c80f102e0e14409406f8c2218542dd81750012001c0c482bd05720acc15f8299002a00ec0208435014a13bc03785c906320b641e5836106da116c2af810709fe0d5405988fd0ff6216c072849f099e04440cb86ab11161b047d6809100fe20f418981648167001c020803b068a0d34176841b01661fbc3f884d7082211fc31d83db0e561e7a23fc17500a207f40aa87e100c61f6a20dc175068a0d3447388dd09ae104431d879f0e560f6c02881fd02aa21bc0318816816705f400a818905320d141a680e5093e133c08886af0836135c26d884f1022065c48d887f01663eb220dc65d0e1a16b420d88db082a237a20dc411083623a21aac7e7115622dc45888ad02fa135c208865d05da127c385908d0c750b660ba8007008200ec21a80a508fe0b64230431982ea001c020803b086a029400a853f0532223c3f28845114615bc1e5835510f2163c1ce889d0a160c64452458f8a7e1414283859a86ab10d429f8fad012a0d542bdc507213915be32e87e502fa223c2778015001206241b683bb08b6225c2af84d7020e2274072849f02221abc267870d032e104420d88791132163c44f44cf9bd237c42388dea828305d405283cb08fe1182037c175057e001c15e8041007610d405286150a8214ec0c482b905660a641a2834d067a176c267806f070215bc0598fad0af605042cc85f5111e21e43d988451012065c0368ecb10c207640ea8fda8beb17d4310c0d30fcd17d62fa80d30fbe065c3f145f5831239e412e8eca8283001c0a090168b33001c020803b0a7e166443c880900da21840ea889105ae18a42d685948b33001c01d859901a61f7a2ccc18901a61f9c3ed87e3032e01b43f0818b08aa39f22bdc007007600540c488af1136) (q (ReplayFast.packedGroup 6 0xae415980f5111e0afc0378007057a11fa07ac05501ea01bc0ba853b0a7e0af415c82bf014a103c215842708521afc2c081bf05261f1444f81c10ace224a0e0c22f0312320436e819710f106fe32084a50f7103460c486b70cd9015602a827900de05d430b80a501a214fc329859281a30d3482e405580aa09e40378175000e0af415c82b3057e184c052845d01a206fc2ba804101b60a4c44740db81b629bc62d41bf84f206fa068c56100aa03d4037800703120af415c82b3057e0a64068888f115a0a140208575116608c420a81c10d1e1da42d140d181a209e40ba80a50c26015400382bd05660afc1a683cf008215d40dfc175037e029222ec0090206142408343cf801206240618c790d6e31440b6810281a309e40ba80a50c26015407a806f000e062415e82b905660afc01d80d118f20a1444786e30d6e3eb46bc8c5081a309e40ba80a501a2140c04d40db83121adc1418c9681a303d41598fad01b60acc07a8fad01a20afc15e80070076015403782b9079e223c43d8087188e30dc12f8c3a879f0a4c37140d1915a065c440405584f203d403781750a7e0afc00a80a500aa03443dc801b0fd60f3c2ba845d0a7e026c287859288bb14fc7d6859681a309e40ba80a500aa117400a80f500de14fc15982bf0c820f3c30985750bea005c3e38009020e1f4407280d10bce14043ec43cf8c2e0f3c176c48b0739015602a859d037f14fc280859280ab0d3413c80150186117407a806f031214fc15982bf00aa185c18c84a90bbe1af40df801d20ba234a0dfc07f0012001c1a2833d0fce1fdc124867f00e61ff428182d5062a40e43ee811d0f5e1b24102405589de0d3413c8015018601fc22e80f500de05d415982bf05320d142b084eb0fce1fc43fb867f0ffa196c18a85030fba05e432181ff0ff61f84176818b04520154296868f0f4a1b040df903905060592275c613069a09e400a80c308ba03d403782bd05660afc0be801d0a1a15d42b784eb01ca03844688509105d13ae33f88d9062a196c27784eb0a06027a275c07f02ea00240038299068a0d3404884eb0c8607fc0b288d710ce1b0417682290a5919fe287858d013d143600488b30cfe041c47c80e501a2179c280890488bb005413c80f500de05d429f82b905660afc1a687e508ba00743e288930186029425485610a1a15d444f450d89de22643f2888f0a7e167411884150cfe2274072859700fe024441485a3062627b40b244a98c2e38441e7427981ea0ae415f82790a1a1f9422e801d0f8a10d4449427984f20f6e21883d484f30afc15c82bd0d7e0f6c3f286e5112612a444c82b3111e103c07a806f05321f14371822f1f5a01fc36880af0c2e19b434886950be6177c3d286af0ede04443328279113e40e42c688a48dcb0afc15c82bd0d7e0f6c3f282b3111e103c07a806f001214fc21a84330f8a227c11786e30dba164c2b086170bda041c44e80e50d611b8e3e28899031221e404e8197010e30e236ecfad00fe274235fc007007610d4020450d8d720afc15982bd01ea14340378189068a0cf436886170632092435f46d18a7614fc2d385808d7f1afc00e8641117a10dc4c882d68d7f002400387eb00e6006c16b87b9086e264235ec7f1003a2332312c42f07a914363f3856f002e10d43e343bd8a7e169c2cb428598f2321412f8c68828314fc2d3859281eb01bc15e82b905660afc42282850c2e03d41de82bd01ea0a14037861702820afc3ef82b9108a0acc42381750012029428685750c4a19fe29f85f58a0e164a286c00708ff010414940f5850a0ae415e884500de14ec29f82b3057e03d421384290b02185a142c2bd02ea001c15f828508fe010421a80a50a0205d414282bf000e0af423f8041086a029415985410a7e13f4301447f82820ae415e884507b701bc1494285857a050415c884500de001c15f803b0525050615e82bf0fbe05f415c88450566211c14c8345067a050423f850d0bbe184c2fa843508661efc42b82330cc242042f683db0cfe212c124830b05c20a1233fc62d05ad17d63ef847f0a42211c2a08009000e14ec29f8399109a00643df843106fa188c124884b05aa0b5c316813b0992180c08184928a1b0af415f87df028211fc037853b0a7e185c35c8581109a10dc2fa43bd8a1a158429087df02fa211c004853f068a0cf41de85a70b2e126442b8a6d1f5a040c330843502ce1efc16a82330e06212c2cf8fea8a1b1584428840f0a7e215427885a70b2e215c5368fad086a01fc3df867f0e05050615c82bd108a0afc3ef82b3108e01bc0ba8009014a05042868625820e21541ed80d10bce140442e46159bea11c46fb450d80de050430b82bd057e0acc15c884501ea05d405284ef0fbe211c29f85090a0e208407083130a1a2134308c5750b2514364108851002a14ec29f839f0032104c2c087bf0dea01fc0b286c70e5e0fba0a0c2bf05660af40ba80a509de00543ef8847069a177c3098141091617b428483cf10ba2084426831501c200643df80c300fe44320a0c175014a150429f85010c0503d60ba80a50a8214fc07a90eb0fbe211c0ba8009014a03d4286850510ba040c16c88550bce03466fe8de104be3882037c175057a0afc06881410fbe01bc198847f8856109c3df840d80322132037c2bd057e050431280d100de18440ba82b308fe) (ReplayFast.packedGroup 6 0x1dca1d5c83710660eac41743b58a7e05d42a090550c060154317831d0176009c395839d01be177c47f883f121623bc27a81790cba0ed416a82f505f2229440f84db07562364216802f01aa23dc1b6845f0cea0f2a1d5c49b070a104c1d543b58cba05d439588ef098604dc09380a5103e236420784db09360e141d5c73f0e110e8e295831b0a5d0bee1c882fa834b239c41988ef0936305a013c53f20aa01542a0862f0c060c7400480bb020a009c60081a50b390bde2d3881c834b1504317853f0c060c7426482d5068e415400480550176041401781890cea072c0d289a685bb1f0c0428880834b001c0f890b51039009e29f90550a8218bc301831d00aa02ec0138009020a06240d2867505ba0bdc16a8347103a41742148437071f026c3b942f782ea001c26180a503e203ca16ec5410a761e4c2ed41a580aa1504317861d05ba34f40d28347103a15d4467889305f2035440741a580aa187403d85a903490b760ba8462834b015430e81750a7614fc16a807b098606940528581038f0f244d341a580aa18740e389a6804f001c29d839f06fa14fc82a80550a8218bc301831d071e177c0ba861f004e0bdc307863300f60b740d2881d05be01f433385a7074623ac017841906c6136422f8835182e23da013c0070a760e7c1be853f20aa01542a0862f0c060c741c78009017604140ba861f07561874319807b034a0b7c40e86670b4e23ac052802f09de117c25082dd02ea117c20c80550c3a158426c89a7002a009c1da841f0f46196c28e47a390ba23dc43b87a311491286250849b11e120760ba81890a7e45444c8821d0f5313fc1fe80a48c6714ec29f85a90b0208dc8a843ab8a7e415402a85410c5e180c18e80bb01be177c33a83aa871f45dc09b838e875716ec29f839f0736001c29d837d0a8218bc30f86330a561ea440e8f4507563d523d4c8e511c60c6c59587a90f5e4234364819902c2204408e883185f20b5240ec175103a414426c4633800e14ec1cf837d107a20dc41f8831093613cc5e9863285ef14fc82a85410c060154317831d0c3a16ec1cf839b0bbe001c0c4861f11ba01ec0e582dd034a0b7c17b807d11d613641d1881d10461ffc1428063074a34ba40ec41902f214ac60b863312150e8e29f839f07360e8c24d828510dd136626b84d9103923ae41888e5109e225c43481790a560c6c15182290f59237629f90550012150430180550c5e0c7405d8105000e0e7c0ba834705aa130c05285ab22a208e411b803f134d236e330865f120123360c487d9119a06ec0d98edc919b06243498c9c8d570cac18f862e8d271aac349488b911635ea464c31d05211ff6278908d0ff91c2e0ab846905b2039c3f3464789f6440c32346338cba106426b870b211a18ca3fec17f09361ff245fc4df114713f4052489588ea0a0c458488b9aa2284c6bb48839b8e048c665487f8f6632740da8c7a8ebb1d747ef486d858e097c4f98fde909309842e5482d8bde427a094c0a9059a04a23fdc567174d0ee629087fa80630d74018426d877209b2194c09b0652027240ac1bb072520063d5874108f919362f3864c8ffb108438544d5870a02146d244d38ffa200426984d5138920063fe89c309b62a323fec4d109ae13644e342ff8122424215cc2ff05711fee202909c8fe705d43f8c50101491fbe12281ca8fdb015430d47d98f661a4c1d883a71d491ece6368e99037239e23d6c65b15150afe15f861a8c9b0c5432647a383160e522e5ccf504ba342a15cc2b90b96099a1f3c31b0c910d4e1a982f2830312fc093400d830213f400883e700191e761318a1b036a44143bc479987ba0292374c3a50dd11c465cb91c52032109c388479786ba14d23cac3f300d1048e02381228abf16cc315855e8f273eac0d2434b869628a23bfc5370a7a1762176c55b05d91c9e213843501351b9602c8539074a1b9451443f787ee0f52136c54707360e6413685470e4d1a263448020838314ec0e0477d934e17fa37ec42b0df91dde337904b01d51dce4c8859b047646ba3b5cc41142630d22dcc5b90a9a150a3aac5030e96133404b84df07a91d2e2818b1e8e730b841248bc50dfe0b3a39bd1e503660e5219cc22905d20ce20a8c31f02a1069617a81a48e5713fc21280a48e4f141400646758a9e4372246c25d20f510f633a843c87ff12341ff83968e3709845888a988e2312fc0c2470d86760d1c10e44ad895a0292380c04b02b211cc39b46fd812a447a37dc23703920cf410e46f58c9e264484e85ab152d1bae483909b20cd1b962348ac506d11b8e39087170dbb280c35fca4f06cd1af6751825f1ed5121e24380708d2b02dc04d40718a7201c2347c32d236d13ae27984ea879f13cc1e740e9882603a2309c5c10c2500de2b28037068119fe15d81c885e7136c17981468c970c4c27c81648c830cac32b4617836617f613f8b3485671c0c2fe82b28c270a9c306459d93f2438a2b7c3570cad149e3d7864a8a1b0c340b144eb8bc21922272c5c90c3112a60418225015d1296251852688ff0afc08c445d81ee46da211c4e5085a02921e7c5e70c9103a627880e8866f19843be42bd8bda1862159c423066d0a16753827983f634820e0c0f1001503d6141847901d901be023918880ab015427f805502ea0af415982bf01ea1f9c0e0856f00dd070621380a480df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c29583a302c2232c36182650dfe229417082ce805b05440138009005a082c15f82d3058600242a0844b0a56062430f829505aa22e445883e70f5e1b2417a8205075611cc19891a91ddd0eae0c491a91df10bd630f818905aa0b0c0048541089614fc0ac82f51df236bc5ab838f84120c76204859a85eb013c161825123ce1bda15fc0090a8200b4225802702ea001c29d818904e2042c18e8e1f04fa0afc5098ee307020dfc21684bf01490afe013800904e2042c0c484cb1f9d082e0048151004e062410582710216132c7e78e1f041b039c16388c284171504004802d0896009c265820b06be147c3db420b8996054401381890c3e082c720820d239a08441d18dcd09c22232106c5410996009c004802d089639a40c48e4102a214ac29f861f1ac24254731820d0a1a1b243d783e711720a5427082578812027a106c8cb12320e8a105c2c720f900b60a8852b0a82002430f82bf04ae18bc105810b117222c41f387af0f621e9436488a70a621c2c07e888f05c20c6c32d8179058e081403f811705320aec7d68529041a00b2105c54104ae18bc15f844d02a2009c00481890c3e0a5406f84e1020a0ac414884e50612082c17a82c7061f232c43e82110c8d0bd60c48f04841714ac0bc81890746058447f888d1196242436286c10cbe1274829874108f6405439e86f9049a0b84153852d0c12082c12f8e8284af009c004825705a70eac085425785860afc0a8852b02f2009c0c4861f052a22e4458865b06360f9c3d787b10d920b5438580fd111e0bd410291a900fe06247418e4104aa095c1698529043e083410e887a85eb0afc0138189052a0544458870b01fa223c1da8027009e062414a87b508890b562958189052a22e41f387af0d920c6c6f883a302ca047403f821105aa21ea15fc151004e0024138810b057e23fc0738e1e857f113429585410312187c1f387ab20a60bd46f88de107460afc13985310c5e230c318886d1c421724463849d0c110bd60c480e101ce09f43fa8e8301fa097444e42bf8a560f9c3d786c9062606246f88de10746059408e807f04220afc16a825d10f10b560c4831f0e1a0b5215fc2f505aa0cf41324151804e062430f8837107e0c3c14a882b062a179c1e787ab0d5e0afc1c781510fba0b6424f829f022237c46f081b304ba208441482b523ad0546013883f061e0afc1c788370c3e062414a882b062a0f3c3d885e70cb603f441483c103120a54415829b167a37c46f082570a52082c0fa81af104a208c41082bb02a10f0641b8189052a20ac2f3827d076b0974741438f906e062414a882b0bce37f41988f2308e613141c742bf906e187c41f802703120c3c14a882b062a0f3c3d885e7057e20d432d85410012001c3178827076a0b643ee80fd10520b8414d824917863b5c7488529043e07d40d788231042090433f8033107208cc3de433182ea14fc4d2833107390ed60048007104e062414a882b1bfa092441485cf011d0c3e01385410012001c29f84e10216041441282b1069218bc41381d5104609042ca42bf857e0c3a1d5ca3506910e3e41b80090312042c41585e71e5a0c7677c827d1c250c3e41f8837004e1504004862f107a0c3c02a8349021620ac2f3831d0b76170c69e8828863b11342a0853b063a475c2ed434983122322187c83d089a20dc2a080090a7606242e9883b0b7a1784187831d0a4a042a18ecf3d03123c2414a8e2104fa20aa187c009031204143ee829505b2388215fc0090a8211342258837107e009c00381890c3e18ac413830f057e20ec2f084eb0f56414c2528829063a04143ee829505b2430c22b8e12863b11341f242bf907e0024003862b104e20dc013818900aa0afc2f3831d10550afe15c88290012001c31588270a8211342258837004e0d24085882b049237f479682d908e61f7479182bf078211fa1a4c009000e18ac4138055004e062418ec2950522138419d833f104a07fc0ea8822804f009c182c175048f13fc114c3f50149009e29f85410c06009c191859a806b0a5c40f402d90f2210c18282310452221c120885e804f009c315853f20aa01542a086030bbe062430f80bb01be00d4016852b0826091a182c87d23c2210a123c8cb103e0c144c8824103a2069643b818183aa2232016c53f20aa009c15c80550a82180c2ef8009000e187c4138837107e1ffc414830f09e60c14324807b0f4a00b4410823d046e24ac411402d843e196c18791e102fe0d2401687bd048e20e201ac53f0a82180c82a80550176009c315861f0bbe037c0c08009020a14fc82a85410c06062429f89a7006a0e3a0c0c18111fe20fc46588ef11b213d41868121070a126c0b0847d0e821b120c0c1a50756060445e831d105d0eae41b88c3063b04841d141818012001c24d8181104e20cc1878385100219220c0c49b07460f9c09087ab11821d041c2847c804f14fc82a80550a82180c2ef81750c3e18bc18e80bb01be009c39583b5026e06040d284190756235c47e883d11da126c1c2880107cd10663ff8817034a02cc40783e70936200209bc1371061069628881a487570ed40ba80270e56177c30f84db03020eac0d2c51509e613dc0d288d0875714fc82a85410c5e180c18e80550176009c0ba872b0302136c0bd83b50cb6037c2ef81890c3e0eac209c31b07ce1ebc364816500fe) (ReplayFast.packedGroup 6 0xb60a8827503aa004c29d81890a7e00b439382d51fea0ff42c6809b0afa02dc70c81b9039a0eda016c15104ea07540098189005a0cac10e8ff50b2208dc11c8de11be2352c08b8e19036a208442880850f7d00b6016815104ea14fc0ea89a5004e062417a82951bfa37847068df11a960b94026887b10fa209444483130542092416384f5093a125443c81610d8a03f435781110fc50bd6327801285cb06246f882111a950b86218837c85ab0264215809e85a7127424d88d482a3004c004815080d305d4003846121a201a213ac013001206242ef82750216145c0824275898a177c0c482950a7e07544d2802700260b0c13a882b05a60b5423882e1115a0b9404d80b5050a0b9e100886285cb06246a28211010a21ec3e3832b05c708e410e42e183120a542c8842b10f602641088d4485ab062416182951c120b544548385115a1644215887b013208446a342d590561c9c21a842705aa351a169c7b50a7e07544d282d3004d0b563e3808511590b4e44a847903c63c6a161c4cf05863bbc2398ef8858711d423c8ee684eb09fc141861483ab1fcc00941b983121ac40ea81b8840b1c2c16c87dc83ab06cc34b41b983121ac46e881b91bb5069629d85410bb2001c1bf8189034a0e543ec88ce834b14ec2a085d9000e0dfc0d28893102a0a4a0d2c53b0a82176431d88cd04ba226c450845908aa15a47c34027802600240138151821606241938105056204863278290822f14ec29f8583086624ea070c18901c206e40dd8d6281c306246b681b31af9009e009864f004e00b4461800903120a5445880e111f6045c0908249113a0b1c01d91ed027d048601680e111f6004c3138117118623f4173865d0662062414a88b1106e0c340bc8dfd1ba637946fa827502a2048440b81d5034a1b04296821f03ea29dc43741d5831201fc10888850656164410e823911ce02143e841a5809e062414a88b1106e192c4a241518996371208bc189052a045a070c02d00260694313860503120a5445888c30a8214ec47e80e1113a175412485bf02a1038641b8189052a22c407080fd0fe90696013802d118620dc00980090c4e06940ea91ed027e15ec40b41d591fa18142a0853b03aa22720d2c189052a22c446188370012092444e91ed027e205c090803b9b8609fc6e64027906e00b4461830d02f2004c2a080070a7614fc1a683450532015447d81a50fea009c44e82ad056a22c416c85ff10aa088410282e505c60b9c40b886f11fa07f40368241007615fc20d4221844608c4442858d11f10816255865f0a521b843c680150836158404785bb0c19009e0098189004e094c0d287f500aa23ec01688c30026150429d88b105b2092431388fd03ab175485241a580aa23ec01688c30026150429d81890a7e0ac415b88b10bfe2274124862711fa17542df8dfb02a33b541418f3c822f0b6487087f4805b18b400940278c9e0a52009c54100120624013802d0026045c47f8151052a22c413f82810bc623ec02a81a5113a0ae431782c31a7a17342258deb1ffe093a0d2c189052a22c4140827f040905460a8811711fe0c6c009852b004e002430f80df02160414158834903aa230a0c0c8cb0bc2231a08bc013005a009c0c081a503120a5415f820b0442179c169805502ea045c82887e7019e202a169c5e7057e082c02a91d7111d08860c48295057e082c02a8541001222e413f82810442229469e85cd08960cc426742218312081612e8dd0834b00b4013818903020a5415f820b0026150431782b9034a22e446582491149069601680270312060414a82bf0416150431782b90bce06942e490e103120a544578621111d069602a86188303004c01681510a56009c2a080090312187c06f84e1021604141588349052218bc184833b067e07fc0c081a5040a0ae40ea8890840b06940bc81d510fa219411082e916561eb43d782a30d92212c862860100661f220eac2c702c21b2429341a5834a232a0c0c2e103aa17840c088ca83ab231c0ea8888806b097459f4013804e00b401a820505a60024082810b05620d240c4829106760cfc16a847103fe0b8400480071d1e3ca40fd84c9005e342403a80bd00250b8643b85e110e50b562a0862f08e20024272844b1e510b4e2388479098a37da15fc5e10bca22e2105c9090bce22d2102c3311e3d00d60a8802d004e00240c4803509c2042c082888505620d2414888c306760cfc0ea81ff10dd00d647f8189052a22c42f188fb00aa00d40708df8806b045c3fa402d82a2009c004802d006a042c6fe820b01ce0cc47918205009e056415f8d8c859f10dc2c942bf82ea25141f683d5013612fc21880a4840b00d401680270012042c6fe82d902a2082c07387f50a56187c47f83e70f5e1b24102807f03123b5c10888851f5a045a105c02d004e002401a810b1bfa22c41058e4f09923cb423983311e45082e0138151005a00d4004810b1bfa082c30f88b911620474132880b0c560cc445b8f2309b611cc2378c171e5a103c017426582ea448a105c8b10a8218bc45383311e4611cc79684c91c9e048414b880a806b009c01681891dae05442a080090c3e0a5406f84e1020a0ac41a482910c5e0c24105811d061e048427080df03123b5c295803507ce1ebc364816504220a5c403420b8312002414a810505620a4419d83090692)) (q (ReplayFast.packedGroup 6 0x1f2c3e2838504923c7a03ec15100fa1f4c3dd87d70f9e1f2c330817b09b60664278849b167501f61598819120623a446984db033219743fe4027802600e419685a702c2062429f853b00fa109421683d10b2e160411b821d02ce009a03ec01300720cb42d38161000e01f40fb807b041f0c0410741f7846a08f41de84270da101f6009813100f9071e0e3843880fb004c01c81330b760cb4313807c8267169c29d853f0c3229b4338802d084e08dc2cb407d800e01f42d384c9023a004c0b085610a7e2694207861f02a204bc09981f710221eec133880483ef0d4c0cc805f0f3e281c3e94133823a169c2b0861f043e0ccc03d8133005a0c1c30c85cd09a618dc3cf87a10b3e0dbc11082f300be07dc3e0422190321c0c3dd41618a7e10ac11c80910b2d04be3eb88e304ce21d2079c30b0e7100e60c48013065a0a44004800702c243040838039086e10cc3f7803f023500e6004818900260cb414881612182041c85384c9023a186c29f89a5081e236c01c8239025e22cc48087d30542179424e80f30b2208747f888e9046e21c427888570442234c21688df0f1604c440c4221893a0e1400d8569076503ce30d8901031214fc2cb8887084e234c0798857032e15a478040f3884a237c00384270a760df4480852102ea15040c481cb083a08f47d580f30c7a21c444f88f300c217042e5412f8472186c0c482910a7e04bc45a87d5054e165c4448425084e09ec46a822110b208f40e542218466065c14e8220854f1f5400381890b2208747f8823710b209ec21688d5060600fc2b3801b194109ee43987d5000e238403c826780c20a1469b84711a5108e60c4853f08560b8c2cb412f8c3606241488541000e14ec29f812f0aca158c11c85e504ce0edc0e582371f56165c44990d10c7a0bea133c007031214fc213842d0b2e08747f88237108201e43df884f00c234da11cc189108e0dc4454412f8c36236c0c48291081e001c29d853f025e1f1c0bf87030ed2167c82982390b2e1094213837d115622a413382a70552223c4238fab0395099e24e81750c1a182c2dd845f115e13441b1851d08ee3d0a11cc49d031208743868ff1046e218c42382a9068218342dd8267111e062c75784711d4904be24e8189054217946db8f010c1608443c4859f0e06168c3e1821f043900e646d8009002643040838189116223ec47c82a1025e21540e681cb047a00e4019821f046e21bc7d588d10fa2221444e856302fe1c0c18882e9205d04be15088f9081e14fc2b282310b4604bc2cb8885084e10ac0cb88d10fa2088600d87fa825f1d9c84687710026429c1968189043a3fc411c886f0fa204bc461830b17c104be009861f0c5204bc47e86ad102d058630d818900260cb4148853f134a103c03f83fd0172072c03d82df03aa16340488161116223ec42a88f90fa20a84110856505ca05fc13d4161881e06240b082f5116a24043ea829d046205fc16e830f04f740cc159827b06310b7616e830f8ace1ae446a430984ee2c0216ec18905b90bd6207830f05ea22b418488e8861f0aa40c487c70fa617942b2823118223c042ee8f3485eb103c1ea842d05ea22a446983098bca0b9217ac22f070a00aa172c1890aca0b767808ebd03660aca0b0c40f0c3e211c42c885110ae1efc24e85e509e205fc16e842d109e0584313885a85bb21341db83851ee909d600a82b283ab0ff429f809d086e165a05cc3fd042a02e404e415191f21f4447e8703102e1d9c8468198805b169c29d81890a7e19c42be83c90391009e003853b031214fc2c081c921c200f2009c1890a7e004c01381d5134a09d40a8802d00aa0bd414a861b05ba438410242dd9c1a0c2416a8d4b05ca20941878429086e0b72187c1891be2378429d853f061a0fb4212842708562c2c25785810d9e1e0a186c53f0b2d0c26195859105a61ae436842d3831208dc0e486950439058626b8661165d02360468825010e1ef2046c08d010a1f0a08bc4290c49034602a818901a103f621b8055000e062401b86870fdd03462bb87ee806f001c21b8433007d00b6009864f02c200b40a882750a7e07544d280270026062414a8205006e0aec08c8015007200cc06880e711521f1c07e842909aa22b207ec8a9116a14ec0c4853f0afa22cc0e58563046e3c046db821110f50346169853b031214fc415883b105e0a84068857d1072158c1868f0081a3103c0c484290fde20cc2b08385076500de0c48295022e03f40688015061220ac41d82a1093a0c3c4128197044600dc78088390ad210cc417430f85420624195821d0b1a087c41c8565006e0c3613e8f34861300540c480e7116a1274184830d10f60cac10e85910b1a08e445688b30f8e159404282b2861b0054104830d05be02fe003853f0ca201ec2d580bf0b2e109c01f430d84460c5c154865f02f2103c33e85290d0a1e3425483410f8e10dc459430983120d341a282b71f5a0c22068c189052a03f408b8119069a0d1415b8fad01a2039c184c87b111e07fc431818b1d0608446b940d1831220ac41280d1032e3a0c0dd8f0082c300b40a8853f03aa26940138013000e14ec0c4872705aa3fd41fe82150b1a0a5404d857d040a02dc21880b5023207341be834503fe03f418480e7105e20cc0b088228613062445688a910c605861c282790fb103f642380e71041) (ReplayFast.packedGroup 6 0x2c40098101003205bc609802d0b921002016c055000e00f429d853f0c3a00b412083a10b0100b6003803d10ce2184016829282df004c0f885ed09c6131420840b18026142415c8c13099217b42718490803314240ba80a5081e0154003803d02fa0064449888f10121f14116829f00ba2a7c0584019800e00f41018019101e01743e540198a1205d405281f30066109421782e9054a05f417881c70032017417382ef0b32204c40c827704fe17b40b7881e8407001c01e8267027600640e3c0cf0f7504ee173825d185101860f88007007a04040e382dd054e0ad413d810103e2071c16e8007007a0a9c15a80610ff2206c06788a080c304040f88007007a187c08e82bf038e0b741538299056a06240e68561048a0d14101806105e205f432f82e505e61ee43f2822b01e604ec3f442f380321eec06787c485e31f9c40580cf111d0b9617782e7094e197c0be82e50f721f6c21080b085df062463481fb18550b9e63581fb18590b9613e827f0b410b76003803d02fa2164423884d0fbe1efc401865f0556006421080b104022102058c18905de08ac02e80b118560c2461641c783e2001c01e853b0a7e06b40df8583038e0b741728569101e1f2c02e820110cd0b963ea881b00ba080443942dd83e2001c01e853b0a7e06b42c181bf038e040463981fb05ce07c4003803d0a7614fc0d68583037e04042a09117069d0afe0f882b78312001c01e853b0a7e15f40e68201056e21343ef88410f7e0edc401801900ba30ba15bc53b0a7e15f4003803d037e053465341c78312071a0f8c01302ea042428486b901490406009850902ea06240808295056e07c405242b78026040428481752092029410584c50925082e29f83fb0731006e0d2820b1089004e0ba801b00260292154c0351e42098c74442a78a76062429f8601039a09142be422d802a007400c88450f8a090c300420b8312073404780070a760dfc149820b006a0a9c467822d10a50a9e0c483950e6e0e4c1d7884c82fb05fc0be87b88027140c009422184420a760df87bf081a1f7a13dc7eb1126099e067880e845b062400e87d9102a1f92110c53b0a7e160c14988a1108a224c448866d0ad20b1c631420b8312188c18c884c83ef05d405241cf9092172c1318cec838f30ac5348c288037045c00d417b88520f5202fc33b229900ce02f803310d10586098906c8037006c29f83f50b2505460a8820b11f5054615f88ff0bc622c20a6c14d1202159c46a414d8aca15a4469412f8aca3032055c35510cd01864028861019e1f82019c05f0066201202fc06100ba017a030c7bb00c2204200dc64f0035017e3e6803380be018c3e0402d8f8200643f040278312090c01981c88037045c009832d00fa00b40138055069a14fc4d28175000e14ec0c4801b015601fc853821d0992165c21284270afa0df4056845f007e216404781a48157009c02a801b068a0d3405581ff10e502ae0138055003624040558013065a01f401588e1029a10b41e8870311aa02b433283b680570184864401b815605fc013805511b6004c196807d068a0d342078175000e00ac3b7859f0be6006c1eb816100fe0ff40e3812f093a132431381ff00f2054c26c81ce825f009c055802b0ede17cc00d816100fe071c00983fd07ae167c02a88db065a01f40168345069a14fc4d2840f000e05ec097805100f2161c0f98150825f0f5c0bf817503fa190c09784d7039f1474278886b11d201842c341c7868a0d3447c858700a201840fe886e82f705d424e84a308c623c20b0c01b07ae00ac3b4905300260cb403e802d004e01541a6853f134a05d4003853b0312429c10e84c90b2e109c2be837d015a117c01f808f02c2069424e885482c314ec29f857d011e069442283b70c26214a00dc02b0156009c009832d00fa0d141a6814d003607fc434401b8ede17cc3b2872d00aa103c29f8425085a0f442cb8fad00fe006c056819910a902b6003818902c1006e1a2834d045e02b40578051003607f4433414d8ece42343b785f30156004c196807d005a009c1a2853f134a103c30f822b029a109421685971f5a01fc056805100ba05ea0ccc85101d221320bdc013050a28ac059414d83e605d400380790c86238c3568a2b102100ae055802b039e23e2015c0ab00260cb403e8027068a0d340a6802b03fe21c44348703085a158c433402b881e08ac1168055081e001c0c4853f11be109421683d10b2e23a44698fad070a01fc015885702c30aec01e81cc829b02ac0138013065a01f40168345069a103c00381890c3e0f5c0b081f3045601840a680790f3e1a1405681cf19f601fc108821d110d05860e78151868a0d340ff8870829b0f5c0ba800703e6018403c8643039e33cc48181f909ae18e2055c02700260cb403e802d068a0d3430f80ab03fe1f02055c0550faa1f4c1a2840f02ea02ac32187d681570bc41168767211a18d42df808f0f8901f621b816080731f443e087cf0f960e14142402d8c4e009c02a852100260cb42a080090a7617542e982ad056e05342648068804f1484009832d0012062430f82910072169c0b081330b76009c853814d00fe0ff405c807b005a18fc0e385610a7e269420781750a76062421685810392005403e814f05fa0be40288151056602ac47c88e911a61a4439680e882a31f443e387cf0f92))) (q (q (ReplayFast.packedGroup 6 0xd640048ecb0502144c771401d8e6a412c239810f01da03ac18981790e7a0d7c0018fb714461ccc34e80f106b20e2c07a827d071a0ea400e84f900be094c06b811f02c61b04045405f82f21cf41ac835f00be1c2436089b702c5017e5e88bdf21da2f6a016c7352096043c07680eb062605e47db87330d3a03c406c8d9d023e0a6c02f838b04fa0e341d683a9003a13e40b1802d0d820514045cbaf0e11017e0048ecb04c20a0477083571dc5008639a8fb7004244fa016c7330d3a1cd47d7904b0d16043c06c8d9d239603ac17581630d861b0481a81470a3214b40db819b044a007a00ecfaf2096022404580eb003a066a010c73d06be000c239873520961a2c08780ed01d613e4044802d07de0ea420b8020805b0c4c399869d0e6a3edc07880050e62057c0b1811f01b211344c5401b83f214a2006c121001a0f52009c82310d602143e0400d801a02fc009400d802605d445181210d72062409085211322006c03f800d02063eb429f85930ca20a44056801300120e6401b8130803702b402f801302ea001c29d853f0036042428280a5085610a42128079007e16041be83f907fa0384016401b80260f5400d80bf885e22fa00dc3d507ae02b400d800d002611a40ba853b0a7e02fc4c88593014a19442168431073200dc2c0807709221fb42c7813b1886367c3758d9281c335bc0fd8cc2805b06244208867005a038434941218026034e0ba80d2820714fc2cb8437010502b60098175015a034e282822881630b1c7d940ad815a00340098175114614fc2c9859b02ea062409981411f5a1fba056c00d002605d400481890a0e194432784ed014a02b411b8591043a0b4c393820b0576040c24c40ad82ea004c28380a5031214fc0588597077a10cc21b80ad0fdd02c60ba80130a0e08a2047ccb904ba32ea00dc01302ea14fc00d80b101a6141c04780a5048a0fd42cb40b18036003411b80b1011f006c006801302ea141c328864f011e0292069c01b001a02c606980b102ea14fc052813302de0624090413387fa0b3c03b4121863e139a069c0b10036003400981750312029409b833b068e0d1404782f70395023e2a581750012062404782bb0206034c2718498811f062409981ca8037023c00d40d3821202f40528499013610cc10e908e803702c4009801b02ea042402f800d014a02f4216843305f620a443087c5113e226444b80850055006e0ba801b02c102fe28285f4803702fc1a6833f003600340048521006e477406940bf82ea02fc090833b068a02c4052811b006f001c01f8037016e08e2090c175024201ec0b086510a7e04dc18f816f8b2a10a42cd4121803602fc090801309c6003430f833d00aa044c0b78173098a124209bc175026d05ce29d853f0b06037c27181750312141428384830b36118c0d2821d108e208442c885d00fe0c542f186468243004c271812100aa05bc058849882df150429f9116817f006c05f8009001a040c090c0b101a7004c0ba85410a7e138c05284990da2193c83440bf80aa0b0200dc013000e14ec29f8a830b06138c05f833b0ca20c8c2ca859b085206f434c840100822ab4264801a817f004c0ba80bf0886118a05fc00700261a64020853b0a7e2a0c2c180bf108a034c3ef40bf80261a6427181750312069420084c9052e41b405f8345024104de2a09194818713ec0b240bd886a029202fc20100be030c05e816e8187080402f80c30dfa04dc05a816f82ea058605880a48187080402f80c3001a004c0a7c17505aa027c28280a4818701b411f83f1018504ee0a683b6826f15040c4853f1fe21aac32882410b2501de3d4809a80bf08040ba80070162029402f842f22562a0202fc1750162029400681890a7e017c03b842501363fc42cb40bf8a8204dc3174077801a0804058800700ee0c040ff8235047a0d3402f8175014a004c00481890a7e165c2ca915107f202fc1488131a3ba1262080c14d005902c627e8012811b0d3408d4083811a20cc3e78083110100b60708c42801b132c00980b1005a003429f82ff214e166a058c00d002614240ba842b0149024e22b84591e1d01a60c482e280c314fc2cd402d801a024c009850902ea0f6c052400d802607c400680f921b2001c01f8114803317b424c400d801a006417e817502c1003600c813100320a5c00c81f1000e00f4009850902ea150429d8189026200b4052800d0baa0154132862f214e17b405c861b03921b42006c131002605d4003853b029e119c006837c805b001c01e801302ea150429d81890bb641b48918347068a18bc0e482bd04410066003801900ee004c28481a2803301840f88007007a00b429d853f00320ae415b85831f562a5c0bd905c8033004c284801900c20c840f88007007a00b42a0862f214e01a40ba80a50b1a0752034c53b0a7e160415b85ed132d018620080b100c2001c0f8803d0a76062429f8069056e015432c861c80d3004c2848175014a02c4030800703e200f42a0853b031214fc15b80550b9207242c0861b0bda18bc2af80688163004c2848175022e0292030c0190026142419f817302ea02e4052402d83120ad47d581c8803307c4003803d020206240308055016200643f387b90fb61f9414d82eb005a017409d81bf0fbe03440e481cd046e1fdc2b087e306222f22016c01904021f8200cc1f100c2) (ReplayFast.packedGroup 6 0x132c5cb8537050e295415242b78916029215ac3c501490aae002805906fd06961ad835f06ba0692153c54900221c42152c329018a2bac19f8aba85470f843cc429b836a17f214bcc1506f10a4e26f90b6850f0ffc3cc423d90fe1ecc11e81bb1db909ee1af901084ef40142d281d713dd09b61f583d484cf3bd47948e670cee3e3a132c5891f21095632b8386849712e425642459cb60b341648e4284830b24516423f809a013c6a7423d83661eca110cc7f1426317a088c2ab022106861bf81a106f9081e11b8fa8825334fc51990ac814f42c420484df0f36027c0b684cc81030a0c23c848f145100be6848081014e1bc47f1802f00b214ec0948cf31a2e097c2a381911a5e06ec8158c308253029c37c86f706b619e4017804f19c6131c7ec8d28814f45c4017c23d005e34d2040c2c70592338c2658d3880e316247d9402f805e30c4094824519e500be0178d09014e34842dd80f119e60974038808119f606d436c827f0d76333c69b839f21f9020603882711a12029c6908cf30a6e08840d48081035a081c69440719a1233cc12e802f014e34842dd80f100b214dc58d91a7049a34a437986f700e21dec38b8469090a0da45398d3684433424679825d005e029c690853704e20a040d48d37035a435435d86d5073e46ac1cd84851a5100be68480a71a4233cc2dd80f106b6016422a825d1a52020403886d9090a33ec69b8221050200bc5db85891a7108861df83f31fed029e67985bb01e2016429c83a5048234a40538469089611341b487130e323edc36b86f9047e33ec1108d08814f16ec07883a5014e11341a540a799e6029c122c25d1a11029e2dd82411a52091467d80a701e233cc29b8191035a06a41388a290e3e3f5c1268d08814f16ec07883a5014d09162dd80f119e64474684827d04fe333c6008d36848316ec07886e9048233ec235847108aa16ec0788cf3036a0e945768d6506d229fc38982e91f5e1c946848b75033a15b42b5825506220cdc8298608848316ec0788cf31ae2333c1d285371a1209042388d37219e06b422a825d0d7509062dd86e901e108fe67985bb01e234240da86e522ce1c62094ccf30b7604a211eca871a6904a607881290d9e1a2c7db81bb00b214e4850824b089a1154694844b08d2288c040cccf0102348211cc2c9079908d668390ff22d61b7a0acc471227103be0ac847301dd08b61ad8dca84570034383420b874e2eea0e1c5c506160a840e14207a1aa1b5c5444043821a010a078c0f10416016429d820702b6464a103ceb922ba0d6c1038ce4844b07ec5eb40f1845a39841158e3b044a457429b80f1151245ea078d15d06b60164263808100e246045fc846901e108ae11287190e4608ac8ae422d844a1c64391915d0a6e425471d822b874e1b72112ceb922ba0d6c36b8be7044a463c115820b148e06cc0cd81d7000508ae02c853b02b6464c024833522b9089688486f90dae3ae4110c5370919082e6568545194d081e12e910882e3142407c817084070b246c441f9809a08442fb41f180923f220c1c059030507be07f8b9683cf016480c8b9709ba101c05241c780b20014176905b014906fe35480ed85b603b2078c1590096043c3bb405980b203c40c38ea680b3061c07880591e3d06de027804919b905763038475050217a452b405980b206dc2a480f1030e3de202cc059038e06fc0da90d50257416436a405983de06dc2a381bf00b2097c0ae8f85019603247368e170256012c0f3415d82ba01660db85490a8e01640f841ef836e15242a3805906be06fc0f781f19f323e3406486d91c3907be1af81c702bb05740da8dc921aa3f948b941c7836e151c07881871ee106fe0e381be800300040e4875a83cf06dc2a380f11ee246d46d941c983ce077c21f41c7830e09740788537038e07242c48ff30a46397c0658f6906be1d6a0e4c0f11ef9071e0db854701e214dc0e38f7b0c9e1e3c10c8da1009a3f4c299835f0a46171a0e3c53704ba06dc2a480f11ef23fcc3bc85471ee2286c22b8f690196397c291804f0a663f4a0dfc0f1030e3baa0dece57018e380a0dbc05901e206c60c38f4482e706d40b941a5830e3d020bdc045205905ce7e290d482df1dd48cf4161830e3a520afc1871e19055e0c38e528133055c04c4147a05a1a7c6ce414586b237220a0c25f025104de1928b4082630e941038ac9071504a60dd819081d70a7c143403b81d600ea090c04f0251047e2aa86f482130a8c19c410388ae1c6a02dc40300b503d606f87a681d7037c8a740d78a1e06c2061c4bf03dd02b618d80c2811f0c9422e408b80224712044c4df0e550206064848680bf156c708405386b6043c344402d86be10f2010c55104d9007e002809f0136007c1708aea803b1cd48258473003a055c08780ea803f1c9c578401d80420074016873d06be000c39a84730e661a74825868b01e2001408780ed01d609c43a4839f06fe017c22680d91b3a15640d481ad003e028404080530136023a02fc0f1000a4712016c7351f6e4402010c7351f6e440400e873d06be000c39a8fb708e6288c825868b06b2043c07680eb004200b4044913e805b0d646ca402184e2026c050801f035a06a42a9855d1eb20a04788401d80421cf41af80030e6a3edc2398a2320960d6421d810f01da00b4226845108ae113c00e8edd23ca)) (q (ReplayFast.packedGroup 6 0x191432d805d10fa086c00d88c70bf2283c413817909f60c6c81b87ab0f5e1e9482986c9015a037c147829905620ab429680731122096c861401b80260034135805d10fa086c02085df00fe002400380550be202ec46180df09e6006c0b688270636443200dc645002605d429f801b0f520f54176824a80bb1914009853f071d0106009800d0a7e01044d1831d02ea0174052800d0082268c009809705e501762818041801a09ac02088cb00ba1404320405d84ae004a020c01304ae0024006826b000e209c009807f0312010402e88a7052a037c05686c50d5e1b2418d865b02f20c8c27082150522152c07d834500aa0ab44258073118e224425581110212033c00b8865101a1f2403681fc80bb00341358645002605d429f85e7118604cc4514041834a0024006826b000e209c18d84fb002601fc0698189206e1ebc36480ad02c6037c14a88a704fa0834785804f0b1246e40a7403b83120a542a0853f0d1e0c942fc8055051d00e6004800700e6230c0718826802700e41148012803705d400d80a480731014009401b801a05d429084cc80270f5400d800d0a7e004c45f81f7073a12e4280850305aa00e4030859a8073034c006826b0a8200240c4853f0c06042c0208039116200ec10688368073034c0068473058e085a009c3d50036004c0068175031214fc29083df085e10c421684cd04020d941cc82d5061a1c347d6874b0b26054c320832b05a600dc08c8489007202cc02e80aa8037003413588c107aa006c43e8071010607dc1ef806905ed020e00d853f0a02166a034c1f30a7e0e741ea83df086210b4034803880e322fc1ef843104021f244328069810e038200dc3d5001a09ac46081890a7e1c3452e886500d2164c05f801a80d30024006826b000e1d2c4138501065601a43e481a3010a038200dc00d04d6230c00480070e96209c0bc81890e1a297443280d30a8214fc46580610cb60c6c45386030216039c2f3864d1be237843d881f504e6006a030c1890a7e1c347d681d10b25010606982c701a600341648dce8027034c006826b02ea150400481890a7e049c26691270a02140c1ce810500c2180c00982c3118622c4163803a80270184009800d024e449c0048175099a140c08280d301b60102030c00d024e449c0048175099a140c082853f0a02062486591af0b3501060d2853f001a449c0ba84cd0a02034c2a0818900c208243868fad0b2608ec0e882f50c0605446e68d4b1c46012c1638070802700340938175099a14fc280859307aa001c020803d02ea003409384cd0a42004c12180c107c606b489380090a06041429f839d0a0215040c4850b0aee17e42cd82950412054404181b11dc63be45098e40836300240828189052a034c06d8dcd1c1a012c35140db85b209f410289888107034c0c4888b1b32383c6a54041802600340938175099a14fc28081890df6166a009c00d024e05d4266850107aa001c020801303620182009c007008200340939127001205d42668503020a14fc1ce85010a760a7412385830b020154110827b0116080400980e1015630fa009c2010a7e0e742a081890106004c38681d1050a0bbc30180db0399088629f839d001a09ac2a081890ed60884041870d03a2180c06d88a7039a0b52123c00d024e05d412384cc84f7034c0068189048a326463d8c551232326a123c5010a7e0ee2093c3d5001a09ac0ba80070a76062429f84b9014a0a8c093842f08620e6401e82470b020a74174827b048a08f4425427b84f6328a174c00d04d60bac45e427b874a329a123c007007a062415c86fb0779073627488ac81a705d429f80d304120c141ea85970b3610bc3f841818a7614fc2be8007031200f40e6813b053a3242069c00d04d60bac0c084fd01a60f540d182e881a7034c0c0c175048e003413582eb05f20604198853f07aa09ec21682fb0c220f2a17dc3e305d308044328e8f058307ec684427b85d6003413588c107aa230c19882e90a82002445e83851c8a16244ff86ed0e2e1cec160844b04f63c6a160c3d7089a40541b58f1b05823c3217cc331001a09ac17588c310fa05d42a080090a02164426683d51182112c21188bd03460e1414282f7840221920c0c00d04d60bac461887d02ea1504004853b0a7e231c0c085010b22163426683d5073a2304462844b084622f42be83850ac63c720c0c00d04d60bac46182e902ea150429f85f90302393c4ff86e70dda3ebc38b824703123b5c74888c30a7e0f541ce88c107ae3c8c1c2819b16ea22f41b381b31e6a3c5c64b836d14810bd62ba85ac845305d411442f38a7e0bc61ea82ed885e164a175c00d05990ba60068f3a85cf12e40d142e5875e1b6c5fe42cd859a0b241638e74859b3cec1668e4a85c706947e442e1801a079a16ec5b7096e12b20f3c1e71ff10afe002805906f906960c382bf034a0b6e1ea83f504950b3e13f8680841f00342dc41ff83f60482062c20f03fd00a6121843100d600a406241b18862447a0d2c1b1085a092c0d241b186b60d7416781b107a60e5c7a241a5834a0b3e0c382ce827b04f41cb42d585aa0b1c1668f2485ab39141648e64859f0afc160c3dd04950afe1af835d1ed104860a18120857b143c2b741b1857a0d6c1ae81b0857b0f7445f42bb83063fe215cc18903990a1e3ca8403212a42dc365805b09fa) (q (ReplayFast.packedGroup 6 0x3ee0d28fb281f306947ee40f7800e40aa074c1a51f79039e0d2867681cb001c6f140e3834a111206dc00706ad035e0d2893481a7001c7e540d1800e411a067c1a5150903160d28fc28183069467240bf834a43ea05ec1a5136d02ee003871c8173001c60e40b3834a4072057c00720f102b60038a588157001c1ec409b834a19ba04bc1a50cd502560d28fd081230694816408f834a1d6a046c1a51fcd021e0d285a4810b069429a4083834a1d4a001c1a5000501f6003826e80f706943664079834a0492039c0071ff1002e003800a80e306947fd406d800e150a034c47123a101860d2828c80bb069433c4055834a3f82028c1a5059201347ee404182ee1cca006c5af001900fe0d2875b0b4a2d2436b870f089a35040c8403d834a459201cc471120d00de0d281e280670e9c86d400d800e0032015c1a51369009e0038512803306945db4013834a2e2a006c54513c100260ad8007806600e41828625060a14fc2cb8007057208dc300805500720c141e883d4800f0c1401c83db00120454003800d0a7e0c142cb800900721484890829d085a0142006c189000e00240068c451926316465782411905001e01c8305000e0f54216829d060a14fc2c980270012003429d81890b0206e43368013195622ec64040138a7e0c141cc800900721484006814d0026006441687f71166039447c40138a7e0c141cc800900721484006814d0ace006441687eb115203944684007807202e403f83050a7e164c0048521081e215c3df823300260acc05786910e5a001c21683990276066400c8854800f001c20540138f7e215c01c829d085a213c0158013000f001c0624033801200e40038041085a10c48a4803c804f082401c83050a7e045c2cb4009860a00e43128008802f07ec2b84009860a00241ea40138fc21f0400b884080130c1400680390a4214fc2c98597004e004c00480070a7606242168431071200f437d8581053a00dc0838271105a04ec0c08033190232ac2c48238806f069401c8431004e10b41828013071214fc2cb8189000e00f437d829d0a7616042c9800d0a4219042f6813b0302310c64089f11955009e01c8305000e14fc013803702260104216842f086200fc2c9859706560b4a028c305002600340048007031214fc2c985970e1a0cac16b8ff1027e01e448d403780720c14312803680830c141ea403780720c14009803707b60e2201bc3050a7e165c7d6811a806704ec182853f073a04043348d9e804f009c04680270a7e03e407b85410efa004c0b38040804f03e4009816901ee059c013853f00720c141784027860a14fc01c8521001a05d42a080070312052407e807d0b2e1c3410e8ff1046e00dc21683c500f20554019802680830c14009800d031214fc0b5816904a900e60ba8039014900ee164900c807313040094027834a0804006837319e634e468b825d0b1208b43ad401b83f61a02009c2eb002605d402080270ca601a402080270caa194c006826b0036004c03f81750a8216442c68215118a00e40a480550076024405287c900ba212c02885670d7222f2028c0d3001a09ac00d88a70026085402080270caa194c2a080390292015403d82df0b1a2314330803b00c202443e4817f00fe017442587030ede1dc42f98bef0b0e01440fd82f680bb06240e586010ac209d201dc00d04d6009c2c888c10072230c27880410ca6006c453801300fe05d40048007104e0c4c07381650d8e1cbc0748071117900e6006826b004e1644460858d118a105402086530036229c2ef801300fe05d400480070bda231c1508039104e026c27c80bd117a40a48cc878080730034013859101ae449a013c00d04d6006c45380410bbe004c2a08009000e14fc46586030bf6196c02e831500aa21f410a821b00f60b7c013809102e2025c3e480731182164c81c80d1109605f414f87b1045e14a2013c00d04d6232c02e887d00361504020853f0c06004c0ba8077026602540528481224d006e02085df002601fc069800d04d600240038189004e0cbc00d88c700722d6c50788cb104e017427d887d206e086c3d587af20a61b2405680df051e0ac4156807311220984861401b8082003413585ef0036232a01cc0270082003413585410a7e18142fc80390b22162c43e8227118900e6020853f0a8218142fc8655004e004c006826b031200e401d828f013e0abc2c6884b0462231201cc00d04d62304020853f0a8218142fc86531186127401385df002601fc0ba80df051600e445e806d00c201c639380a480db087c0c4853f10fa165c111884b0af2072a030c013001a09ac2c68091118a08cc3e440278082177c006826b0012001c03088cb0bde231c013808f0d1e01cc145806d0b22163446088c5082a30342b08565040e212a036c0410ca6004c0ba8068807313c41c280e90e8611f2013c00d04d6010403088cb0bde231c5ad88c3093a004c32a865302ea002401c80bb020a009c034c1d50149009e02085df0026003413585910b1a230404d88c5004e105442583410aca302201cc009001a09ac00388270082018446585ef118e197c5ad88c30bbe004c03f80d305320ac415682af00e600e4448884b00d20c5c43e85910b1a23044628415025d01a627a817902ca1b0412c852c80c301042ef801300fe034c006826b0a82002400381890a7e) (ReplayFast.packedGroup 6 0x4640e4811282d307ec02480971fc6462c7248c6304ba0632091c54701ca048c66c8c270c2e339a091c54701ca0124607913908e239ca07ec049181e025c391873d1fc606448c580fd045639ba074c0e901e604ac0568e5e81e7132c07480ad01e6336c8058cdd08aa26ec673812319c20e940da916114fe2f9c60781d716e903ce056804901e60244803898681e7012402e86d52316461472a80b91cb103a626580ad01d232dc026811500ba06d436f8ce1147a00bc0728ce704fe3362074c4cb01e602b40fd804901d2017436a918b1ab602e40b48d5e81e7132c07941638a8e0392079c0ad1aa6012402e86ed0dbe07ec30f8211022a28f40f481af01e6030209fc0c701ed03a602481fb01d2084436f86ed033e07a412480c481cf012465b40ad815a000c02782c701ce02f402e86f704a209c489c90f11d85008e1f1802281a3156c068411f808e012c65c40d9881244da061c79701771cec2388440815b000c7474095874e17ac52791ce80cf019c1ea84bf0345019e25987a880630fb4018404380222e5c868813e80470ad404582bf08d9005e88990988007030c02180030046013c00b84c51a0a04646934017809e151c072805d098a1bdc6828a7d1a59000e02180170006019c00180230086151c072804f017a479c0ac86f7148a3432033c0bd02b202b469b4043808e005c04a868d03f6019a011c023008602ec2628d128177005c0118043000602f426287191a0a02fc0738a791a5634b40138d268087008c5098d0101ce074468d40238046010a032c3a7148e1b8c36a4043808e017437b86ed0daa13140fd918b14d601940218f2680cb0b1c0e64043817205fa011c047002e000c0ca91e70daa010c0118065047a29aa032c047181e05640fd8125191602fc03240238086011c607815923ce1b540118fd900ca462c65480ada162102408f40658ac202ec07880e48087011c607815923ce1b54021806502c6462c78880bf22ba08aa032c047181e05648f386d50ac24614056915d01c9010e0238c0f0e32011c048869f012a1a348f386d503f629ac0d6814308aa01941b480d901420e7c0214067a1be019a011c09b0d1606cc1d38125004617aa0b1d18b1eb102ee05c8cb0815b461405c8f60802f02b402780bb002e06240b18cc1023232ea0b1c04f00ba1b548c58d87037202fc0b18db48313013c6c981b71979005e05d804f0006005c0c481d10361005e108801703f603a437681e9058e3cc20e8c02f045506c611a8d30832347245198a8e817702b405d81910a8e039405c8d8901ce02fc6df41919b02039c05f8d99004e365a05dc0bb032206c42a380e5098a34b48de8d048363013c08581fb0a8e084407480950dda1a340f482c703621a6c1078c8e83630f5c03341918176151c07281911a1246f469b41918006084402780bb03f603a437681e9058e151c072817d80d23ce205dc04f015a02ec68091bd1a36048e01780e4817708440fd80e90dda07a41638f12815b02b409180bb098a013c0c880bf00ba1b5436f81b11b52462c65f4123815a013c05d802701ca13140be805d024505f66c280bf1b59048e36f813d017e3ca205dc4c5015a065408e8122815b013c8f386d50dda1bdc056817d03a206d405d41d19b0e33041638a6b03f60736128819703d106e66c380e71b6d05f6001804f181e1cf48f386df02fa28f4138903b08d21d3c0d8c13d045505f6056804f23ce1bb436f837b042206d40be91bd1e6105f679a8d31058e07ec0f440ad82fa15340568d89034b02fc6dc417d8006013c607854d015a05f4607873d034a02fc22991c91e71069679b91bd1f4505f62a780d1009e479c36f8fd9027b08445ba80f0825712fc1498403216e0a1c09e4003830e000a05dc04f23ce1b54070818e80c31b7c5684003817606940be80610256013c00180590012328c09291e70dbe3dc45ba81d905c5000e027806d0b623de40018ca300120d647a283e307ee0b82001d133000504ae05d81a502fa06c403685b1037234840e6812b231506c605d817d050a018402c81b0839b347c7f68f1c8373348c7908f73058e462c3698fd70552093a030c0bb1b4206247b8400380c2000c12f8fd91e1902ee05d81a5015a05f47bc804f03723d140e5c01107c62e5c2a380ff06f906e60018fd881770694056817d039616d405d8f791e8a06e469041cb834a02b41428f791e3e1d7c13f8f7a8373114c8bc8d54836306c40928409226a06e407b8ca2837306c46888f43036f07ec06741b1823a06da0d2cf1f01ce15547bd41998a6e19cc00881ee83233c9c68280171b0906260da81148303013c171417f9a0a3cac049918282fb061c0bdc4c51ed105e612e915882ef0a0400c4035806a03120b5c2c902d6004a0bac26300f505ce12f817180ba44420b5c78501f505a612f80c48057097401540f384922d3c5a580f282cb017437b41638a92036a0adc1410dae023a0aac25d02a70b240a8c05d08c9053e377808e829b0974126414980061c620a3c1a504ed001e00382bc827f001c0f3413b834a1d62099c007057504be0d2867a824f06940f84125834a2f5a091c1a504cd046e0d28bb2823306940b94117834a05ea08ac1a503f1044e0d29196822306940a3410b834a0892084c1a50ea102c60d280b0820b06940914101834a220a07ec0071471))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7a019c035005e00cc08880b304ca023a019c04d016604442a480db02b206dc7d3402f802e131c0178017006a014426581951b72365401981b91b6100ce0198c4480a300d48b7805080670e9c12f81c50416114c6b58033217e06ec38c871508d61be43948fdf038628da028c04d006200d401780b323a61c6437b805100ca161422a81791f29019602691d30dee32cc16481dc80a306dc7b140318996005a017c017098e00c401a8017005e132c87b8db904be056c0608cc301a636ca018c04d006a005c017805d0daa132c018825f00a205040608f9d01a634e2018c04d00ba1bdc0bc8fa4805f132c622804d23a61bdc6568fdf059232ba00bc14b1c96052c6c481490062052c01a901f0dda324c0aa8017005e3cec1668f2913fe1c0410481368073162479d402f806a4554391804f036e3c6479780391e7d005e01a814b0062055464991550e46446c1c1820d07da058c5178f131e62005c032802e82c73ce40fe8f2882ab06042c481111e7500c60a58d89006205260a58035203e02a626281551e7500c6027814b006a00c40548d8b1b0a2a440a48d808153052c018803501523c3c0b28c8e8153455438c8c931e26082c79b4031829636240a58f29006a324c02791e70dda45540ac8f3901520b040e58b9700623cc2054c04f03aa02a479881631e7505c60228cd882d70e9c39187190d7e452a0a4c149177505960b291550e310596049858482bb0a240c9414b8232357408c815d098a052a0aec15d023205940a5c04f00ba052c6de416582ca284c6d54165822236520aec119034905562c48796829716240424119809a15640b840a39ab2011c65f40358146061c74480351d5a35a41648589009a03ec04882091fae15640d540a3830e028c01a8f250b1200f46c140a3830e00d40518da7021b0b242c481ae81f301340aa40a3830e00d405184c704ba0b5472f824f00960592078c58903e1028e0518187006a04cc7b48f7d238e3d12069c0110a8e068480c83c30296118a051c035030e013405185890ab205aa051c13b1a4901961d881bb008a019201ac1871e3e061c6d081871d4e00d40c480a2806b028c02c90b3009a061c01a818301f203c42a980d302e63daa078c0592166060c07c855901e103e602683591e8e3d2407c8f430aa605ca07cc25f06b2181c0ae8e01018e394c22b82c703b103c602c90b301a63d0435e8f6b1eda3d9c7f98779143d00d60c38279009a00d2051c1871d4e061c0bd818701f2028c004810d04f21742051c5b10b7604442ac806d01e23d1408c8ca280cb028c03241118ab201f207cc18701f204362658e5e81f3013416380f91ef1041e13084571412296c57e811104e211a408681071bc1085e6c283591b0108560228cde842307ec667420d8c46280a103c2c120ee3cda0c4c559031104de8188df8805300a410c8559210a102404f8139207e04da102c589024d07e602481f883a311e44e68a3f03a107f6238803914463d520fcc1fb039900a65c88559005107de12e84551fe63552014c409043200a485841f5896a09b204ec0491acd00a604e8029034d078e2668521080e2bc202dc795096a0ada00fc40300b604cc00f405b80b6016407b412199de0a14090405b877629543ca805a823f078c3cd406f823e01bc66a41df874e077a044c43101120e220d5c269035507c68ad808e811709f469f847301d9015e0459019073e015a0c8c73d032107be1d28455143107a68ab808483cf11cc22041e5a226092a098c0850e421c5c09841e395d60e220efc6e30109052e00883e902950776144824e82e309740b841d993ea093a0d7c25d035d075e027805c83ab017436a878683a3446404841cd97d6023a0dec2c9058e373a0dcc2c90b1201520dbc58905c506c613e8012835f093c7eb808c834709fc0094071859201c2049c3610125066e1319106803f016400f40f381e637020c6c3dd052d001e1968006828b05140de418980b241920bfc55d219d02c602780b082d30fec52940ed8e3e3edc35380ec82af34040048c8a827b32a40048d30825f013c163812584ba0542091c1b5028e077c0f28a008233097422a90a0822b01240db4113836a04ba085c54d00d9024e04984551e5502b607e80ac81ff012408540fd8366051c0f281df14c903a602e80c503ba1192000c22d000102b6171812503b2125204bc25f0eb9018602e806080cf0b4454c40238a9e25da001c4c50006008c7584065a15e025a021c0491989000e2658003004613147334023899603a4056843b0046019403380431c51019e056802300ce38ac0748359001231741d38da280cf454c032c02301d202b46a781871c5601945cb81cb07da38bc03380590012317410882e480cb008c0568e29047e061c71580e906b2002404a8c5c804703a421d80650086008a033c01101fe022a011c0e900ca12fc2598023015a31940d981151ab90196074806700c9034612e81b5022501960568e57015a03a4068835901fa00245498c350dc606cc03280950dbe075c0cd40fd86b20134059809522c23f640048c630172319a068ce5d02ae03f402680b301363f647d790ff027a39cc0688e5e81fb061c6ab40e9899603a40568e3081e70d648cd40e9899603a407980ad0232003c0e08ce301fa03042d883908233048c0b48cd9184e338412e81b30227) (ReplayFast.packedGroup 6 0xc22c85570aaa01140cd879d010e16247c1404584c611642ab854d1a4241346cf8117008a1a7c8d980c500c60372060c0eb04c615544dd80c11a6d03ae826802a81cf024c22c85550a9a039c75a8eaf0e363a3a073c5570aaa153400180b31a4e3e2c070c13b016f162401740b384c611643ce8d651ed9024e2aa854d01263acc7c98f8701570a6c79540938aae15542a6845501263aa47638b231d75024e2ab85550a9a024c7cf809d93763dca049c5570aaa15cc7bf829b1e41017601a854d00ba3a747ab81151a31017601a854d0aaa017403fce971e9a3d4414d8f0e80bb15542a6805d1d323a7c0818e8e80bb1534131803d0182345201ec1b502dd00d62ab85550a9a15648f2803d006a39e47708ee31db63b741318fb5157900d62ac854d0aaa155c01e91e5006a3bfc78481ef1ded00d62aa854d0ab200d477c80911de6181c1318fb918a500d62aa854d0ab2017473f80351d0501762a685591dfa098c2aa8559074a436c22481fb19f900f68f28ee71cf63ba47778eed04c6421a01ac34320262af2017c187002b3c7c00a8e8f00ba024c03f802f06c200f40568c19042e3614091803480ff30640a381ad013a021403f8a27073e1b8a03fc0ad00fe323c22a80ea813b049c60c8d050246051c68381ad08aa2d2425d839f00463432049c0150126131c0398c188127029400a8c19098e1d5a039c04d009e354a02ece8f002a017401e8d8880bb017404980e680bb01740438fe3010a1a84047800300e602b404e8009017a3944726845922c602ca04ec0bd18c101ce065800903be324a017c03d005d0176001805d098e049c6878d0b01c2341202ec757183100d6042873b05c611540a38b49239206b41cf80350046002462440358012310a00ac03d002a3622018c04900d1005600a80351d1e02ac7898f1f0006017408e804f019a44cc05382c1041200c202ec05d00e6031c3ab81231c9202b46128c6080e744cc04e405d9c960174376913308120b0409c807303d902ae00a8f2880e7082404f4035806a01cc78680ad024e055a039c07301ee323407f91331a0501ce07b8073024e02b4616409d83d2049c6644035802a3a2c7438e89000603dc89980af19da02746e94031829e07b200ac43b002a00c406580ab1e2e3c348d08e43009e00d2055c059000a111c25c80aa806300c40128e870b66041c0528f1102263402052c2e7216101de2588167097a01be05280b700ed00d614191d300de0742018c0311d0e3c5404786d7006a055c0d98b68806b4614743403181ee3a3c0188011016900c604786d7006207ec523815c806330b40e786b4802b00c400a805901b5005601a8e870006042c00a8157098e09140fc410b83ca3a1c64580ff1a01041e2a2810a806300d401880cb0302390a018c0350006041c00480311d1d041e01a80031e323a1c78a8c8b023606cc382403580da016401a40ef8592386a075c5d707ae42c43318d84816b131c1f1824b016a2a92073d0df0bad02be05790b1014e137c3aa81e281c3162480d404188ae01047ae40ab85460e02054c2c70151007e005801f015605b48f14051809a0142057c409015e42c204ac403012a002a06bc0db1ce502ce08d8459173502be08f8431071102a6027815080db16dc2aa806c814701340248cb4813708540514097810602348038fb7025102563ca81c6812339f400bc029002d01be36f8a74805700ac6b74065830e39ea015c02b002e3a02015c003005500d62db855500da00d416e83dd05b500d61ba82da804b152422d818d0495005e00b8e8f004a005c6b74025802e00ac2628017004a3a6c75884cb142638c2015d097007900960998025098e00ac01a801700de474c84b879680571314012c025009a005c84b82e2804b013400b80350222474c37b80251d6645cc2658e2c804b00d400b91d30dee04440ca8d750122401c34f8025157a115c5048f5d04c2296c57e8271049e11a423582c5207603ac71a8106804b132c7194017802e3624012801721ee00aa012c4c5002e362400b80250ab207dc6d5402b8ab200aa019c25d0459009601280171b2900c678a8d011e3207ec2c48174802f00c400b8035009a474c05440178062009400b80351e52013478983590012474c04d86d5209634240938a6b007206b42ac81a904e2132c72580ef1bf205fc0be40318ab200d402691d32359009601880251b1100c60128017006600d400780af038200f479480b3006100ce0128017012a00d401984c50072019204ac025002e00d404a8111007200cc0324095804a005c7948033009a479c36a8206806300e411580311e71019604282e3203e05c2012c0650232005c09f803301c200940d6818f0dae132c87b808e80cb005c01981191aba03842ac82c701ae025c87b81111b71014602780e68067060c00440258ab2003c0d481a7042644a489d4017804a005c6c4402f824e32ea00bc035002e00940178c9309963c4c01c81de805f00f40178025007100c63918190805f044400b84c7006a009400b811d00623ca4026803903d245f4039839105820312012c0510066005c01a8025099600bc03285891b360254069c25d000101960ef8d94805f04346254025806636ac0178033006a044487b8025018636ea019c03300a3131c00b4033806a005c01984cb0166023c2c48caf02d6)) (q (ReplayFast.packedGroup 6 0x5406580df000a3894015804f016202ac029820903e6028403a833b1b1d01c60368e788053019c03680650052032c0388e388053019c0658061005201ca032c01700c901b600b806700da01f406581d71c7101b603380cb00b204bc12e806d01363902033c067005e0054033827d0216005403380030129019e0488067002e3b3c12e8059013608ac77c40678122005c767825d00cd026e0688014812b06c475b406781e23bea022c4c10545007e12e8019802a09f400c40158206005c04a80c900ce3bd400f8015008a025406480672289011600180950192031c04d81830089026e05382090161007e04a80670192031c0c1801f013600fa00fc0c900b20014095801e80cf061c0798017012a031c0338e3d01e6019c1ac80170222060c76f4111822203cc033801706ee1744769411181e6019c06bc0171d01019e02e91bf020600bc04a825d010e019c063805901ae39c2081c05d028903ce00b8eeb1756005c01882c7009e0d6407981251d2903ce001812f00563ab4899812081670824059409581e6060c0c380951c3e37e47058ccf0206377401f804704ba019c6e4410b84ba0062081c0171bdd02560798005020600ac04a91331bae04260628cc6820703cc0c18df9011e1b5c12e8211032503ce0798df3002e379c6ea825d000603c470340f380ba03cc08180cb098a373a081c3591c2a000c00b810881e7017408180f28213370c0658dea82070d64086918c80af016402b40fb8092335a04ec473013902ee23c80ba806300bc766401580620052075c0312035030e01880c281d300c40e640e7806207e206ec03103bd03460188176819f00c409840c5806245d2060c0310e8902fe0188146817700c408440b1806202c205bc0310f2d02ce01880fa815700c43a340198062006202ac03100a90276018874c811b00c40464097806207aa043c03100aa021c1718fe303b641da049c031012d023e018808e810b35fc026c04d007d020e01881e8810300c460c406988ea01a2022c031008901fe024803e80f7115403d407d8062021203dc0310cc501c601886b280d700c461e402f806200ba034c2810d49018e018807a80c300c45d2405d809e00fa028c0310d05011602882e2807f00c41714039802e3baa018c031000600e484b825d039203a2018c0170b123c1c01884cb1c7900c60188a1300623b7c76985891e0e10ec00d807d1e0602fc740403b898a3c1a018cef5098a1624783402d836a06cc655401b8a9a006c01d803f0062011402e825d000615540688fa102a6155401681990a9a006c01d803f0062011402e80d1009234c202ec25d153202ec37b4045806200fc01d801b0a9a0114238827f00ba000c8418ebe80bb00ec0188045003600fc2388a310e6a1102022c03b005a155400181991d92081467b40319d1e00ec00d803f005a15542a68199000602dc0228d3300623e82022c003024604540348d3a807f00b401d85570aaa000c0cc803f1d563a3c7568cef04fe0a14340403f805a00ec2ab81990aaa000c2a6803f1eea3ddc68f81fb059e02da01fc02d0076155c0cc82850246033a01dc5570ab23bac01681990ab2006c2aa8f05006233ea00dc5591dea006c00185551d1e3ad40d18eb68037006c0018265005d006e2a68555005a066401d800304fe00fc7c5801b1a4d00fe2aa802d03320a6c01dcd2d0276000c05b8f96805b00ec0168045007e3a5c00180351ea500ee01f802d008a155c2aa806100c60174238803b0246450201dc045005a155401f803b00c1018e2aa8045005a00fc030803b008a00d401f40619d3e000c01a8f6480bb000c7a5403b805a155c01d8e94807f00b402285550a9a3d64001803f1eb500b602285550a9a0174001802d1f163e2401fc58900e202da016c557005a011402e8061000600fc01a8f6e807f06d429e8537074a00fc001826480c30114001854d00ba3abc2ab8ea300d63ada02ec06100ba01142aa854d00c63af40018ec900d7162461e406380c201741ac8045005a15542a6800300c63e842c48127015a04f2031c3a5162e113437186d50ec2018a030c05d008a155c2aa854d1d563dd400180351f05017602285570a9a26ec035800300fe162402e81b502460184792406b80d601fe0468083002a3f5c7d7827f1fd237fc171406b8b12000c7564063a2be06d4129856d0c0a1dfa01dc0451d2e000c747803b1d4101760018f76808b156476f804500ba15542ac8f050a9a15640f78efc80bb155c2ac8eea808b156477a403d80d60e2201ac123036d00b62ab85550a9a156401a805d005a155c2aa854d007a01140318f9301563aca031c4550aae000c87a8d5508121b5c015915f0ae6097405b8f80808b3e7c04e8f86807b153401e8f850aae15347b885550a9a26ec7cd403d88b2155c2aa803d01d63ad475181d30e36020463891a3001100f601e80b2805b15342ac85550aae017403f854d0ab215542ab805d005a011474a402d8a9a15542ac855700ba018c01687910006153422b8f571ec60a6c05b40639d3e3d8401e8f58805b11c48e487350e663ebc7f180631d3a3d5c0da8b75221600b2031cf5523921cd401e8a311d0d01768f2805d1dc23b8c76c8edb1dba2af473c873304c62bea02ecef51dd642ec4dd8f00806b00d402e40459e8600f47a34035806a024c07380eb0182) (ReplayFast.packedGroup 5 0xa92029c0dd011e02f462640058b66131408390b1014a0f5c2638053009616cc0128005048a0402029cccd01de039c6ed40518366013e05f803e8097061c7054043830e382c0478009098e018405e8042808f13146a6404581a60202020c04d1a8500de2d98106805b00bc7654029805e39da013c27f0215008e09a80b6800b00140674021800a03da00fc0eb1e06030c76b802700d63b4200ec01d00fe33fa00ec01d030e3bc200ec01d1dca002406e8c88803b44cc0424009800a002200cc037005d0056001802c8017002c002c187000a012c01c4005802a011c00286d90096061c00181b11d590016023804b000a061c00f8ea4800b013c00280230042006400b8047005210ec00a80df008a3c0c00e82c300a209843b680410d6d007600e805901c9014600a8019002e013c0028023004231f4087801d0c3e00a40238eef00a201a2027c023000a00a400a804f00462904226801d000a008400c8017008e00a400a80591cf60114781825f0ec603947774045817200760228053000a008c0108019002e00a400a8e7b003a015a022c0530046006400b80290876005406f8c690d3601140664057802a079c0144053800a008c0108019002e3bac0298019002e015c02380658592039c67d4057804600a402b801480a7005c00c8f06804700a41ac80171dbe0066023801504fa00a4033847300321b7c7d781be8033019c03680150052011c490835900ca3a74015827d08e603b41c683ed01160e7c21d80df019a014c1c18017033e067410481ad013e008c0968295092e006406a89b880db011c014801504fa11cc7ff814c80cf0194023801504fa042c014835902c10196032801f008d0196023802900ca005404580050042037c015806718de0f1c5fa807f19dd019e0028021008e00a40328015011609f402c810f22fe3aa405c8ead00ce036c07a4067808e005413e91bb20961bcc8d84065805210ec00a80df019a0014010804704fa01641cf82ab06fa113402983dd00ca093415484c1030901961cf80290556113459b4053802a02740144051808e097415480b91d59013e02c8092808f00a41ac804702be012e00a80830051011e0178017030601fc67c4029805200bc0148037002900a600b8029002a019c0368065019601640238c6900963a14107822b1cfe3a0c23c80bb00a23c0c0128e78809700ac712801501be0b2c06c810519d5011e014806700da01940658047009e38f40028061009602d46bf404f80ca009478182610152032c07d8060808f00a4033806d00e2013c03283a7002a032c712802b19d6011c0a182c70162014c03c820901420262027c065074e))) (q (q (ReplayFast.packedGroup 4 0x2c01e80ae803703746274007800a00bc7078003005600b4004900b0062006c20490b10982413425a806b03ea10bc044806f0b2646440038dde805b017471840259342016c152401f830e00c200ec187003a007c0228ede803f00740168031003e00da00eced3006e007412e8034803b021c12e8f03054e152400e9019089a009201bc0051de900c600b8eeb006200dc01c80051d46023403f900719de44cc4c38e94807301446514037809a3682018c017006200e400480031d4e01fc0868d24806b0ddc031402585922d92002c0050076000c012804d1b1236f41018055006a36e401b8db28077005c0028084804b00140154023832e025a002c0a5030e001467980c51d4d001600280a500ba131c6714005804a00ec01780050006005c0c380ff01c23d7c6578f7d004601dc0214025807600bc00180a5004a0e4426382cd165a015469a403b802e3a040528cfb0076131c0ff8e3c808738f40018e748083023c0408be7045a078428d4005802e00140208e8100ca00ea020c4c5003a02946bf80f90055001600c804b00860014020804d01ba30ca020c0050082001401281330146011c16480e902a200ac0fd825f19a1011e002804d008d00160258043000a13142638053037a015c70280551ba9015e25c8409098e42c4021913307ba) (ReplayFast.packedGroup 3 0x32ca00cc00f021a001a00bc2c9011e02fc07880130dde00460c580228007000c005400f805e002e00b801d000f0014003802b01ae002c008800f0006006c01880af0031006e003800b001e0044015801b0ab6017c0b483510806009200cc0190211006e00f80070042001406b8007002e00ac00d8383000644cc0578201052a125c7618eb104fe11c48068a2103b6474200dc0170051001e00380171cf2001403d8090800f00140038e97000a061c018801b00120374638401b800a00bc0018eb7059200ac678804901c6376405980a6800f3a6c017802b005a000c70780070036402c018401b800a00ac20490b10036)) (q (ReplayFast.packedGroup 2 0x40088250802b000c0078007004205e468e4013801e001c00982c901ce00fc005800701fa30c2009c0c10006012469c400d801a00c4007800700160134047803f017e02b43778015059203c40088012802b000c0078007189644cc0198c9e801b003c003803f0032021c003800b000602fc0d98015001a) (q (ReplayFast.packedGroup 1 0x3c003802700150006003800b00a200140008ca5001a00060048000801b00340094001800e002c027800f000e002c03f808f0dde1be401f80150082) (ReplayFast.packedGroup 0 0xfc00780070016005c00180011f4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30035 : (runProg 6 (evenMask 217) (s30035,get4 s30035 0) p30035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h54 h57 h67 h69 h74 h82 h85 h89 h101 h108 h109 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u45 := (R u109 Z2295 109)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s30035 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4123,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5359,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u119 (R u101 Z2015 101) 119),(R (R Z6636 u54 54) u118 118),(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨Z3050,Z7353,Z3050,Z3050⟩⟩,⟨⟨Z302,Z4390,Z302,Z302⟩,⟨Z1376,Z5751,Z1376,Z1376⟩,⟨Z2227,Z6812,Z2227,Z2227⟩,⟨Z3331,(R (R (R Z7496 u54 54) u82 82) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z557,Z4710,Z557,Z557⟩,⟨(R u96 Z1559 96),(R Z6126 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 (R u109 Z2430 109) 112),(R Z6982 u89 89),(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,⟨Z3613,Z7621,Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4985,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1763 u97 97),(R Z6374 u82 82),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2677,(R Z7118 u89 89),Z2677,Z2677⟩,⟨Z3858,Z7795,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4190,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1203 32),Z5448,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z6706,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3109,Z7395,Z3109,Z3109⟩⟩,⟨⟨Z353,Z4458,Z353,Z353⟩,⟨(R u32 Z1420 32),Z5956,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),Z6850,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3418,(R Z7530 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z621,Z4758,Z621,Z621⟩,⟨(R u96 Z1601 96),Z6166,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R (R Z7004 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3649,(R Z7702 u89 89),Z3649,Z3649⟩⟩,⟨⟨Z967,Z5075,Z967,Z967⟩,⟨Z1819,Z6428,Z1819,Z1819⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z7140 u54 54) u118 118),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,⟨Z3878,Z7842,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4254,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1242 96),Z5585,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u45 45) u57 57),Z6741,(R (R (R Z2109 u9 9) u45 45) u57 57),(R (R (R Z2109 u9 9) u45 45) u57 57)⟩,⟨(R Z3208 u118 118),Z7421,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z403,Z4522,Z403,Z403⟩,⟨Z1463,Z6008,Z1463,Z1463⟩,⟨(R u109 (R u101 Z2336 101) 109),Z6895,(R u109 (R u101 Z2336 101) 109),(R u109 (R u101 Z2336 101) 109)⟩,⟨Z3460,(R (R (R Z7558 u54 54) u82 82) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z671,Z4861,Z671,Z671⟩,⟨(R u96 Z1646 96),Z6288,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2519 113),(R Z7057 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3719,Z7734,Z3719,Z3719⟩⟩,⟨⟨Z1014,Z5148,Z1014,Z1014⟩,⟨Z1854,(R Z6522 u89 89),Z1854,Z1854⟩,⟨Z2962,(R Z7293 u82 82),Z2962,Z2962⟩,Z3990⟩⟩,⟨⟨⟨Z263,Z4318,Z263,Z263⟩,⟨(R u10 Z1317 10),Z5686,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6782 u89 89),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7458,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z518,Z4610,Z518,Z518⟩,⟨(R u32 Z1520 32),Z6065,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R u109 Z2377 109) 112),Z6940,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3506,Z7594,Z3506,Z3506⟩⟩,⟨⟨Z747,Z4930,Z747,Z747⟩,⟨Z1712,Z6338,Z1712,Z1712⟩,⟨Z2628,Z7080,Z2628,Z2628⟩,⟨Z3799,Z7766,Z3799,Z3799⟩⟩,⟨⟨(R u21 Z1056 21),Z5235,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u101 Z1955 101),Z6564,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z3005,(R Z7318 u82 82),Z3005,Z3005⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5369,Z1148,Z1148⟩,⟨(R u119 (R u101 Z2019 101) 119),Z6648,(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨Z3075,Z7363,Z3075,Z3075⟩⟩,⟨⟨Z315,Z4410,Z315,Z315⟩,⟨Z1394,Z5785,Z1394,Z1394⟩,⟨Z2231,Z6817,Z2231,Z2231⟩,⟨Z3351,(R (R Z7513 u82 82) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z563 u67 67),Z4726,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1572,Z6134,Z1572,Z1572⟩,⟨(R u112 Z2434 112),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3617,Z7630,Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4996,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6390 u82 82),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z7123 u54 54) u89 89) u118 118),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3862,Z7821,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z179,Z4202,Z179,Z179⟩,⟨(R u32 Z1212 32),Z5505,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),(R Z6717 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3135,(R Z7401 u82 82),Z3135,Z3135⟩⟩,⟨⟨Z359,Z4474,Z359,Z359⟩,⟨(R u32 Z1431 32),(R Z5973 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z6872,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3428,(R Z7536 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R (R Z643 u9 9) u45 45),Z4771,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,⟨(R u96 Z1606 96),(R Z6238 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),(R (R Z7017 u54 54) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3672,(R (R (R Z7713 u54 54) u89 89) u118 118),Z3672,Z3672⟩⟩,⟨⟨(R Z986 u67 67),Z5105,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1825,Z6446,Z1825,Z1825⟩,⟨(R u119 Z2873 119),Z7152,(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3882⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4267,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1255,Z5601,Z1255,Z1255⟩,⟨(R u109 Z2122 109),Z6746,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3234,(R Z7438 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z447 65),Z4546,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1484 21),Z6024,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u109 Z2340 109),(R Z6921 u89 89),(R u109 Z2340 109),(R u109 Z2340 109)⟩,⟨Z3465,(R Z7566 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z705,Z4906,Z705,Z705⟩,⟨(R u96 Z1650 96),Z6300,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2556 113),(R (R Z7063 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3759,Z7739,Z3759,Z3759⟩⟩,⟨⟨(R Z1036 u82 82),Z5181,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1863,(R Z6532 u89 89),Z1863,Z1863⟩,⟨Z2984,(R (R Z7302 u54 54) u118 118),Z2984,Z2984⟩,Z4006⟩⟩,⟨⟨⟨Z284,Z4334,Z284,Z284⟩,⟨(R (R Z1356 u74 74) u89 89),Z5695,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2189,(R Z6793 u82 82),Z2189,Z2189⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7472,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4634,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z6078,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2388 112),Z6945,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3521,Z7599,Z3521,Z3521⟩⟩,⟨⟨Z762,Z4939,Z762,Z762⟩,⟨(R (R Z1736 u2 2) u50 50),Z6348,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2648,(R Z7086 u82 82),Z2648,Z2648⟩,⟨Z3828,(R (R Z7777 u54 54) u118 118),Z3828,Z3828⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5240,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1968,Z6578,Z1968,Z1968⟩,⟨(R (R Z3023 u51 51) u57 57),Z7323,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4154,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1160 21),Z5376,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2032 48),Z6665,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3082,(R (R Z7378 u54 54) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z334,Z4426,Z334,Z334⟩,⟨(R Z1408 u89 89),Z5857,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2236 u108 108),(R Z6833 u89 89),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3392,(R (R Z7520 u82 82) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z590,Z4735,Z590,Z590⟩,⟨(R u32 Z1577 32),Z6148,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),Z6992,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3632,(R Z7691 u89 89),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5014,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1797,(R Z6408 u89 89),Z1797,Z1797⟩,⟨(R u119 Z2833 119),Z7130,(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3868,(R (R Z7826 u54 54) u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z183,Z4218,Z183,Z183⟩,⟨(R u32 Z1219 32),Z5526,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),(R (R Z6726 u54 54) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3158,(R (R (R Z7406 u54 54) u82 82) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z379,Z4490,Z379,Z379⟩,⟨(R u96 Z1445 96),(R Z5986 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2328 109),Z6881,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3436,(R (R (R Z7547 u54 54) u82 82) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u109 Z648 109),Z4778,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u32 Z1630 32),(R Z6252 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 (R Z2487 u108 108) 112),Z7025,(R u112 (R Z2487 u108 108) 112),(R u112 (R Z2487 u108 108) 112)⟩,⟨Z3688,(R (R (R Z7718 u54 54) u89 89) u118 118),Z3688,Z3688⟩⟩,⟨⟨Z991,Z5120,Z991,Z991⟩,⟨Z1834,(R Z6498 u89 89),Z1834,Z1834⟩,⟨(R u113 Z2924 113),Z7157,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3886⟩⟩,⟨⟨⟨Z247,Z4282,Z247,Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5649,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u10 Z2143 10),Z6766,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R u119 Z3252 119),(R Z7443 u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u10 Z472 10),Z4566,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1502,Z6040,Z1502,Z1502⟩,⟨(R u48 Z2359 48),Z6929,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3491,(R Z7582 u89 89),Z3491,Z3491⟩⟩,⟨⟨(R Z720 u74 74),Z4921,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1654 96),(R Z6308 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2604 113),Z7069,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3765,Z7752,Z3765,Z3765⟩⟩,⟨⟨Z1040,Z5196,Z1040,Z1040⟩,⟨(R Z1870 u108 108),Z6547,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2992,(R Z7307 u82 82),Z2992,Z2992⟩,Z4026⟩⟩,⟨⟨⟨Z292,Z4354,Z292,Z292⟩,⟨Z1360,Z5704,Z1360,Z1360⟩,⟨Z2203,(R Z6799 u82 82),Z2203,Z2203⟩,⟨Z3320,(R (R Z7480 u54 54) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z539,Z4650,Z539,Z539⟩,⟨(R u32 Z1534 32),(R (R Z6084 u54 54) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),(R Z6952 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3553,Z7604,Z3553,Z3553⟩⟩,⟨⟨Z773,Z4952,Z773,Z773⟩,⟨Z1752,(R (R Z6357 u82 82) u89 89),Z1752,Z1752⟩,⟨Z2669,(R Z7092 u82 82),Z2669,Z2669⟩,⟨Z3832,(R (R Z7782 u54 54) u118 118),Z3832,Z3832⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5330,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R Z2002 u55 55),Z6590,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3035,Z7330,Z3035,Z3035⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨Z159,Z4174,Z159,Z159⟩,⟨(R u119 Z1193 119),Z5413,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2041 48),(R (R Z6684 u54 54) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3101 u108 108),Z7386,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4438,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1413,Z5871,Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z6839,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3397,(R Z7525 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z616 u108 108),Z4741,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u32 Z1581 32),(R (R Z6152 u54 54) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2463 48),Z6998,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3641,(R Z7696 u89 89),Z3641,Z3641⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5058,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6422,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7135,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,⟨Z3873,(R (R Z7834 u54 54) u118 118),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z187,Z4238,Z187,Z187⟩,⟨(R u96 Z1235 96),Z5573,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2079,Z6735,Z2079,Z2079⟩,⟨(R Z3182 u54 54),(R Z7412 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z389,Z4510,Z389,Z389⟩,⟨(R u96 Z1452 96),Z6002,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u109 (R u101 Z2332 101) 109),(R Z6887 u82 82),(R u109 (R u101 Z2332 101) 109),(R u109 (R u101 Z2332 101) 109)⟩,⟨Z3447,(R (R (R Z7552 u54 54) u82 82) u118 118),Z3447,Z3447⟩⟩,⟨⟨(R u109 Z657 109),Z4839,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1642 32),(R (R Z6274 u54 54) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2508 113),(R (R Z7030 u54 54) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3703,(R (R (R Z7725 u54 54) u89 89) u118 118),Z3703,Z3703⟩⟩,⟨⟨Z999,Z5132,Z999,Z999⟩,⟨Z1847,(R Z6510 u89 89),Z1847,Z1847⟩,⟨(R u113 Z2936 113),(R (R Z7164 u54 54) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3974⟩⟩,⟨⟨⟨Z256,Z4302,Z256,Z256⟩,⟨(R u10 Z1313 10),Z5668,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u10 Z2156 10),(R (R Z6774 u54 54) u118 118),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3264,Z7450,Z3264,Z3264⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4586,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R Z1515 u89 89),Z6050,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2363 48),(R Z6935 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3498,Z7588,Z3498,Z3498⟩⟩,⟨⟨Z735,Z4926,Z735,Z735⟩,⟨(R u96 Z1658 96),Z6322,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7075,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3773,Z7757,Z3773,Z3773⟩⟩,⟨⟨(R u21 Z1046 21),Z5202,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6558,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2996,(R Z7313 u82 82),Z2996,Z2996⟩,Z4046⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4370,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1372,Z5714,Z1372,Z1372⟩,⟨Z2209,(R Z6807 u89 89),Z2209,Z2209⟩,⟨Z3325,(R Z7491 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z545,Z4678,Z545,Z545⟩,⟨(R u96 Z1548 96),Z6110,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),(R Z6960 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3561,Z7616,Z3561,Z3561⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4979,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1759 u97 97),(R Z6362 u82 82),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2673,Z7098,Z2673,Z2673⟩,⟨Z3849,(R (R Z7788 u54 54) u118 118),Z3849,Z3849⟩⟩,⟨⟨(R u21 Z1100 21),Z5345,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u119 Z2009 119),Z6600,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3046,(R (R (R Z7348 u54 54) u89 89) u118 118),Z3046,Z3046⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4126,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5360,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z2016 101),Z6642,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3051,(R (R Z7357 u54 54) u118 118),Z3051,Z3051⟩⟩,⟨⟨Z308,Z4394,Z308,Z308⟩,⟨Z1380,Z5775,Z1380,Z1380⟩,⟨Z2228,(R (R Z6813 u54 54) u118 118),Z2228,Z2228⟩,⟨Z3333,(R Z7499 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R Z559 u67 67),Z4714,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1560 96),(R Z6128 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 (R u109 Z2431 109) 112),(R Z6983 u89 89),(R u112 (R u109 Z2431 109) 112),(R u112 (R u109 Z2431 109) 112)⟩,⟨Z3614,(R (R Z7624 u54 54) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4988,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,(R Z6378 u82 82),Z1765,Z1765⟩,⟨Z2678,(R Z7119 u89 89),Z2678,Z2678⟩,⟨Z3859,Z7796,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4194,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z5453,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z6710,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3130 u45 45) u57 57),Z7397,(R (R Z3130 u45 45) u57 57),(R (R Z3130 u45 45) u57 57)⟩⟩,⟨⟨Z354,Z4462,Z354,Z354⟩,⟨(R u32 Z1424 32),Z5958,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R (R Z6851 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3420,(R Z7532 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z632,Z4768,Z632,Z632⟩,⟨(R u96 Z1603 96),Z6168,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),Z7006,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3651,(R Z7703 u89 89),Z3651,Z3651⟩⟩,⟨⟨Z971,Z5078,Z971,Z971⟩,⟨Z1820,(R (R Z6429 u54 54) u118 118),Z1820,Z1820⟩,⟨(R Z2865 u55 55),Z7142,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3879,(R (R Z7846 u54 54) u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4258,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1244 96),Z5591,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u109 Z2110 109),Z6742,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3210 u118 118),(R Z7434 u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z404,Z4530,Z404,Z404⟩,⟨Z1466,(R (R Z6010 u54 54) u118 118),Z1466,Z1466⟩,⟨(R u109 Z2337 109),(R (R Z6896 u54 54) u118 118),(R u109 Z2337 109),(R u109 Z2337 109)⟩,⟨Z3462,(R (R (R Z7559 u54 54) u82 82) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u10 Z676 10),Z4862,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1647 96),(R Z6293 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u117 117),Z7058,(R (R u113 (R Z2521 u97 97) 113) u117 117),(R (R u113 (R Z2521 u97 97) 113) u117 117)⟩,⟨Z3721,Z7735,Z3721,Z3721⟩⟩,⟨⟨Z1015,Z5158,Z1015,Z1015⟩,⟨Z1856,(R Z6525 u89 89),Z1856,Z1856⟩,⟨Z2965,Z7294,Z2965,Z2965⟩,Z3994⟩⟩,⟨⟨⟨Z267,Z4322,Z267,Z267⟩,⟨(R u10 Z1327 10),Z5687,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6787,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7459,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z519,Z4614,Z519,Z519⟩,⟨(R u32 Z1521 32),Z6066,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R u109 Z2378 109) 112),(R (R Z6941 u54 54) u118 118),(R u112 (R u109 Z2378 109) 112),(R u112 (R u109 Z2378 109) 112)⟩,⟨Z3510,Z7595,Z3510,Z3510⟩⟩,⟨⟨Z748,Z4931,Z748,Z748⟩,⟨Z1723,Z6342,Z1723,Z1723⟩,⟨Z2645,(R Z7082 u82 82),Z2645,Z2645⟩,⟨Z3823,Z7767,Z3823,Z3823⟩⟩,⟨⟨(R u21 Z1057 21),Z5236,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1957 101),Z6566,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z3006,(R Z7319 u82 82),Z3006,Z3006⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4142,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u21 Z1149 21),Z5370,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2021,Z6650,Z2021,Z2021⟩,⟨Z3077,(R (R Z7365 u54 54) u118 118),Z3077,Z3077⟩⟩,⟨⟨Z316,Z4414,Z316,Z316⟩,⟨Z1396,Z5787,Z1396,Z1396⟩,⟨Z2232,(R Z6829 u89 89),Z2232,Z2232⟩,⟨Z3352,(R (R Z7515 u82 82) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R Z564 u67 67),Z4730,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1573 32),Z6136,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),(R Z6989 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3618,Z7632,Z3618,Z3618⟩⟩,⟨⟨Z894,Z5001,Z894,Z894⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6396 u82 82),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u119 Z2821 119),(R Z7125 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3863,Z7822,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z180,Z4206,Z180,Z180⟩,⟨(R u32 Z1215 32),Z5511,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z6718,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u109 Z3141 109),(R Z7402 u82 82),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z375,Z4478,Z375,Z375⟩,⟨(R u32 Z1432 32),(R Z5974 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z6873,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3432,(R Z7537 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z4773,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,⟨(R u96 Z1607 96),Z6242,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),Z7019,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3675,(R Z7715 u89 89),Z3675,Z3675⟩⟩,⟨⟨(R Z988 u67 67),Z5115,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1826,Z6448,Z1826,Z1826⟩,⟨(R u119 Z2876 119),(R (R Z7153 u54 54) u118 118),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4270,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5602,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2133 u97 97),Z6747,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3235 u55 55),(R (R (R Z7439 u54 54) u89 89) u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u65 Z450 65),Z4550,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1485,Z6026,Z1485,Z1485⟩,⟨(R u109 (R u101 Z2341 101) 109),Z6922,(R u109 (R u101 Z2341 101) 109),(R u109 (R u101 Z2341 101) 109)⟩,⟨Z3467,(R Z7578 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z706,Z4908,Z706,Z706⟩,⟨(R u96 Z1651 96),(R Z6305 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2574 u82 82) u118 118),Z7066,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3760,Z7740,Z3760,Z3760⟩⟩,⟨⟨(R Z1037 u82 82),Z5182,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1865 u108 108),Z6534,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2985,Z7304,Z2985,Z2985⟩,Z4010⟩⟩,⟨⟨⟨Z286,Z4338,Z286,Z286⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5696,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2191,(R (R Z6795 u82 82) u89 89),Z2191,Z2191⟩,⟨Z3317,Z7473,Z3317,Z3317⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4638,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z6080,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R Z6946 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3522,(R (R Z7600 u54 54) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z763,Z4940,Z763,Z763⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6349 u82 82),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7088 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3829,Z7779,Z3829,Z3829⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5241,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z1976 u118 118),Z6580,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7325,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4158,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u119 Z1181 119),Z5381,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2035 48),Z6668,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3087,Z7381,Z3087,Z3087⟩⟩,⟨⟨Z335,Z4430,Z335,Z335⟩,⟨(R Z1409 u89 89),Z5859,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2237 u108 108),(R (R (R Z6834 u54 54) u89 89) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3393,(R (R Z7521 u82 82) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z599,Z4736,Z599,Z599⟩,⟨(R u32 Z1578 32),(R (R Z6149 u54 54) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),Z6994,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3633,(R (R (R Z7692 u54 54) u89 89) u118 118),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5015,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z6410,Z1799,Z1799⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7131,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,⟨Z3870,Z7830,Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z184,Z4222,Z184,Z184⟩,⟨(R u32 Z1221 32),Z5529,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z6732,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3179 u54 54),(R Z7408 u82 82),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z380,Z4498,Z380,Z380⟩,⟨(R u96 Z1446 96),Z5990,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u109 (R u101 Z2329 101) 109),Z6882,(R u109 (R u101 Z2329 101) 109),(R u109 (R u101 Z2329 101) 109)⟩,⟨Z3437,(R Z7549 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z650,Z4803,Z650,Z650⟩,⟨(R u32 Z1633 32),Z6254,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 Z2500 49),Z7026,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3697,(R Z7720 u89 89),Z3697,Z3697⟩⟩,⟨⟨Z992,Z5124,Z992,Z992⟩,⟨Z1843,(R Z6500 u89 89),Z1843,Z1843⟩,⟨(R u113 Z2927 113),(R (R Z7158 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3923⟩⟩,⟨⟨⟨Z249,Z4286,Z249,Z249⟩,⟨Z1307,Z5659,Z1307,Z1307⟩,⟨Z2144,(R Z6768 u89 89),Z2144,Z2144⟩,⟨(R u119 Z3254 119),Z7444,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u10 Z475 10),Z4574,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1508,Z6042,Z1508,Z1508⟩,⟨(R u48 Z2360 48),Z6930,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3493,(R (R (R Z7583 u54 54) u89 89) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z721,Z4922,Z721,Z721⟩,⟨(R u96 Z1655 96),Z6310,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2605 113),(R Z7071 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3767,Z7753,Z3767,Z3767⟩⟩,⟨⟨(R Z1041 u82 82),Z5197,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u109 (R u101 Z1899 101) 109),(R (R Z6549 u54 54) u118 118),(R u109 (R u101 Z1899 101) 109),(R u109 (R u101 Z1899 101) 109)⟩,⟨Z2993,(R (R Z7309 u82 82) u89 89),Z2993,Z2993⟩,Z4034⟩⟩,⟨⟨⟨Z293,Z4358,Z293,Z293⟩,⟨Z1362,Z5706,Z1362,Z1362⟩,⟨Z2204,(R Z6800 u82 82),Z2204,Z2204⟩,⟨Z3321,(R (R Z7481 u54 54) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z541,Z4658,Z541,Z541⟩,⟨(R u32 Z1535 32),Z6090,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z6954 u54 54) u82 82) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3555,Z7612,Z3555,Z3555⟩⟩,⟨⟨Z774,Z4953,Z774,Z774⟩,⟨Z1753,(R (R Z6358 u82 82) u89 89),Z1753,Z1753⟩,⟨Z2670,(R Z7093 u82 82),Z2670,Z2670⟩,⟨Z3842,Z7784,Z3842,Z3842⟩⟩,⟨⟨Z1095,Z5336,Z1095,Z1095⟩,⟨(R u101 Z2004 101),Z6594,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3041,(R Z7343 u89 89),Z3041,Z3041⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨Z160,Z4178,Z160,Z160⟩,⟨(R u119 Z1194 119),Z5414,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2044 48),(R (R Z6686 u54 54) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3103 u108 108),Z7387,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4442,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1414 32),(R (R Z5934 u54 54) u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),Z6841,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3399,(R (R (R Z7526 u54 54) u82 82) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4745,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u32 Z1582 32),Z6158,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2469 48),Z6999,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3642,(R Z7698 u89 89),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5062,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6424,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7136,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,⟨Z3874,(R (R Z7835 u54 54) u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4242,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1236 96),Z5574,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R Z6737 u89 89),Z2083,Z2083⟩,⟨(R Z3184 u54 54),Z7414,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z391,Z4511,Z391,Z391⟩,⟨(R u96 Z1456 96),Z6004,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u109 Z2333 109),(R Z6890 u89 89),(R u109 Z2333 109),(R u109 Z2333 109)⟩,⟨Z3452,(R Z7554 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u109 Z660 109),Z4848,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u96 Z1643 96),(R (R Z6276 u54 54) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2510 113),Z7036,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3704,(R (R (R Z7726 u54 54) u89 89) u118 118),Z3704,Z3704⟩⟩,⟨⟨Z1005,Z5137,Z1005,Z1005⟩,⟨Z1848,(R Z6512 u89 89),Z1848,Z1848⟩,⟨Z2946,(R (R Z7165 u54 54) u118 118),Z2946,Z2946⟩,Z3978⟩⟩,⟨⟨⟨Z257,Z4306,Z257,Z257⟩,⟨Z1314,Z5669,Z1314,Z1314⟩,⟨Z2170,Z6777,Z2170,Z2170⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7452,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4590,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6058 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),Z6936,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3500,Z7590,Z3500,Z3500⟩⟩,⟨⟨Z743,Z4927,Z743,Z743⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6324,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),Z7076,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3774,Z7758,Z3774,Z3774⟩⟩,⟨⟨(R u21 Z1050 21),Z5213,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1950 u54 54),Z6559,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2997,(R Z7314 u82 82),Z2997,Z2997⟩,Z4050⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4374,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1373,Z5718,Z1373,Z1373⟩,⟨Z2212,Z6808,Z2212,Z2212⟩,⟨Z3326,(R Z7492 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z548,Z4682,Z548,Z548⟩,⟨(R u96 Z1556 96),(R Z6114 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R (R Z6966 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3572,Z7617,Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4980,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1760 u97 97),(R Z6365 u82 82),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2674,Z7100,Z2674,Z2674⟩,⟨Z3852,(R (R Z7789 u54 54) u118 118),Z3852,Z3852⟩⟩,⟨⟨(R u21 Z1101 21),Z5352,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2010,Z6630,Z2010,Z2010⟩,⟨Z3047,(R Z7350 u89 89),Z3047,Z3047⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5362,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u119 (R u101 Z2017 101) 119),Z6644,(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨Z3052,Z7359,Z3052,Z3052⟩⟩,⟨⟨Z309,Z4398,Z309,Z309⟩,⟨Z1383,Z5776,Z1383,Z1383⟩,⟨Z2229,Z6815,Z2229,Z2229⟩,⟨Z3335,(R Z7500 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R Z560 u67 67),Z4718,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1561 96),Z6130,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2432 112),(R Z6985 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3615,(R (R Z7625 u54 54) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4989,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,(R (R (R Z6381 u54 54) u82 82) u118 118),Z1770,Z1770⟩,⟨Z2679,(R Z7121 u89 89),Z2679,Z2679⟩,⟨Z3860,(R (R Z7818 u54 54) u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4198,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z5464,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6712,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3131 u45 45) u57 57),(R Z7398 u82 82),(R (R Z3131 u45 45) u57 57),(R (R Z3131 u45 45) u57 57)⟩⟩,⟨⟨Z356,Z4466,Z356,Z356⟩,⟨(R u32 Z1425 32),Z5966,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),(R (R Z6864 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3424,(R Z7533 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R Z639 u9 9),Z4769,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1604 96),Z6234,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),Z7008,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3656,(R Z7704 u89 89),Z3656,Z3656⟩⟩,⟨⟨Z980,Z5089,Z980,Z980⟩,⟨Z1821,(R (R Z6432 u54 54) u118 118),Z1821,Z1821⟩,⟨(R Z2866 u54 54),Z7143,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3880,(R (R Z7847 u54 54) u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4262,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),Z5592,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2113,(R (R Z6743 u54 54) u118 118),Z2113,Z2113⟩,⟨Z3211,(R Z7435 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z405,Z4538,Z405,Z405⟩,⟨(R u21 Z1477 21),(R (R Z6012 u54 54) u118 118),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u109 (R u101 Z2338 101) 109),Z6917,(R u109 (R u101 Z2338 101) 109),(R u109 (R u101 Z2338 101) 109)⟩,⟨Z3463,(R (R (R Z7560 u54 54) u82 82) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u10 Z689 10),Z4900,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u96 Z1648 96),(R Z6294 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2550 113),Z7059,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3756,(R (R Z7736 u54 54) u118 118),Z3756,Z3756⟩⟩,⟨⟨Z1025,Z5163,Z1025,Z1025⟩,⟨Z1857,(R Z6528 u89 89),Z1857,Z1857⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7296 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3998⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4326,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5692,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z6788 u54 54) u118 118),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7460,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z522,Z4618,Z522,Z522⟩,⟨(R u32 Z1522 32),Z6074,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),Z6943,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3515,Z7596,Z3515,Z3515⟩⟩,⟨⟨Z749,Z4933,Z749,Z749⟩,⟨(R Z1734 u2 2),Z6344,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2646,(R (R Z7084 u82 82) u89 89),Z2646,Z2646⟩,⟨Z3826,Z7768,Z3826,Z3826⟩⟩,⟨⟨(R u21 Z1058 21),Z5237,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z1959 101),Z6574,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z3009,(R Z7321 u89 89),Z3009,Z3009⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1151 21),Z5372,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u119 Z2022 119),Z6652,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3078,Z7368,Z3078,Z3078⟩⟩,⟨⟨Z320,Z4418,Z320,Z320⟩,⟨Z1406,Z5800,Z1406,Z1406⟩,⟨Z2233,(R Z6830 u89 89),Z2233,Z2233⟩,⟨Z3375,(R (R Z7516 u82 82) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z565,Z4733,Z565,Z565⟩,⟨(R u32 Z1575 32),Z6142,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R Z6990 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3619,(R Z7688 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5002,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6398 u82 82),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u119 Z2822 119),(R Z7126 u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3864,(R (R Z7824 u54 54) u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z181,Z4210,Z181,Z181⟩,⟨(R u32 Z1216 32),Z5514,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),(R Z6720 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u109 Z3147 109),(R Z7404 u82 82),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z377,Z4482,Z377,Z377⟩,⟨(R u96 Z1440 96),Z5977,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 (R u101 Z2326 101) 109),(R (R Z6875 u54 54) u118 118),(R u109 (R u101 Z2326 101) 109),(R u109 (R u101 Z2326 101) 109)⟩,⟨Z3433,(R Z7538 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z645,Z4774,Z645,Z645⟩,⟨(R u96 Z1608 96),Z6244,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2484 112),Z7020,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3680,(R Z7716 u89 89),Z3680,Z3680⟩⟩,⟨⟨Z989,Z5116,Z989,Z989⟩,⟨Z1827,(R Z6494 u89 89),Z1827,Z1827⟩,⟨(R Z2892 u118 118),Z7155,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3884⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4274,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5618,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z6764,Z2136,Z2136⟩,⟨(R Z3236 u55 55),(R Z7441 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4558,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u21 Z1486 21),Z6030,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u109 Z2344 109),Z6926,(R u109 Z2344 109),(R u109 Z2344 109)⟩,⟨Z3488,(R Z7579 u89 89),Z3488,Z3488⟩⟩,⟨⟨(R Z718 u74 74),Z4910,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1652 96),(R Z6306 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7067,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3761,Z7748,Z3761,Z3761⟩⟩,⟨⟨(R Z1038 u82 82),Z5189,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1866 u108 108),Z6542,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2988,Z7305,Z2988,Z2988⟩,Z4014⟩⟩,⟨⟨⟨Z287,Z4342,Z287,Z287⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5697,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2197,(R Z6796 u82 82),Z2197,Z2197⟩,⟨Z3318,(R (R Z7474 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4642,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R (R Z6081 u54 54) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3524,Z7602,Z3524,Z3524⟩⟩,⟨⟨Z768,Z4942,Z768,Z768⟩,⟨Z1749,(R Z6350 u82 82),Z1749,Z1749⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7089 u82 82),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3830,Z7780,Z3830,Z3830⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5257,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1977,(R (R Z6582 u54 54) u118 118),Z1977,Z1977⟩,⟨Z3031,Z7326,Z3031,Z3031⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨Z141,Z4162,Z141,Z141⟩,⟨(R u119 Z1184 119),Z5404,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2038 48),Z6672,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3093,Z7382,Z3093,Z3093⟩⟩,⟨⟨Z336,Z4431,Z336,Z336⟩,⟨(R Z1410 u89 89),Z5869,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2238 u108 108),(R Z6836 u89 89),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3394,(R Z7522 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4737,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u32 Z1579 32),(R (R Z6150 u54 54) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),Z6995,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3637,(R Z7694 u89 89),Z3637,Z3637⟩⟩,⟨⟨Z936,Z5022,Z936,Z936⟩,⟨(R Z1812 u97 97),Z6414,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R Z7132 u54 54) u118 118),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,⟨Z3871,Z7831,Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z185,Z4226,Z185,Z185⟩,⟨(R u96 Z1229 96),Z5547,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z6733,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3180 u54 54),(R Z7409 u82 82),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z383,Z4502,Z383,Z383⟩,⟨(R u96 Z1450 96),Z5992,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 (R u101 Z2330 101) 109),Z6885,(R u109 (R u101 Z2330 101) 109),(R u109 (R u101 Z2330 101) 109)⟩,⟨Z3445,(R Z7550 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u109 Z651 109),Z4828,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u32 Z1637 32),Z6270,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7028 u54 54) u118 118),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3699,(R Z7721 u89 89),Z3699,Z3699⟩⟩,⟨⟨Z993,Z5125,Z993,Z993⟩,⟨Z1844,(R Z6506 u89 89),Z1844,Z1844⟩,⟨(R u113 Z2930 113),Z7160,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3927⟩⟩,⟨⟨⟨Z251,Z4290,Z251,Z251⟩,⟨Z1309,Z5660,Z1309,Z1309⟩,⟨(R u10 Z2145 10),Z6769,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u119 Z3255 119),Z7447,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u10 Z478 10),Z4578,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6046 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R Z6932 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3495,(R Z7585 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R Z723 u74 74),Z4923,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1656 96),Z6314,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7072,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3769,(R (R Z7754 u54 54) u118 118),Z3769,Z3769⟩⟩,⟨⟨(R u21 Z1044 21),Z5198,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R Z6550 u54 54) u118 118),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2994,(R Z7310 u82 82),Z2994,Z2994⟩,Z4038⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4362,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1369,Z5707,Z1369,Z1369⟩,⟨Z2205,(R Z6803 u82 82),Z2205,Z2205⟩,⟨Z3323,(R (R Z7482 u54 54) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z542,Z4666,Z542,Z542⟩,⟨(R u96 Z1546 96),Z6094,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2408 48),(R Z6956 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3559,(R (R Z7613 u54 54) u118 118),Z3559,Z3559⟩⟩,⟨⟨Z775,Z4956,Z775,Z775⟩,⟨Z1755,(R (R Z6360 u82 82) u89 89),Z1755,Z1755⟩,⟨Z2671,(R Z7094 u82 82),Z2671,Z2671⟩,⟨Z3847,Z7785,Z3847,Z3847⟩⟩,⟨⟨(R u21 Z1096 21),Z5337,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u119 (R u101 Z2006 101) 119),Z6596,(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨Z3044,(R Z7344 u89 89),Z3044,Z3044⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨Z161,Z4182,Z161,Z161⟩,⟨(R Z1195 u85 85),Z5416,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z6688 u54 54) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3104 u108 108),(R (R Z7389 u54 54) u118 118),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4446,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1418 32),Z5954,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),Z6842,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3412,(R Z7528 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z618,Z4751,Z618,Z618⟩,⟨(R u96 Z1599 96),Z6162,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),Z7000,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3644,(R Z7699 u89 89),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5063,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6425,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2840,Z7138,Z2840,Z2840⟩,⟨Z3875,(R (R Z7836 u54 54) u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4246,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1238 96),Z5576,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2105 u9 9) u45 45),Z6738,(R (R Z2105 u9 9) u45 45),(R (R Z2105 u9 9) u45 45)⟩,⟨Z3190,(R (R Z7418 u54 54) u118 118),Z3190,Z3190⟩⟩,⟨⟨Z392,Z4514,Z392,Z392⟩,⟨(R u96 Z1457 96),Z6005,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u109 Z2334 109),Z6891,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3455,(R Z7555 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u109 Z663 109),Z4852,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u96 Z1644 96),Z6285,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2512 113),Z7053,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3706,(R Z7730 u89 89),Z3706,Z3706⟩⟩,⟨⟨Z1010,Z5141,Z1010,Z1010⟩,⟨Z1850,(R (R (R Z6514 u54 54) u89 89) u118 118),Z1850,Z1850⟩,⟨Z2958,(R (R Z7166 u54 54) u118 118),Z2958,Z2958⟩,Z3982⟩⟩,⟨⟨⟨Z261,Z4310,Z261,Z261⟩,⟨(R u10 Z1315 10),Z5671,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2179,(R Z6779 u82 82),Z2179,Z2179⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7455,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4598,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6061,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 (R u109 Z2375 109) 112),Z6937,(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨Z3503,Z7591,Z3503,Z3503⟩⟩,⟨⟨Z745,Z4928,Z745,Z745⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6326,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7077 u54 54) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3793,(R (R Z7760 u54 54) u118 118),Z3793,Z3793⟩⟩,⟨⟨(R u21 Z1051 21),Z5222,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1951 101),Z6562,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2998,(R (R (R Z7315 u54 54) u82 82) u118 118),Z2998,Z2998⟩,Z4054⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4378,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1374,Z5747,Z1374,Z1374⟩,⟨Z2214,Z6809,Z2214,Z2214⟩,⟨Z3327,(R Z7494 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z550,Z4686,Z550,Z550⟩,⟨(R u96 Z1557 96),Z6118,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 (R u109 Z2428 109) 112),Z6969,(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,⟨Z3579,(R (R Z7618 u54 54) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4981,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1761 u97 97),(R Z6366 u82 82),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2675,Z7101,Z2675,Z2675⟩,⟨Z3854,(R (R Z7790 u54 54) u118 118),Z3854,Z3854⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5353,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u119 Z2013 119),Z6632,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3048,(R Z7351 u89 89),Z3048,Z3048⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1147 u82 82) u118 118),Z5363,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z2018 101),Z6646,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3054,Z7361,Z3054,Z3054⟩⟩,⟨⟨Z310,Z4406,Z310,Z310⟩,⟨Z1385,Z5784,Z1385,Z1385⟩,⟨Z2230,Z6816,Z2230,Z2230⟩,⟨Z3339,(R (R Z7512 u82 82) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z562 u67 67),Z4719,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1570,Z6132,Z1570,Z1570⟩,⟨(R u112 Z2433 112),(R Z6986 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3616,(R (R Z7626 u54 54) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4992,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1787 u3 3),(R (R (R Z6384 u54 54) u82 82) u118 118),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2680,(R Z7122 u89 89),Z2680,Z2680⟩,⟨Z3861,Z7820,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z178,Z4199,Z178,Z178⟩,⟨(R u32 Z1210 32),Z5480,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6716,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u109 Z3134 109),(R (R Z7400 u82 82) u89 89),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z357,Z4470,Z357,Z357⟩,⟨(R u32 Z1426 32),Z5970,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R (R Z6869 u54 54) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3427,(R (R (R Z7534 u54 54) u82 82) u118 118),Z3427,Z3427⟩⟩,⟨⟨(R (R Z640 u9 9) u45 45),Z4770,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,⟨(R u96 Z1605 96),(R Z6237 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),Z7016,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3660,(R Z7712 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R Z985 u67 67),Z5092,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1822,Z6444,Z1822,Z1822⟩,⟨(R u119 Z2872 119),Z7144,(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3881,(R (R Z7848 u54 54) u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4266,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1247 96),Z5597,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u109 Z2116 109),Z6745,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3233 u55 55),(R Z7437 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u65 Z443 65),Z4542,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1483 21),Z6018,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u109 (R u101 Z2339 101) 109),(R Z6918 u82 82),(R u109 (R u101 Z2339 101) 109),(R u109 (R u101 Z2339 101) 109)⟩,⟨Z3464,(R Z7564 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z695,Z4904,Z695,Z695⟩,⟨(R u96 Z1649 96),Z6298,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2551 113),Z7061,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3758,Z7738,Z3758,Z3758⟩⟩,⟨⟨Z1034,Z5176,Z1034,Z1034⟩,⟨Z1860,(R Z6530 u89 89),Z1860,Z1860⟩,⟨(R (R Z2971 u50 50) u57 57),Z7297,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4002⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4330,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5694,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6790,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7469 u54 54) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z531,Z4626,Z531,Z531⟩,⟨(R u32 Z1523 32),Z6076,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),Z6944,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3519,Z7598,Z3519,Z3519⟩⟩,⟨⟨Z761,Z4936,Z761,Z761⟩,⟨(R (R Z1735 u2 2) u50 50),Z6346,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2647,(R Z7085 u82 82),Z2647,Z2647⟩,⟨Z3827,Z7776,Z3827,Z3827⟩⟩,⟨⟨(R u21 Z1062 21),Z5239,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1963,Z6576,Z1963,Z1963⟩,⟨Z3018,Z7322,Z3018,Z3018⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1159 21),Z5375,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2030,(R (R Z6656 u54 54) u118 118),Z2030,Z2030⟩,⟨Z3080,Z7369,Z3080,Z3080⟩⟩,⟨⟨(R Z326 u3 3),Z4422,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1407 u89 89),Z5849,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2235,(R Z6832 u89 89),Z2235,Z2235⟩,⟨Z3385,(R (R (R (R Z7517 u54 54) u82 82) u89 89) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R u10 Z567 10),Z4734,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1576 32),Z6146,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),(R Z6991 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3620,(R Z7690 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5012,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,(R Z6400 u82 82),Z1796,Z1796⟩,⟨(R u119 Z2823 119),Z7128,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3866,(R (R Z7825 u54 54) u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z182,Z4214,Z182,Z182⟩,⟨(R u32 Z1218 32),Z5521,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6725,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3153 u117 117),(R Z7405 u82 82),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z378,Z4486,Z378,Z378⟩,⟨(R u96 Z1444 96),Z5978,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2327 109),(R (R Z6877 u54 54) u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3434,(R Z7546 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z647,Z4775,Z647,Z647⟩,⟨(R u32 Z1629 32),(R Z6250 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),(R (R Z7022 u54 54) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3684,(R Z7717 u89 89),Z3684,Z3684⟩⟩,⟨⟨Z990,Z5117,Z990,Z990⟩,⟨Z1828,(R Z6495 u89 89),Z1828,Z1828⟩,⟨(R u113 Z2921 113),Z7156,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4278,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5636,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u10 Z2140 10),(R Z6765 u82 82),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u119 Z3248 119),(R Z7442 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u10 Z471 10),Z4562,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1489,Z6038,Z1489,Z1489⟩,⟨Z2348,(R (R Z6927 u54 54) u118 118),Z2348,Z2348⟩,⟨Z3489,(R Z7581 u89 89),Z3489,Z3489⟩⟩,⟨⟨(R Z719 u74 74),Z4911,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1653 96),(R Z6307 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2603 113),(R Z7068 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3763,(R (R Z7749 u54 54) u118 118),Z3763,Z3763⟩⟩,⟨⟨(R Z1039 u82 82),Z5194,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1869 u108 108),Z6546,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2991,Z7306,Z2991,Z2991⟩,Z4018⟩⟩,⟨⟨⟨Z288,Z4346,Z288,Z288⟩,⟨(R (R Z1359 u74 74) u82 82),Z5702,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2198,(R Z6797 u82 82),Z2198,Z2198⟩,⟨Z3319,Z7477,Z3319,Z3319⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4646,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),(R (R Z6082 u54 54) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2401,(R Z6950 u82 82),Z2401,Z2401⟩,⟨Z3525,Z7603,Z3525,Z3525⟩⟩,⟨⟨Z771,Z4946,Z771,Z771⟩,⟨Z1751,(R Z6351 u82 82),Z1751,Z1751⟩,⟨Z2664,(R (R (R Z7090 u54 54) u82 82) u118 118),Z2664,Z2664⟩,⟨Z3831,Z7781,Z3831,Z3831⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5309,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z2001 u37 37) u55 55),(R (R Z6584 u54 54) u118 118),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z3032,(R (R Z7327 u54 54) u118 118),Z3032,Z3032⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨Z158,Z4166,Z158,Z158⟩,⟨(R u119 Z1192 119),Z5405,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2039 48),(R (R Z6680 u54 54) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3099 u108 108),(R (R Z7383 u54 54) u118 118),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z346,Z4434,Z346,Z346⟩,⟨(R Z1412 u89 89),Z5870,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2239 u108 108),(R Z6837 u89 89),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3395,(R Z7524 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4740,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u32 Z1580 32),(R (R Z6151 u54 54) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2460 48),(R (R Z6996 u54 54) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3639,(R Z7695 u89 89),Z3639,Z3639⟩⟩,⟨⟨Z941,Z5053,Z941,Z941⟩,⟨(R (R Z1813 u67 67) u97 97),Z6416,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7134,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,⟨Z3872,Z7832,Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z186,Z4230,Z186,Z186⟩,⟨(R u96 Z1232 96),Z5548,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),(R Z6734 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3181,(R Z7410 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z386,Z4506,Z386,Z386⟩,⟨(R u96 Z1451 96),Z5994,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2331 109),Z6886,(R u109 Z2331 109),(R u109 Z2331 109)⟩,⟨Z3446,(R Z7551 u82 82),Z3446,Z3446⟩⟩,⟨⟨(R u109 Z654 109),Z4831,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u32 Z1639 32),Z6272,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2506 113),(R (R Z7029 u54 54) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3701,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3701,Z3701⟩⟩,⟨⟨Z995,Z5128,Z995,Z995⟩,⟨Z1845,(R Z6508 u89 89),Z1845,Z1845⟩,⟨(R u113 Z2933 113),Z7161,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3931⟩⟩,⟨⟨⟨Z255,Z4298,Z255,Z255⟩,⟨Z1312,Z5662,Z1312,Z1312⟩,⟨(R u10 Z2146 10),Z6773,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3260,(R (R Z7448 u54 54) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4582,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6048 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),Z6933,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3496,(R Z7586 u89 89),Z3496,Z3496⟩⟩,⟨⟨Z724,Z4924,Z724,Z724⟩,⟨(R u96 Z1657 96),Z6316,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7073,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3771,Z7756,Z3771,Z3771⟩⟩,⟨⟨(R u21 Z1045 21),Z5200,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1924,(R (R Z6552 u54 54) u118 118),Z1924,Z1924⟩,⟨Z2995,(R Z7311 u82 82),Z2995,Z2995⟩,Z4042⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4366,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1371,Z5713,Z1371,Z1371⟩,⟨Z2206,(R Z6804 u82 82),Z2206,Z2206⟩,⟨Z3324,(R (R Z7490 u82 82) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z544,Z4670,Z544,Z544⟩,⟨(R u96 Z1547 96),Z6098,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2409 48),(R Z6957 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3560,Z7615,Z3560,Z3560⟩⟩,⟨⟨Z777,Z4969,Z777,Z777⟩,⟨Z1756,(R Z6361 u82 82),Z1756,Z1756⟩,⟨Z2672,Z7097,Z2672,Z2672⟩,⟨Z3848,Z7786,Z3848,Z3848⟩⟩,⟨⟨(R u21 Z1098 21),Z5342,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z2007 101),Z6598,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3045,(R Z7346 u89 89),Z3045,Z3045⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4186,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1201,Z5436,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z6702,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3105,(R (R Z7390 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4454,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1419 32),Z5955,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z6847,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3417,(R Z7529 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z620,Z4755,Z620,Z620⟩,⟨(R u96 Z1600 96),Z6164,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),Z7003,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3647,(R (R (R Z7700 u54 54) u89 89) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5064,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z6426,Z1818,Z1818⟩,⟨(R (R Z2862 u54 54) u55 55),Z7139,(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩,⟨Z3877,Z7840,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4250,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1241 96),Z5581,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u45 45) u57 57),Z6739,(R (R (R Z2108 u9 9) u45 45) u57 57),(R (R (R Z2108 u9 9) u45 45) u57 57)⟩,⟨Z3191,Z7420,Z3191,Z3191⟩⟩,⟨⟨Z398,Z4518,Z398,Z398⟩,⟨(R u96 Z1458 96),Z6006,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u109 (R u101 Z2335 101) 109),Z6894,(R u109 (R u101 Z2335 101) 109),(R u109 (R u101 Z2335 101) 109)⟩,⟨Z3456,(R Z7556 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z665 u69 69),Z4859,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1645 96),Z6286,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2514 113),(R Z7054 u82 82),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3716,(R Z7732 u89 89),Z3716,Z3716⟩⟩,⟨⟨Z1011,Z5142,Z1011,Z1011⟩,⟨Z1851,(R (R (R Z6516 u54 54) u89 89) u118 118),Z1851,Z1851⟩,⟨Z2959,Z7170,Z2959,Z2959⟩,Z3986⟩⟩,⟨⟨⟨Z262,Z4314,Z262,Z262⟩,⟨Z1316,Z5679,Z1316,Z1316⟩,⟨(R Z2183 u108 108),Z6780,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7456 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z512,Z4606,Z512,Z512⟩,⟨Z1519,Z6062,Z1519,Z1519⟩,⟨(R u112 (R u109 Z2376 109) 112),Z6939,(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3505,(R (R Z7592 u54 54) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z746,Z4929,Z746,Z746⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6330 u54 54) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),Z7079,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3794,(R (R Z7762 u54 54) u118 118),Z3794,Z3794⟩⟩,⟨⟨(R u21 Z1052 21),Z5224,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u101 Z1954 101),Z6563,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2999,(R Z7317 u82 82),Z2999,Z2999⟩,Z4058⟩⟩,⟨⟨⟨Z300,Z4386,Z300,Z300⟩,⟨Z1375,Z5749,Z1375,Z1375⟩,⟨Z2226,Z6811,Z2226,Z2226⟩,⟨Z3328,(R Z7495 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z554,Z4690,Z554,Z554⟩,⟨(R u96 Z1558 96),Z6120,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 (R u109 Z2429 109) 112),Z6970,(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,⟨Z3591,Z7620,Z3591,Z3591⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4984,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1762 u97 97),(R Z6373 u82 82),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2676,(R (R Z7102 u54 54) u118 118),Z2676,Z2676⟩,⟨Z3855,Z7794,Z3855,Z3855⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5357,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z2014 101),(R (R Z6634 u54 54) u118 118),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3049,(R Z7352 u89 89),Z3049,Z3049⟩,Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30035 ok30035)
