import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s38078 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 7600959370658021179432) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486237360290627659) (lf 747686058225090572) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098120) (lf 9076536752677232869390) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387172460931514421) (lf 8855337970971087274030) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7583965263) (lf 1157532867380150308) (lf 7583965263) (lf 7583965263)) (node (lf 7986913395) (lf 8560235090792355086362) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282175623) (lf 9298059812248247402512) (lf 12282175623) (lf 12282175623)) (node (lf 8389107757) (lf 8855401027962940342330) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 5239505895649074839560) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 8781596026274342125606) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319069) (lf 9150341752166807830558) (lf 1319069) (lf 1319069)) (node (lf 117111478853765) (lf 9298276019115222040654) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604059) (lf 9076707886164538376200) (lf 8523604059) (lf 8523604059)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 9371873823335123632168) (lf 3020201997) (lf 3020201997)) (node (lf 5167996941) (lf 1157515273717448718) (lf 5167996941) (lf 5167996941)) (node (lf 1925323) (lf 8560181040999756775438) (lf 1925323) (lf 1925323))) (node (node (lf 113809185431687) (lf 1080983770423492698) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 9298113871936450363438) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 1157536166049300518) (lf 14027399313) (lf 14027399313)) (node (lf 13724918087124272185396) (lf 9076545771971115532324) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1515673) (lf 6198817661073102192664) (lf 1515673) (lf 1515673)) (node (lf 8523341879) (lf 7896134315027861192776) (lf 8523341879) (lf 8523341879)) (node (lf 14564384981) (lf 8559928836122088685576) (lf 14564384981) (lf 14564384981)) (node (lf 1702428836518117434) (lf 9076707919149887209540) (lf 1702428836518117434) (lf 1702428836518117434))) (node (node (lf 99517413499013) (lf 8043618172535514284062) (lf 99517413499013) (lf 99517413499013)) (node (lf 179226167279687) (lf 9372062999808240975958) (lf 179226167279687) (lf 179226167279687)) (node (lf 778329) (lf 7305604284502109274124) (lf 778329) (lf 778329)) (lf 3391773))) (node (node (node (lf 110510650499207) (lf 3309929) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819226791) (lf 9372080988917983051816) (lf 12819226791) (lf 12819226791)) (node (lf 61028331806795) (lf 1157560353694859278) (lf 61028331806795) (lf 61028331806795)) (node (lf 1648379043718479918) (lf 7453223280784909303834) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 82208726765350394861289480) (lf 6198817656675055681552) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655833) (lf 9371864822732938641460) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610195) (lf 1044942876494856260) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511223) (lf 8781559996377811468324) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119857371906203) (lf 6420178592157042720796) (lf 119857371906203) (lf 119857371906203)) (node (lf 96718788214909369626001440) (lf 9372081006510169096264) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6107586635) (lf 7305649318299359805448) (lf 6107586635) (lf 6107586635)) (node (lf 115457138711701987074490430) (lf 8781596043866528170054) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 96218610196615) (lf 9371873817837565493278) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 1157502079175065608) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 7453232280287582666764) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326247))) (node (node (node (lf 7379454317793767399558) (lf 3178869) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702673) (lf 8855419034664868462636) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717255) (lf 945844442769276954) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 7748515301152875118618) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295474329) (lf 7600842263873569800208) (lf 14295474329) (lf 14295474329)) (node (lf 16711622809) (lf 9372026953419035902006) (lf 16711622809) (lf 16711622809)) (node (lf 16443449557) (lf 1157555959674814538) (lf 16443449557) (lf 16443449557)) (node (lf 1144050661371723958) (lf 8560172046994641551398) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 34636696870927) (lf 9371783744745506291740) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 9298276018015710412876) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810525) (lf 7453367386077380771848) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 9076897073632771997770) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241161) (lf 7895990182247599030312) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 945830697196208136) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 7231817309306648477710) (lf 16040927463) (lf 16040927463)) (lf 3178821)))) (node (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 9150485872852442087464) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 181425459003467) (lf 891801246301208588) (lf 181425459003467) (lf 181425459003467)) (node (lf 128108608430249) (lf 7748380186566983991310) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443187381) (lf 8855355985369596788782) (lf 16443187381) (lf 16443187381)) (node (lf 5436448785) (lf 1157536165915082788) (lf 5436448785) (lf 5436448785)) (node (lf 7986896979) (lf 8781695098869074690074) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429905055) (lf 7896134284241535614992) (lf 14429905055) (lf 14429905055)) (node (lf 12685107357) (lf 8855419042361449857082) (lf 12685107357) (lf 12685107357)) (node (lf 16577650887) (lf 7453115184498247565320) (lf 16577650887) (lf 16577650887)) (node (lf 8523849843) (lf 9076843010646034153510) (lf 8523849843) (lf 8523849843))) (node (node (lf 29140078370853) (lf 7600842271570151194654) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311429) (lf 9298140914424935563348) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523604047) (lf 9076743914961557405704) (lf 8523604047) (lf 8523604047)) (lf 3326223))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 8043744278822639026216) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082885) (lf 882794047180668942) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389238829) (lf 8560199055398266290190) (lf 8389238829) (lf 8389238829))) (node (node (lf 783713206245908614) (lf 1144046259834699888) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639143) (lf 9150548926545760272430) (lf 12416639143) (lf 12416639143)) (node (lf 5839167571) (lf 1044926383820439590) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 8560172045895129923620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 7600842268271616311320) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 8043744296414825070664) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 6051225685288554807304) (lf 14564368585) (lf 14564368585)) (node (lf 8389566525) (lf 9076743947946906239044) (lf 8389566525) (lf 8389566525))) (node (node (lf 1026919682631073957) (lf 9371783745845017919518) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 113812943986823) (lf 9372063002007264231514) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827025) (lf 8781343810401557757964) (lf 1827025) (lf 1827025)) (lf 3408159))) (node (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040583343) (lf 7527109346167288709164) (lf 16040583343) (lf 16040583343)) (node (lf 43435743043599) (lf 1157516374034399258) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090799) (lf 9002749782979330211866) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 6862900443329807499280) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825541145) (lf 7896107283534492270646) (lf 3825541145) (lf 3825541145)) (node (lf 64327672045637) (lf 1157560357318737988) (lf 64327672045637) (lf 64327672045637)) (node (lf 65428660084791) (lf 8781596025174830497828) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286173) (lf 9371657643955939688476) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 9298086866831360507980) (lf 1564833) (lf 1564833)) (node (lf 121510733439179) (lf 8781388844198808289288) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061708313116862) (lf 9003056051943247773766) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 127005875364007) (lf 9298140884738121613342) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 738678858701897736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 7305793435686459179020) (lf 1876163) (lf 1876163)) (lf 3424565))) (node (node (node (lf 42333143965709) (lf 3211639) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 9298239971626505338924) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717199) (lf 1157552657918656538) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 9076680874462378754074) (lf 1974385) (lf 1974385))) (node (node (lf 12147990661) (lf 9371729694952907980816) (lf 12147990661) (lf 12147990661)) (node (lf 4228341787) (lf 8855337977568157040698) (lf 4228341787) (lf 4228341787)) (node (lf 1761367) (lf 1071972170840522834) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7453376409769309945894) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844549646) (lf 9371864809538799108124) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1728707) (lf 8043744299713359953998) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 9002893888271801679880) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 9003083080138081812562) (lf 3416479) (lf 3416479))) (node (node (lf 89464347826477860678565896) (lf 9297942731852075089960) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906181) (lf 1071945231127920648) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 8559982882616152113166) (lf 16577847527) (lf 16577847527)) (lf 3293509)))) (node (node (node (node (lf 1155205) (lf 3293523) (lf 1155205) (lf 1155205)) (node (lf 15772115117) (lf 8855355982071061905448) (lf 15772115117) (lf 15772115117)) (node (lf 981897982156300482) (lf 1157540562351046668) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9150666052579048063176) (lf 9076545759876487626766) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43432789811215) (lf 981891932425502760) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482917) (lf 7822347324439237607470) (lf 1482917) (lf 1482917)) (node (lf 14027448525) (lf 1157552658589745188) (lf 14027448525) (lf 14027448525)) (node (lf 68727329415253) (lf 9076897047244492931098) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117659959279768) (lf 9298239956233342550032) (lf 117659959279768) (lf 117659959279768)) (node (lf 12684992669) (lf 9150666026733141884986) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 9076428662987640897544) (lf 8120901719) (lf 8120901719)) (node (lf 8389550139) (lf 7453376426261984362564) (lf 8389550139) (lf 8389550139))) (node (node (lf 160532187643941) (lf 9297942726354516951070) (lf 160532187643941) (lf 160532187643941)) (node (lf 8412634141899923931268) (lf 8855419057754612645974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070927) (lf 9003083039456151584776) (lf 14967070927) (lf 14967070927)) (lf 3490065))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 8855419032465845207080) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769924) (lf 1157533965415399438) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 200119438377004) (lf 9002956941965119864846) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 927837191354310790) (lf 5829855753602429288464) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819292327) (lf 9298239972726016966702) (lf 12819292327) (lf 12819292327)) (node (lf 7718232147) (lf 1098969579348983846) (lf 7718232147) (lf 7718232147)) (node (lf 1117027413064843444) (lf 7453376408669798318116) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 6107144219) (lf 8043618169236979400728) (lf 6107144219) (lf 6107144219)) (node (lf 12819292319) (lf 9371909869724328706120) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 7453178234893030866952) (lf 16711884953) (lf 16711884953)) (node (lf 140754468700348) (lf 9076870048736472842308) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1368103) (lf 8043699237328807100446) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 9372081032898448162936) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810641) (lf 7305649320498383061004) (lf 1810641) (lf 1810641)) (lf 3227941))) (node (node (node (lf 110511187370117) (lf 3244399) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719405) (lf 8043699245025388494892) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 1157532866709061658) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 7453232287984164061210) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114908697043081) (lf 9150296708473952649232) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639145) (lf 9371864823832450269238) (lf 12416639145) (lf 12416639145)) (node (lf 14564368595) (lf 1157552660871446598) (lf 14564368595) (lf 14564368595)) (node (lf 13798705064518622036022) (lf 9003056033251550101540) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10537361549) (lf 6862972507520915324956) (lf 10537361549) (lf 10537361549)) (node (lf 1548449) (lf 9298122895628379537484) (lf 1548449) (lf 1548449)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 9076897071433748742214) (lf 1056893) (lf 1056893))) (node (node (lf 1035923583082487942) (lf 9372026940224896368670) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259970569) (lf 882794046778015752) (lf 57729259970569) (lf 57729259970569)) (node (lf 128658297356482) (lf 8560181039900245147660) (lf 128658297356482) (lf 128658297356482)) (lf 3350935))) (node (node (node (lf 1207006484530167821) (lf 3375481) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12483739828) (lf 9372080991117006307372) (lf 12483739828) (lf 12483739828)) (node (lf 8781650092566125297862) (lf 1157559254988521498) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 8781541976481743814682) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 98966516727940) (lf 7527109330774125920272) (lf 98966516727940) (lf 98966516727940)) (node (lf 1564859) (lf 9371864826031473524794) (lf 1564859) (lf 1564859)) (node (lf 12618104422856315822162) (lf 1108000965712068690) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950943288) (lf 9002902911963730853926) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14966579343) (lf 8855419025868775440412) (lf 14966579343) (lf 14966579343)) (node (lf 1459212463857270853) (lf 9371909873022863589454) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 8560181037701221892104) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 97318121824393) (lf 8855256902879259574312) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 1098953084527083528) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 6125057700878335901710) (lf 16577781927) (lf 16577781927)) (lf 3227975)))) (node (node (node (node (lf 1613957) (lf 3424599) (lf 1613957) (lf 1613957)) (node (lf 15704998060) (lf 7896134297435675148328) (lf 15704998060) (lf 15704998060)) (node (lf 1679437) (lf 1157560353560641548) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 8781532962685419290638) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1216014783430656015) (lf 981896882039767116) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16443187381) (lf 9150512897748741242926) (lf 16443187381) (lf 16443187381)) (node (lf 14027432137) (lf 882796797234806822) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 7748380198661611896868) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1261056277933719577) (lf 9372080975723843518480) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4228341791) (lf 9372062984415078187066) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 7231763262812585050120) (lf 5973385241) (lf 5973385241)) (node (lf 8523571259) (lf 9076689904751377694788) (lf 8523571259) (lf 8523571259))) (node (node (lf 125905692598437) (lf 9297978755151535980574) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 9150666042126304673878) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 9002650696090946486284) (lf 17114587351) (lf 17114587351)) (lf 3424537))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 9298239969427482083368) (lf 61026049777679) (lf 61026049777679)) (node (lf 990904631520952460) (lf 1157540562485264398) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856700463) (lf 9076897040647423164430) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898509) (lf 6862891436130552741904) (lf 44531361898509) (lf 44531361898509)) (node (lf 2023607) (lf 9372080992216517935150) (lf 2023607) (lf 2023607)) (node (lf 117661972979906) (lf 891820489163980868) (lf 117661972979906) (lf 117661972979906)) (node (lf 69827109511283) (lf 9002902910864219226148) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 102815008792731) (lf 9371864807339775852568) (lf 102815008792731) (lf 102815008792731)) (node (lf 516153) (lf 9298239987019668127816) (lf 516153) (lf 516153)) (node (lf 6241869851) (lf 9002704737087451774984) (lf 6241869851) (lf 6241869851)) (node (lf 8523800671) (lf 8781560015069509140550) (lf 8523800671) (lf 8523800671))) (node (node (lf 161631296618535) (lf 8043708244528061857822) (lf 161631296618535) (lf 161631296618535)) (node (lf 7896134315035445444742) (lf 141302814277665) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105561) (lf 9002749775282748817420) (lf 2105561) (lf 2105561)) (lf 3211559))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583703081) (lf 9371864818334892130348) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 909815645750247450) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407143362735) (lf 9002758790178584969242) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 679963) (lf 9150341744470226436112) (lf 679963) (lf 679963)) (node (lf 12416622745) (lf 9371909859828724056118) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 1157560357452955718) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 9076897052742051069988) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12684861581) (lf 8043618171436002656284) (lf 12684861581) (lf 12684861581)) (node (lf 2105529) (lf 9371927886321861476428) (lf 2105529) (lf 2105529)) (node (lf 999920078253867162) (lf 8781397851398063046664) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105597) (lf 9076743951245441122378) (lf 2105597) (lf 2105597))) (node (node (lf 26940786663461) (lf 8855211866882985787432) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 909815644542287880) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 9076743917160580661260) (lf 16443547845) (lf 16443547845)) (lf 3473729))) (node (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 7896026214343152943150) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125265038) (lf 1157560354500165658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 8560199061995336056858) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 116560313417860) (lf 7527172381168909221904) (lf 116560313417860) (lf 116560313417860)) (node (lf 8389107771) (lf 9298086856935755857978) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 1157560359734657128) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 8781559997477323096102) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270365) (lf 9150666010240467468316) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 9371927887421373104206) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 7748542312855034740744) (lf 16980353237) (lf 16980353237)) (lf 3293449)) (node (node (lf 97318121808009) (lf 7527109343968265453608) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 725157614727577612) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 7748371179367729233934) (lf 66528037642313) (lf 66528037642313)) (lf 3457353))))) (node (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 6789194545579406164104) (lf 7896107275837910876200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290627659) (lf 1157516373094875148) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098088) (lf 7231871352502177021966) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 774704907479523460) (lf 3244411) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363716799950966136868) (lf 9150485876150976970798) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465169) (lf 891802896977936420) (lf 5436465169) (lf 5436465169)) (node (lf 958579) (lf 8781596019677272358938) (lf 958579) (lf 958579))) (node (node (lf 14429659271) (lf 8043699229632225706000) (lf 14429659271) (lf 14429659271)) (node (lf 8389107741) (lf 9150548933142830039098) (lf 8389107741) (lf 8389107741)) (node (lf 14430134471) (lf 5682227753418909384712) (lf 14430134471) (lf 14430134471)) (node (lf 9445854497302812229816) (lf 9002956955159259398182) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319065) (lf 8043555122140730982430) (lf 1319065) (lf 1319065)) (node (lf 125907571875973) (lf 9372062995410194464846) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376087583) (lf 8560235080896750436360) (lf 6376087583) (lf 6376087583)) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 8855392010868080934952) (lf 11879686309) (lf 11879686309)) (node (lf 5436448781) (lf 747686058359308302) (lf 5436448781) (lf 5436448781)) (node (lf 8389533773) (lf 9002902898769591320590) (lf 8389533773) (lf 8389533773))) (node (node (lf 113811198713999) (lf 1144034165206794330) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424767508519) (lf 9371900848231422787630) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948497) (lf 945847186716147745) (lf 16174948497) (lf 16174948497)) (node (lf 13724936101522781667380) (lf 7305793448880598712356) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1777817) (lf 6862900447727854010392) (lf 1777817) (lf 1777817)) (node (lf 4228243487) (lf 8855365006862502707272) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 8781289765007005958152) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936029745210) (lf 8560235113882099269700) (lf 1702429936029745210) (lf 1702429936029745210))) (node (node (lf 125906229502117) (lf 8855274911780210950174) (lf 125906229502117) (lf 125906229502117)) (node (lf 179226167328839) (lf 9150666044325327929434) (lf 179226167328839) (lf 179226167328839)) (node (lf 106390194915959185433296928) (lf 7453178237092054122508) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440925))) (node (node (node (lf 92919001325703) (lf 3342697) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745419407) (lf 8855220876281263800364) (lf 11745419407) (lf 11745419407)) (node (lf 44535523106831) (lf 738678859909857306) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740299874350) (lf 7748371185964799000602) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849072140) (lf 6420178585559972954128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 8855419039062914973748) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045651) (lf 1157552660737228868) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440148023) (lf 9002920925262728740900) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983952629915) (lf 6862900449926877265948) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564861) (lf 7822347340931912024140) (lf 1564861) (lf 1564861)) (node (lf 50033349713947) (lf 7453223270889304653832) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388959) (lf 9002956972751445442630) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 100616656707719) (lf 8043744273325080887326) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453701) (lf 725157614459142152) (lf 44535120453701) (lf 44535120453701)) (node (lf 2900082) (lf 7748380185467472363532) (lf 2900082) (lf 2900082)) (lf 3457321))) (node (node (node (lf 7379454317793767399556) (lf 3277173) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686383) (lf 9150566939844758159404) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 945840592800858138) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 8560172040397571784730) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12147957893) (lf 7895990169053459496976) (lf 12147957893) (lf 12147957893)) (node (lf 9150418326558640242840) (lf 9372062982216054931510) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832804037) (lf 1157559258209747018) (lf 14832804037) (lf 14832804037)) (node (lf 1144050661371592886) (lf 8781532975879558823974) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52228882915343) (lf 7527172387765978988572) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 9372062994310682837068) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 7748515291257270468616) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 8781695129655400267858) (lf 3252619) (lf 3252619))) (node (node (lf 26940786647049) (lf 8043564134837543878696) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125705) (lf 1157540562082611208) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 7305604285601620901902) (lf 16577798375) (lf 16577798375)) (lf 3195205)))) (node (node (node (node (lf 1122437) (lf 3457359) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 9298059825442386935848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 181425459019851) (lf 1157533965281181708) (lf 181425459019851) (lf 181425459019851)) (node (lf 136904835899593) (lf 8560036925811680657422) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685058213) (lf 9150503890549486485550) (lf 12685058213) (lf 12685058213)) (node (lf 7583965257) (lf 945846092506480676) (lf 7583965257) (lf 7583965257)) (node (lf 942163) (lf 9003056027753991962650) (lf 942163) (lf 942163))) (node (node (lf 14429905031) (lf 8855364976076177129488) (lf 14429905031) (lf 14429905031)) (node (lf 16980091067) (lf 9150566947541339553850) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061571270) (lf 7748263089678137262088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523849819) (lf 9003083055948826001446) (lf 8523849819) (lf 8523849819))) (node (node (lf 1315079681447624741) (lf 8043564129339985739806) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125908377182341) (lf 9298239993616737894484) (lf 125908377182341) (lf 125908377182341)) (node (lf 6375989279) (lf 8781695088973470040072) (lf 6375989279) (lf 6375989279)) (lf 3408145))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 12684992653) (lf 8855401018067335692328) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 882783600947789838) (lf 114912724082829) (lf 114912724082829)) (node (lf 200119438671948) (lf 9002920913168100835342) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 927828394321764486) (lf 1135043458626453624) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515703) (lf 9371909855430677545006) (lf 1515703) (lf 1515703)) (node (lf 6107603027) (lf 1157552658723962918) (lf 6107603027) (lf 6107603027)) (node (lf 1135043461982748884) (lf 8781532974780047196196) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 2080612379) (lf 7379517368183718068248) (lf 2080612379) (lf 2080612379)) (node (lf 12819325087) (lf 8855401035659521736776) (lf 12819325087) (lf 12819325087)) (node (lf 16711885013) (lf 6125012661583527231496) (lf 16711885013) (lf 16711885013)) (node (lf 1024093) (lf 8781695121958818873412) (lf 1024093) (lf 1024093))) (node (node (lf 1026915284316102788) (lf 7600959365160463040542) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023060679) (lf 9298276037806919712880) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105567) (lf 9076491715581447454732) (lf 2105567) (lf 2105567)) (lf 3522847))) (node (node (node (lf 92918464454789) (lf 3309933) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040452239) (lf 8043618180232095678508) (lf 16040452239) (lf 16040452239)) (node (lf 61029271330891) (lf 882790193923629082) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507192058031) (lf 9076536759274302636058) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97316511015049) (lf 7379409277394614468624) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639529) (lf 8855337975369133785142) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230546) (lf 1157536168196784198) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975031351) (lf 9002956954059747770404) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958042) (lf 7379454319987958022172) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105535) (lf 8855392030659290234956) (lf 2105535) (lf 2105535)) (node (lf 121510733439131) (lf 9002749773083725561864) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881518900173848766) (lf 9076843028238220197958) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 127005338427527) (lf 9371927861033094037534) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874311) (lf 1157515273314795528) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 7748515293456293724172) (lf 1925351) (lf 1925351)) (lf 3506485))) (node (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686377) (lf 9372026947921477763116) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 1071945232335880218) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211049) (lf 7453376403172240179226) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295474309) (lf 7379517363785671557136) (lf 14295474309) (lf 14295474309)) (node (lf 1548475) (lf 9150485882748046737466) (lf 1548475) (lf 1548475)) (node (lf 65426915254343) (lf 1157555960211685458) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393833) (lf 7748524314949199642662) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10671579279) (lf 8043708243428550230044) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 8855401038958056620110) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 9076680864566774104072) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 9076870056433054236754) (lf 3449251) (lf 3449251))) (node (node (lf 97318121824421) (lf 9371729708147047514152) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502109321) (lf 1157555955245629448) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 8781343811501069385742) (lf 16040911047) (lf 16040911047)) (lf 3342661)))) (node (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 15772115119) (lf 9150503887250951602216) (lf 15772115119) (lf 15772115119)) (node (lf 1053955576194228418) (lf 1157552656979132428) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9150666052579048063144) (lf 7305793436785970806798) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43433863553039) (lf 1144021519950659638) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443154597) (lf 7896134300734210031662) (lf 16443154597) (lf 16443154597)) (node (lf 14027448521) (lf 1157555957124677668) (lf 14027448521) (lf 14027448521)) (node (lf 64329148440629) (lf 7231871364596804927524) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117659959230598) (lf 9372026932528314974224) (lf 117659959230598) (lf 117659959230598)) (node (lf 16980091053) (lf 9298239979323086733370) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 5682236760618164142088) (lf 5973401625) (lf 5973401625)) (node (lf 8389353531) (lf 7748524331441874059332) (lf 8389353531) (lf 8389353531))) (node (node (lf 160532187676709) (lf 9371729702649489375262) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412670170696942895236) (lf 9150566962934502342742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587355) (lf 9076897037348888281096) (lf 17114587355) (lf 17114587355)) (lf 3522833))) (node (node (node (lf 22541666230281) (lf 3195235) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 9150566937645734903848) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1157536164438687758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 9076743918260092289038) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 8043465042451602014224) (lf 1187857) (lf 1187857)) (node (lf 1564855) (lf 9372026949020989390894) (lf 1564855) (lf 1564855)) (node (lf 12470512453668972429395) (lf 1157559255793827878) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1135041811574325428) (lf 7748524313849688014884) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 50031738724379) (lf 9297996766251510611992) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 8855419050058031251528) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 7748326140072920563720) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 9076897070334237114436) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 30239724216359) (lf 9298077834343338311710) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 88521021857818) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105565) (lf 7453223273088327909388) (lf 2105565) (lf 2105565)) (lf 3309861))) (node (node (node (lf 110512261111941) (lf 3260783) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719377) (lf 8855355984270085161004) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465414) (lf 891801247240732698) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 7748380193164053757978) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252850316) (lf 9297870661063897497616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 7822347328837284118582) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 1157555959406379078) (lf 121510330785989) (lf 121510330785989)) (node (lf 13798732086116386258998) (lf 9076843009546522525732) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12684861595) (lf 9371765730346996776988) (lf 12684861595) (lf 12684861595)) (node (lf 2105533) (lf 8855419052257054507084) (lf 2105533) (lf 2105533)) (node (lf 120410684874907) (lf 7453232278088559411208) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 8560235117180634153034) (lf 1056889) (lf 1056889))) (node (node (lf 1035927981128999046) (lf 9298275992726942973982) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485877828) (lf 1157532865501102088) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 7748542315054057996300) (lf 16443580645) (lf 16443580645)) (lf 3375425))) (node (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 1491124) (lf 7600869301964008489006) (lf 1491124) (lf 1491124)) (node (lf 8191291231262545068174) (lf 1107970178647597082) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 9002902905366661087258) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 116558702772356) (lf 8043618164838932889616) (lf 116558702772356) (lf 116558702772356)) (node (lf 12819325083) (lf 7896134307331279798330) (lf 12819325083) (lf 12819325083)) (node (lf 119311441748167) (lf 1157560358258262098) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 9076689888258703278118) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104910) (lf 9150566931048665137180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178125984563269) (lf 8855419053356566134862) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353243) (lf 8781541966586139164680) (lf 16980353243) (lf 16980353243)) (lf 3383707)) (node (node (lf 101716168335497) (lf 9150404808059149271080) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 1157559253780561928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 7231862345302922264590) (lf 15503777959) (lf 15503777959)) (lf 3260743)))) (node (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 15704998062) (lf 8043708250025619996712) (lf 15704998062) (lf 15704998062)) (node (lf 5167996997) (lf 725164211931660302) (lf 5167996997) (lf 5167996997)) (node (lf 9150666052578913616040) (lf 9002893891570336563214) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1216014783430770703) (lf 1144026468625399884) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685058213) (lf 9298086850338686091310) (lf 12685058213) (lf 12685058213)) (node (lf 16174948557) (lf 1157532867514368038) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 8560036937906308562980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028833030774792) (lf 6198808653873847435288) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341883) (lf 8855355999663247949896) (lf 8523341883) (lf 8523341883)) (node (lf 8120901705) (lf 7305550239107557474312) (lf 8120901705) (lf 8120901705)) (node (lf 7718264891) (lf 7748542345840383574084) (lf 7718264891) (lf 7718264891))) (node (node (lf 99517145063557) (lf 9371765731446508404766) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468220762757857351) (lf 9298239994716249522262) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 9076437672385918910476) (lf 14967038111) (lf 14967038111)) (lf 3490073))) (node (node (node (lf 1188989886728896521) (lf 3342691) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702695) (lf 9372026945722454507560) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989720716) (lf 1157552657113350158) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438094895) (lf 6125057707475405668378) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854089) (lf 7379400270195359711248) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292327) (lf 9371765743541136310324) (lf 12819292327) (lf 12819292327)) (node (lf 119860996235458) (lf 1157533969039278148) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528440377431) (lf 9076689887159191650340) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 120409073885339) (lf 8855419023669752184856) (lf 120409073885339) (lf 120409073885339)) (node (lf 516145) (lf 9372026963314640552008) (lf 516145) (lf 516145)) (node (lf 6376087635) (lf 9076491713382424199176) (lf 6376087635) (lf 6376087635)) (node (lf 8523800639) (lf 9002920943954426413126) (lf 8523800639) (lf 8523800639))) (node (node (lf 161631833489447) (lf 8855364983772758523934) (lf 161631833489447) (lf 161631833489447)) (node (lf 8486430125394151096454) (lf 141303216980001) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1777825) (lf 9076536751577721241612) (lf 1777825) (lf 1777825)) (lf 3227943))) (node (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703057) (lf 7896134299634698403884) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967751) (lf 909811795781828634) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773255855) (lf 9076545766473557393434) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 18388500506) (lf 7379472327789397770256) (lf 18388500506) (lf 18388500506)) (node (lf 16711622837) (lf 8855419040162426601526) (lf 16711622837) (lf 16711622837)) (node (lf 14295916741) (lf 945866983227408458) (lf 14295916741) (lf 14295916741)) (node (lf 140204310192311) (lf 7305793449980110340134) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14832345229) (lf 8855274910680699322396) (lf 14832345229) (lf 14832345229)) (node (lf 1450145) (lf 9150666036628746534988) (lf 1450145) (lf 1450145)) (node (lf 999920078253801626) (lf 9002758780282980319240) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105593) (lf 8781695125257353756746) (lf 2105593) (lf 2105593))) (node (node (lf 31338833174565) (lf 9297933724652820332584) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 1157536164036034568) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 9076842996352382992396) (lf 16443547813) (lf 16443547813)) (lf 3506497))) (node (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 9150404811357684154414) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092016033906830) (lf 747687708901818404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731607728) (lf 8781559990880253329434) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671562887) (lf 7600959357463881646096) (lf 10671562887) (lf 10671562887)) (node (lf 4094074925) (lf 9371873833230728282170) (lf 4094074925) (lf 4094074925)) (node (lf 14564384967) (lf 1157559260625666158) (lf 14564384967) (lf 14564384967)) (node (lf 136905775456473) (lf 9002920926362240368678) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270361) (lf 9298239962830412316700) (lf 270361) (lf 270361)) (node (lf 125907840344261) (lf 9150666037728258162766) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 8560199052099731406856) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 128105521160357) (lf 8855274917277769089064) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 725164211797442572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 8560027918612425900046) (lf 66528037642281) (lf 66528037642281)) (lf 3490121))))) (node (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 8043681228427855724584) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181424653697099) (lf 882794047046451212) (lf 181424653697099) (lf 181424653697099)) (node (lf 1621357445551554600) (lf 7305658328797149446158) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 918820095555379332) (lf 3277179) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622757) (lf 9298059828740921819182) (lf 12416622757) (lf 12416622757)) (node (lf 5436448841) (lf 1157533966891794468) (lf 5436448841) (lf 5436448841)) (node (lf 7852679251) (lf 9002956948562189631514) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905049) (lf 9298077826646756917264) (lf 14429905049) (lf 14429905049)) (node (lf 12685107381) (lf 9298122885732774887482) (lf 12685107381) (lf 12685107381)) (node (lf 16577650899) (lf 7231754255613330292744) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302006923448) (lf 9076743931454231822374) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319057) (lf 6862972508620426952734) (lf 1319057) (lf 1319057)) (node (lf 125908377247941) (lf 9372081009808703979598) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054863) (lf 8781596009781667708936) (lf 6376054863) (lf 6376054863)) (lf 3244303))) (node (node (node (lf 1171591) (lf 3408225) (lf 1171591) (lf 1171591)) (node (lf 11879686285) (lf 9150539916047970631720) (lf 11879686285) (lf 11879686285)) (node (lf 6241755205) (lf 1157516373229092878) (lf 6241755205) (lf 6241755205)) (node (lf 8389533741) (lf 9076689875064563744782) (lf 8389533741) (lf 8389533741))) (node (node (lf 113811198697607) (lf 1117024662070427760) (lf 113811198697607) (lf 113811198697607)) (node (lf 65425170161703) (lf 8043744282121173909550) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 945847192018108454) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 7453367401470543560740) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416393353) (lf 8043492068447412797464) (lf 12416393353) (lf 12416393353)) (node (lf 8523341855) (lf 9150512912042392404040) (lf 8523341855) (lf 8523341855)) (node (lf 16711885015) (lf 9002650693891923230728) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 8781596042767016542276) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 9150422816960100646942) (lf 125906229436549) (lf 125906229436549)) (node (lf 118211393167559) (lf 9298239996915272777818) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 7748326142271943819276) (lf 1827037) (lf 1827037)) (lf 3490077))) (node (node (node (lf 110511187370119) (lf 3178861) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452263) (lf 9297942734051098345516) (lf 16040452263) (lf 16040452263)) (node (lf 52232104534087) (lf 747682203089248282) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735787) (lf 8560027925209495666714) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 82209907429036952849072136) (lf 6641539514444890226704) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 9298140896832749518900) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158341) (lf 1157555959272161348) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975260759) (lf 9076707901557701165092) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 119859250954395) (lf 8043492070646436053020) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564857) (lf 8855365009061525962828) (lf 1564857) (lf 1564857)) (node (lf 6107586587) (lf 7748371176069194350600) (lf 6107586587) (lf 6107586587)) (node (lf 1153061708850118878) (lf 9076743949046417866822) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 127005875314855) (lf 8855419026968287068190) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964805) (lf 1157503178686709768) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 8781397853597086302220) (lf 1892581) (lf 1892581)) (lf 3522857))) (node (node (node (lf 1155085) (lf 3342709) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 9298140892434703007788) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491851) (lf 1157540563290570778) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 8781532969282489057306) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295441541) (lf 8855220860888101011472) (lf 14295441541) (lf 14295441541)) (node (lf 1531963) (lf 9372080996614564446262) (lf 1531963) (lf 1531963)) (node (lf 16443416773) (lf 1157560357721391178) (lf 16443416773) (lf 16443416773)) (node (lf 1117028512710705334) (lf 9002893904764476096550) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10551960982613844549658) (lf 8043699236229295472668) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1630403) (lf 9372081008709192351820) (lf 1630403) (lf 1630403)) (node (lf 6241869853) (lf 8560172030501967134728) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 9003056058540317540434) (lf 3318163) (lf 3318163))) (node (node (lf 31338833158153) (lf 8855220874082240544808) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 1044923633363648520) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7453178238191565750286) (lf 15638257863) (lf 15638257863)) (lf 3227973)))) (node (node (node (node (lf 11074084997) (lf 3162451) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 9371846801737359360040) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 1157536164304470028) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474212521) (lf 8781397854696597929998) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171471) (lf 878304192522305566) (lf 1171471) (lf 1171471)) (node (lf 1548469) (lf 9298077843139431333934) (lf 1548469) (lf 1548469)) (node (lf 5436416017) (lf 1157540563961659428) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 9076843004048964386842) (lf 2007157) (lf 2007157))) (node (node (lf 100066162573446) (lf 9150512881256066826256) (lf 100066162573446) (lf 100066162573446)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 8781280757807751200776) (lf 5973401685) (lf 5973401685)) (node (lf 8523849787) (lf 9076870032243798425638) (lf 8523849787) (lf 8523849787))) (node (node (lf 1315079681447624741) (lf 8855220868584682405918) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670172896167502018) (lf 9372026969911710318676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523603999) (lf 9003056017858387312648) (lf 8523603999) (lf 8523603999)) (lf 3440913))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 9150548923247225389096) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 1157532865903755278) (lf 121509793849541) (lf 121509793849541)) (node (lf 200119438671916) (lf 8560235084195285319694) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 927837190414786694) (lf 1144052856904466556) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16577405111) (lf 9371927869829187059758) (lf 16577405111) (lf 16577405111)) (node (lf 7718215763) (lf 1071947981584711718) (lf 7718215763) (lf 7718215763)) (node (lf 1135043461982748852) (lf 9002893903664964468772) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 32437673631771) (lf 9371765728147973521432) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 9150548940839411433544) (lf 17114325179) (lf 17114325179)) (node (lf 14564368537) (lf 7231817306008113594376) (lf 14564368537) (lf 14564368537)) (node (lf 1024061) (lf 9076843027138708570180) (lf 1024061) (lf 1024061))) (node (node (lf 1026919682362613892) (lf 7896107270340352737310) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118210990497927) (lf 9372063014101892137072) (lf 118210990497927) (lf 118210990497927)) (node (lf 1826977) (lf 6125057699778824273932) (lf 1826977) (lf 1826977)) (lf 3178789))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384938639) (lf 7527172396562072010796) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 882794047985975322) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 7231871359099246788634) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114910844559503) (lf 8043492064049366286352) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120639513) (lf 9150485880549023481910) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262711230532) (lf 1157540566243360838) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13798732086666477846614) (lf 9076743930354720194596) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 85837127663781805736280076) (lf 7379472334386467536924) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9371900864724097204300) (lf 1548473) (lf 1548473)) (node (lf 121510733373595) (lf 9076536749378697986056) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 9003083073541012045894) (lf 2105473) (lf 2105473))) (node (node (lf 819750800968704134) (lf 9150666011339979096094) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57730333745223) (lf 747686057956655112) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 7453376395475658784780) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686353) (lf 9298276000423524368428) (lf 16174686353) (lf 16174686353)) (node (lf 131405532684431) (lf 1157555956453589018) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211025) (lf 7748524308352129875994) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295670941) (lf 9150404794865009737744) (lf 14295670941) (lf 14295670941)) (node (lf 12685107355) (lf 8043699252721969889338) (lf 12685107355) (lf 12685107355)) (node (lf 65426781003847) (lf 1157559258746617938) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393785) (lf 8560181054193896308774) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12819095707) (lf 8043744272225569259548) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 9150548944137946316878) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 7453376393276635529224) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 9076897078030818508882) (lf 3482023) (lf 3482023))) (node (node (lf 92919941079177) (lf 7379517376979811090472) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1098953083653988360) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 9002704740385986658318) (lf 16040911015) (lf 16040911015)) (lf 3162439)))) (node (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 12483674284) (lf 9298077839840896450600) (lf 12483674284) (lf 12483674284)) (node (lf 1053962173263995074) (lf 1157555955514064908) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8855486620552901755048) (lf 7453367389375915655182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43433863667727) (lf 918841538850160698) (lf 43433863667727) (lf 43433863667727)) (node (lf 2007221) (lf 8043708253324154880046) (lf 2007221) (lf 2007221)) (node (lf 16174948559) (lf 1157559255659610148) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 7305658340891777351716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117659959279750) (lf 9298275985030361579536) (lf 117659959279750) (lf 117659959279750)) (node (lf 4228341815) (lf 9372026955618059157562) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 6051171642093026263048) (lf 5973385289) (lf 5973385289)) (node (lf 8523767899) (lf 8560181070686570725444) (lf 8523767899) (lf 8523767899))) (node (node (lf 99517413531813) (lf 7379517371482252951582) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 9298140915524447191126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967070879) (lf 6051171644292049518604) (lf 14967070879) (lf 14967070879)) (lf 3358995))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189316623) (lf 9371927866530652176424) (lf 26941189316623) (lf 26941189316623)) (node (lf 936861435992506508) (lf 945844441963970574) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574799) (lf 8781695092272004923406) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 5829873768000938803216) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499303) (lf 9298276001523035996206) (lf 1499303) (lf 1499303)) (node (lf 120410953392339) (lf 1107976778603741222) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040562678857908) (lf 8560181053094384680996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3959676955) (lf 8043699234030272217112) (lf 3959676955) (lf 3959676955)) (node (lf 12819226783) (lf 9150566955237920948296) (lf 12819226783) (lf 12819226783)) (node (lf 6241869907) (lf 8559982879317617229832) (lf 6241869907) (lf 6241869907)) (node (lf 2089087) (lf 7748542346939895201862) (lf 2089087) (lf 2089087))) (node (node (lf 1324087980348211239) (lf 9371864810638310735902) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007486173319) (lf 141300398063649) (lf 127007486173319) (lf 127007486173319)) (node (lf 1810593) (lf 7748371178268217606156) (lf 1810593) (lf 1810593)) (lf 3326245))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702993) (lf 9150503889449974857772) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 1157533966220705818) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485231) (lf 8560036932408750424090) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252850312) (lf 9371657637358869921808) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 9298086854736732602422) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 1098987171535028294) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 9003083054849314373668) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14832345243) (lf 7527109337371195686940) (lf 14832345243) (lf 14832345243)) (node (lf 1515697) (lf 9150566957436944203852) (lf 1515697) (lf 1515697)) (node (lf 999920078253867210) (lf 7748380183268449107976) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056881) (lf 8781596046065551425610) (lf 1056881) (lf 1056881))) (node (node (lf 1035927981531652230) (lf 9372080983420424912926) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485877768) (lf 891801246032773128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 8560235083095773691916) (lf 15638241477) (lf 15638241477)) (lf 3408193))) (node (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (node (lf 1523892) (lf 7379517380278345973806) (lf 1523892) (lf 1523892)) (node (lf 8781587041621250719886) (lf 1107974029354909722) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074417) (lf 9076689881661633511450) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 116560313417880) (lf 9297996761853464100880) (lf 116560313417880) (lf 116560313417880)) (node (lf 1532059) (lf 8043708259921224646714) (lf 1532059) (lf 1532059)) (node (lf 135804250415315) (lf 1157555961688080488) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 7748542329347709157414) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1318945) (lf 9298140883638609985564) (lf 1318945) (lf 1318945)) (node (lf 178126521434181) (lf 9150566958536455831630) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853149) (lf 9002902895471056437256) (lf 14832853149) (lf 14832853149)) (lf 3178761)) (node (node (lf 128105521160359) (lf 9371765736944066543656) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 1107974028146950152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 7305649321597894688782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293511)))) (node (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 8855364989270316662824) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1157509776159227918) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 9076680867865308987406) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365063) (lf 981897981551394894) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443220149) (lf 9371873826633658515502) (lf 16443220149) (lf 16443220149)) (node (lf 14027432081) (lf 891803996489564198) (lf 14027432081) (lf 14027432081)) (node (lf 13724936103172250681428) (lf 8781397866791225835556) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10330573028833030774792) (lf 6862891440528599253016) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228309039) (lf 9298077857433082495048) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 7453124191697502322696) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936701030490) (lf 8781560013969997512772) (lf 1702429936701030490) (lf 1702429936701030490))) (node (node (lf 125906229469349) (lf 7527109338470707314718) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468220762757857351) (lf 9372026971011221946454) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587343) (lf 6051225687487578062860) (lf 17114587343) (lf 17114587343)) (lf 3522841))) (node (node (node (lf 1188989886728962057) (lf 3178857) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702671) (lf 9298275998224501112872) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 1157555955648282638) (lf 1695823) (lf 1695823)) (node (lf 1648386740367253582) (lf 7231862351899992031258) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 44531361898505) (lf 7526974222785304559632) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577388711) (lf 8855355988668131672116) (lf 16577388711) (lf 16577388711)) (node (lf 119861130453186) (lf 1157536168062566468) (lf 119861130453186) (lf 119861130453186)) (node (lf 66528440377399) (lf 7748542328248197529636) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 120409073901723) (lf 9372026936926361485336) (lf 120409073901723) (lf 120409073901723)) (node (lf 1056831) (lf 9298276015816687157320) (lf 1056831) (lf 1056831)) (node (lf 6376087627) (lf 6125057697579801018376) (lf 6376087627) (lf 6376087627)) (node (lf 8523735135) (lf 9076707920249398837318) (lf 8523735135) (lf 8523735135))) (node (node (lf 161631833538599) (lf 9150512888952648220702) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486466154191170060422) (lf 141303619682337) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105553) (lf 7231871351402665394188) (lf 2105553) (lf 2105553)) (lf 3260711))) (node (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702701) (lf 8043708252224643252268) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 1157536165243994138) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017742) (lf 7305793443383040573466) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10537345157) (lf 7527046280379342618640) (lf 10537345157) (lf 10537345157)) (node (lf 12416524441) (lf 9150566945342316298294) (lf 12416524441) (lf 12416524441)) (node (lf 16443416787) (lf 1157540566511796298) (lf 16443416787) (lf 16443416787)) (node (lf 135805189939383) (lf 7453367402570055188518) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8117414157133615939724) (lf 9150422815860589019164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 9298239989218691383372) (lf 2105521) (lf 2105521)) (node (lf 990912328639266970) (lf 9076545756577952743432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105585) (lf 9003056054142271029322) (lf 2105585) (lf 2105585))) (node (node (lf 22542605918217) (lf 7379481348182792060968) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 945830694041690120) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 6051225688587089690638) (lf 15369543845) (lf 15369543845)) (lf 3522881))) (node (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299813) (lf 7600896323561772761134) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465229) (lf 1157516374705487908) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464106941382832) (lf 9002920919765170602010) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282224793) (lf 7896107262643771342864) (lf 12282224793) (lf 12282224793)) (node (lf 8389107765) (lf 8855392020763685584954) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068499) (lf 1157560360137310318) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238745) (lf 9076707902657212792870) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270353) (lf 9372026939125384740892) (lf 270353) (lf 270353)) (node (lf 112713432342661) (lf 9298239990318203011150) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832738461) (lf 8781559980984648679432) (lf 14832738461) (lf 14832738461)) (lf 3178765)) (node (node (lf 128104447385737) (lf 9150422822457658785832) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 738678858970333196) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 8781388847497343172622) (lf 62129453998121) (lf 62129453998121)) (lf 3539273))))) (node (node (node (node (node (lf 13020217476) (lf 3293515) (lf 13020217476) (lf 13020217476)) (node (lf 8560081976655523119240) (lf 8855337967672552390696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1486237360290627659) (lf 1157532865769537548) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361843598065704) (lf 7453232281387094294542) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515701) (lf 8043699246124900122670) (lf 1515701) (lf 1515701)) (node (lf 7583965261) (lf 909817295487451172) (lf 7583965261) (lf 7583965261)) (node (lf 974963) (lf 9076743924857162055706) (lf 974963) (lf 974963))) (node (node (lf 12282224775) (lf 9371864802941729341456) (lf 12282224775) (lf 12282224775)) (node (lf 12685107373) (lf 9371909862027747311674) (lf 12685107373) (lf 12685107373)) (node (lf 14967038151) (lf 7305541231908302716936) (lf 14967038151) (lf 14967038151)) (node (lf 9445854496202495295672) (lf 9003056034351061729318) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351717) (lf 7379481342685233922078) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 9150566961834990714964) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 9002956938666584981512) (lf 6376054815) (lf 6376054815)) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 9298113868637915480104) (lf 12684992677) (lf 12684992677)) (node (lf 5167947789) (lf 882783596853862414) (lf 5167947789) (lf 5167947789)) (node (lf 7583932461) (lf 7748542316153569624078) (lf 7583932461) (lf 7583932461))) (node (node (lf 113811198828687) (lf 1135039060579942512) (lf 113811198828687) (lf 113811198828687)) (node (lf 1396180759832100919) (lf 8855401021365870575662) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 50033618231379) (lf 1157540564095877158) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 7748515306650433257508) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14563877001) (lf 9297870665461944008728) (lf 14563877001) (lf 14563877001)) (node (lf 12819325111) (lf 9371873840927309676616) (lf 12819325111) (lf 12819325111)) (node (lf 14564384921) (lf 9076437670186895654920) (lf 14564384921) (lf 14564384921)) (node (lf 1024117) (lf 9002956971651933814852) (lf 1024117) (lf 1024117))) (node (node (lf 810742502202318980) (lf 9297996769550045495326) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486189767) (lf 9298276025712291807322) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827033) (lf 8559982881516640485388) (lf 1827033) (lf 1827033)) (lf 3359007))) (node (node (node (lf 110512261111943) (lf 3195245) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226767) (lf 9371765739143089799212) (lf 12819226767) (lf 12819226767)) (node (lf 61028197556295) (lf 747686059164614682) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192090831) (lf 8781388854094412939290) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 82209907429036952849055752) (lf 6715326490739862650896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 9372026952319524274228) (lf 8120639541) (lf 8120639541)) (node (lf 64327403610181) (lf 1157559257807093828) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975260727) (lf 8560235096289913225252) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 119859250970779) (lf 9297870667660967264284) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564849) (lf 9150512914241415659596) (lf 1564849) (lf 1564849)) (node (lf 6107521051) (lf 8560027915313891016712) (lf 6107521051) (lf 6107521051)) (node (lf 1153061708849987774) (lf 8781695123058330501190) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 127004935774343) (lf 9150566932148176764958) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259987013) (lf 725164211529007112) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 9002758782482003574796) (lf 1925349) (lf 1925349)) (lf 3391797))) (node (node (node (lf 24740957921293) (lf 3162487) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 9150666019036560490540) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 1044923634571608090) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 9002893898167406329882) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295670937) (lf 9150368766067990708240) (lf 14295670937) (lf 14295670937)) (node (lf 4094124059) (lf 7896107285733515526202) (lf 4094124059) (lf 4094124059)) (node (lf 9003002018649834406084) (lf 1157552661676752978) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050110474928310) (lf 9076680881059448520742) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 86441664369572614550798350) (lf 9298077833243826683932) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 8855392031758801862734) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 8781532959386884407304) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 9076843034835289964626) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 9150368779262130241576) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 1157552656710696968) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 7748326143371455447054) (lf 15638257831) (lf 15638257831)) (lf 3260741)))) (node (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (node (lf 12550791341) (lf 8043699242826365239336) (lf 12550791341) (lf 12550791341)) (node (lf 8634058124478226456770) (lf 945844441829752844) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136904835670185) (lf 9002758783581515202574) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 25840603766799) (lf 981891931754414110) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443220149) (lf 9371864819434403758126) (lf 16443220149) (lf 16443220149)) (node (lf 7583965201) (lf 1044925284308811812) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867123) (lf 9076870025646728658970) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117658348617862) (lf 9371873810140984098832) (lf 117658348617862) (lf 117658348617862)) (node (lf 12685058205) (lf 9371927876426256826426) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 9002641686692668473352) (lf 5973401673) (lf 5973401673)) (node (lf 8389550171) (lf 9076897053841562697766) (lf 8389550171) (lf 8389550171))) (node (node (lf 160531650773029) (lf 9150368773764572102686) (lf 160531650773029) (lf 160531650773029)) (node (lf 7822338331541218279556) (lf 9298276022413756923988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070935) (lf 9076842994153359736840) (lf 14967070935) (lf 14967070935)) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 9371909852132142661672) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 891801246435426318) (lf 112713566560397) (lf 112713566560397)) (node (lf 200118633070636) (lf 8781596013080202592270) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 927837191354318991) (lf 5756068777307456864272) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639143) (lf 9150666020136072118318) (lf 12416639143) (lf 12416639143)) (node (lf 6107619411) (lf 1157555957258895398) (lf 6107619411) (lf 6107619411)) (node (lf 1135043461982617780) (lf 9076680879959936892964) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50029859676187) (lf 7527109335172172431384) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 9298122893429356281928) (lf 12819292335) (lf 12819292335)) (node (lf 16711885001) (lf 7305604282303086018568) (lf 16711885001) (lf 16711885001)) (node (lf 140754468896956) (lf 9003083072441500418116) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1026919682631049348) (lf 9150485867354883948574) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127007083520135) (lf 9372081028500401651824) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810649) (lf 7231862344203410636812) (lf 1810649) (lf 1810649)) (lf 3195173))) (node (node (node (lf 92919001325701) (lf 3211631) (lf 92919001325701) (lf 92919001325701)) (node (lf 8781505959783715618958) (lf 7600977387255553949740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61029271330887) (lf 882790198017556506) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735727) (lf 7305658335394219212826) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316510998665) (lf 8855148803294062952464) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639157) (lf 9371846809433940754486) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 1044943976006484038) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798732086666477846582) (lf 8781695104366632828964) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 10478164998020239958028) (lf 6715398554930970476572) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548465) (lf 8855401037858544992332) (lf 1548465) (lf 1548465)) (node (lf 122610245066955) (lf 7231871349203642138632) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056895) (lf 9076870049835984470086) (lf 1056895) (lf 1056895))) (node (node (lf 1035927981531660455) (lf 9298239963929923944478) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259986953) (lf 1157516372826439688) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 7748524300655548481548) (lf 1925315) (lf 1925315)) (lf 3522871))) (node (node (node (lf 1207006484530069517) (lf 3342711) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12550856885) (lf 9372062976718496792620) (lf 12550856885) (lf 12550856885)) (node (lf 131406606491791) (lf 1098966830100152346) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584210993) (lf 8560181047596826542106) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295670917) (lf 9371765723749927010320) (lf 14295670917) (lf 14295670917)) (node (lf 12685107355) (lf 9298077849736501100602) (lf 12685107355) (lf 12685107355)) (node (lf 12617996333166656897094) (lf 1108000964973576225) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 66528306077785) (lf 8781541983078813581350) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 122606218076303) (lf 8855401011470265925660) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459212463857270853) (lf 9298122896727891165262) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853205) (lf 7748524298456525225992) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 9076897090125446414440) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402149) (lf 8043600163634562908200) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 1098966828892192776) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 9076491716680959082510) (lf 16577781959) (lf 16577781959)) (lf 3211591)))) (node (node (node (node (lf 1351813) (lf 3539285) (lf 1351813) (lf 1351813)) (node (lf 15704899756) (lf 9371864816135868874792) (lf 15704899756) (lf 15704899756)) (node (lf 1053962173398212802) (lf 1157559254048997388) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9150634525732254580904) (lf 7748515294555805351950) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1215997190170869775) (lf 981894683016511560) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416622757) (lf 8855364992568851546158) (lf 12416622757) (lf 12416622757)) (node (lf 14027448465) (lf 1157560355171254308) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 7453232293481722200100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 9372062961325334003728) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 9298276008120105762874) (lf 4228341807) (lf 4228341807)) (node (lf 8120901717) (lf 6124958618387998687240) (lf 8120901717) (lf 8120901717)) (node (lf 8523767867) (lf 8781541999571487998020) (lf 8523767867) (lf 8523767867))) (node (node (lf 95119098552453) (lf 9150404802561591132190) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 9371927891819419615318) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 6124958620587021942796) (lf 14967038159) (lf 14967038159)) (lf 3408153))) (node (node (node (lf 40134926016521) (lf 3260771) (lf 40134926016521) (lf 40134926016521)) (node (lf 34637770711055) (lf 9150666016837537234984) (lf 34637770711055) (lf 34637770711055)) (node (lf 990906280989769868) (lf 945833995731091470) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574767) (lf 9076842997451894620174) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854093) (lf 6198808649475800924176) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388711) (lf 9372062977818008420398) (lf 16577388711) (lf 16577388711)) (node (lf 981902380739748034) (lf 1157560355305472038) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2023543) (lf 8781541981979301953572) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 9298077831044803428376) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 9371927884122838220872) (lf 17114325151) (lf 17114325151)) (node (lf 6241869899) (lf 8781343808202534502408) (lf 6241869899) (lf 6241869899)) (node (lf 8523800687) (lf 8560199086184591867974) (lf 8523800687) (lf 8523800687))) (node (node (lf 1324087980348211239) (lf 7896134291938117009438) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466157489772093634) (lf 141300800765985) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777873) (lf 8781388846397831544844) (lf 1777873) (lf 1777873)) (lf 3162407))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670225) (lf 9298077842039919706156) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967755) (lf 909811792090505242) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452463) (lf 8781397861293667696666) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7674638256168252833928) (lf 7379454313390888255504) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 9371900852629469298742) (lf 12416622761) (lf 12416622761)) (node (lf 14832804051) (lf 1157559257941311558) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672183) (lf 9076870031144286797860) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121506572230797) (lf 7600896313666168111132) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515681) (lf 9298140910026889052236) (lf 1515681) (lf 1515681)) (node (lf 8191345281055680184474) (lf 8560036922513145774088) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105599) (lf 9002956974950468698186) (lf 2105599) (lf 2105599))) (node (node (lf 1384489) (lf 7379472340983537303592) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 1157533965012746248) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 9002956940865608237068) (lf 15638241445) (lf 15638241445)) (lf 3440961))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 1523894) (lf 7600878309163263246382) (lf 1523894) (lf 1523894)) (node (lf 8781650092566125297806) (lf 1107970179386490906) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 7748542322750639390746) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 116560313385092) (lf 9371783738148436525072) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094124061) (lf 8855364999165921312826) (lf 4094124061) (lf 4094124061)) (node (lf 14564384979) (lf 1157559260223012968) (lf 14564384979) (lf 14564384979)) (node (lf 113643749955257345633878072) (lf 8560199068592405823526) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270367) (lf 9371927859933582409756) (lf 270367) (lf 270367)) (node (lf 178126521466949) (lf 9298140911126400680014) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832804045) (lf 9076689871766028861448) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 128104447402121) (lf 7379535391378320605224) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 1157560353292206088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 7453223274187839537166) (lf 1908841) (lf 1908841)) (lf 3342663)))) (node (node (node (node (lf 1122439) (lf 3539287) (lf 1122439) (lf 1122439)) (node (lf 4094009381) (lf 9150512894450206359592) (lf 4094009381) (lf 4094009381)) (node (lf 6241755211) (lf 738678859104550926) (lf 6241755211) (lf 6241755211)) (node (lf 1958123) (lf 7748524301755060109326) (lf 1958123) (lf 1958123))) (node (node (lf 96216999387271) (lf 981902379597906006) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443154597) (lf 8855392014166615818286) (lf 16443154597) (lf 16443154597)) (node (lf 16174948553) (lf 1157533967026012198) (lf 16174948553) (lf 16174948553)) (node (lf 13724936103172250681396) (lf 9002758795676143108132) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1253513) (lf 8043483061248158040088) (lf 1253513) (lf 1253513)) (node (lf 4228309023) (lf 9371864833728054919240) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 7748272096877392019464) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936701030458) (lf 9002920942854914785348) (lf 1702429936701030458) (lf 1702429936701030458))) (node (node (lf 125905424130181) (lf 7600896314765679738910) (lf 125905424130181) (lf 125905424130181)) (node (lf 179225630408775) (lf 9298276023513268551766) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 6125012663782550487052) (lf 17114587295) (lf 17114587295)) (lf 3375389))) (node (node (node (lf 92918464454791) (lf 3211625) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040468655) (lf 9372062974519473537064) (lf 16040468655) (lf 16040468655)) (node (lf 44535523139655) (lf 1157559254183215118) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740367253550) (lf 7305649328194964455450) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 44533509398537) (lf 8043483056850111528976) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655861) (lf 9150503893848021368884) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 1157540566109143108) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 8560199067492894195748) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102265185861787) (lf 9372080980121890029592) (lf 102265185861787) (lf 102265185861787)) (node (lf 466993) (lf 9372062992111659581512) (lf 466993) (lf 466993)) (node (lf 6376087579) (lf 7231862342004387381256) (lf 6376087579) (lf 6376087579)) (node (lf 8523735103) (lf 8560235114981610897478) (lf 8523735103) (lf 8523735103))) (node (node (lf 100617059377319) (lf 9298086841542593069086) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 725156514947497992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1712289) (lf 7305658327697637818380) (lf 1712289) (lf 1712289)) (lf 3309863))) (node (node (node (lf 7379454317793297612932) (lf 3506545) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702697) (lf 8043744281021662281772) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 945840589646340122) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 7453367395972985421850) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147990681) (lf 7379481334988652527632) (lf 12147990681) (lf 12147990681)) (node (lf 16711622825) (lf 9150666024534118629430) (lf 16711622825) (lf 16711622825)) (node (lf 14564368581) (lf 1157552661139882058) (lf 14564368581) (lf 14564368581)) (node (lf 1144050661371723990) (lf 7748515307749944885286) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1302559) (lf 9297996768450533867548) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 9372026965513663807564) (lf 2105505) (lf 2105505)) (node (lf 999919527894007962) (lf 7305793433487435923464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3187075) (lf 9076843030437243453514) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241189) (lf 7600842277067709333544) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 945844441561317384) (lf 110514274869385) (lf 110514274869385)) (node (lf 1099005867796758692) (lf 6125012664882062114830) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3547567))) (node (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363716799950966136868) (lf 7600959373956556062766) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465225) (lf 882795697723179044) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011328954544) (lf 9076707896060143026202) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14429708441) (lf 9150485859658302554128) (lf 14429708441) (lf 14429708441)) (node (lf 4094009373) (lf 8043744288718243676218) (lf 4094009373) (lf 4094009373)) (node (lf 14967038163) (lf 1157560360539963508) (lf 14967038163) (lf 14967038163)) (node (lf 136905641238713) (lf 8560235097389424853030) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319071) (lf 7379454321087469649950) (lf 1319071) (lf 1319071)) (node (lf 125908377215173) (lf 9372026966613175435342) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353181) (lf 9002920909869565952008) (lf 16980353181) (lf 16980353181)) (lf 3244301)) (node (node (lf 128104984289417) (lf 7527172394363048755240) (lf 128104984289417) (lf 128104984289417)) (node (lf 50033081294923) (lf 1157515273583230988) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 9002749776382260445198) (lf 66527500509225) (lf 66527500509225)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p38078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc43987691026133235ac7590eae2b941bc8ad70eb62b8c34a837b0eba2b843e180310c4a291c2de85b906ba0d641fc820d041600bc0ca85f303aa1ad467b866b048a33ea3e1c7570eb62b8c3ae8ae10eb22b942de85b906ba0d643e185f70bf627d485b83fb041a189431185dd148e2b440ca837915761ad434b8bf2a16f1d5c3ae8ae10eb62b8c3e185fb13ea014c0238893000d42d63c6876b21531e6408d47c38eae1d74570875915ca16f42d986250c46291c56890ad0f8642a421d806500f20204477895302fa096c2b68303214a1e2c3b487a1029d42b63ab875d15c21d645728625148e1d6c571889306b20b2c16682c7215a27d44968abb20ee038c855c02b000d1f0e3ab875b15c62b5c3ac8ae50d2a1f0c5f38bf30ba61aaa3e1c7570eb62b8c56b85170eb22b9434a874d0dee21e43b687c310ea1dac3c6875d15c2188c5688625148e16f42d9835d06a642ac852843b04620dec1f6818719ee07a435a819513e94296032807911de05f485250b3874242c61ba90af9f461fb2856c2cb059a27d402b892ca157096412d89f500aa23ba854c7570eba2b843ac8ae506f2429e3118ad0a14b123c06350a38a8e3372850c797023142762de835f06ba427284fcfdd0c25427603c80d6a0931a5428b85690dee132c8248872a13342641bb509b8ebe1eb40c950998fd61ed40c95097a01e06ea84ac7b3212720843f450918c1217423cec7710f39423e023908d80a6001a845c56d029d42261b990878b861f84332c87f1061198e33285cb0cc5421634385c2a107176c7e34b558eba1d6c5aa86231745420615c86e09f8310747e0507f8b7a16e400a800907f541f601d87b70eeb21fc3ba50078f82401c1d0507b8a0641ca83cc02d20e541de1328195040541d6288875305860c7436183410dea41343eb507386ca0efa834c49920d141c6825814ea08f082c1048265208d41462d5875720a122261a585ab02e51d062d187411112208a831c1810aea418a837c7c7050541b60c08309064e0d82835c5d7035941a61bc83f2a0c716442e043db86c6124c2c8906307b6170420685290729419e0e08202a0cb301460383608cff1d7433f50638ade15c41ca5061881a11ca82fc61f0cbd4176335864087b7124c1ed85c0a0b7416c0498091130d416e4d5808f14fd4166101820d0bce075282bc363072541560ca820c87b70f6c239505386ca0ea4003505188e611e430e865ea09f1dc4417504d8ed621d2825c5a30f42221c412457d830215f4040815ca093221c409482b8ede20ac2d150478bb606ba444c88b11114116105802f07f1410e6408c7f06c12ffe2ea839297fb2ffc5fe8360a083053c14187a310ee1f2281fc5e70ba140f6186826506c140ee2ee8430a07300bc003502786c6409a81bc29101e140d62248f129fd3170c7f481b8a067026c3c287f0a0570c0c81550318c3e40be2f485d08f0b21ac3c2502d86ce188420b43b786ca0eda3a0c74f0e8140ae3a8856d0682053c3ea9029910e1e823ecc7550ce20d0442d885d0fb1409e26d84baa04b21ac44150238452020a810c291052a36e2422c87f1089407e3af88450c6140763af88450c55290e3ac8a431519406e34185c2a03316f42d9801f000e003c004843aa02f0d741a9801b002a08c24fdc5bd06be0d7403c80d293ef1d743ad89fd13ee17e44fd4fff9ffe0e7a80ac8210fe9404e14881aca02306e40c8900f9fb21eda806c11f01e52e663ae875b1731402e7d5839e8ecf1d9c3e050098f820e8c803c7670fed40160eb81e103be2fdc64b800d0355400e2248a44a0031d743ad86110c260f040eb839f03723ffe3fa88210f7d3ff61e083c7079e33245fb800f07213fee00780069ff3005c0034adf8eba1d6c2fe85ff15bd2e662fe85ff17313fde0078f94948b29142e1480390d6200a7facc6d01b233aa3dac7670f693fce1b38015085e0e52406cfa3101903be07780069fe3007c0034811904220427f7c5c3106e203e42a880e9fdb0f7430841b7836e3fae2e18fe98f7222044194fe783be06427f2c23903793f8e1e3839e9fc300540034fdf88423f527eec5c50eba1d6c2de85b90bca0fcc30d4fdb89b21aaa7ecc87f0f591df643f877c9faf006426d80f89fab1d942044fd39efa200a7e8c04101a93f3e2f18cfc9f9b1b2c55b4fcb85721b8a7e4c6cb0d862e0a7e3c75b0eb23f1614986ac948b20e47df840a94871d743ac8a4514853f0e41a8f909f8310247d283729f7f20844034fbd9912077c66f4fbb9902077c6614fb98d1e1d9640385c30eca20e27dbc7b9036d3ed63b087b91f3a09da7d9c029000d3ec62238faf88163eb61d18fab9f1620027d4c41b1f4f10241bb8fa58ffe3e8e43f87e09f431d6c3ab85010dbd3e7e0eb81b89f3b0a840de4a458eba1d6431386291561290e522862314853e6e01280069f331d6c3ac82950d593e5e00485cf1f2b00740034f9388360dda7c8c6810b853e3e2e183a31f1b20cc7c5c8810fdd3e266368ce10a8633aa3b1c7631f0f20d42e14a738eb61d645398a990d2e2a6a7c2c7610f7206f27c1cb790c6e2dca7c0c5030979101e40384069eff189c3148ba49efb21ac41a4f7b91021ee27bcc75d0eae091432f4f77888e102a7bac75b0eb21d5c37186df04de17143564f7386ba0d640df82049ee316f42dc83a507e1) (ReplayFast.packedGroup 6 0x241c0be87c90bee1d6c5b1874d110e2d3428b869505fa1bdc560887b01be1dbc49c879b0231010652380550eae1d745af875916ca226c003876100ca1f243ad8b630e9a16f41af835d12d202140bc856d0606053c3d0803f0ed2285c30d87d504b2010406a809f013a2a3c4da832305960d02443c7c90bee1d6c3ab8b630eb22d943a680e101da24e4560851f05f900fe2de835f06ba0d6401f88ef04050bf634b82fd05021bdc3e3888710e52c7e3ad875716c60b34161893902020202578c3ed07212b961bb8ad1a12a064255dc5d31f311d861ae80550eae1d645b2875d16be0d4c3b04a4780aa1d5c3ac8b650eba2d7c1ae835300221d8611887608f9301543ad875716c61d745af835d06a62b4411887c9142e17ec523907f001201cc58f8be7006e241a523c75b0eae2d8c3ae8b5f0f92285c2fd80551922226c003802b1956077400f8be68f930154568835306ba08c43ab889b0f470d6410682050f1700840b0c009000d04767c685c280ab0a443ad875716c61d745af811d142e17ec02a80130eb22d9456081ad0d2e176c2eb8cf6823b015400987570eb62d8c3ac8b65023a1a5c34a8ac1169a0654076808a823b01540098065030e1d6c3ab8b630eb22d9408e890702c225a4045856d0606065456082c704ff05e4820416180aa1d5c3ac8b650eba2d7c03b8760823b1d5c3ac8b650eba2d7c523875d0eae2d7c247825b02fa015403281870eb62d8c3ac8b650e9a2b0417e82c7023a24e414187c70f921da43b5878b0faa1e8c061834102c2422c4b44161811a1d6c3ac875706be054407088890d5e26d40b08c70823b1d6c3ab8b630a3e0b1c3ac8b6505fa05f40c382830f8e1da48504055830e1d6c3ab8b630eba2d7c13f85f90bf62c7c50b8055120e2aec0be8ad1032e06540cc8ac10eb61d5c5b182c70eb22d9417e875d16be17ec50b85f9163e226c14187c70ed21e5c572803100ae24e428f811c95cb17dc2de85b906ba0d641fd83f904160e542f984e50cd633ec571c61f1ef12b862de85b906ba0d64023904495af00bc1054ad18eae1d745af87590ec22d92567c5db053e005c0d74abb8eae1d6c5b1875d16be09fc2fd8a170eb22d9434b8ac1148f06543b0c62514b101562de835f06ba015406b427f8eae09fc1488ac08ebf175c3ae875b0bce07bc309427fa1061d5c3ac8b650eb62d8c16382fd0d2e09e452385d7030e1d3413f87c70ed221cc37b86f10a362c7c34380170b8606b430488330ec21fbc3dc88310ebe1f843ad875716c61d645b28697177a0bf452385d70eba2d7c2de835f06ba184c30881d703fa07bc1e080d71966241c0dc81bb04b60dcc83a8cc707420f7466b4a478eae1d645b2908313eb1c9c67b499b8b863f4c2024953804e001a496c373212a063a42dc76d10b523be01380d491272bc43898b5890eb0d741a9800703420024118461b8c36171430c47f997ae2f4c1e38be68f8b21743fc448b80360eb6007820c83d30d741ac82050416058e0068f9481031d5c3ae8ae10eb22b9444987570eba2b843ac8ae5214e1d5c3ad8ae3010224b4166817b075a2b3c28d875d15c2058c0f4807911de096c85a90a483d3058c3ab875b15c61d6457288750d2e2aec040892d059a1d7457083ad159e17e428d848b0b7a16cc1ae8353087608c41b58187032a0f5c4fa87fd04b207a43b887c490eb1d5c3ad8ae3010224b4166875d15c20eb456785f90a36122c3ac8ae50e9a16f42d986f70c4621e4568876d0ff2058c1eb887506d610ea0b1c757010224b41d68acf006200d484e88ee810302043ab875d15c21d6c57183ad159e17e428d875915ca1d341ae8353148e266c07380e11576254c17e82c70dee058c43982310ed2061c837499b81021d5c3ad8ae30eb2266c5724a478eae1d74570875911262b924cdc69701ce2aea449c625148d21d603287570eba2b843ad8ae3075a2b3c2fc851b09161d3416686f710ea1dac0b1817b0f1a254c03b88ef04b6031a0b1c0650eae1d74570875b15c60eb456785f90a361d6457281630c4623bc03c8ad081031d5c3ae8ae10eb62b8c1d68acf0bf21d64572889315ae1a54040801907262ffc2ec8cf681031d643ab8ae50eb62b8c56b875d15c20eb456785f9112616f42d983590c462b4421d80650c4a291c03c807f010223bc4a9899b05960b3416389f5125a2aec0038043005641da1d6c7570eba2b843ac8ae5075a429a85bc5d90f8700641ca43ad8f8600c43ab88930b7a16e42d983ad06f241a421d90ad802240e21d6c7570eba2b843ad8ae3075a27d42fd82cb0f8600c43ac8ae511261d342de85b90b662b5c34a85170ad21bdc43987691026189452384cd06d610ec1f9807f207300b40034ad98ba61d6c3ac86aa8d6b004400343ad8f8600c43ab875b15c61d74570875915ca224c2de85b90b660d6431290ad148e427447786b508760fec1f9806500fe02042fb8953075a058c34b8abb207241da1d6c7570eb62b8c449851115b20eb400341638eb21d5c57283030ada1d74570848f04b605f43ad8ae30e9a0d7c0b1499b8eb21d5c57283030ada1d74570848f04b605f43ad8ae30e9a0d7c34a851702c71bdc43988750ed21dac3d0878d104e053406185a30252058c046888913351ad63ab875915ca42b43ad8ae30e9a0dac1bc8ad70d2a145c2b486b50bee)) (q (ReplayFast.packedGroup 6 0x1b0c04080fd13a20c641378b1481771d743ab833f04ae095451d8a6b0eae1d6c3ae8bad0e9a2d3408f80bb0ded09fe3ab875d016e2b1c43987d50eb22ebc1818179017e1d6c5d6874d0b7a0d7c1ae80ff020a274404082c3063e0d045a6811f01ce035c5c689130a2e095c12a86f7147629ac05dc5f714e102de3ea87a90f2e1d643ab875d175e0c0c0bc80bf0eb62eb43a685bd06be0d741638799127a09fc2d08511173a03fc08289d101020c7c1a08169011a034c48980b70175040e0818006816f1d743ab833b016e05a407f89d081771d5c3ae875b175a09fc28d8b3b0a222e742d087970f3224f416387d50f521d645d7830302f202fc3a680ff020a2744040831f068205a412b80bb1476015c5e0427f8eae1d6c3ae8bad058e1d645d786970e9a21cc37b87970f3224f413f85f70eae1d6c3ae8bad04f2052405f88a90b7a0d7c1ae8359023e035c48980690ec21f5c477820b041a00ac7fc47d78b7a16e41fd801906f203e213fc5f70eae1d6c3ae8bad058e1d645d78697060615b405f835d06b209fc08f8187178208340f38a3a8f330b1c0bc851f023102fe3ab875d002202fc5ac478f8eb61d5c2f882bc8f1b1d643ab875d175e15b42b4897d01da2e323b6c75b0eb23f6a08dc34102361f5c2b5c8770f3112362de835f06ba028c06a444f8baa1842070c75d0eae17ac82f40c188da198a05fc0bf004a16f41af835d003e035205fc01f01821d5c3ae8913017e24f42de835d06b200b40708b3b006a1234012856b0ed6082c3fc81c1038e4144227476b8eba1d6c3ab835d06b2178430885c70bae419c32f456b978a2f5c3ae87570b7a16ac23c8beb08a22dfa070c0250eba030401685b90b7a0fcc5708609000216ac1ae835901c2113c2399051085e070404382290405113e06087570eba244c3ad8bad017e24f428f817b00ca1d645d7874d16fe1dac55986630126094c61e8c310186113c223878f18661db42178829008215ac2d1476b8eba1d5c1ae834b0382093c063c61f0cb903063ab875d1226000405f893d02f6019451d803304ae007c4438b5f0ed61e3406380c1090602345bf905301c12d7e01987570eb61d745d682cd0a3e05ec8544815971a03b4563476f8ede2052070c7570eba16f41ae835f01aa244c2dc85ab090612342448b7f16760104239842f07e502fe03287590eae1d745d7875b175a1d342de835f06ba2d7c07d801f0202040c01280e113a202043718b9d01aa25f40bb82c3063e14442c386c3122615b4181902b20e202fc5fb4b5f80221d743ab8b599152001a5a6c7590eae1d745d7875b175a1a5434b8b8d01ce2b1a58fc7710f9d1f3644587cc81c31d643ab875d175e1d6c5d680e1142e2e3434a87570eb61d745d68101020602043718b9d0d8633fa56cd04b02991e6e43d882d0f352b061e38cc909da32fa55dcbf30792331a49cc5fd127109363ae87570bda093432f4a8f8ada168a483ccd119be111c67a42bd857a1b823fcc9070ff232ec1e78cc2948f1d743ad81d70bf6186c67b48ef8eba1d5c52385f911dd291e3ae8757148e2cea538c35d06b241524b4c79910ee209a49fc4bf01e51e9e44587a68ee7168c41187730f4e0592434c88110d100fe01f85c91f3101de3ad8757127d015615a8272807f015403b800b007e001a49fc5090dbd245e08f81128f93002c003405586c6015203bc0410f9201dc49f89070b7216f41f98916920f1fe41e88906927f1f2403b85b90b7a0fcc0208bd31976330c1e7891680ef16e42de83f30eba1d6c3ac85d30c363f1403b49178eba1d643ab896916810bf63ae87590eae0bf448b8bae8f932aec1b2803f00821f2449f80e3000d24fe3ad87590d5e039400348ef8bfe28ea44dc5db03591f261b2835d06b202747fc820c813b16f42dc83fb0eb61d643ab88870c462ec45a0893f148217e43e4403f800a015400f809d007e285c477804106ba0d6444d802b04152966664841b19c9226e2de85b907f6226a523c5fb1419285e3ad875901c2037c3574939806e2f9a04ec09d007d23be01687590eae1d6c5d8875d175e16f42dc83f3013a24e45a0403f803e00fa04fc5a30dee4134413403f91de001402a875b0eb200fc14f85db0d5900fe0008041007e02144da403f8eb21d5c3ad8bb10eba2ebc2de85b906be0d7401f80d5148200a404f80a10bf60fcc55c8663170a186c31c8cf4936b1d643ab875d175e0d741a98231122f189c53848ef800a015400080410eba1d6c3ab85bd06be0d741ac88ef01f200ac14f801f040600b401280d515b226d43118bac91df001402a804111de007c48b42fd8eba1d5c17e4917805600043ad87590b7a0d7c1ae802d004a035448b85d30d59245e2dc85bd07e61d6c3ab8359208e26d459f8a3f122e00dc3fc49b58b7216f41f9875d0eae26d43fc8939147600dc48949b58eba1d5c4b4c623167523be002805500820a7c35480e7003e00ac47749398bf21fe4661890787923342477c75d0eb616f42dc835d06b2080c477909f07f523be1ac835d0406226e31188878eba1d6c30d8757175a24f451d8b3b0bfe1f2601c8be685fb188c3148a6a813b174c3ad875915b203b435640778eba1d6c2de85b906ba0d6410183f30bce184202ac4e5216d01063ab8a471136001c58f875d0eae2d7c3ac8b650c4a29643b0804100ee) (q (ReplayFast.packedGroup 6 0x17842e6835d06b20814105819b1fe1417e2e681df03c230845e29051801a3fc25ebcbd704e9412e2e69047800e09cc071c0e3021941161728276943b287450f85f9140128fe3ad875711de28fa820ccf5120e40ae39b864293a31d6c3ab89d094ff1d743ad8a99152e17e453f4a7996e218dc5b549d193a240ac36086bf14f140ae3ab875b13a202043618aaaa00f00940b580b0909f22044274fdb8e6e02fa7e9d00903793f463358c3a945b17e45164fcd83423fc27e2ccff19e613346644fa1972a1c345cb4c518b9a31427c6cfeb03793de641985c298e3173427484ed097a3372628c275181700940b58c03800e2f5e074813e97831d743ad87590c52189c5d8cbab147217fc59c4baf8b9a16f42dc83f11fee0fe25d6c7190e26031a5cec16b028d2e3600981aa8e2f1c5c38880c6970b421467c4b7f95f22de43868b7696c73ef47e38ce296bf00247f84afb8b9a171400a839095f31d643ab8af515f61c2c57c4b598eb20104577870b15d92d3620d8c5091cb18d4472809113192d061e38372962b07b40d54af188423052525ca4b0e1a299231cc63b0c7200fa563c54718d929765b98b770c4a297255cc75706ba0d2c61e8c1d088e151c61885f30bde093c6208737155b00fc31c8aac949f108452749898eba1d5c4e089bb0c6e2622559c5470e6e2de2547cb5716a618945284a7b8b8629c67c6839e949f01043ae8759168a18d45278625169129ae53f8b270c6e2c8a520d05b11f5018e031800100c1285e13380d293a329ec7e68aa8936b18fc2fd86ce87ef0acc13b832b02190fd61fa85b707ed25f6248906092ef12642b885c08eab1d5433849698942034a4b0c00f0baa2bc24a4c5230b2e124c2e0493d804a02a2489c01720d522b60bc8751151d221e1b484dd09751e4e166851f0b4625a408c40c7818e00943ab8759110e244c4568793000d221e3ac8757115a004444349138032031c3ac8757115a3e6a454d0070375221e0038025018d21ce21b838e90bf090c10d481585220152409c75d0eb61794227c3dd089d1ff62f78fa08faf1ad460c47d5856a04523e3c01101ed1eae61f8c3b0dd631023d4cfeb03751e9641d85c28383178430940c78382031c00c8793802e16f43ac87570b6610ec4da8b648edb10bc042476b8f261f7c3fe40c7818e1d643ab88ad0d69070606387590eae22b400340c7803e00b401f87590eae1d6c5d880c7168217e42de85ab038230ec668876d19be11cc2248b8483831d5c3ac85bd06ba0d7c06a8919018e1d743ad85ab0696186c3b584790f4a070412747a58eb21d5c5c2803f157218e43e3476d8eae1d642de835d06be035448c803f0eb62ec40638b410bf200044568c3b17ce1db43fc80b50bba0e442178c128ed71d743ad876b0c35031e3ae87590eae16f42dc85ab0f562464063843d075211cc3d2801f07f2178482882330f561d743ad85bd0b720d741ac83f907e6175430981c104061ea43ea87d720022f3c05a8c028faf2f5c05a8c0a8fab0004114842f010d1ea661890011849031e3ab87590f5624643ae85bd0b720d741a58b850f52007c016802b07f21f1c12785e1018d1f1e3ac8757170a1d7455c8663012630f23c8c85f105a1e423d5c35f0b7a0d747e847a98eb21d5c01f835d069618cc31c8ab90056093a3d2c5bd0b560ea423c40c384b6123c06147a18eb61d5c2f186de8f3741fc0034799803e1fe23cbc01907251e362e987718bc617423b6c03f0eb21d5c2de85b906ba0d6410683f9148224e45a047698032001a3b0c503021d16861b2800f07be0e42266c5d90ed90efe25f86aa867f05ec166851f02321e6c37b433b905a1e9218fc3650b7a16e41df83b905fb17941fd42c384221742075c0eb12ee258409b894881d703ac4d4812f161d0a0e02680d684ff0a5413a42558ee21eaa075c133025a272a05fc66b007d02de0d98caa807f00fc00f87570eba00fc0058b58807f09fc05f803f04aa305a01fc03f017e16cc3ac875b0b7a02dc35784e5087502de3ab875d016e25f407588a920721d743ab80bf0b6602dc4be80ed171a1e34075875b175a285c49e82cd0a3e00fc13f88a90e9a16f42dc843b06d61764266839310260fe43b485f710e61bda075c75b0eb203a407586ae84ab00fc3ab875d0b7a0d741af80bf01ae244c13f85b317e602d461f8255003210ea12ac7570eba22a47cd403f817e0d7c3ab875d007e09fc60b85bd06ba035c4898bf3016a30fc12a814e84ff1d5c3ae80b712fa1d645d7875b175a1a5434b881484ab02fc1a987570eba22a41ae82310177005c7cd40b98fc20dda05bc0b70ed21e8405c87570eba02fc1a9835d017608c453585bd04aa22a41af80671226406406b4255817602fc1ae8353008208c417e41698bba0e4a0a7c2fd008102ee0c380b70ed21f1c3ac87570eba2ebc181875b175a02ec1488ac6817b14147e540bb8d2e0b1c14140b98eae1d743ac8baf060615b40bc814e816f1d5c3ae81790eb62eb43cb80b7127a147c1668118816f02fc3ab875d0b7a0d7c1ae80b71226047c06b40b78eae1d6c3ae8bad04fe2e7428888250f521d645d7856d02f202fc3a680b706720b0c04080fd023e27442c385a302d202f405c8bc0816f21cc3ab875d016e2b1c3ad8bad04fe2e7428880bb0faa1d645d7830302f21d341a08b4d0de6) (ReplayFast.packedGroup 6 0x434e34a8a2281c71eac07181a121a314145b450a78d061c9c2e18baf8e42409441a49e38b9a171480b839081c706842f185e90b9a16cc2d5855901c6334c6688ccd18aa15140f48baf0cd62cca071c5ab0b6615640d085e3175e17340f485e916d213a436e827313c6038c853890711de3fd4223863519ba31742a28b3281c717340128007205a029c07150a78b7a16ac23890bb0eb223bc5bb8f8e9f9719ac5b94b778e2a1c245bb4a5d8eba1d647c48a5c93c71d6c7fa90bb1f96278c4f489e49f9723bc4f88637214e2ccc653854518912da63ad87571f9529ae3ae875714d52ca63ac875716de2dc43858b68960f1d643ab8b3116521c2c5974b059ffe06f257fc7590eae2bfc5d68b070e162c12867c86b10a1418617a8c508343068412585f50b9a0d741ac8025000e006400b800b219d053e2de85b3086e053c86b41a18342172c10d82f520c217d410b85cd004a436a860c757218232ba82fc75d0eae33f46728cf3088e150482f50618eba1d5c2f08663175e10f4234906119b2333462a8ccb0d0e151452250618b9a07a42d585b30ab241845278c718eb631c42768ce718ca23bc2a386bf216f2ccc59a85fd1465293e85b8c78834317342d985ab034212e425e8a4f21a6438417a90d10ab54356343873713e543462fa80250b9a001c07290d10b9a001c2e590d5021e029c20950e18b9a068425c827521bf009407750dd9ef61f8a869c5cd034212f452785f5004a434a86dc00721a23f72864c6870e6e1c8a527c5cb0eba1d5c2d985ab0496198c10d846905ea156a0d0c5cd004a001c86485f521a2068466990db19b1068601290c90bea43442e6800709d206845278cb7195e436e39b80c7007e435456f50d3a1a2434a85fd08706ed293e17a802521a2173400385cb21a608cc10790d5217e104c86b90d9088e0e8c3f8886b10a2190c39b8a4f18314366672814f8e6e053a86bc5b30b56156c3ae875919c22b1c5788a8ea17f08cc2e68025000e10f405383a30fea20843df81bd03720a840eb90bf021943562e6875d0eb616f42d9835d06b2406421d837d0036080c30d50d38b9a001c2e582171fbb0d741a990170462065c0068fdc8343009486885cd000e172c1ae8353043209d40d08230a1a31734003835d06b23f840048013219f080c7ee50cd8782075c30d50c989d2172c3ae87570bc2092c8378663043610f423482f520c233646658c550d0e431e2a38a44a0c317340f483a30fde220440088331f4223bc83087150b8541862e18687081633927d0cc6919be3dd62a3840a8f57172c2de85b30b560d741a58c2518621eac2f485e3049e30f423c8c3b04360bd460e90610a663dd47d085589eeb0b942f48c3d0bc630ec3ae875b0eae1b8c7ba82a1187e1a0c2e18833106a220443587ef0f72220c0de81bb0e4618e431b839f218b17fc5bd4fa18b8a1d6c3ac84b51f421aac3418c3ea0c317342e5875d0eae105c61984470a8e417e7c18a949f4313a42e5821b05ca1d743ad85330b8620cc41a888110d61fbc3dc888307460e8439186390c6a2abc2ff81b88f5730c43ab85bd0b560d741a58c4121921eac61c84ed1f42093c61e84790e6e29e431c8aaa9f4330e462084ed218e309257fc7590eae3e8457f47aba192310434385cd0b960d741a584bd0a661eac1278c3d04361cdc17289f38e461d8e3b188828f57309461885c50eb61d641af85e1187627cc17a888920c20a84137905f218a1ab40dd87ab0f821f444218606a0c3173425c8273147f039c08849f38bc230ec6208c250eb609d44f9906120de417c8628a3f21971afc50450c9988230c461285cd0b961d5c2de85b90b560d741a584e90a16431c1278c3d08f2086c39b82e52192105c619844716f20bd42a38c1ca1931a1c2e2875b0eb214cc25a87230d56220c61f886b106a406a863c75b0bc241bc61d905f218a22a4150827320c223bc3608a08a18b17341e383cf185a419c5e249f38b96086c13b8233054227cc0de50c3994e03646244b338eba1d6c5998ba30bfe28c24f2c75d0eb62792575c5fb15d543066538c490e6e13b42a28b96a17f1d743ad861b00a200647ee4a798eba1d5c53c8a92a17b141437149f38f821f4443787bf10421fd461d8c4107421b441e389f30f55416615a905894571d7451550598b9a001c1ae835904e607340cd9058a177339c85cc0d918d142de06c8cf2a16b03bc13950a9887a08cc3314ae991de1d743ad8bb10e1a27dc58885ff15d12ec63ae875b0eb22ec2853c75d0eb206cc31b8a390e1628c259fd015074528ae5158b99165523be3ad8757007e23bc51f85fd167d416600590589503335c8418c8493c31d743ad89e093d317ec2fe8a8293c71d643ab89eb13d21c2c4f149e5955e27942ff8a80a14b154c25e4a2f8eb61d5c01f8ba10bf628ba850c16b004a001c09f80dd021d427e3458cf295531fa41b949e1955227842fd8aa6a13b0ae413b42838b9a172c1af85bd0b6616ac1ae84630052105c20980ad0ab2140c00383b900ea0a0a84ac2b504ed422e07784baa0ff1b142e15075807e031c56fc62300812b3613b8acb85423e3241bc8370b8527c63ae875b13e22b7c56585fb159941c664b800d17ed27ce2668c2c93e31d743ad89f113e617e44f6506f8bd61784835c5cd0b7a16e41f883f920cf003c7f850618bda)))) (q (q (ReplayFast.packedGroup 6 0x279e2d585b30ab2428c54a49e58b5616cc2ac85bd011a11e43ae875713ca327c6578ca708a2438c7c149e58b5616f404684790472334c67a8f8919c227bc22481b3143527764f289e913ce17e44ee428385063364071808d0b9616f42d985ab06ba0d2c5658479049e086c17a8559205a417a565c28319e61a2c65b85e119f241bc5158b3104662b2c679875b0b6616ac1c98277192e0bd40ef855918f215145b8cb2d16652cc62f08cf919e6038c04685cd0b961d743ad875706be16f42d985ab042e086c33182f508e615644448c79082a15144fd8b33165a17ec2fe8a82965b28cc2fc8a0495e71d643ab85b30b562dc45b78b290e1a156417a8af296431aac67d4ac983c2277255dcc9f09da329a515c5cd06ba0d641029051041512063ad8a2b18710a0e2dc85ab0a16038c04685cd0b9617142de85b306ba0d2c1418fc7090217d423c824f042e086c11482f51fba15648169059086e0e4c7f882a104de06b47e886090722280c55d8c9f19ae08e45394abb81c616e42d5850b0b6615642de808d08f240b482c8abb0e6e1c9c0634a03889a114466544818506178424083931406287e1488274940717141ae8359041e09bc0d781a9001a082a240c5e10b960a0c071808d0b9a17143ae87570b7a16cc2d5835d06b2085c10d866304520bd42398559082a10ec00d848104de3fc410581ac89030a0c1c9c29104e50be63938cd6850716e42d5850b01c602342e585c50eb61d642d9835d06b20d2c1418233049e178432c820505f2086417a8559205a0e4c150826f20de1ab42408c71193e33446428cd72146077c3758a328903038c5018a2b19a232ac2408cde940716ac2d98559160d0e4e1af80e3011a22242d585b30ab20d741ac85e1040a16e428585cd0b8a044408a906f04e6000400f80e707261fe450f8c711406332c65d868921c628b620d8fd4943f1d6c3ab8ac91f022cc2240c4491fa50be61ae835901c602341a58283049e178410286590c6608cc2dc85ab0a1617342e5875b0eb216cc10e820f04ee0a84837827504f228b42aa841313f60be42408a1f193e334464288ef03be1afc4fb8ae78e1a28f250fc35d06b208143ad839909da339c6538c8d15d2077c2fc8a1e89030d741ac8205145632ac64881bd0f7222043d7819285f30d741ac82050eb60be450184ed193e33442408c8494070d741ac82050eb6339c6538c8d090323bc0ef90ca85f31d743ad87590eae2c845988b2b165e2cb45018ae711fa12042fd82cb04b20c6c17c817d0fb128b62e6902d145a43060a28147020e03a40034a2d86ba0d64102875b15fe31c464f8cd1190a23bc85181df0d7e28ca141c5b90b56142c071808d0b9a172c3ae875b06be16f42d9835d06b2085c10d82f50ab2222414182a104de28b42f08479205a41647e883c10c36080c830c01f1fe2013c08750598b5616f4046847919a633847db844916513f462d585b30ab216f4071808d08f240b43ac85c50eb61ab47e88c9f1996335c11c844d14e53f462d585b30ab216e428580e308a2430411c8b049f6f334c2768cea945b038c04685ab0b6615642e685cb0eba1d5c2de835d06a617d43318473082a15f47db807f046128ae3ad8a2b173228b27dbc5cd000e04040784a83935e2a0c04788fe850716ac2d985cb04360bd42ac85b90a16038c4e882830c6608e48608c9e8507172c10d82f5042e0a0c2f08ff48f33112467042838b7216ac28589d106be038c04688890eba1d5c2de85f50cc611cc141800102290a0e2e685cb0b5616cc2ac841505060d4c2be80e3011a27ec1ae8359040a001c7db80b713e242ea05bc7990eb61d5c7c088ef016e28327dbc35d06a61db411842838b7a16e41f8837905053e0636086cb16590a0e2e2835d06a63fcc11840e381c617c42f685e7050630f461d8fdb188131460398230987328ac59685fb14052ae60c986658b8619943d64a4f8436072413b428381c6090c013905881c70a0c52785b30b56038c55c855b166e17bc2f285cd0b9616f42dc8c410052118c00384130a0612e41dc838700160fea60ec2790d590a0e1418a4f0b6616ac0718ab90ab62cdc2f28737007e3f442e685cb0052118c00384130a0612e41c3800b063d2ae62f585cb06ba0d2c55c428381c6293c59b85e50bd617342e585b30b5630f46578cf50052001c830855b08c60a0c209823308323074150850309720ee41c383c1198a0c7c1b9800d0fc6324c44081df1f6d307607185eb187a00a413985cd0a06044c07384b8966f17ac2e585b30b560d741a5855915730bd410d8c51049d293e07185cd1f02038c2f585ef21ca17943ad8757149e40b41d38463187a30ec6208c39183a1cdc2a2803f175217e459b4a4f81c617ac2f790e51572293a872c5cb06ba0d2c870c2f52173086c5ce824e9573438439b80e30bca17ac2e690a3157207a485c8a3519cd2ae63ab85bd0b5611dc6198ab916f142e639b85e50b9a07a451a90b8a147438c8518c64a1c715142a08c5ca1c3038c2f58c3d15ba2e1e17a8b9c95bb17ac7fa4adb99d633d467e875b0b7216cc67d80190dd6139c66284c5170d27be3ae875b15ba2b6c2fd89ee946b1d6c3ab803f175217ec51a4b358bfa2cd23d5c75b0eae1cdc3618ba883431d743ac803f174a1c3458440e38f56068407190db85ea427286bd0cf0fe1) (ReplayFast.packedGroup 6 0x20ec5c248d98eba1d5c331835f01c602342e5821b05ea22244f586eda0de277205bc0b70bca16ac2de80e3011a178423c85cb0436085c2e6875706be0d7417a88890dda32bc50189890e6e023c48780d5152e3fc2376c35f01c602342e5821b05ea2224141875b0eba02dc30d83c10bca16ac2de85e108f217dc10b85cd0b8a1d641a982391776334c46c84e907421fbc440880113c6104c20b89fb0afa12d43558cfb0dda09bc08280f48ddb08d411b82390eba1d6c3ac88ed0dda279c04980950886234c4678a218e521f624f3c7590eae279c56a869515a5279e0d986c11441278e3cc8ce1158e102a46cc35f01c6023444482830b5616f423c85cd0b9616e42d984bd0972156c20983afa0d2007c4cb40b7816e17ac35b80e311b232bc65583af0e6e0e9c47748d986be038c04685cb04360bd44448283016e17ac10b85cd047233d446c802d0a060c7e0878007077212e40288381063d236607182390bd602342e6875b074e0ed461c88ef000e1afc54b88d903c2077c5f5800d192502de3ae87570d6e17d4331843d0b96086c10b828301c602342e685c50eb61d641af85ab05ea22244f38c9f19561a1c05b82a104de41bc3568cb30dd62a0c27484bd12fa278c64d8727078e2cf2541c3a30da21fcc436c85510d902de655828301c602342d5843d0d6e17d42e68a8309d212f44be906f022a278c05b89f095071a1c7c78c9e93cf0d7c071808d0b96086c17a888905061d743ab86b70bea198c17285cd0b8a1d6c3ac89e70d0e27ac13786ad19ee2a0c27484bd0a662e143938bae910b21544424a8399a210f435b83a30fde22044198b8493d73344141843d0d6e17341398b85106622043f783a309d228fc25c49e786be038c04685cb04360bd444482830eba1d5c35b85f50cc6085c2e6875b0b7a16ac1ae89e709d212e425e897d20de23bc4f186bf132e007c06a87f91505265e00380e5021d260636589f091db23640d98997011e23b246cc981011e23624f3c0e3011a1adc2fa85cd0b8a1d6c3ac89e720de27ac150810504de042c3568007152e018480b87f915061bac66b8bf3154f07844544a9786be16f41ae807301a527ae47780e3011a1d6c1af85bd06ba27c40d986c11302023c46c80d5003e412a4f3d06f090127863ae875b13be2a642fd8a9693871d6c3ab8a9d0d7e2a621d5c03f156e17ec4f5428381c6023414185f306960d742f5824f0bca17342e58359042e270c1d543af8eb61d5c31c8239195632dc39b803f170617ec51043ab87562aac2e580e3011a0a0c2f9834b06ba17ac127821b0bde17942d985ab05ea156481683af0472279c2268cdf19ca1cdc8518a34875f32ac65b8ca71942150439b8a3487570a0c4f083af050617ac1d585ef19d6172c071808d0be60d2c1ae824f043613a42f285cd0b8a1d6c3ac835f05ea2a9c4448c6d000e04542a28adb04de1ab2555c5cb01c6023414185f306960d742f5824f042e17942e68359074e0ed44f08205032e001a4f0c5cb01c6023414185f306960d742f5824f04360eac27485ef0bca17143ad875913c22aac11c89dd19f22744150826f037a1ab43e08cf70fa220ec80d4aab995632dc50cc73711dd27862e580e3011a0a0c2f9834b06ba17ac127821b075617bc2f2875b19fa33ac67a88ef0d7e0bd45538c6d0a8a42da1d5c0e3011a0a0c2f9834b06ba17ac12785e50b9a172c1ac82170756270e102820b032e29e21d5ca19087a172c071808d050617cc1a5835d0bd6093c2f285cd13860eac4f08639089a277466f8417154f0a0c2f98b3693c30a0c2f585f30b96038c046834b06ba093c10d82f515b9270e50c80e3011a0a0c2f9834b06ba17ac127875d0eae270c31c8aa70c6a2aaa4e1ca1901c6023414185f306960d742f5824f0bca33d44f08095050617ac67585cb01c602342f9834b06ba093c10d835f0b6616ac17a8559111231b42a289c294330a0c2f9835d0bca17341ac8a1916d70814105800d14f3008c0034a5d8eb61d6467e8cf519f61bac3938b9e9433038c04682830be60d2c1ae85eb049e17bc2f28757187228641d58a7914ba32ac67c823914d71cdc54e4a5d94d61d743ad8a5d11dd29e62f985eb0bca17346578cf513de287250cc75d0eb628645b58b6d14f217ec67a4c3981c602342f9834b06ba17ac12785ef0bca1d5c1d383b1090232ac67a8cf904721cdc5554b698042001a52eca1d16d229fa4dbccd108a233d2484c9b7011e242252dcfb719f9293e027820c93cb16f42dc837d07e10a0e14185cb149e16e42d582830be2142c2de80e3011a17b423c85e70eba16cc17a8559205a1e645b889e5041e297452d8b3121463f2a4f2c7590eae27925b8c5ab0b6615642dc850b0eba1d6c3ab8af321462dd45b98b790d7e18dc67e49dd8eb627725b7c08d06960d7412785ab0b7a11e43ae875b195e32ac5018a6b11de28745b4c637218928763ae875b14392bae3ad8aeb13ed2aee55d8cb694b71d743ac8b6b16de189452d4b3199a233e42768ce695971d6c5b84a03993e114465749ef83c2077c5f59051192527a62d585bd01c6023423c85cd0b961d643ab84170f32279654e8a9b0e162a52141c0e3011a0d2c1ae82830bd2093c2d585bd08f2178c2e585b304360bd42ac902d0f3227a436e8a2b13ca279a4f4cb6905051e66501879919a5)) (q (ReplayFast.packedGroup 6 0x38c04685ed08f2179c0e58cd119ea26dc39b84ef0466072432180818102215c80a845289df038c04685cb06be086c17a888908ff00ac15a904a8397018414183210be616ac2de80e3011a17b423c85cd0b960d7c12c8799075e222423f81c90396411a23fc35f01c602342e585cd050601842f985ab0b7a17b423c82590f320ebc44484130eba085c4ee89fb0126025446788cb0bfa2302190c5f30bce17342de85b907e20fe405bc0211ff50186071808d06960d7405b824f0bc2018465585eb193e196414185cd0b961d6c3ac835f20de23bc12c84491942104c1d7888909de27c4287821915d227ec19085fd0bf211fa190cae911de1d6c3ac83208a1f038c046834b06ba093c83785e1195617a465b85eb193e17342e2875b0eb209bc356901919661c9c5e786eb079e2cf2277c35f01c602342e585cd05060d2c1ae80b7049e196403085eb193e1784655906f04b2112465083af1112105c20985e9196e23bc15086cb090212d480c84ee80c30a0c2e580e3011a0d2c1ae80b7049e17a403085eb19b2178467c8659046617343ad875906be41bc47782590892339420983af1112143c10789fb04ee2ba415081bd0f821f4441d86c706430c8457585fb0e1a282a363c283094a0f1c80d8fc48a1f23bc14184a50b8a1d6480281b90f821f4441d85c30d061c247e283c7141511fe57389fc80c3038c046834b06ba02dc12785eb0bd2178432c823300c2334423f8277054206f447687c088ff172c34380e3046617342e282e5170a20cc41a888110d61fbc3dc8883037a06e4229844919be104c20b90190a662f9c39081dd0e4e32447e38cf688a71d6c3ab8fc907450186071808d06960d7405b824f0bd6178411985cd00c20bd413b8275054206f483587c10fa220ec22984810212042c6014453a0fe23ba030c2830b96038c046834b06ba02dc12785eb0bc2196411985cd0b8a1d6c3ac835f111241bc12c845309d211fc10c827704ea0a840858105037a001c3df8a97104201843fa850f082e405c25a87f90d560c841d086eb19ad143e2e682830b6616ac2ad908a88ff114c27480e3011a0d2c1ae80b7049e196414185cb20de09642f5835f1112178411985cd0b8a1d6c3ac847f0826105c80c84b50d5613bc15081bd0f7e1f0441087d10fea20ec437850f19ae1b1634386eb0da1143e1d083cf1f222fca277c75b0b8a16f4071808d06be0d7406a88ef0bd617842e689f10d820c843cb87f888ff038c2e2875b0eb211fc150826f037a1ab43e087d1107613bc2248f9119ad13be7c88ce288ff0a0c2e685b30b56156c25d84bf11de038c3ad827313e209e436386c108fe112462a8547216d11fe2e285c3106620c4440887f0f7221840dc86a116c5114e071808d06960d7405b824f0cb20a0c2e5906f11de09642c485eb06be22243198233094a17343ad85b30b56120425e84b90d961afc362855b097e27c40de83fd08261f043e888650dda08644fd8321073211fc287845309de202c42e881a8ddb038c04685cd0b8a1d6c3ac835f0b7a0d7413786ad20320354190839919ae0eae393869c864326bc04888fe84b31d7450e82590bfe17ec59142598eba1d6c5bd85fd164902f64c08480816f0a0c071808d0b9a172c3ae875b0eae0d7c10b80b7017a17ac2f285ef196e33e467e823913ba0e9c4f0844d19ca104c1d789fb111223941d540bd816e038c04685bd0b56096405e8cb70bd2178c23c8a0313c232aa05ec0e304b202dc046875d0eb61d5c3a685bd0b561bb423c80bd0bee178c30d831f19b20f04228839f153a2a644ef8b050fde0c8416582a711021f3c41987df203621f437840bd85061d6c3ab80bd0be91bb62f085e90dda33e212cc0b701c616f42dc8259196e17a42f18b6f07e20fe400785cd1fe1096605b80e30472096418fc5e11f9d096618f8259057217d212cc2a101c602dc2e58217011a17343ae87570bd2198c67c8cd9087a096483584e9020a042c1d180070fea2a5c41080630f7e2fdc1dac1e103750c7e14180b70eb61d5c18f90bd0be90c7e13982790b96085c10e875d0eae17a43318cf919b210f412c84e9074641ac3f687ef13e221fc44081b30f5a20cc80d8cff2106063464b425999b210f414180e3094a02342e685c50b5612f425c897d097e3ff41cf87ed0fde21fc44087e11066170c34183751f8902de05b82830a0600b42e5821b01c602342e6835f05ea222418f82830b9a0ec41da8997097102de05b80e3011a1d5c2de85ab04b223642f08479195e280c53548d984b202dc2e582170b9a16f42dc8cab13ba0fc41fc90171fe10ebe2a9841684b30a0c2e580e3016e085c10d808d0b9a1d743ad835f0b7a16cc2d5835305ea222446c85f70bc2186c23c83c104b209bc4f4855b082615f41d789e3820a12d407a43af850617342dc83af097109662d585bd01c6023423c82830b9617342e2875b0eb21d5c4e8825913121e642288417096a1cdc35580c7156e2a8c34a8cd69313262453b425993a213a42d585bd01c6023423c82830b9617342e2875b0eb21d5c5dd8cd307421fbc3fa8881104220043df89e3037a06e420b82a5054612d43558cfb1312110c12c86c1018e1a5455142598eba1d6c3ac8aaf156a096451049898eb61d5c54e86c11531236605b86b70bea236415081bd20de1f044ee88ed8fa2) (q (ReplayFast.packedGroup 6 0x1aa61d1839f15820f3c8338bf6831b011c3ab875d0c3e197c12585bd0cba16ac239836715c60634277c4ef0ba106362de8757008e1d7430f865d0b56197c1258473017a0bd410c8233087a2b8c10e8367008e174413b8275054209e418181a30d52334464281df037a403c0c646a984ea068c13c827705420d9c7e981bd160a13a43dc88810f5e42941e0821d16622b041e78ae9202e17f47f8818d179519c6023875b0eae1b8436f82a109d23f4a05ec757008e1d6c84080bc8c331f443c4460990421e1a05ec0470b7a1d5c3ae861f0cba16ac32f824b08e60d9c2e88ae3017a13be2eb85d50886114e023875d0eb616f42dc835d06b2080c1f98618846b0d741ac82372032080a05ec0470b7a1d5c3ae861f0cba16ac32f824b08e60d9c05e85d1094a08cc21e8ae3046a32dc66c8cf9063e33241e3839f0fea20843df81b903be07848388ff117ed0c7e1b585dd1f8a325c34181df1fd108d602385bd0eae1d7430f865d0b56197c125847306ce174421e8ae3046a327c6558687063e326c1cec3c714f50c7e3438cab0eba1d6c3ac835d06b217642ee8cb3040a1bac3938bab147a170c2fe8a70846b16f43ab80470eba187c32e85ab0cbe092c23983670ba208d41ce831f0d520a442ef431f808e1d5c3ae861f0cbe092c2de865d0b5611cc1b38ae3046602f42e8831f082a14cc13a84ef19a21a1c22944ef808e1d5c3ae861f0cbe092c1198273054206f43df88210fea19742de85ab08e60d9c1ce843d073e1fe4221c00b1fe10e7605e84db046b011c3ab875d0c3e197c12585bd0cba16ac239836715c608cc05e85d1063e0e74221823488a708cc17285c3106620d4440886b0f72220c0dc872103be1c9c540444385220a542ef4235808e1d5c3ae861f0cbe08cc13982a104690e7600c833f8b7a16e47f883f9071d0c7e2de85ab08e60d9c21e841912fa12f425d84e9097e0e1418f8c9f1956326c1d183c70fda3e8c1b7431f897e13a418f8273054206f47e987bf197620843f48376863f12fc13c80ef0522007c3fc831f073a33446428cbb03be2b9218fc7ed0fea21fc41087e10f7e0dbc7dd81b886070d741ac819d04090a0e2de85b906fe0fc205ec0470eb61d5c84085bd0eae011c3ae861f0cba16ac32f824b08e60d9c2d98559082a0d7c4448ae30b720d741ac850b017a08dc83082030bae174211bc0470eba1d6c2de85b90c32184c2ea901907e502f60238ae30eae1d7430f865d0cbe0d7c12588890b7a16ac23983670b66156420a835d06b202f46798cb719f231e42a2823700623fc44f2800d20e208140ef8aca846f33e465b85bd0b720d741ac820b07f22fdc0f08aca817b16e42d5850b017a430c1508233046b06f43e087d1038f20ec84240e38416067c7f840bd8b7a16e41ae8359022a007c10583f9217602f447740618b7a16e41bd83f0808f01842e6835d06b2011c2f381c7038a001c139819b00160832023c0610b9a0d741ac80470bca2daa023c4530b5616f4071808d08f20d2c1ae824f0b9a172c1af8353042e086c17a8889046a011c3cc841313f615f411b82830bc60c7c2288cd8850728ac03042378eb6038c046834b06ba093c11b8a0300c2075c0dc87c10fa220ec2e585cd0b5616f423c8799082e0a0c2e2875d0eb21d5c35b85f50bee1824181809111d2239435f88e3096a406c59043038eb608dc3ae87590eae1d344618993131a26444c38941091e096c2c488e50a3622b4338885b105108de4c7809111cd011e11a80e3011a172c229834b06ba093c10b85ab0b7a11e403081d70eb21d5c54e8a9b046e011c2f18cb70e123fa2023c0e3011a114c1a5835d049e01842e685c506b208141058fc7032a065c539800719ee011c53f4237846a038c046845306960d7412786b7067e17dc2fa423586be038c04685cb08a60d2c1ae824f04360bd444482170b5616f423c80610b9a17143ae875b0eb21d5c1ac835309de1e645018093012a18e42098237046a2eec66989fb0afa110c46988b5119e235446883030d8e0c7c1028fc7032a33ec34b88c48d8f1adc36085f5118e17dc13787d9058e2312277c35f01c602342e5845306960d74127821b05ea222410b85ab0b7a11e403085cd0eba1d6c1ac84ef0d8e178c102820b0452065c06980070dda011c3788cab047233d2378c6f1011e23ec2fc890a8de326ec2fc89aa8d8f32dc11c8cfc89df0d7c071808d0b96114c1a5835d049e086c17a8889042e16ac2de8479050617343ad87570b660d4c277855b082627ec2be86c704de1bb437886bf13c62422378c9c1011e243a376c9bd011e2432363c0e3011a114c1a5835d049e172c10b85cd04360bd41af888900c20d641399077003e3fc4027c04f021913be22985cb01c602341a5835d049e085c14180610b9a0d6425e84bb09de042c00381970a1f002c10144ef86be038c04685cb08a60d2c1ae824f04360bd4444821700c217341ac827320ee007c7f880e50219114e03085e10bda28aa19fc5ab0b7a038c04684790eb62a643a689891386114c549826f020a29cc19f892888a71d643ab8a9d15361c3453e4321854241120e5c35f0b7a0d7406a800901a5020667a8cd10e6e020482041c98cd6334a030c0610be616ac2de80e3011a17b423c85f10bce0c840e48cf919b233f42288258839301842f985ab0b7a) (ReplayFast.packedGroup 6 0x13c17a83af0436090c23c404f808e0da431085d100c202f4657835f0b560d741ac834b00560ad4003828303a609cc0d28173009e0832354c04709030ad4141433f817202f40308caf063f42541b485b30b560bd42ad84bb00560ad485a43039f56102a071c5b30b5615542dc850b157632842238b28817302e407185b30b5618842aa85b90a1602f43ae875919d6296c6708aff0a8208445c88b950c4a297a05cc0b901c7045407142838486009c0ea41158b7216ac285804706be00ac15a81d5022a090c44481e985ea09da0a7c5b30b5615543ab8b2915fe111c17a8ce521461cdc5cb40e38b7216ac285806106ba0d646558cb715761cdc0718a2f0dd608148418cb2817316e42d5850b017a1d743ac85bd19d633d467e8a5b0d16038c3758cfb017217641f88cc50b860f1c41c8b2f165620843118aa88173011c05c83670ba1038e3ad87590eae16cc2d58b9f17421c343858b03172602fe17a8558817302f467580470b6616ac2aa8ce10a82227c2e840618eb6011c3ab814f0eb61d5c023908100c1020643f80b880c302042e3806105ca1c5c13b821b0b860a841198f851065018618181e90a6602f40308cf521aa33e2030c1b1010202fc071830303d2129405e828309d212d403088ef067e1cdc24085c3106622043f783a3074218e41e3831f1991120647787090cd62ec219fc5c90b8e33f434385c3106622043f783a3074210f41e7841320322faa030c5c90b7a16e41f8806107060cfa141c1b10102038c18185c90eba12e414188ef09021e5c39b86a908a20e6431a8c41140e00940ef81e120e2001a354c4bf0b9202f42de85ab04b211e4012800707161aa4664479791de172405e875b19fa1afc3cb839913de28223cbc4bf0b9202f42de85ab04b211e4012800707163314354c3c7070b42c41cf40e38b920d741ac80e3040907a605f80810b92171c0d880bd0b7a16ac8168415097612f421e84790832018425f838509d207a41d187ed10fe1f841bb8cc3199228646624303810217242e381b1017a16e42d5835d0696142c18182f50f2d0c0e2dc85ab0a1602fc04085c90b8e06c405e85bd0b6615648168415087a11e420c806121760c0c52d802503d2001c47783890e6e2b0466486a90f8342bc1b9430387462c1c3fb87670b8e06c41ae8359173212040dc82050466066410b40bf8eb6011c3ab80bf029f420405e81c8817f1d6c3ab8047210202f404085c90b8e06c41ae834b0f82053c13a8303017e086c605824e817f16f405e85ab08e202042e481b10b66156c04e84bb0f32241c14180bf0fd1053e04085c90b6616ac2aa87cf029d1f062de80bd0b5611c404085c9036216cc17a855b029e12ec25e828309d21f043cc89070fd2111c6728c330e6e07a447747e98b6616ac2ad875b19c22b1c61e81e915962ccc2fd8b348f8306c41d187ef0fea220441088010f7e3e8412c81d706061eb60dd82a104e5053e05e81b1010217242d985ab0ab6428c0a78799120e1e242238ce518661cdc0f48a348f1302f47fa414f8b7216ac28585bd017a11c43ac875715e62de452d8b3116ee053a203c35d069642e20a7c75d0eb61d5c5bc8b7516e617ec31b8fe8813b2be45d6809c8103020407fc0470eb61d5c84040bf91de18d4574409d8eb21d5c5bf4081817a027431081c90f1202041b482f50f9e09dc13a8533054216f405e85ab08e21d743ac80ff017e33e467284470cd600fc57b870d16f902fe39b80c7007e02fc66f8b85120e20e43118821080d03fe67a8cfd0d0e170c41988810f7206f40dd823303be078410a8c931f9a2faa04ec78906d21eb2040c78906d2011c2d985ab0ba218842ad84bd0976020413b8275021603ba040c0470f120da42e88211042616ac2d986210ab612f405e85bd08e21f0404e80ff029e020408586b481ff16cc2d5855b0b7a11c463c8c4119ca1e6411c8547152902062de85ab08e21cdc05f8c3b136e08e4040409d8b6616ac2ad81b10eba07a40128007016202b407f809d18f233e48028ce50a8e19ac518409d8e6e053c7cb8fe100ea027402047c1842216cc2d586210ab616f405e81c903621d6c2dc8cf519fa3384343814f158e400c61e8f9703d20fe45f58b3303c22cb23c4c5b30b561f042e786210aaa1e243e7c2f504ee430413a4789817a1e240e4ccd319b233440e48737007d1e262d985ab0f8218842aa85b90a1602f4851878915fe068452d866b16611e263e08621017a428c2de85ab08e216cc2aa85b90a161d6c3ac82e50426417c3c4826f0d5a1f3c27690a719d91f3e5798aa50c7229723c4cf990f111f060d885bd0b721eb41b183f106ce02f42d985ab06ba0d2c2aa90e10b6616ac1b385550eae1f046698cd90e6e428c45147c18b6616ac1b385550b7a11c42dc850b2146225c44e8399113d1eb602385d08f2f086c850824e8f1316ac2d985590b72142c05e875b0b7a11c4851905f13a22dc448386391f6e33ec3758b928f0f0df41f9418d86ba0d648478202817b063486d80bc8de30f1c376c4c506e908d62eb8234831b1d5c023875d0c3e197432f824b15c616ac0c685bd08e60d9c27746c7878e0dba0c6c0470eae1d7430f865f04962b8c0c680bd0b7a19742d5847306ce0bd4363855304ee12f408481468d8f32ac2de85b90b560d741ac850b1576110c10583f90901))))) (q (q (q (ReplayFast.packedGroup 6 0x1022463c3cf07412316202843d07760f040ca48c387a234ba45ac0d91cb922b637586a0914711247d68404913f0f041d0489d82d624f244bc41b0a863f52445c43d133520d62ee8834911314c407b429b853606ba441c0b500dd220613c86b090ff0f241d0487783ce063a439c0d91cdd21be06c8e4490d70eec432c3c106e5218e21e83ba90c308cc334866090bb0b9484a48558fca1fa431848518dd63de443486d090930a841c9483f81b2393a41ec7250cd218aa41dc5dd072920e606c8e3a906b006c0d74833880a20c61e08419072120364068376905f05440a2482d86ca40e2414c4210809209e06c8e54904b09d4411c27915712086172827904e9207613a881b84f2064a40cc4490745202e0a8801101f11e4e1b1887282f705ec3c948078ea241223fdc2d720791bde3a986f68deb1d4c37a414d82f205320a5c17902951bce3a986f2823305ec08c47f9905a20723e8c82d0ff51e0e3e887828ef71f443bd478190421e023bcc8210ef11fd643b881881b7222c06d47ef90aa218a3f4c86b10911dfe435877e8fc3220441f477791021dda3efc87f10c11f7643f883c8b8720e42e145a3905e168a3edc8290b451f5641385a28fa720942d147959046168a1a0c7db0681036e3ca80da8f9f1d7402387570cb91f0e1b18fe082cb05dc0b2416782ee059a062c17d01891ee62c8897c8f57061450b47a1830a25a23b6c0150ed905a600d8168818705f4061479986c61f0a3c3c02d20f501de02380768e9714a4834474985ae41da3a3c01320451d161b18bfe81af061406b40d5830a03521c8c3630721034e0c280d282bb06040ae441386ce104a33ec75d0cf919ee3ae867a8cf31d7433c438f86c60e3a1cac363072912e61b484b8896f0da425b438d86c60e321dec36507790ee61b283b887770d941dd44bb86d212ea207c367081d105e1b3841688230d9c208441586ce1052399c7590e651c1e3ad87068e631d5c3a547058eb61c12381c75b0e051c063ad870082e705fc0b9472f8eae1d222bec7570e8d13be3ab8744897b1d6439844818eb21cba23dc36312c10386070804e88eb0c442be44078bda2b8a1d7c01f122d0e061a085a3209e1f721afc7d306810cfe1a087df0fb90c7e0b580aa85f300a483942378192021a11ac1df0375072627685411f5d06de335863d017b170c7be8850813b11ec2d48474809f013c04e80bd0a0a1e820cac41b06e5063625f8374817b063404e80bd0c420c7a05ec04f008e02741b485d10baa16cc2de81b70b5602f40ca8479082610ec0c68011215506de04e831f03190656354818d813a0da402780bd008e1d5c2de85ab06ba0d2c0c68cd319b2327c39b80c7032a174431081c908e230c4127879904722a720cac5d305f106360c68621036d0636023875b009e1d740db85c70c26184404e8369017a16cc2d5835d0696072412782350ab60bd413a8215032a063211ac1b703920274023875b009e1d742e3861303ae18441e085bd017a16ac23883690eae12f43e784e9046a0a844548cb7195e32846248c2514062aca11ac1b7013a0da41ae80470eb6013c3ae85c70c2618441ac8273211e0a4410141c9813a011c3ad804f0eba171c309861106d216cc2d5835d06b207242ad82f504ea009484780070336080a0e4c0470eb6013c3ae85c70c26184404e83690b7a16e425d8025211e001c1c083f2836f02741b4804f008e13ba0a7c01d0f9104561cf80e39f161eba04ec0ff017a16f42d580e3013a0d9c31086a908f20d7a04ec0e3013a02f46698cd90e6e33343ab85bd0b6616ac2388ccb0aaa0cfc2a08c3116f2090c55640e3817a16f42d985ab06ba0d2c07183670c42045423c824f0901045607186210469038e04e8c9f017a334c66c87370b7216ac2858ccd0d161d5c2de85b308e2332c2aa8541172e228c5bc87ab0c72038c0eb81b681c7013c023875d0eb6184c11b85d50082106c65d409d81fe04542dc85ab0a1616cc04e86210aaa16f405e84710b9e171c3e781c9029e038c2038447075d027607f809c86bf104c02780470eba1d6c2de85b30056001c11b87870c221754008843a813b04541af80bd06960d7412785ab0b7a11e42d9809d06ce120620b80bf04350d7e023848106be08d61b385b90b56142c02780470eba1d6c2d9823506ce0bd485042358ab210540128237000e1e1c11a86108f0f16f42dc908f0f0d1e26343909e86bf011c240809d839216cc2d585550b7a02f423885b90a161d643ab80e3029e101c223809d05ea428c5bc8b7706be170a203cce509da33721d7c5bd017a16ac238804f008e2dc4800435f906622043dc835f080e02748518639088e06f43d58ce486bf20d443588831072208440382e505ea428c39187371eee33920e4c5b30b5615542dc850b017a296c57f82f50f11018641885c2809f013c05e8061193e1e3c0e4433f999a1d5c2d985ab199615543cc854116f1069617a821a809f03fc02740b986d212f2027c04f034a0cfc31080b906d202f4023835f0b7a16ac1ae8359069617443548479075e05cc01582b5000e074c086819f149d1e5e01587d4867f01846558fdb196d069603080b9009e16f405e85ab08e20c7c3ad87570b7a16e46558cb719421cdc223803f17061bac2fc8cb3164e13341f8404f80c202f465780b906d216f42d5833f0c42) (ReplayFast.packedGroup 6 0xd4c01183bb08ee3e547cb804b001a08c421b8c710bf32444534806b16b903861e085f910ea0384023875b0eae013c1b2866b0c4a188c36687170e12174458c821114dd1b3602780470d9a22ac67e8f790b8621a47df8a6315c700b41dd4a63808e16f42d5843d08ee1004014870b15c60ef2455c61f11161f3a366c04f06ca011c2d985ab0ffa1554477804f0ffa0d94023875b0eae33ac2a085d114c62ea41088cd689171cdc36643ad86ca2cc2070c8750bf217f41e085f7008e1d6c3ac85bd0b6616ac4558fb7180e0874335862716c210c41d680e10aaa2e9c2a088ef19d5038625f85bd0b661d643ad8b610862122c1b584cd1f9e334c03087df0d3a33ec070840704663fa46594fcf808e1d6c3ac875706ba0d6436f86e11f222e9c5d68b1704de1e3c0d78204980f1d6c3ac85f7008e1d5c2de85b30cd6301c5b0863108621fa41b583ad1f0e2e546698ba71f221b7a603c419083610846038fcd89160e42603c7590eb629b46628c0706ba0d641148fcb880e08125aac7df00c12cc602388ef8c3e174243ac5f90bfa0f042fb80470eb61d642de85b311de2e6465e843106ca0f445ed8023077a21d45b0862706da2e3c7c88ba7172a1e9441b87b50fde063c34e8c892106338a43ac75b0eb21894393862314aa338c020870b16aa3e4443a86ae91df17e41e085f716621c9c7e58ce311de13941d64b319eee17e41e085f71f6e20dc3f783ad097e1a742728ce289170d741ac848a875b0d8c59883ac9eef1a2c3418f769f971d6c2d985ab0e1618943938ce3099a155453190171f93139482b42bd8d060af27e3c0191f353eee0ef81b89f6f0f043ad8759176217f42fc8a3c9f5b006c0034fa58d021a1467c87fd19cd3e866728ce31f3f1a042e14f99887a3f4a7c8c5b30b5612d42aa4f8fa10e0dba7c4c4c515453e160ef818f1f07403c0dc48438ece210a7c0c2a11efb09e41394f7799ba13346714cf386ca414c00387cf18f13366011816093b71d743ac89db0bf629a266bc75b0eb22e9c3868b0a99a71a0c343868b1f89334637586cc999b011c3ae875708c2197265dc92d192d329e80a839e993f08740c742bd808e1d6c3ab8687057a33fa642c0271ff131e61ae834b005200bc1274c71982a1cdc60c4c6d80ee33e2632c78f194d315611c81b898730d9461c4a7d9022424c2628c4914fa0dd2624c685098a12ca620c023077930e601187c88d53011c01781d10b7a16ac61c86a908ed30e61b28047211a0eea5bfc02916fd30c623b8786985b013406b4ab1897e2a8e8438374953f18d455846cf8d9e1e4e4368836875b16f42d9835d06b205a41d6879295231d743ab8aa3153e18d45484c258a1241ca608c73719e5303e03f8006981702a423b4c038e6e33e25ffc02f04052f9e84b818e979f3de43f086069797111c5ddd00b08092ebe0f689dc97431c243858a449733337c66583c719792e5e40187091f0d2e563878715018d2e4e1b9909317231a0c2e14b85878e24b24eec02103a109664ee863904b11f061e387c0970742bc1cf47c18f820e7a3d1c35d0f452dfe0058365000d2dde020870b08112dd616a8704861f057418780f696e315ec5b7c30902b92db62b7855a96d7006c1c84b6384c619ea59bc02f03a92cd619a81729663005482b4b2f8cd627f43174b2d985230b42e046038dd6180a595c3c10c292ca605880ab164f098406b4b2589da0e8a591c2b503992c86276897c960f17240034b03888e1012307c60f0d612bfe2748af9897e12e257bc5d714052bce4328ae69463106c5184aeb803617748094ae9861a09741b04ae78bd60eea571c4e90d992b766088c0f06c12b6e6328c6106c12b56375860695a713143514ac78dd61a7a560cf9f03552aee210841b1b792ade134867a95673e1c2e18803202a20ca54cc5e715312abe08f80f6955b0a840dd4aab88921012554c3c91a692a9627683a0953b1f0c21b4a9983de074254bc3d103292a4e1498272950703646f04a819f463e4a53fc49d0f5529f61e084e9077929de2e283ba90c717941ee886294e717941dd4a718a6602e4535c4e912f9297e25f8f92930f0fb44c3445b88b6263a52ec2d50e0520ce2248833073d13ae1e284eb0741296e11981bc949f106c51acf870b86200c8498a31881228862998a20945f136c3a24a2b89d20e82510c4bb097e0dda50ec503017128662ea83dd072121ae48585c3087a424c4354a1793ca0e8a505c40b13cb13a44f24a0985be1c0a501c5e10ba127f6422806093f71f143ed49f187820e424f7c6690c59134e26984ba93d719944c449e989b612e24f3c4d90971279629980b8919f3e1c2e188032126233a4f1c4ab06ed0abe1e083ba83eb179c0fa82af03a5278606c8e3c93bf111c4cd49d181b238fa4e1c419122d26f680a83a0937719ac3024157828206040ab85c0936f174c2e849af81b234b24d5c02b03a1264e1b9806f0f061faa4c7c3d9077526362f283dd077526260ee818e930f003c3a2498189220e42487c5e5121d25f622383a292d3111c1cd49618a66102a4a0c3c1097e1d1248bc0190721243e1ee83bc921b04741d0490b8836266a484d087032923fe292870291f7036472648ed8bc223a61b185d50ba1239e08f88e58016017a471cfa5080923660f08fe891ab07747f448d1878e0e82467c3770956)) (q (ReplayFast.packedGroup 6 0xd640118bfe94c702fc0cc835306ba08c4513c5c90d6927f63ae875b0eb2331467d8cf5098a1c9c5c58b8f0bf6289a46ec9fd0c6102fe2e380bf11b924ee34485c291bb02041c585c70b6616ac02782191276331453188dd0832109c2098415182a118c2ac81cb0276022246eca631276020402785c70b7a16cc1ae8011002e002c60a843b19262fac06b82210826237423180b51879298e02785c7042e31e4583493b92760ecc04085d919f61a142ee8c930b8e1d6c3ac87271f0e29b48128221148610bc60a493b8102176467d85d519ea1bac2fc47898b9240e23b1c5fd031d0ece040838b0b8e33ac05fcccd009d02061c585c7008e18cc3c4821d010202fc31287270c5200fc4b78ced0e1217641d98cbe817f02041c580c718221d8c3358ce7017e013a3b1c0810716298c6768683018e304449d8789043a171c31584190ec6290a531c75b008e1d5c1c58081018e304437086df12761e2410e85c70d1a17642e985db12de19ac3158419042e104c7b98f71176125ee63c8006810325ec040866b0d163e1c3f4862b083240943c4821d0b8e290e10c841513ef0b94299872092f70204335803f0e6e1a2c3c4821d0c66171c02387270c5203fc67f85d919920ece7c38061009e433c7d18373042e0f041198c79077610f482e40818f12087431985c90b8e25ec2e985d701021c9c64a8221182e013c10b8c790d69020606387370b6625ec2e985b907161754273868b0f121d743ac80ff19fe33242628b8b00c2189c04040bf808e1d5c3ad86df0f1208741c585c70b6616ac3c783b3043202fc81649f5818e1d743ac8a9f15350ece2e38789043a27642d985d50bae18cc2e4875d0eb616f41ae83590696118c1d983a5049e186c521820302c210ea4ecc233042d25ee3c4821d0b8e013c10c897b139b0b943458f87204a0bd4390854518d125ee312803f12f31cdc636496f99ce174c676493b8eb6011c3ab86e105420e2c4238f7b13fa1a0c6768c650ba6176c6738235191924463f4862e914f229c65585d31965229e31b8f8c8f1303fc1c585c7114e106420a88a71156304439b87890c66011c3ae87590b7216cc299891119fe1c9c49d85d51992139c2628b8b0b8618dc0278a7d18f22a8249dccf90cd627f431649118b9217642e985db199233e464b8427183201847ec818f10ee077c5fb86b5004232da455c03f0c46031a453c7890eba1d6c4558737018e1c9c45385d50ba6175c6638c9500c23f647d1818f219a0dca453c03f0cd61d6c3ac88a70bb2176c6618c9100c23f647d1819306ee09e425f86ae91571e2445048a7807e031c452c66b13e922860308b2f108a33e431885d30e4e33fa43acfeb1fc91f4e0ee88a88f2b1c2c4d4438b8716011c3c3804e88a710bc209438b8f2a172425c879f000e0e2c22987a789ba12e2229c5c901721e7c0038553097216ac1a58997002e002c07281730bbe044c23182b508a51e7e016804e8f2b140c027477399fa1ff4675471788922eea366c41917750e6e274839a8bf303fc67e458d8d56063465e4581805e0ef22b1c22917190bfe03b8ce4858f08e47f442558b7a16ac203824308ed05e60068b1482cb011c1ae83590776008c56b40e19fde12ca06fc4bf058d012e1e0875b0eb2038401f804b0e1a1c2c384872b0e5a1c9c06f816502f209547ea82c78d56338a12ac75d0b7a16cc21880611f462d4c01f80470eb61d5c25f8f910dbe2d3c35f8377199105e612a84e502f10b0e01483ba84ab16f42d99057071a005421b41799faa338a0b2c03f0eba1d6c2de85b30b562e8c5888b5b0ab604ec09e8437025225e44e68065064a16340a6813984aa1e7a06fc04b01c200fc386875d0eb618a406f8b1114ce1d6c3ae88a5008e0b0a06fc04b0c52038401f870b008e1d742d985ab01be04a42ad88a103420b0c53040df8bee0f040708419009618a42ff81650e4e00fc3ad875901be16240bc841b027230746714179807e2e8465e41398bee0f040708419009618a42ff8165007e1c241e8841b17322f6c55c836500463fe464440df8bee0f040708419009618a42ff816502f20b1c28d84850e561d343e980df205204e2163cbb508362eda0bccb4d18b905963ae8391202e3f344ec41398782038401f804b0e161cac39685ff02721c9c2fb80470eb61d640b283d108362e646718bdb0d56008c7c883bc82cb00fc023875d0eb61d643ab8cbd198e1084355814d1f221b7c4b786bf14b104e620c85f70eba2b2c4b88fcd029a109c2108cbc81bf012c395851b0e9a12143ca87a710561c9c070803f0e16037c02580e1007e1c2c3ae8179027204ec4e2832502c905e62ff841900961c9c070803f0e161c341e085f70eba1d6c3ac89f703423f3452c86bf16023e443558afd06da331a06fc87b0b6616ac35b86f3059a0b1c06f90d10aa9037e3ae893b01be2b0a025c0e1007e1d743ad87590e9a16cc2d58bab0a36012c2aa8ba5172a2eb42c090a300c22c4c09488450c5618b4242856302f225ec09c85f9139d05e60bc82ff00da2b622fcc177064a1dca12ac7a702c9065e12a85a280971d643ae80e1114e011c2e880e10bee0f045d890d10c3e013c3ac875d114e00fc2de85b306ba0d64025820b041a00bc0038013032e10dc63880d70bf1012e30f804f0eb21d74453803f008e16f42d985ab06ba) (q (ReplayFast.packedGroup 6 0x2d9c20d8695198d0b0e2de80810b6610c4023875b0eae16e431180410a2e1b7c3fe83a509ce2d1c5a186950585145e31185bd010216cc218851700810dfe2de80810b66096421881a30ba60dfc33586230082300c0d1837f0cd6188c2de80810b66096421880410d1a011c3ad87570dc20a84384878f114d0dfe01f80ff04b2027c02781a306fe145e04087370e121c2c52c86b886ff00fc2e985bd010216cc218875d0b561ff42aa837f1986106c3858b5286ff16cc04085ab0ffa155402387570eb61b7c01f870b0eba145c5b940ff81fe0dfa28bc3a516650dfe0d1808119ca0dfc2e98fdb19bd0dfe04085891912096465e804f0eba1d6c2ef8ce31f42186c53e90930782298c314837284b3096401f85d903461c9c161c73701fe33fa157c25503a109662ec85d5114a068a04fc04f0346011c21e82af089a027c2ea851704b219ac54d8c3b06f60b0a12cc09f087a013c023825900520eec1c18b0684b3145c04f85d90baa068c157844d087a013c2c4875d0eb6308461d8c3f04b20dfc1ef8a371789145e04f81a30c7210f402785c7008e27d463c83bb070633ca225c7c31825027e0d180810eba1d642de85b30862027c020844b0c6a2d7204fc09f0b7a16cc0d182af089a10f402785c90b7216ac1ae835906a60d2c20d8421165a330c83280290f360962225c1a30b7a02042d98431153600fc2c4809f055e113431c843d009e011c3ae835d06b20d4c1a58a11151231e41dd83c10ad2112c28b9042889716f42d9803f0b7216ac0ef844b06e62a7c5964569807e330c28bc3730897424c220c7090b85027e2de80810b6610c4157804f0b12068c3ae875b0bee174c30d83e507822b0c54d85bd010216cc218844d0882112c31c843d06ba0d641a9834b013e410c64a841b1425027e2de80810b6610c43ae8517013e2844511841b0d21145e01f85bd010216cc218875d0eb617ec20d8b5b142617f204fc75d0b7a16e42d985ab013e2d2c548841b157d027e3ae875b0e9a15a4348841b16b617e41658517177a027a565d04d0fa91a4666385f90d221a6c3148ab89587113431c843d0eba1d642de85b90b6616ac06389f50c6a28e45ae841b19022afe5968bd303ba2a7e1218c9a855f068c31c843d009e162404085c9008e1d743ac85bd0b66322415780c713ea18d463c8a3907762a7c2188cbd16ba109c35a8c0c9543020465e804f0b7216cc25f84e706ea1ff48498fa0953f02042ea83df19be079c5ed42af81021624644843d009e068c3ae875b055e17542ec8cdf19c619ac12c837f07be2f6c51bc1e721a628da12cc047077631e412c42af834602042de85b308620abc54dc63515bd0abe0408589191232f42de85b30862013c3ae875b055e338c2ef861b0782284c3148a6314fb1a143408a6f99ba1ff46724a638f4a01843da8fa303261a6c1ba4a138eba1d6c5ad83730d1e421a157c1a30102162464485bd0b6610c431c843d009e1d742e98cdf055e18a41108a11151230340f38c7917b6002458342af807e020465e85891912013c38480810ba6337c023875b0eb21e940308ab90f6a3e8c13c88770d5e2f6c25f8023055e0dd205ed02b0d0e02f24fec2a113d7411486a4793805e074a245c6870f26122a4bcc7dd00c117fe84983748b1302042eb85db0bba068c2c48cdf0cd617fc483ccdf19c632f43ae875b0eb216f42dc85b317562ec437583f119ca1ff466e84e7098a2e2a2ffc0810bb61c9c67145898b7a02042d9903b0bae17740d185891986106c02089790bfd1ae63b284008bff16f404085b32076175c2ed8cf70eb61d642d58471120e2d242028fb9168d16262ed85dd01021d743ad87590b6616ac33585890836331c02785ff17561bac52c87fd197e15542a08ba48bff106c2ee85db0bf71c9c66345898cd600fc2de80810b6640ec2eb85db0bba011c3ae875b0eae1d342dc83b316b6284416585ff16360fc42fd8bbd0bfa2d2c28b85690e6e33fc37986df10f63dc45a28589088220aa2feccc70b7216cc25f84e706de1ff48498cff0d72170a2fdc75d0eb62d6c2dc85b30dd617e4347869509ce01843fe8fa306de33222fcc75d0eb62d6c34a8b4a87671d743ad875916ba28542fd8b608717054404541a38bf2068c2ec8cfb0e4e068c0408ce107662bc400a838b19ea177464985d919f61bac2e4875b0eb228f40ef81e7195e2da45f543b3871633d40d185d919f61bac3ad875907660dec3938fb716790ece1c58cf50346176467d86eb0eb61d643938b6083470e2c67a83b3010233843ae875b0eb216f42d98cc50862106c4f585db19f61bac5b08a1316b6018431285fd1f4629541b781a30d362afa4f5c08119c2331420d85bd0b6610c41c583b319ea1d743ad87591926177c0308fd91f463e4c1b984bf1f6e1abc13c8ab9032218942ff8b5a8767013c343868b0ee50e2e0408ce10eba1d6c2ea85d30c36331467d83c1017f106c5c940818b8e02041d980bf043a013c666868b0716324c4fe8023005e2fac4f58cae93fb171c0278ccd0102298c1d9868b0eba1d6c4fe85d50ba6186c6628cfb07823e224fec38b0b8e013c666808119260d4c1ae80bf04620ecc345821d0b9233d40308fd910ee05845f5438b94c6171c0278ccd01020ecc1c585b90b6617742ed85d709ce27f2531c04f017e06645318a6786ba) (ReplayFast.packedGroup 6 0x1d743ab8047007e197c1ae8359009e101c67982051781027e04f80810b7a16cc21b804106a60d7402982310b8e1d743ab8047007e197421e8759033a067c6488c13044210145cb8a56833f0d4c1ae8231010216f42d984370eae171c023875d007e197421e875b0baa174c64a8cc7182e08842028a5314aa1ffc7ec8fa3031e0dcc1e08a46833b014c04085bd0b6610dc01f819d0bee0d741ac8fcb0765067604085bd0b6610dc0d14053810216f42d984370b8e1d743ab8047007e197421e85dd0bb6175c07f804100a6067467b819f0765068e02087570b8e011c3ae803f0cba10f40cfc709133506762ee80ff013d014e01f840700a5027e341809e81ff0d741ac83530696108420d9064813f1d5c2e380470eba00fc445865c80a7067c2e48f9b0bae0d741ac820b033e02042de85c70eba1d5c023803f0cba17242d58a7908e500fe2e4803f013e18345708053033e001a029c09f06b200fc1ae860d041a014c5708b0681470ad4086409f807e075c040809f014608740cc8c89009e0dfc0c785d31fb208da051c03f010216f42d9835d06b2028c218903b0baa068a051c04f0102027c670803f03ae171c02380a3181a06746448221031e3f6412a8a6701fe0eea12ac08106ba0d6410285d3046f0b0c671419d810217742ed85d7033a32f46718cdf084e19ac15740a3809e00fc04085c7008e16f42d5835d06b2085c63c83bb08ee09540518237010e004c1014237801208da161ca7d00c10af62138c0c81873efc3d9409f813e175c2e985d5010200fc0eb85c7008e16f42d5835d06b2013c53383bb08ee023415e82170466090c0518203006215a40618cc70a2e326a061c5c7042e08cc02785bd010216cc2ea84310ba617dc20d8041018632cc7f487370d1633fc3fe896e818716f404085b30baa10c420d85c7042e08cc02783970bae17dc3ac844b0cda0b0c061851718f9030e1c18a57163a2414110851b01861dac1ea4569807e174c0eb8cfb195e145e3418fe8857b027c2eb803f009e299c02383bb0baa174c0eb85c906ba0d6410e87c904060af467d8c93198a063c20d83d38f621fa43938630857b10f42eb804f14ce02042ea85d303ae09541e98cc708360af44cd43d38bae17541ae835906a60d2c1e99043031e3f64242c68300c10f4e2de80810b661754218875b0eb2106c020844b0c6e2a34545868f07a5112e2de80810b66175421885c90eba1d641578b5d01de17e21e9c41b0eb61d645468a8b00c21a5454043838d2e1a54572437f807e0d4c1ae82310b921e8a192c21d0c5d05963328190813f05942ed809e8347068c10242cb91c63e4a161c75b0eb22d843128a54843f10744cd4165807e087c2de8081033e17242d5804f02ca3ecc23b42af8eba1d6c3ac8b5d16b61a5c55e421f807e0d741ac8205041a00842ef800f160d068e01f80810b8e013c0b280ff84aa085a04fc03f06ba0d64102820d0102013c0b282550d5100fe040875d0eb6068c027803f01fe19ac10f8419013e186c66f841b0842330c60985d9002a33dc1c78fa5097e01843ef86a304f2136c67389cd04e9027e07f821f0c4e068c01f80c70cd6013c2c4809f08360abc66183830f110abe20d85d50ba60f946408cc717a61a0c20d87a50f6a262439b8c9b04b31e3c664409f878203fc10f8627034600fc335809f009e1624040875b0eb2322466f85d50ba632f46718a7d1542170c3d290930f6a0dd40c984c50d3233745c083a50971087e0d180ff0cd6013c040875d0eb6087c66f85d50ba6186c65e8ce307820dcc53e9086843f068c01f80c701fe18dc335866f013e013c2c48081008e1d6c3ac87570e9a16f42d58259055e2d245468a1516c211dc1d280a705961b7c5a889b30d7e14440bb8325192e33e437a85d307ca21f45fb833f03ba087c65b82bd11410abe04085bd0b660dec2184259807e031c0d180ff0c6e027c02780810eba1d6c3ac85bd0b6616ac30d825917022d8451e8ab5167a11dc218838918f2028c02e8939122909663ae875b0c3600fc06381a301fe18dc02780810b921d642de85b304b22c745428431071225ea12cc1a301fe19ac2c48bb9007e031c31b866d013e013c1cb80810e9a146c12c87d10f8a21ec15785d919ee3e947c3880308021cf429b87da855f02043ac85bd0b6610c42ef8a150d1a0b2c37b42598eb216f42d985ab07a60f541b5843116922a3450a8477014600dc48240ff807e027c02783970102011c3ae875b0eb21d5c2de85ab17562df451c8477059600a407f86b70dbe0e9430d8b391762146c66f86f510f21f14157825916b90abe242841b07a503fe2de80810b561d643ae803f013e2df423b80c7009e16240d185b301fe1764218856916b903fe01480810eba1d641ae835304b22d7415780ff00ca10841188c89044229a2157c7590eb61d745d580c70102177c52c861b0d7e0e945cd40ff80521d643ae8a390eb62eac06385d501fe0f7c1d28b9b08961afc64b81e717ed03fe2ea802901fd096604085bd0b6610dc218837b00ca175407fcbb1089500fe04f804f0b12068c04080470eba1d6c2de85b304b210c407f837f0bbe186c1f282c3007e145c2fd8b5b14222d141d283a9169e1afc64b8bf703ba0abc65b45fb810215a639b8a588a2f011c3ae875b0eae16e42d986df0ffa0e942738b7b168a)))) (q (q (ReplayFast.packedGroup 6 0x204043841b080e324c3b9892d094a150410e85550339021e040875b0eba011c01f804b0c260d74308804f07ca0d6403b820310260962040c75b0eba011c01f804b0c260d74308804f07ca0d6403b8203102602fc2038cc480ef013c0258813007e1d74023875b0c220f04029875f2106020403b8087017f012c0298687007e1d74023875b0c220f0448440878d0e1d6c3ae8047007e012c30981d70c22013c40987590eae331c64d8727018e3de47f48f7b046606ec33186cb0d82021a03bd08300961d7c2de85b3009e204c218803f0eba011c3ad861107ca184c02987590b7216ac03b8cc9198e1ff4393855509ce32fc2a08b57174a2e9c5c486270d3229943a48ac480ef014c02585f7009e204c01f875d008e1d6c308861303ae0f042de85b30862420c20d80770b7a16cc027804b102610c401f875d008e1d6c30883e500a61d642d58bf717e61ff4393855517c615045ab4077883606543f187e50eee200c01e803b16ee1d743ad875916ba01dc5b0408199f602fc6624077859a147c247825b0dea1d5442d88788097013c03b87fd010200fc02584a500a60d94023875d0eb61d642de85b301ba03047e28cff06d6106c35585d10862010425f861f06de1dcc849866b08822d72060c0811fb6030434380dd00ee020401f804b00a61d6c3ac8cfb099a1aac66284bf08363e3a0bdc1e10371037e00d81aa81bb1c9c0638683009e01dc3fe808100a61e7c06080dd0cd61cdc7c387e90c56108452c87c318e10376341804f00ee020425285b30b561dcc37588370fde2b1c34e8279097e0b0c13a40c1807e0eb40274087874a2e7a040c04f00ee1ff41b2803f008e33e40408cf70e4e031c39b88ef19e9020602780770ffa33e41b28053007e011c2de85b3099a10c466185d10836187c020873719e901de03b8011055d01de2d985ab0aaa014c2de843700ee021c34580530b7a16cc21b804f0f3e00fc0238fd5010203fc25f8798810f1d641ae835906a60d2c56e8421010d01de2de85b3086e014c3ae875906ba0d641a9834b0a822e546738add084201043858b5d0cd6266c675843d00ed02ce20d8cbe810f10240208b9716ad02067f784b309d241cc21e8a4480fb151c18140778c3e1f3a029c04f00a600fc2de85b3005e020465e8077153a168203bcbdb010e338c0408cbd099a337403e8cdf007e012c029878f21063394644868903ce01dc5e7408794fa021c670807d19be19ac01f804b00a601843ee86010dd61e3c67240818166338c03e8cdf007e012c0608375212602042e140c18eb21d6c01f83be81670dac0438ce100fa337c335803f00961a3453e85c300c2424c3ee83751376180434a81d7120d01f64098cbd00a61d7c64485bd0b6610c401f875d008e1d6c30883c10c26075c0438ce100fa1ed40c7821d0f1e4362043c40700a501de2e19093007e012c3ad87590dd6338c35584e50eb600fc3ac858c80a7013c029802900ee08cc01f80470eba1d6c04386110776337c21e846d19c2417486780811f0d021e02780b319ba1ff46728687010d02ce345808780ee021c670804f0466328401f80470eba1d6c7c387e91fd2075c3098cdf1f7a19ac0f0856317b630341ef800d197a06ac2138324810f01dc125805281031a2c3438a6e80ef01dc027407b8d0e170a03bcca1007e011c3ae875b00ee184c308881303ae0f0465e807d0ece2ab403d407d807e1d6c3ac87eb0f4a0dd453e80de80f7014c3ad875d008e00fc03b861303ae18441e083e517b600a43bd803d0076045c05980ad074a044a03bc05300ee338466f8fdb05fd01de3ae87570181014e0278365007e011c2de85ab00a6174430f8c3080a7013c1b2875d0eb61d643a685b30b56155466e802d0102014c0a2800701ba01dc03d8535175a14ec5ac88ab0e162c4c58b8933090e05ea03dc0770eb2068411b88ab0c4e292c80b807b057a32f203bc5bd0b6601f421b40538102013c01685b30b5615541b287590eae0d2c0b98c5d2146014c04380eb03961c3403b41cb961a04b44ba4087809e0d942d983530d6a0572040ccdd05ea036462e4077809e0d9401f80470ba201dc30f8ce521aa3382029c75d0eb216f42d989c51392188c31289b11306303c21b403f80a602040438ce500ee0204029808719ca171c3ae8757008e00fc32f82330cba10f42de85ab08e6332c12686711941021e01f84070102014c650803f0eae171c023875d0cbe021c34382331599021e0408053007e021c2ee85d51eee101c04080530b8e1d743ab8047007e197c1198ca11f7a3fa2043c08100a6171c3ae8757008e00fc32f82330cba10f43ad8087186611b41268ccb194219c467286871fd2170c0eb9015073e0f0430d8b98810f014c0408cbd0b7a16cc21885c70eba1d5c023803f0cbe02341bf8427181a083c04385c70eba1d5c023803f0cbe16f432e80810b5611cc2e481cb04a9021e008808686ff020401f85c70eba1d5c023865f041e16f432e85ab011a11cc2d9843105ea156c0ce8a1d2145014e3cf8a2700a50b0e17a855b09750abe416804e84ab29e424642378eb201045ab870d16b1068e2a3819f8d063f520cec75d0eb22a3a04fc6830ec9014e029809f01fe17640ce8421182d067607f85d506a60d74118803f0eb61d641ac87270842304c00c819d14da3f2c4ed419d8b8e) (q (ReplayFast.packedGroup 6 0x9d41678276913710bc20842fd8b4e16a483982fd077115a619381af0ad2226a03ec44700fa25f21d6c491034202e41d684ba9423187420b416986c605a24fac0091f2927b62f188e893b73e1c867905c939b17941ee85d50c2926ce110818e93270a4c44d498389d2043a4bdc10d022200b42854977804a02aa4b7c5bf0b6a23a421d495f830a05fc0148463015525361e0805a929307747c1898892730774496476198a60f245e342af82fe060c3b0420586ae06141ad81830012016402d82af040924ce37c86ac82971c9c34188dc827304e40a5490782fe06040038141003e2f1a0dac0110369143e2e986f90c2d06d60da8001014506d600c8c0500020d5c0c2817f06a20d6c1a481831802143c0318bbf002e2ff40ee88d712fe241c4998915036924ce0c081830f7e1edc8498fd906ea064425f827901e9241e000818502fe241a495c185030627b4495803311d52456150810c920f08cc04780a917f1143e1ab835b002e143a471c3d1078e2f5246dc2d303a522ae16b82cf03a5229e1e886eb06ea1e6c30348a58522244a450c3e500460eea445c273060a09da41dc41d1325204e2288fe28eab096c24787548ffb148c28544898912159c3ea41bf85a2097c0df820a8faf1f5c13b87fb865605cc3e8c4ff0fa11f5e198810902e61f462ca80b88f9f10bc57d47c98b961e8e0ea81d304e609dc194825f05ae0a3c060479f8a5214841de44f98dce1b8427c8706845f15d42ac422d845a08bc060479ba12621023c7c46308251e2621084088ef7187423484128ee7149438042bb80560aec0ea476b8b2211e233cc4950cf11d7e0e9832f059e00fa3aec5dd03591d6e1fd83bc8eb315cc25e4757892e035a0cdc001033607422b1c2290ac51d3642788468ac7085c10c81cb0ac51d26114843a8e7f164c2be44cd8c420cbc266468f80361774310868f035e06ac10c83050d511cf618582188def0ccc2be465d8cba199c131867e8d87006c2ee883b082a2dac29485910ade124c06346bf8c42104c81683bb20e616ce2c785b28d2310741b9466f8b362cd22b1c0130452158c3378691035d1a5e0008219042e06ac0d7868f060a1a5a348c3050d211ae630f82168597107416546a98c4214d410b869786521a4612f80c08d1f06bc16b81aa8ce30f441b9466f8452004c2b182d7035d19b62cd8172877f00bc1df4649816a00ea31bc00d03da18da31cc577018d18de0d5830d035918d628481128c4b07bc2f381ab0002074a21cc02f20e510d621c85b10869183637086e70a4a1c1a2fec59d0e5d17ee1e483728bf317cc59b45c187aa181a2dec5910b2e02e22dcc21b060e085a2d9c523032d16ae226840a8b1b18842f9802f0436074410b8589864e15a6168851a8a77086c28d82168a6b188410c451b84ca0c1c06045178a8e1c8a288c1ef0bce185a266c3270435121e0c281830042003424340a382fe060c051448d82fe060417a813e890f07b402c4477802e06040c19036849b17bc126444b803203ca220c181030603ca203c3c70c0a0f6e1cf83d5a02a21021dfc5f307750ece24f8678875b14841c1c597018d0dfe0008f8b0eee3dec1d0803d037613a408b82a102250dbe1338c5086c33dec7c583a10d8606ea1aec0d706b3098410b43538a4a1c121a5c5e1136d0c9628284b885ff166419986db0af901b6310821b042e0c1c133823080d701ac034806d11b501ae4a6806b11750b0e13680d6857b0784303884303750abe306909084b3192433d415982b2095600880f0849b00b461242378a621c1a0e5c217065208620d0c5710aee12ea045c08b010a067613380d4807f00fc5744157807e055a0cbc03f12ed065601f894882ef00fc1ed4167807e418a07fc03f0ff5037601f906c818f00fc2e040c1807e0d8205fc419016710f420940a786ce40e2023c1cb13910106097895e807f01041b3803f008e021e31085d0810312fc13c86a280ef2b441ba405388c6105a027cf790fc226ea025c5411fa9010603b85bd0b66013c0258813086200fc3ae80470eb618441f2835d06b2184c02985ab20ea1cdc04382030082296407f87fd0aaa02cc2a082290101010604380770b7a16cc027804b102610c483a8737007e1d74023875b0c220f0430981d700a616ac05380410aaa1ff46648cb706e61f8c3f28f7b100606e431c8400814f021c03b85bd0b66013c0258813086241d439f873d0c6600fc3ae80470eb6184402987590e9a0d741a585370a8e1c2c5ae8b610c6e19b431a8a8d1692093c05383a5011a26cc5a8817702ce14440cb408780ee16f42d9804f0096204c21890750e6e1d7c043878f192d02063ae875901022944532862314c1021e05f804b0ebe01dc2de85b3009e204c218808700821e3c52c40418eba01040ce823716a6083c31b8a86810f030401f875d008e1d6c02586110782184c0eb804f1026014c2d985ab0aaa021c3fe842119763322060c0bf0b7a16cc027804b102610c41108087010102fe027804b102600fc3ae80470eb618441e080530a822e5405f87fd121232fa05fcb95009e012c409803f0eba011c3ad8611078229648448cc8810f16cc02783650f3e16ac2aa87fd0fad020610e875d0eb23dfc0ce40778b7a16cc027804b102610c401f875d008e1d6c30883c10c26075c1f280530b560d741ac80770406) (ReplayFast.packedGroup 6 0x4cc0348bb3030a05d41a885b50306061c102873318de1c9c3188aef12ce241449b8a571096213418c82f71512424c3da8c4d06e6063c28e811a840b061c096817f0302050c02080a50266094c1028c4d1512294452b871314910816020817f0302050c129812d014a31640998257040a18c4166c8930e161c34576420582fe06040a18041014a3164099825304ae18bc334812d0b5a0d24397857d040a0b347ec80610e221c3c57642e98ba61be430842cd8bd2063c0eb82c918ce21dc0ef8bc7188e09144ee42c98ba61be43094257830a060c425884d21261ed47c98373031e064c25f83c103ae09e403186b3178e174c1e88c66840b094c020817f0302050c09680a502662bbc0a6cb570e36237209bc84f0c7d04b62da80a50b7e10c40c08437002a0614041821d02fe050c0208747188604cc09b8631104a05fc0c0814306ae0d441ad83490d0e1a2c388870f0e1231d456d812d161d04de42687b5103902960bf81810286010481686210a6a105410e8419026e02940a58c6e814b31ac20c8535043a188410d8233087a0d9c2d685bf014a311c12184790be617442e98c670cd641743a6862e814b16fc1ad84190c42086c29a83670b6a0d240d8824f12be02940a68fad0e9105360d8821d06ce06140c0835106b6310c118876d040a31345e38761127104de3108415083214d410e821b205a0d9c0bf81810286010432c8461048a314c62385d1029631bc2ed85d90ba6310c6268c6703be2e12099cc59030a060420c8a87083602243a38a89189901a60bf85ad069201a4099872f026e1c4c38689ca826f1e544d0413382fe06040a1804100d21c9c63781330c4616fc2da813704ae2684446899d130a1c2c0a689a884af05fc2df85b50e261c3444789b11316272c0a6c6570caa196c2e885d9205a10c209bc17f0302050c0208069030a08cc0a687130e1a23344e582c9026e26e20a6c23302fe06040a1804100d206144d088c90e160b244d4899f026f194c10d406982fe06040a180410b6a0d4425e813304ae2ecc2d6835706b60d244e489a70aca1c6417b871b13aa1cbc2be813700d20c5c18a89911332196c36d80b9205a2b6c2a08c5880d305fc0c288d304b605d41a0833b029a019c03488dc826f060c0bf892705820b344cc813713a50b26119818502fe10f41644133808205fc0c08143030a0d442df85b506b612f4191867b067227244d388d30e322754099864d05d20b244c8433986b616fc0bf85b506a212f4020818102860c8c33f867b0b5a0d243938c6f067a2684446870b067226a219ec5ad02fe0d24389870d111e272c19cc57d0c8a1e32191c9a3138a1c4c4e742e982fe193412989be859302bc1644257830205fc1a885b504ae12f44a342c98126306a12bc17f03022514389894284a70d442da84bc82370b2408d41378b5a0d2436b857c826716fc1ad864f0cf5046e0198257023504b613b86db0171011e1af87cd054d01062d6817f0692060c023857d00821b5c36a811081d71f543fa84f08083011c2da8351097a05fc0c080eb008204dc0998713128d01062d683490afa1adc397818503020ce4096804105d204bc45c848f0906256c32689568083094c28f82cd0b6a0d4425e80410ea214fc29c818502ea06042df835b11e620ac2fb887b0cfe1bcc3948381064604bc45c825b12b50c8e0c2817f1192096c4d1412d8b6a0d4425e804104a616b41a4872f0afa1adc191812c867305fc0c089a5025e2572020c17f03020102191c18503020ba4097832311722544247864f12b50ba60c2817f1192123c24189a30c9a267a129c17f0302060c48e812f124504b619c833d0a7e14e40ba851f105621ec12940eb8b5a0d24023857d0d6e16d41a884bd0b7e0d6c0c180eb0cfe162c0968b0d12622c2c166851f0ada0b9e3ce8118825b06140bf817505ce0ba4492812d138e272446685871389162e0c281750302060c4ac897512e622fc48f897105ce0ba42c3c751059a147c12d833f0adb21f4129c7270de503ae2d68349008e15f435b872f0b6a0d4425e817f030217dc07582e705d215b41298973025a271a129c9250d6e06140ba81810ea60b3428f86f510e221e443e87cd10b60cfc54588f3151a04b42c58587117e25ac4b682a704a6196c36d894e951b18cc0c2817f119a1d5412989c50c9e262a545c633030a05fc545812d119a1d5424189c50c9a26e2545c633030a060445f8755090625c4326896a8adb16d41a884bd02fe06042b6872b12e915b6096856d139124960bf818103062494096891e91e71d4c166851f15961bd2075c633030a05fc0ba8181030626844798b0d12b224c458587510ada0b3428f86f510f221ec42d87551612193457a858b090620aa023c17f030203ac2da8351097a011c545817f134206040958958808f05fc0c087190e1a011a545c17f03021c2c020c041134d2a260c2818106a20d6c118801501092a1e62c842117f52a1612e823095030bb413a4a7d85d609d23adca550eb529be2e68f9494db0f1c4864a6984860742533c61f0cc129962ba815c94c718842094a6185b61a9c38340d784ce035a52cc61f0496086a52ac3bd092641ca529c4150922105a525c00f071d291e3f087ae947b177426d879894730f7c6204a3785ea287a513c2f50a69288e2cf857c942b091c11e80c09427))) (q (ReplayFast.packedGroup 6 0x1ba430b49dd8c3e3be24eac49b13a9276630b89d584d619ea4e9c61d205d1d7e2f3875e8d571be435545fd8f661efc2fe49cf8bc6021a4e5c7670bf9009e2f381f7004d272639b871c8a87150c20549c78b3213ba398c1d716550cde19b8730938b19a432049bf83ae06ea498c27912621ac24dccb750d6126c62138372912b22540c749a98f7e06ea4d3c5990e5d269664f82148dfb0f0457343e187c21bf4308464d87761934839433386661b7a49bc279126d22063748880934714cc4b649a1906e267e436811a890f1c94359429b844e0a6a208c5b10b5212642ac841082f3121c0bc499d8df21ac2326c95f08c619343c7499984660b941b04991845206ba3fcc7f90f95262e37c86de8c6f151c20441ed8d0e3d620bcc637175e07b40bc81d3035a097419788ab01811d7e54c81ef035a1d7c0d545638c3e158a4c2c6b30d560b6c1a949758e4a09e435949738d0e3a1a4b8c6871d9910e621c85db0bae3d224b6c4190ab925ae2e285090dc9259e7ec88768ec7109c110876292cb08e404d495d8836256a22ec46b08ba031a4add0931f7e23123a6c44d148917f60ef874c877f105c1df841288733ad42e98eb886671b9419985fc877f10341df85b308711c1e16a870686071124181881885ef19ac17b495992b6175c4ac495b9c8a174c72449598bb63a2a4abc7810f6525562ed85d91c7925464a88f270baa3d924a8c5d30bb23c8a038c427044201c24a1c94300c10c4618882188f4301643d0805e929f09a433f4947884e2d024a2d033073d250e7d18b40924f0f2449349378e4a18c2059c41901660e7a49ac39f017e2d02498c6e90c0d1d360c7874d1f7524be13c8190924f2e0c2fd4925878e351a34cc1e70d31248e1e4839e92330f440f3892c8ec7170c7c3806121261fa47ec876306e5225644a862e87d7137c1f58a4a922321dc48c83728fcb24443f242f78c820bdc7dd491f83be079c6aa47638ec618ba48ec2331f3924663138604920f09140ea49058b222db2481c4e9087123de21e83be91eb0f0427484828b93172466c48f38b8e0bc413b832f043523c6175830d0431234e20b84130b1e15c42ac48cd85b61c1a464d087067522fe0c08185010522f63bc87b29173104c2c88558915b075c0c848a1861a0c1429a4631832618c444ac7e90f61224e3938720911f087429a488d84f218a243ec4431a4921ee1e4807690f30c9c43c44f38b8a13ca43cc3290bf113ce279879f097121c620d89de90b7151c7ea4383882e294c1c1484d8042074a415c183030203c206ac26101a9186e33984990c3516f62de8472904b1cd438f415b8f8e03c40ad84e6903b087417285348feb1724855460b8c161b923eac2b704e51f361e4837489f700b41f084fb07791eb62b7857708291e7627b84d1097110ae22b842b08251e561ba90af15491d4e1e490b28ea307744c481b90e9b08744ec473f8886349a081c10301ed0eb61d684168e6714ac25c47298ade031a38dc7a50ece1eb238cc7a505421d9c0dd4713802220b2388c0d91bd91c3e01183e507791c3617a82748e13142437ac02d07791a660c886990c0d1a8e86e83748c5320dc3d290bf0fde1ed4351862903251bce25f84bb0a663f5236dd0931f251b5e25483748dab106c85f46c384663eea32dc3c71545195e2a08fa88cab1ba4372464f8792077403b464d8b66105a31fc5330c4b106420a458d844a08fc10b44f98c42290a244c5ef09f105f60be84888ad3176c2b4458b8d86104a2c3c68515a5160e3408ac68b031a04456435d81ae0d722b6c58d0bf10ba62f182e88593178c1644027804e29a2104c5d900323f22103c20906aa081a1c5c0110715096612e82588acb175c31245118bae14422afc2f5028d1576310841483330cb40cc45398a562982157c02d055d10e62f984388a3f1794450451d866e288a241c5f30b0108de17082368587128c1614437865a1cfa1b0c62104350d062ee8b6a83eb00ac0fa408786ce021a19ec3610c0d0cee1e88374867322ac139432388a208e47e9431985d6285208dc68702350c5e2af85a50ab90c5611c8fe50c860bde86787ba859b0ae413942579c4238d42238e2884a7172c2e284290722081624984128333164c397417580c21f7c351414d82fe060c000810e8273140405c412d88d2284208dc7370da5029626c84ba81130224389870b11ed022647a8719123101a62df85b506ce0d8c2184041a12624fc1bb4033806604b40bf8181028601040528133030a0d442da821d01122fec034806712ca255438984bd12cd01a60bf8181028601040968185014a04cc4788903030a0d442da8713097a2412019c17f0302050c020811b188600cc09680a5026631642d6835706a216d41ad8349097a01a40a6872f0c3e04e41b488990a822b6a0a6c2cd16ae1c645b2413982fe06040a18041014a04cc096811b188600cc2da8351097a01a40a6812d02fe06040a18041014a04cc2d683490e4e0b34637872f0afa176c81740698b5a0d245778a49112a27e416681990e5e40c42be4033808205fc0c08143014a0614096813300d2005c0ba8033117a23c4481856505ee0c642c1813882eb04b40bf8181028601040528133030624bc49a83510b6a060c38984bd126d00ce0eb8185030600cc5e38059000a241a08dc12d02fe06040a18041014a) (q (ReplayFast.packedGroup 6 0x306c3a38bfb016a00ec45fc477168d1d1e246818503021d1c45f8c43043a258a21bc0a3091a10da515c17f0572060c5158110969f0d9c22144718b5a06140bf85bf00fe24f41258470969b036461a4b4b86d2110a5a4c00b00d529d63f9886d0d89293623b844b183e1f4c614464f88ee112c60f864f18512656137882a92c707740c548eb830a05fc4758a75011e265247cc47719151d26012818502fe24f43a480aa8aff06140bf88d7012225fa035c185030615fa033c185030201ac4b188f900ce2932225c1810306136c2254403889220647d58402870f0e1c25d487b898a21ea5a3c1dd18852d160ee81b896870f743a24ae58016016e0c2818300b2016c0eb83c1115124b60c28183001e016402d83ed125925de00f810e929b2fd42828bde92971a047ea45578b5a05fc0c085b5006604fc2ab46458bd21b843228610927305fc0c1894a91c724e44718cb892970ae4086493f879e0af637582bc9273238c66083cf17a124b61ab818506b6060c0eb820b129a22a23a4c2331f3115fe00f805a886f311c1e9c0d91949084606c8c8a8083010410883d3081b002c54843d3803e01061b585bf0b6a1d241a8835b008208c20a0c97f0256252a03fc18502fe25da020c211028210341b3836b0b7e16d43a4841900fe001c0168367000e00941e98041086e12345e344378b7e0dac2dd83f3043a10dc49c848d0ec110de0bf81811906307c62183c9027e083c46f40418b7e0dac2dd83f3008224b421b857e925b320c60f83c90bf6237c3f18233041e3ed22bfc1810306077449f8ae4808304a410e818103062f242bf8279032601043d9457f8a6609d416682e5041e2fd421890d517d10f4e1b3800707a60d9c003821d005632742fd87eb0f6a31ec0c9843784f220aa218c6210b5a05fc2df835b06c215fc21b8ad30cf908461b585bf0b6a10c20a0c03304220dac2df85b50e92087420c85ad06ce40b421e8b4500fe001c0128141005a11e45a1834b02962fba1e9c02b1799050620c817f030205041b38007004a40b4016843d0b5a16fc23c83d3087a249c0158c9c87a706c4496834b124e320c66a83d313112d161b585bf0b6a1d241a8835b046124b61ad8357040616fc1b585bb07e605fc0c088e3168e2d14496897f129628140978c42968f323c49c8ca8968b079c0f08c7a96872f943e08bd4967b16b42df85e50bc211e246fc18502fe237a520c3671f29238e4718be50792333a46fd05b1482237c04a88ca948306140bf8a409673137c27180c68c6b00b431a4a498bae292259bc2df04ca082a142c28504e52cce2ea8616911314ac4444b1d802e175c58e41c5838a09ca598c8cd03aa0cd40604b2d878e42ca591c41d1f4d2c76489851b035d2c6e2c980b8963317c415b88cc86a71c141a98732919b074c12f81d489ab12043ac84d50979149e293852d0971149629288cc962f0cc40894b15804a044a589c01f02192c465878e6b0a8a3cd2587c5410a8e39b20aec1730b4a0572586c25f00b1125e149849682f317cc0bc4143823e03c2076c26f017212ec07681090285135626a84ba820304040034b0b8d0e3de2584c4ad1ef11e8e2e680050f452b060008ac094fb171c4788a7c960f0ab41438272960309cc13a82d101b92bf63bc9093007a0dd408b8afb897e03da57ac0f101ee15ec0ae4af18bca17422c4c27304ea06b42c481ae95df07748084a8984922a22576caed0a8a151c78d4aed9cc2150472f4ae995d2390c2a08e4095d3151c2a28ebc95c3391c2a38ec095bf1884178824104351d7600d875c8ca3194472985471de919462a285411ca10e0e3d68382892b12543288b6295b7188410b4ad98ae2156a56bc2b90dcd2b4e1928505057228fc1664853910a214a33ec67d062d19fe154802b0cfe09ca0cdc23b03352b46400884f20552b363938e4886230c4409f4acb9c961cdc723467f85560b64086467d8ab215c4531457f8cce198c2f0867e83d70a2c13a419b83d6066a251c4a30cf915962bf815c8337088c2b285cb0b8e066a563c02b16452a6617a82148ad30bc42be4565844608ec10b44978ad209d2131c4b9000217642d94259865e098c06041a983de175c0d681a90002096454c41cf83de179c2b28259039d028604284970142022a1d6c5cb075a10521c1c521070516ce2d99056958b22243584ac3883a102238ec5410e3916ce1ca85b309752afe2c880c6957b0a841d74639a0ae0e442908638956b10bc1c84aad8442064a550c233034907f60fe88a48fa70f243e94411892610420bcc02102f10f862f283e0953f1a0466840038bae000a499c5d312651aae2e986aa8537005c14d49078bda241a27dc5e509f510ae30e842a8e1f179438747098bde1c22051c02b0145017600480c9003a017254ec3671f652a6e0a8813e95230d9c0034a8f8022376a546c3651f652a2e12285ed03a12a2611f80c0950f437419d4a6988c22b9a324c3d103ce1922207c419081d298601b806e94af005c0058d4094a3077c5f34a4b8fba1812426c49f156d066e0d4819b03551d7e2eb875e83ef179c0fb884c949307f400681ac8007000c002875e8c9b118c014864c85f3118c17c49c5938a1cc2161c2c301591cc67c58f7b073e1cc40dc4935878e17f62fe9015212624d2521c21d1f0922b613c88ac94470f1c0ef88a893f3) (ReplayFast.packedGroup 6 0x25ec27489cf18b204cc201405b891a318415082b9037631d43df87b709da1a244088fd900b502162468c61030a0604299854118b21884816855d0eda2cf44b74069891a318402083c102fe060c0168709021e043463a84e905421a240dd87bf0f6e1ef44088fd910da1b4c02d87370a8231ac5348c5880b712346308181030612cc25f847701ea310c13c826f0316223c2ab40338062010402d82af007201a40bf802d055e0d9402083c1014612342d68357030a16fc2da835b0406082c2f285d70776156401980870ba2084c30f8c0a8073010424685ad030a05fc0c085b5030600dc01c88af116204bc2ac88b280b7010424685ad030a05fc0c085b5030602140958037007222bc458812f1166156402d84771905016e02083c900b504ae1ad80a306ae00c409584770405050620c8340825701a40204085808207741ad80a306ae00c40c3807f840601a60bf8181030601a401a891b02562482034c18502fe0604107406782fe060c3a34041814612341ab818502fe06041ad8183008201fc01884770406019c00880f3010a01a435a802d18a63274641874b03ba0502033c35b01460d5c03f803108ee080c020818502fe060403381b3036a302464e8c83016a0774107c8b7025623020dac1b306ae0d441ad8349055e06d406c8adc836b019c03f80b502fe060c016810d05420abc0d984770146083c1e981dd0369083e1578210836b41f40dd41b380fe019c23b8041014612340bf8183188e314c5fd8c43005a02d40ee810d00760a843bc89a880cf010424681b318a6019c60d41b386b6028c1ab807f006211dc10180410b7616b40bf81810b7e060c0d980251272043c0338c9d1906142c0ee844b07e60502033c02506ca019a0d9c041185e0abc5a6406780ce001a03fc04100fe2f542dd85ad003e24e40c1817f021e2d2c285407f855e30e40d9406782fe060c016810f055e0d940c285bf0b6a01fc49e83a5076206d44af8557041e084c03385d1071210ca0d9c48d031b2f1c06c8bde808306cc21b817f03060104150810d022213a41d087ed1f4600042dd85ad12f62c4c2258441031a2f420d9c183086e16ec2d6817f00820a844bd80a3021a044427483a10fda3e8c7ec827304f2000423b844b088212fc0d98375168e32620d9c37518fd016e23b844b18fd01060518437072e06140bf8041196a016c611807f127a11c4234843d046602f4656405b86b6028c1ab805b0062010423b8203072e16fc2dd8963194a112c1f9892b06d206cc0c2817f030210c408586b511763002218c0410146258c652844b193211dc63d8437196a053425c882b097e137413c84311961010602d896302fe060c2de84e9029a043c0128041186a12e425f882b04f2193a020c5bd09d2016c4b187490fee0e7c21e844908a201044b1848d0b5a16d4225855919d2284466d404180b6028c4b185bd09d21d243fb839f089210f40c1817f021e0094088814d00620e5c2dd85bf06b60d241f988df049e187c21e803101460d5c1ad84771056080c137857f043207746438c7f0082104a3a4c18302fe04440a6848d0b5a16d43b381bd037608cc0ee88f90172156c4ca83608b7b016c0188963072e16ec2df83a111521fdc0ee8767037a16f43a4878507e6112c47c4785830a05fc47e808f13591d263a48a4d186916f602d8749086e0e5c2dd85ad0a1629342dd83970b5a10dc28583a10fee1d9c0de823300b622a43a48031036606140bf81810b7e1e14085844b07e6237c2de8a91036a22ee05a88bb0256232a3c2c1d700b600c41cb85bb0b7e24ac22583f286e3187c476405b92c610dc1cb80a30b7605fc2df818309aa0da402d837102222c4c2748bcd07420c8c3fb8be90ece187c0de823311d60fe447683f280b70e5c21b896309aa028c0bf818300b62f0c5e68747804a260c3a4405b86d2002c0c1817f003e043c27480a31f2a016c61144d58b7616b40bf81830a1625dc5ef4371886e05fc0c1837109d2053408784b9003e12fc5fa8477089620ac26e8bc917a209e45f784318d0218a21b8c0a307421fdc3b383710002007c5e68323037a2fa4119861f132a086a1b8c3a10fda3e8c35a83970b760d442df85b506b60dc45df8477089608c41f9843b00cd0dc6051844b06e226c45728c0086e32b9464c41b3814612340bf8183188e06cc5e3801f1626043c15084e9125a0e8402d8c4d0fda00247d189b117f506ce4b1848d18c20da41cb818502fe06041a88183006206cc2748111021e12e41508025097e306c21887bf202a424c1cf843d0892316453184190e960dc4626876d09b22fec26a8c6f016a1c9c48044318146123462383b503763f9421841b383661234051894d188d10c60ee8c6718d6310c30f8af6836712340518c470e92306c1d087f70ece1fc43c287ed1fb21dd40bf8183054209cc086827704f200043a38bfb016a00ec0f081dd0366319c62180990bae10f4224845115823164635820f086240b23a4c17f0306009448a874892c710dc1cb80a3091a16ec2d6817f03061294285897b021e0a8400f80d9188e2f1c63a84ed129b22fc4544437891a05fc0c186b7057204445898437178e03644a6443782fe2b4c51584370fda3f64166896304f211dc6458b4783ba06424b1c17f15a628ac21b87ed1fb21dd449c802500020b3413c848d01b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167419686530e5d1596184813b0ac9046616081188a5f14bc38145778b2e0ec2290c5d5001e1c3c4c385a10a3e14842bb859707ce031a2a5c3dd0bca175428083bd076e00045a1854b017115e637c899d0af21ab2001c5d7000640fa465c36515e106b619381af035a0b4410848c38bc6262a460c449073d133613a84cd04ed22fe487898d07ba12462cb8490917b12ec25c854909ea031a45dc363003203dc0808272916f109c2fd48b38d021bac5e744618bd611840d948b1889a107420244cd859e0d8429a84cd007d22be15982f104e11e4e2f987929137005c4c94115879e045443b4895879e21dc05a88bd007502663048098892300641c8905709220eb2091c1230e8d1bd601686f503e6043c09183fa91270a844df488f911e0f1c554488f918639ba43cc01f11cd017e00f800b023e017a1f8c427217d017e02f805909420fc227cc21d09f1219605c84b90a6612fc7d4482b8f6e170a3e4d09703211ee62998fa68f6f405484983a10f5713a457c83748f4717144cd8061087a3e8c3c8c86515c51e1e20d89428f0b106c38b4761888e29ea3afc113046e1b9205fd01521260e7c05f83728eab0f1c3aa40b39ef2250c7c580b28eab0f446b7472980021ca23a4c5c3202a285c52246a196aa1a820c1c18301711d1e18780f28e7b170c1e789bc83731df453040938372024c01d472982a2028235fd0351c2d16ee08f801f0b8a16ec02a44738002226c217843d082a0e7c2e389f08317164400087b9071e124c23984b90a92062a1c1c0b9070612ea354c51b0fae2b4a2fcc2b50bf11a5e13a8a13007d1a3e7c58f7b074642a40de4481804616841ef8a7686271204189873c85bf17545a18fed139a000416f88ff121d193e19382108c73164c2aa40c58eaa1e44062443188622a4a1f4c3e90e890bf61f9846b05f9126601286b4891f15dc24c80c682ff12740bf40c5891e03122dfc4fd0171100e182832901810d062f3802b056a174c1a084030ba1012e345804a88971a2c22545bd8442108433588948b7722ac15a828d071204322dac3a909260fe22d9c689023a2a92131c4d904c516b61a783430432085430f824e8b3735044928d3e8a17166c285458b8b362c4a2c4c1510a6605122bfcb1702e5096e0b5813e818b096c062456d8032136c1e9456383d21c3417a81a5050e0864197803e8aaf164417e454b8b2215bc2678351018e05dc4c0453b804a05ac087451b95a6141484e813d017113ee17a8361007e289a279c5e5005a1e1c50e850309f6164424b8a550a96031a188c61f0e5d0bbe177831089ab1134568840a826f19ac09b8f7883e7047c08741f183e207cc06043e789220f9c1c844978972241405c448d89b20f4a23bc68b12e511c61a682d715e91176290850a8897150452243d387a612e2220d009037110de13b827310f20c14060443383c2229a1cdc39b097100ce0198588886300cc24b440380661e8a1e9c0330b650efe0198a88876300cc31c43ad80662ce212cc03304b10e0e019838284c700cc13143a780660eb21d2c03316390e260198b30800700cc001435b80661d7a1acc0330ac50d5e01983be86a300cc22e431980660c62116c03304590d260198a14868300cc3e442af806614ea122c0330d510846019851a841f00cc34b41b580661a3a0d9c0330d7d065e019856c832b00cc2c5403f806600fa0c6c033032d062e019819482ef00cc0bb40ff806603fa063c033018d030601980c0830b13147d3418380661714839859114aa12e42798728830310a4209417f80f2035a0b7c16f1651034e06987ab06b104ce019800f07be140c1dc83bd0b8a04cc82b8a1d034212442678abe829b255c44141338b8a0e9c1c840df8bba037a097c00f148104ae35382728217111c7ba40a98a821022051c6831125021626e82950d6501fe3da892e80d7002c52040698442052a033c00b01e5016e13c909b0ffd010617290d4806b091435c4033806612340bf8183006a0ae45698b13031900d60198041078212342d685b5006a05340358bf500ce156402d882a80cf01041e0814d00d600cc0c1817f021e00b42468bc70172036426a4035806616ec2d68035000200b400f810b0a162fd4139805b84f21a1c0198181030611dc079844b052a2f2425f8bd10c522fba01cc239017900d6274803300820f0401a8b4917e900d602083c1006a2d2401985bb030216d40c18bbf00221ad441580f306c60da414a84e6806b05fc0c1810d00b600e4032861f054200d41a8835b00ce06f411984770462085a033c0650c3e00d40198041091a1efc80a8069178e03645ef82af08962f544718067074617845e1843d089225bc5318bd880d301041e08b4880b705fc0c1810d0542016c4cf87bc80b705fc0c1810d054200d40198041078206140dd8fe5037a075c119806301522f0a01cc03300820f045a48be8806b00cc02083c101462d245e64033814612340198c4700b600d401c405b814612340198c47006201041ab835b08ee01fa01ac04101460abc2258c9d07923262019c48d006600d445f805a806b00c402080a3091a16b40c285bf06b60d240c182af18a61d841e78067189a319c60d837118d611e41278451047224a401a88e080b700cc0188041091a16ec2d6817f030601a46298761079e019c6268c6718361754042805b0222) (ReplayFast.packedGroup 6 0x21845a943b78b4e163c1fd83b6945f153c517480d898a20346244b57923e06425aac1dd0afd2d4e0f0860488c300b423049379b7213146d7451d8bd21472062c0c50c5d0cbe1978327068e0d0c118821491eb22cc47a88508d57260449b86aa96a30bc4060412d8ef604b42348571200e2b440b88558969b1a0447c4b4986a61562201c7ad0a52031a123c23d048e00fc20182188def1bdc2b482768b3b171c2e2865f14ce16742be4b43877e19d432f4b3f8a66429a530cac114c12cf62a390a6967308ec17580c0826f1a1c39b8136966f0f1c2d945258a4a1b8253aca7511a12cb63da876716592cc63f187eb1ef61ed4596c1df102f205c11a457b8016047c2bd407f80fe09ca453c7dd1fb20f440f38699114d019e08f80669653141c2c8907891d701843d28fd90ece23aa11bc2b9046d2c7650b896b81c6231a3cac4c50f2917060f383cf0b82231a3cfc1d700bd18d614380c08af7171407b80f10f3e15ea11bc635046e25aa58cc3c10e112c5e0058295155d0b5625d85d304ea0c2c16a46d9878e25dc1ba43e783be1b644bb87f707cd21567c9841b10a922ee14a88ba96270bd452c485f855e0bc442f4a81851a2a02584c44903912be6274853306051896299862513c5017e3ce805e81db09dc076827495ef057c4944af18f661efc3a84ae796e203c2572c00915211b663b387b511d51abe01582b515b91a5e13c805486a7171c479869685ab12e413986af05aa1b641a94add8b8a24e2568c02501612b1616b840294ff08ac2d6407980f229fa560c2d105ae09ca55fc42704422ad60a689b295530b4c16c82728e531ca435a494f85e22c1c06046cf8b8e085c2dc8269129e10ac11844378dd61a043674339805e233419c8436951317cc1c44a7789ca03da31cc2ab04e5051e28e813f028e15d431c4a698f5a14a4233c467018d29860ff80c0949b10bc3bd48db85ba236a4edc43d0466276a51fc23913b5272e3da89ca93ab185c4ea861093b327643084a2f8a92031a174c41b1f260dcc25f83c105d114ae35686b30a562dd23a5c3cf03c21f8419e448f83ba1f221bcc67503810bf624783790e9600a417e464f802e175c1488a1f114a09cc32781ae94570064517492b878e24ac3634a1783ce064217ec5a905f919162e3864489c3138456249c9939209ca428c68110a105fe30f817e891b0f1c24642c58a320b120b7c5a902dd285600b892487130f7c1c448bb89ca22ea38ec68b0e3923c616b88f093e3154c81341198a2604622bcc5d30af122fe2ea88be82f300340bc41f3803e07ca4e9c36713a5116e2f5845a933b005455a41eb85d607aa4c0c5d31339193e168864e8b3f11b44c0430b86161d62247c529091d0cde2cf83368b1b187c2c649a18d0e26822ccc6e50b321b824e4c02509721f5c51f476986c61da21dec5e5077926fe3108452937b08844c445978b2e166433344a3898a2cb2136c26d094505ce7f58234827b1654195813d02e526c6194803e91e3099482a483d81b234d23eac57f1aca077c6a742e98d5620f417442cf937a01ea0ccc2b9213a14140cc82ce83ab1f5415b85f103a90b3e13980b909721b8c37385e30a7109be30f82cf04de23c41df821a8d2f0bd40d286970431237e0168365057242742f788df0ba126b60168a5485db054c176813e93530a2414780c0934f0024546499f8f4e0a54139810502770a5413a87a709ba221c07a87c7027615d45b749958d0e27224c9c0610cd64072116c799122e124c1d640b3878e02ca0fcc0c1045a07e40d3498d883a06124c5c2f50999260e29583e882ff092c10b817f015926060148ae68e0b16a430e870492f70bd413849778fd61ed43f18f7b11d706ec40bcf8103211bee1e389ba87c300bc2f981d085bf17941ee85d50c220f8437d852b05bd1d3e475902a8c83114462a82390f76433c32043bd87ba0ef20a0c3c102811c5638a8642891b0e7c1c28f8b16110b9e2ec848c858b0b1426582e7102d1d063a787408e0b119432e457f9a7e3aa40f08e928a6315fc087433186620302170c53105c21c124b9ce931d360f1c74a496f9d3e356c0f38f0686b7006c1ad496380560ad449c495f90023e2c4be49578852031a4a6c1df0f911b8e13b86e50dc617a40cc426b800216442ca80b084071be42e385cb05d2185c1358202927b1a2c030493984e607560ea8276830311540c046b1853e2b3c44d8b370d6122ae37286e1065a269a0eac8cd03aa22ac20144b58baa15b212ac15104a904ee25a813b01e924be3408b550b0106b600c85dd052206b4139492d8bb215b23d5c5c50d611a962e18451167d15de2e286e50d4a09ca1f3c3c70f5623421dec5d5077a0eec1f385d50aed04ce0118132870f176426c838d070e415a495caff074124a608f8b12924b0a4401945238a4612e2473c4e913d116ee00c83af023e239c2dd858b0ffa415a490c0250f85124613c82cc8713008c51c849107750a76224844a8533002c08f80f7053a0a64589801f07121734003491b852a0b322bdc57b09cd245614a8272920b0a4416649018b1e156a380c8890e0123f61e38aa491f31a2c3438f6c91db1a0c3458f2691d7435c1d1428585520a1227dc28709f5239e58380210faa17c415b8b1904ee100c0ea48e3817212e4470d07314aa16442b7879f018d237e2f790730dce)) (q (ReplayFast.packedGroup 6 0x38c73b8879097202e42b783ef0a46031c2ca81f28907038c55e42a59cee038c3d3412b82f239ac0718e771a62077407381bb0f7e424c25c812b097e39e454383cf1cbe0af43b0412b81c605e47358e77097212fc3e682a481cf038c73b82a1139212e4073827281c704ac07143238b82220458e412b856a04aa188c9a11cf50bfe56a8a47032104ae13982911cee09cc13c80e309d205e47358e4105fe397c0958e79163a34c40108add0ad90bfe720827304f2038c27481791cd60bfc73e83111cf22c74698802103aa39fc3408a6c8623038c180c5e712c50bfe139827901c613a40bc8e6b05fe39e458e8d3100422b740ea81791cd639e41e38e771cfe0c0425f8375212601ea180c4bb0ae6261217fce7701c613a40bc8e6b0bce07dc2e98d3107920bfc73f84fd0df20c0217fc179059e39aa071c2ff01c639e472884e91cee0c4473b81791cd60c8c7208483086239f453a86c51cbe219c2ee87df07a600cc25f82790b01120e006801b1a62397c1e88aa6864739dc0bc8e6b03be288c11a88a91cbe1ef41e7886d1a621b1400782e71cf90bfe73b82ff06210c061b483010ba10bfe0718e791cee39441508323152639f40bc8e6b09d209cc17f8e5f0bba006c1e9832d897e09e449743239cee0c4427480e31cf20a8473b8e5102f239ac13982ff1cbe39040ef83231cfa1bac2e08d3106d2419a191ce7704e609e40bc8e6b0bb213641e9800f032225ac69842ff84f223443f68fd91fce0a4472040e381c6397c095c4b51ced038e3278e7706223904728812b1cfa1a040bc8e6b09d2038c3e98d31064639ec19684bf0c5209e413982ff0e4e3de403088eb0d1e21140c489ee865b39dc25d858f0016156c2ba900c864705e473587d31a621a0473b8369064637944fa8da3084e088441b88dd217e21b434a86d081c713a40bc8e6b1cee0a84139827901c62d2c69840e390fe038c5a3412b825617842f18e7f09d239dc26e8e7b1cee0cb419fc2a113410cb625d853313d639ea095c12b1c8213a40bc8e6b052610c4524801b002634c472f8da310fe1fb47d188b6825739dc09583118a0a39fa180c2770dc20cb4188412b9cee04ac152c4b51cbd04ae0bc8e6b09d20a9425f90b307821a1c2e988eb0602075c150812b0c2d0a9673b84ff02f239ac27485d309760a9434382cf07820c0641b88eb10da075c4fc86d0854b14cc0bc8e6b18ae316c15082a3054a09cc13b827905ca156c34382cf13e61584030883711d60f0c1e287390b463f6444281d9067e064c180872083070a8448a417982f2397c73b8b530b8a15b20bcc4f31cee0dac5c289250be600bc5c48483030605e43ad8529097124965c284f31cf239dc7288b8911c617142f78e7f0f4e39f425c84bf086634c40068924950f2a1c1da4b898a0639da5c2cb8516a617bc3438e7e970b39042798e7916a617cc7288b8383be23aa1a8c35107712d4e73b88e38a0600b447144f389e639da597c5d909b202944f386b30ae7163c2b9855a95e7174c465476189b239f23afc3d116c51bc63428f791f161d7c4638d291032377400e85c321261bc43b48e3c8ebf13a415c875f075e34a23afc2b909d21a147bc8f8b0d1a17dc1e7839f0ec211247238ddd0bd200943af495589da214229cc5c321261bc20e8c68d12b214e40e847d193ea36720e8c9550fa239040e88e3f0d1a25641e385c713b702fc2e147d18d1a25644aa81d11c7e14e43c347a389d20b3a1abc43d036507463e8868d12b225542e385c5165e37743d18af31c82118472385c900c219ac69487dd07a22d4c0278e3b03ae00bc1ab89db03a12bce5978ddd12aa2bcc7238b81889a242a579c95508361a344ac85c31216424c21e8a971a52008c5794b2f92aa17142e3864d1c8200a420d85c510d51e8e6ce8955084e1a344ac85c70b8a1e8c72385c3165e424c7df821d0ce222c46948e41004606cc4ed82168f4711847208d9d12aa109c3d147d18a721a0c4ac46e3887a0fea0ccc199017114e629c8e430d0a392448d87d08a731f4428287d10bee02e425c82cd057214e437147d18d0e392a35ec7f70ece1fb43ee81e1076a1af430346a383760f1c351425784ae1f447ad84491e8d1f46228844d1e6d1c1e223821e892713dc06344038926100a373c3cf1ffe05ea15bc2b70be200ac49c46df804a0d9435a40e781ce044a350c4c50d41119e3e88b6c87b31b7c38386e683030f6422a818116f6119a5becd551b06077c6a248bd917a153c25d44678b8e0e4222cc45908cd27a628189e896f7000420985cb0775148e294852289a715242694b7794c605dc2ae4b758c3a104c20a8457145d0be617c878e863f009418f4b73804a02b25b7c0290771035624e80d496c719ac5b1498380a60be62e582f881f3006407c44b789b612da487c90f13b200044c14b6b855e085c2dc834704612da600a8a90842308442664245843a220a108cac105d60bc4108824496cf2b7c0604b658bb226142b980a496c705ec5b0c84316a519de06083bf0cee19824ecc5e507ba17544ec4957885a255a102c205071909867cd9007015609846164b5d8832012a5adc5dd0ad91ee61928505097e1ee405c495f92be2c0a5aac5c308a2329a3eac2b50f2515fe3ea857f16aa079c7704b59884e1f92430c367136d1f963f283728e0b164c38243fb82f6) (q (ReplayFast.packedGroup 6 0x147c369c43d0895039e07380e28da310f41e08ae28403009c1008e4b1cb63a1c4718e750da20f9c74646d19d0e0da436886831d2226dc30f868f1d1d1b4620d8e8700c2170c7d18fbf0bf62aac69d8def06d21a5c4fa8daa840308043ad8e528d8b0da44fa86971b3d0806013820105421d6c721847701c634cc2e18fbf00c23e8c7bc8869038e1d9c3628e6d0376075c20d8aab06e6379c1e0805d1b4a087c7ea82210732237438586d2840308043688e430df63a02368c0270da21a1c471879a8f7b106c555479b8b863efc3d287b506d209cc13c86971fce2d1c6d38e6f1a6a27d420d8aab1bd11e5611a8d348da3009c72286870da21e1c71f46d19c8a1a1c01380611f462a5c3684201804e1d6c23b80611f461b14736841b06e617ec1e082011a651d8620e90be8eb71a1c52780268e5f09e457e471b89d22142387c1df0d0e1ea237dc1c70f6a0372370c41d16811b466948503075d1b162e1802d12b91a8e69b8da913ea37aa34bc41d14691a566f18d2f13ea3682337c3c10cdd1a3e20d8b0312be1ffc2748fa314be12e2337c1d710f118a63448e3d1c8a38fc2768a6c8a1739cc26286d48763106c19cc1df12ee2d0206ec0dd04e5038e0ee87a880ef04343378112806b0f3c2d94027804e205403b40278d1e009c720807701c639fc01a8e7d0d2a39e437583391cd6255431482a11a62008456e800f01c6129408f83af1252162c28587fd0b6e0ec219cce7f1c8200d473e86951cf2009c03b85f306720a8447a885103ce13a451c8d30867301dc2f983388d2b00d40718e7f004e01dc2f385d50d2e39ac2d983c10032245c3a284df005607d415a87030d2a275234bc077068300bc45f403581c639fc3448027006a39ac27683411cf2170c80a88c70b0234c201ac0270bb2038c73f86891c8201dc5448d31068239e40f387a51f0e1ed4867818f043a00d473d866b009e1cdc1e088f70c79009e72f80270d1f0adc03b41418f4a018455187b50fba12fc4988190804f390403b8e7f028239f434b8e6b005e1a3c0eb80271cf60ad434a468f8d2e1a3c735469781c61314344807708ce196c6988e79056a07da347c7d500ed05060718e7f0d1205040138e7b0cca1a3a34ac90700ed1a3e03b818f043a00d2013c0e30d1201dc03085c31fb21f7480a89b31b461a3c73584ed05321bec3528d311cf2009c6f2468f80ee0d9401786b4828301dc0eb868f1a6200840a08a8b1cf5050634781411a611a3e0f38e7906830d0403b43e187c21e4c11982a1017a268421e8902853313b443f414181c61a2403b8737106e3e1c43690cf028239e43478e6b09da196c4d084bf05420a62347c1d707c21e4c11982a11369050603b80e303ee0a844d084e909da1c3c7354057853e082402b869480ef01dc0a081ad835a287a0a0c1410b0201da322c1dd0f4a1ea43da82a11efa285a2ccc5e306c61be43c6820316660d1416885990dc2191439741419c82050416682791a6239440ee807701c622ec73e868502c908de284823711bd050603b81410b03003c1b18ff0828339fc0a0858087ab13b41e788c707aa2b520a0c68f1cfa050403b82910eba20d4132820b05a20e4a0a0c6971cd6038c2768077052220d410e82cf0282052a34bc07700360ef234ac01b14ed0ef601683bc8d1f01dc00d843080ff0a8403f444188a208e422046478cca26f2314c4ed0b8112ae3b9850714660eb42558a248b47199450b45819c82394469881dd01c639fc34487191cfe34c47208f7d01c639440ee868902c914ae01688be80ef01dc4828e5f1c820ae4071891b1cfa1314342888d04e5037613c8fe680ef39fc03b8e5f01c6037473e852b03fa39e42c08e6b094713b42514581801a15861b28a788a57037473e8e7f1cbe39440718e410ac239e40ef85730a560f1c73545738dda1e6c56a45619cbe038c06e8e7d1cfe394403b852b1cd61e541e082010542038c34488790657075c3d4420190f209cc494820103fe0a34060832b04ed14ae61c807681bb01dc06e8e4107cb003421840dd9cfe394406e8e7903be060c07186890f51037673f80771cbe0374188c4bf162d03762e9891505420c4473580e309da42cc1e082ab00160a5408f887904fe03c40ff80dc8623038c344870f0a3e0f942f288cb09d220dc43686d10dd21844323831089e709e415ec4bf130101de15e8e5f1ca213cc73e82b91a6201dc1c98e4080ef0ae40ee80e3098a09cc13c887b00ee2c6473544f392360af66988e511cfe397c15e8e41109213cc73e80e3098a10cc73c82bd1c821a247bc8f7b0376075c45244f3857a3904241c0170861119e1e4879487df09e438d42bd81c60a4e344817983ba3de40308f7b1fb204ae0dd80e79f022d1a071ce770256038c1b4905081c739dc071814301c639dc05c812b1cfe0fbc73c82931cfa039c40a8e5081cf05e47358d31079e039c15e42938bb60a4c5498275061614aa1f7c64f025739dc071814302550a962c98b6c828702e425c846715a504ae09580e31cee12e40a18e7f054a39f473b80e3097212fc0bc8e6b060239e41e383750fce1fbc34b85808287136c72f412b9c8239fc728812b01c605e47358e77097212fc0a18e7903be136c72f84830d45050e7208e7f1ca204ac24183ef03ae08040ff87c904f209cc13a80dd0016050a1f7ce7f0256) (ReplayFast.packedGroup 6 0xf3c1ed847ba0623a0a1edc44707b626ea152c5d905ce02944f3800f06be13f427a83f90b62156a09cc04700ba0a3c174848102723a0474281df096e3e1c3d4902505422c1c13b848905ca1cd4393871e8273140409c84b9099e0a941ec42e98286390a147c28f00ba011c01382e908f61a2c41b8885213a0b940bc8509071a34e2284c541014511ee2528ae90a123922174c8bb00b90a3e023805d051e175401382e91176050c73684b71d0a3de403085c31f161f7c7df872706e23a0c223839f10520f046d280150e8a0e4425f847b13a90f76455827685d314841ee854b1a66166425b8178851f17542b68e4280bb011c147805d004e0ba42a0868b213a0f7c199c2e50e6a27ca174c91b008d0a3e02e84a5008e0ba4576828e849b1be41268332851f0a3c7338509a13a12f617290a685d30ba402e40db8a82036a126caf3049a142432988c286670934284833285d307fc013428f8ba61be4166909d09fe0a3c14482f1077e03041bc82650d7107fe34586fa81cf1a1406dc5c3212620443768a450732312202ec05d008e050c730405d804e01741288e431d02106c06d83391cd9036e20d80db1a66008c5968b311012231206dcb31152d0176013804704a2390c28f8e6d00ba12dc2e980db01ce08741108da505d207fc74142e98ba61be430f858d0432072c4d482eb0d5a15e425e41ff8836111c0408927046608e4699821701073e5c6f3405d8836170c03090931f7e21142fd837315560ba469983c11bce3a140a5821d044236940058f9700ba032410c821703fe2b1458080828a4b163453e88f30181147e15c85090e12182c46f44ffa13a0ae445544b78d063a12255c2370903142415c857711bd11ee374869c87bf0b3415c852515ad094602381438a0a050a073c7e3108e0ba206dc41b0d5612fc42a90990e4a09e44994081909e2712023c0e706c6011c72d808101b60c5c32881c70f6a22ec00c8ff11caa396c72c86eb1c7634ac10381e70a3e285a06dc0810342039a040c0471cb6039c0408e530ca214ac727807b102211ea040c04701ce396c01380811c9e1a1c2ea80191456136c1ca83c108320b3c7ea84e90a6612da040c0e707ba28aa023c0811c9631dc63980e706c622ec74880db1d1a00640238ff11a75011e34187a50f6a3de47bd817b142e038c4c4831d008d06864f481a081b7009c25a8e8701b60e3469d40db8d0631dc63981dd0f4a038c46a87b5063a06440c7804784fa09ec12880468103036c25283170d1202040738363004e120445d83df0956071c2a08f790ece21a483382071a5e34e43ca8d3509da077c3658a9e89571a2401881dd040e12aa1efc0810902009c07380db094a0c5c27f88bb0032071c2a087b50c220f7c011879a8c23081c69c8d350dd6077c0c8851f946609e438044ff81020a4c06d44ab838e150407187b505421dcc0c8448181b61a2404080e7004e14ac1498541106e203c1c68d2f08f700641c3438d96ba11ea1c3c68909da0b3c4a084b281b7020407380db070e1a1c1b1838d1d023a140ef88b307da39b41e7844f888634ca1f6cc3902f234ca1c6c8e30343006426d9027097213dc27f855b0b6206842ba838f201a0fe21c3c0e70102036c2cb847717063a021afc4d9070e279c1c6858f15b1036e2ea8687089e12d474281c7106e01843da87ef108a1c9c06d8d3307da261c23d84bf08321a7431586e90cd2184206dcc6318be077446a80e31312064418e82a304a20bec06d835e889f14ac34380270baa0d8c2278e6d090234cc0078f790b863e2c7df88330a3d12063438178889f1a1c2ea84d9014a279c4c3858f09d2156c0d0838d078205e41678d2e8103039c0138081094a0c5c2278e450d0e0d8c7bc8019090238fc584874b1bba3e54694448191761a1c7228e490a823e1c40186eb0816102421e841920f212040168d29040e263c0f084aa889f009c45d8e490baa15044a584190032245c50c83c10b6638fa16fc9cd089e0b7c5044583888e0722040c0e71c86020472286870b2e392437588370fde2b342c1869d04f212fc13984b905421c6a2cbc4d913ce02945b289008103390c073868711d2165c7248acd106e1fbc442861f1c8e2b2c4ca871f0a660b9425d808104e9165e2ea802709b20b9c4f380a5002a13a4299858f0ab636740d0838d07820f7471f83a10fe2200c3c4451f9f2a379a200c4bb0972080629984e91f61039e01382011cd238f4726840101ce398c28ac1df127a071c7ec8767102d039e2a08e690d0e312c62785f7127a20dc7ec880f01ce34b428f8e5d039213b42d98445087e12cc28a804b07ae107c4fd40e78d0e039a200c2011cd2393434380271c7a39844718e5d0802398c03fc1df038e01fc3d444019cc20da473486871ef23e2c2008533017213a44be83a31032399421e8de10c3e092c33385970ded100634385c31f7e20dc4428f79109e400c6f084011cca187c52c89b705ca429c73344018e6e111c4ca863d0c461002385c4a508ee1bea36ac1791a75142e0ef893d1fb20fbe1f78fe6890f15042528477106e0db4442850b0ba609fc14a86d505ca12fc243872086db20dc407854109da16cc259836d0095080638582008f371b4c1dd477384f209c417289f30d971b043658a330ee628a23adc41d12b51c2e2528477004e1bee2a08a2c8a3f)))) (q (q (ReplayFast.packedGroup 6 0x87c2bb8689016214841e685c31f7e18cc0a085f30ca243542bb868900c23f6417285f30b8a102426784190a72168413a8d2b04f2285a1e6ce3f0be638ea10fc3cb004e05040588047079a087c2f78b0f0d1601847ec8f791ef6170c7df874d1bc617342e587511a5e1a547ca800f1586397210fc1b10c6617d423b821f0a821d346f7802900c23f647bc8f7b0b863efc2e685cb0ea2001c69d8009001e36ac5618e68843f18cc0d885f5043e11dc28482e50a824352284c1df0e3209da21bc23909a9087e23b821e879b0504058804715d217ec7228737008209dc13f82a1086e39221e5c027028202c40238e431d02142422383cb1ca617c474384770e6e06da1e5c3971d0218cc0d885f503be1adc2238c6318be0b3413c81910f5e1ecc7c58fbf12fa0e7c20583cb079a14dc29e80ea8a1305041f6ce6d1c86011c28485ef08ee0fb2147c28f1d1e17b472d46119c8e17a4725460d8af21a24305c60b0bde17a4738460b9d1e17ac73a45778aee39d42f98e5a8bf738fc2f78e4a8b3339742f58e648b2f391c2f58e3e8af33a0c2f58e6c8a7339742f98e4c8a4339542f98e6e8a13394c2f98e6c889f394c2f68e82852714e472b85f31ce10a3e2f885e91cad087e0bc8c391a6905060a18027008e113c10f80b102820a4c2f985ed0a1239d47478683088e3a442cb828f1cd11426343814085271a1c72d4141804e011c2278509028239d472d85ed08f63a3a0a0c509089e087c14980470b8a009c0308fd9028215b47268e5d0bda399422380bd09fb08cc02a88ad158d050603085c509fa393c29083d103ce229c0a045218d2e36842e6878b1a5d14262278293043e02c402380270be6396c28481a11c99142603085f30b8a142469583d103ce229c29045098be6008c2fd444f808e087c14981df0b8a23ac22786830b323a42227c293043e077c34388ea8527392c3438027043e011c2e285091c7e0a4c71d85ed1c8e113c223839c8527142471f8e4b004e087c02385cd0b8a113c343839d00f63de4224901521261d2c6ee82930fa234a2284c0470b8a113c02385eb1c8e17cc71d8e4b0d0e009c10f80611f0e3e8c40185091bba15e469483d112111426343844d147d087e05880470b8a14240588e45008e173410f85e90bda3a3472a868702f2110c69a421f81623914023802702863a242e68e8d0d0e182c72a85f3043e39ba305c5cd036217d40bc86971a6a33646d345fb8b9a1a5c0b08d9e8b93272c3d2421f888e170c10f90151b4e248c3c58d348af3269c6ce841d14422b0a2bbc5f10bde393a29cc5ed0bd6393a0a0c1411ce514860a08e588a1315b473144fd878e17342e186970cb6405425f88c1097213a446389690d4617b469586c51bbd113e2b68e3c8527107449540b1808e179c2f185e10bca02c41498e5b1cae393c28480268527011c2f180b1004e17842f2852108ee0a4c743870b1cd20e3436a42938bc617842f285210a72113c2bb84fd1d060a4c1c68d3689fb17842f185e50a4214e4227857708ee13f423b85cb0a4217342bc8de700c23de47ec8f7b0ea23fdc6994579888e171411c902b219e215c3f887bb1f7e315441981dd001e34ca243c03f0435113e29c85e308ee17842f2844f090e3a0a227c5c3202a17342238b211246113a2bbce610b06399229cc5e50bc639d473684870a723972058c0470bca17842f185e70b8a009c0588e5b1cae393c223807b202a15dc2b68e4c8aef173449184431a5502c605880470b8a15b42f080270bc617142bb85791d1e166474885bd8d0611ea165c447059515e62f085cd0af21a1c0bc84431a6d15e601385790aed16660428887061609fa2bcc68708f515de2f085e50bc6173473a8e711cba1a1c34b8f8702f21a54867844d0ab708e4815454b851218e2058c0470bca17842f185e7004e38ec7258e3f1c8e111c03d80bd202a08cc11c897d1bba13a40128497097202e4058817116d914e61c682931a5d14867258e431c7e160c72345098b06394a27ec11d16410b2e16584bf080111f6224847c89eb236c10642db8e06297416d8272871317241c4447d8bb21394104879907821b32100c4db09720804813441f8dd6079c303431b92d621da174c5410e990b56226844a846f435403082e51fb2269202ec29509ba0b52023c963004e011c02e81ff05d213f427a8e591caa1a2c2a08c450d6e1c9c11b8e4f091220dc853804b08961fbc442847d083e111438e831b0e821bbc260869c89eb17641b1848109ea393a27ec51f09fa393a280c2e5014513f62ea836309eb12248188e56899f0d9434585411cae1d340258ddf083a00a435a8d9e83ff017401382e903fe3932244c447089511ee22385c3148a405453843338d0a14e2174c05d008e050c729428f878e09461cf83850fe212fc40189610975020e1b185d9205d017602e8581008e020c147805d004e12ac12882e911761a2c7bc8f7b08f61e542a082a1160e09dc199860c88f71a2c32242e99a6a22ec745868502f109467228e3f0de222ec724413984c60d8c7fd4083851e017402382e90272020c1288e811d0a077c25b88370f5222141508727160e09dc30683db85ca2092061c0c310510f662c983d8854b1a0c0bc408386c6009c2ec85d1054a3a0473681df07b611ec73681df0cd616f432080831b490f6e2ec83631a66) (q (ReplayFast.packedGroup 6 0x401c8ec71d920b3c75383c7076637e422882390dce188c6a243b39d8e0f1c1b3806b1a8a07847cd837f1ef21a1c3418ecd12363b2a167cec91d8e14f46fc845104721b9c6a28263801e0d9c7f840398002098c01c862a84c700e413187d707663aac76783c7059e1aa40f987a31dad0b3e1b382ce87670ecc2824407878e188a1d9c40d040e0fd435484ef0c5e353468a868708a20e7469f426380720d9c131814f059f3b3c75583c7000e35240f0819906fe2c2c76b426384c63aa41b382cf0792053c6a342cf83323b4c34382cf04db2bfc551426386ce053c01c820707ea06642778263079e166a131c66b04c61cdc09b8b3b046609b433c80ac84c719ac6a68eaf03c22d8c506863b080d00e601c8263004a0ecc76a86830d471c9c41b88850d450ece1d985059bf6114411c80bd0d523b4a1d9c01f040e1aa41d98d151a961a0c29c43b389de0f3c0f08505141a0ecc3358a3a8d4713344fb85ba8073009401c86a3003e3522351c039003e34543548451047202f46a640398062081c1fa86a909de18bc7678dfb1da6114401c462f879e078450685051dae1a1c29dc74b1ef11416282845104721b9a282c7371c0113e615687f080033a5c74a8e9d06ce13e42a98e990d16000400387691d2a25cc7498aa31ef213147c58e9f0016245469e82b905323a82000c3671d36000474980251be22d541e785811a790006000839d08a23e6c6f844f989f2009471d862f0ed23a744b98e930a76066628281988a773a843b98aa3097e12e425d84e90a6627f44d044f99c763a7429d862f1be23a6c35182631d3e19ac3938683132620dc7c38419110a1fa427c862c8d473a542288e9b1d260e743b986831d3e01743d389150dba021a29dcdf11c7614ec354862f81b23a6229dce951d3a114474d8ea10a7634f41e7839f202a3e7c74f88bb1d261dcc1ce453b88a22b946d6853b1d26003c548453b884e1f0209fcb9d02d62ca409f450381b20d421f6c0b5157e08840eb862f107619a4595413f8aaa15d409f43e3883a233a1dcc051072e0fb21a8c047043e0a4a17ec21f1d050be6210804a8267011c10f8598824f107402540e5829e37da028c0e50052140c25c805108c60be41a882fd0771014628184b901ca00a41b287fd00a2238c2f28503097202e40728029024d014628180b9097215bc072813300a21a8a1a8c50301ca00a4231898307c60be2093c1a10aae2db2028c50301ca00a41b28f9b0a76049c02883508d472db40b886a28ffb05ac4cb4799850a0ac43cc47f1851209ca3f3c0131321145e39b85168fab107442d43e38772153c1f140e593d203923e9c4cd0fa616ea2a9c5530b7513be4e38b1b09dd184e2a9838281cb184c3108563005a039454847d385ca14cc86a461391c6172c2b187d70d450e9e13c870c81cb238c1d3854f0002140c07245318bca3a6a072c4b901ca14c2297c52f0c250c5639b83148fa31a1c3418e388f9f1a0c7994297852e244a3ddc44d12c91ede1b285eb11dd1a8e281802d143a12e45b686a30aad1c56226880910b21c542d54799833607ac06047958b96158a3c5c61f0ac51e2602e8915052a26e23bdc6830d0e3c3a3b9c6871d411d9620e886a8e83107431b436d8d120db21dbc591076d19de30f86768deb26b437a4695830e1a521afc5d906bd1a8634286a08e3b2ddc1c845298b6e243a238c2eb129d0b7616e8470849b179412644b78d1612da16fc5e505bd081621482048483090459c42fd8a520bf22abc58f0aad028600080a084a70054129451f8bca147a0a1c51b0285015e02b889a83a3176c0e8471b8d6e2d32358c369000d16ee3108382810b017404241818852060212fc25f1589167e15a85ba88db176c358404d8c3e0132039c5f312c501362f583651f6611b42cf824b0052299c0568217093e013403980d68e33341c4908d5e8a1f143c42682c884c305ac13044af9ef229147c584af07451b16362870b83ba04aa384c801078213a47bd86cc8ceb19d411847019f3e405449146f786d2053a378c3631fed1bbe27483c10d991bb61e08ab101ed1b561e0850e8d9b21e444983ae8d97107455a4543888e150a2e0c6eb0b81094622382508d8b0f243db46ad90ca106c27488a28883315422087bf09d23efc05c85330b551aae27483028d47140c0f9469d83be22ca287c5e30a1d0206228823901011a560d881dd16f915ee016857a8ca71d94458414d844205344de40eb99e203aa326c6850c811916012876882ff00940bf4641898a0fc231cc02d0ed118ae00c8a9082ff11a40bf877a8c5317bc32643e387c60632311c45104722c144a282a115ed18461e480be8c1b179432645fb969e35122d0c1e11a89165e6c3878d1b1115e62218d628aef110c6b2453d86ce3f1a095c7b30f7e04aa29cc451147d14de13c8aee8a430f2405f8af08a17077449183c9012514260088a9082ef00542178453082a17540bb8390899f110c6ba425384a617143e78015085e114c0bb841484a717143e78ff308a6094c5344489888635ba1e5c027008e087c30881411c8602c41e583970c52171400c85b31062012a1e5c5790b2e183428583ca88ef092c35c43cb9d1217ac737421f843e0f2c2448026879b111c522421f804e18cc0a080b1008e087c2bb86b7079a2c3c2fa885d21a90f3601383cb008e) (ReplayFast.packedGroup 6 0x1b92382d0a7103a052a373c44708a237da371c4ed0dc6160c1908e968dcb0d8c7cd858101151b8e2c18df68aa3298c816855112ad1b761e4882a8d9f10744a142519a7a0f2412846bd86d21262358c9f51b691a7e06c83ca8bbf2784753411b922a0a8408d45b589da0c822cfc59f0e9e3aba08ec11d1245167e75384ed1d5d162e22487488a771a0429d455b827614e61cb84fb896a000222ec397056a00840ea811f0b3e0ebc2c5845c89a3087429c440781b2087a08dc4ed02350256139809507b90f7e08e82ce86773e6c6ee43258a8a429a190c45104721d3a185c4510ab50b3e2288b2483a300ac3b4408b80320d9c21781510e521db404584530942171c48b417b879e2d5209dc6af0ad904e60f083d4824703644c58e3a810b16d41c74083834a289c1248a8509f60bb4083897a80bb0c2c0424001800201740418eb0812b09e4374869e81073a540418eb30d163ad404a8ea3127a1e947d18767024612fc2628eb9122a0a5415083b51a82295c557412386ce0cec2218d40812b3acc30e8eb50d161e943b389d10b023504550817a8107020c048c3670d520c9486f82cc8107020c26e87890a4e04ea041c0831d761a1c1b38ebb1d6a3ae43758ea308863ad474a8d4103c20f445e740838c3a3a5475a809101063ae434187a50ece098c6a083b5054209dc81382e5167d024645d8ebb1d72136c81384b90a6613a4853832110a10176000805d1d7e024475e80951d4a0f1c2d98ec50bd21a2c53684e9213a2b5c172873513e6129c55140959d7a1a2c04a8ec50246187c04141239d7a1a2c41b88851d8617a4136409586c6048c74b40919d7e024475283c7012a1a1c1674091859e3a5c048836902473afc29d90671a85024675f82cf0d023b0c09c89e71a8613a41e786bd118d0176048805d024625cc749868b0b8640542d983a11d4213a42f482cd05721b9413c82950dd21a8474f412382460f7c75041238c3a048c41b888503a10f7e30e81230b86405474d836709da231c2218d3c83a317a4041826d1d3d048e34486851d42020c74f409180ba02442e19015024618741b383df03a213b42038ea910fe110c6a344078b8640541b3853b11fa110c69f43df93a6246c2ef41d19d5e02cc769412382460064048836703a23e6c6fd853b1fe234520e8c36703a23e6c2f4861d0106024441b888504da1ac20e8c3671f363802091c123131621ba091c0910c3a170c3d290150ef220443b3801907be07442f489d313162c1c26684710a4a08fc367865f14ce1d0c21e8457075a0e7c1e0838f085a048c4ab43df894a187427685b3164a0f0421e8413142210b429984b3097e415c2e28705169107461b381d107b7110c6a6426d8e4e42741ed83de83a30f3c0f08093073d02464c580d90121023e53187470a4e255a02ec08f1d8e017441b8885099a16ec17285330e421c9404290a71da1017634186871da20174769408f811e3a640e889731d2602541b3844304d90fee51783b389a222f2136c26d02fe37c2136c08d0d521dca0e8c1d10b861f041318d3c83a318740e880830ee507463418e9e811f2d3c04740d5878e0252048c6830d0e392472581d113a5023e20386dd0c3a081c0478d451d4e0f3c048839d00c21e9429d843d0fba1d9c1368ecc81233a9c6a286831d960f3c30e80bf0f7e060c1da408f8122023c06a426d8bd20fea0cec5c3202a424c49540d58c3a05fc06a8df3079e276a047c091011a1f5c04683f5011e03562cd8d3f012b09b45364091812205fc04a405d80ba274a04ac6870d523802048c3f5011a1f5c371808f879e07844bf80910dce2804119808f08ae1ae40ce88d6812307841e7808d087a02540488a630766035446b46e38d0e1aa46a6440784c6101c30e87591a8a0f3c0f087a31166170c03087a50dc63b323d1c8bb1d951d6626685bb05ca14cc85385bb099a0bac0bf86a90f461fc426c85d913ce1d644c247f18a76352a371d0150fba1d9c2f486e3073d1f0680a88e7118d1ac66ff80831c01101e30e84070f8204e4007812f0d0e1ac43418ed90bd2133417882eb0b76136c58388bd031619da3e0c17f0c3a101c34186870d521e8e45d8ed88dbb18742b144078d061a1c76580831d99000600080390c5e3ac476084070cf3036401344079d7e101c75283c70b66436c76244079d7e1a2c20385811a8518be01c898b10de262c01c862f0c770364723462f931600e44e88001131600e4317868b0c4202cc4f0462f84c61a2c2a98407879e101a311c3cf14f5154e06c8d288a7310640a54505964e0c7a203c1e1009d0ece1e78ac88073000401c850506d214e47588ebf1d820ecc6fb84071d4a0f1c17a81e9054219ac2a98d4313ea36cc4a38b590fc608747bd821594b608522a9cb610769101e3788d43079e07840f482a11376210c1da43b388a208e43738d4307663b0c09c84071d490ece34183b310e914e601c85530a0b262c75e4407878e2c141d9c2a103d100e600080391d623afc7608ebd076637dc22882390dce350c28284071d4914166fb845104721b9c6a1800f05ce3b0c3548ec50d0214e21d9ceb11d7e0ecc75283c70a0a350c0f081431d8a22cc4cf8ec28a0b02341b480e487673afc1d98d43079e07840a188bb1d8a22cc76143b386d23fda167c1431d8900e601c8eb31d6e1f4c0cc8eba8073))) (q (ReplayFast.packedGroup 6 0x3c6c79483cf017a043c79143fb87f60e0a2abc7a715f2221a20fc3cf083d14e6228892284a7172c129452f8362011c0138141043e17b41478441161237aa027c3cf03ce013a28fc4491ee9141630e8176845f02842c8822e80df0884213806e85bb079c1e885c30f4a018484987b50fba2442106c2dd041913fe3a68d7289df0d3c57a44d986d226da269d0870ce112ae334861489271a243428f50891b09e4556444f80ea0a0e2f68962848712fc191403980723aca0b7c59102dd071612182b5158e0a0c0e285cb05ae217a220c21f089e011a205c0d9008d07de0fb8f5281930324004805888031a1c7b343db8d0e36221bec68311f10d76297861486931a1c6ec433f8d523aea19dc2131d990c5605e86d1154509ae150887484a30bd484a42138a3e12aa102c0290c42118c029878f11a619f45b7855706fa2a72100c5750aa903962829006813f0da435a82f503d2041c54d407580ea08046fe820508920394755809f05ea09fc76a86831215027e03a82011bfa081422483fd00722b844cf840b013e3b52102c0751d8200e426685bb0a660b944cf8212840301d40728eab00720da40a78d49133e0d2476a405d80ba16ea09ed02709b614cc35584b8826b12d40d040e5867603941fe803901df15b425a83530341039629c80388173429c74f4075872e03941fe80b9013a111c1008039033213bc03a87d70282042c4008f8b109e03bc491813500fa13a40f98d151a7a0c2c6a641358f2e13a403e40ef821620144428547088e3abc39b90c9026a270203ac44703d20a8415a80ef03d20ad4150856306a60da409e84430f3a0b6c03a413d83d20ad420082a10ac61c341a983690d4e110c03ac5cb088e0e5c03a82510472110458281d707820f2430b859a81df37cc75783151d2502e6072844707fa080401c836903323e6c01284070282042c4008f8b109e03bc491807d080213a41ed80b920562db4119826a81df042c40288850a8e0da475790c905ca1004077827481cb04f4072833f0dce37dc74b823900720664102433f8072133417285bb0a66039409e820106d2066419f90d506b90cfe7578df31d260c2c42990c881cb080419f8ea5011a00e41b481991d8a1a1c36e80e51a85101e1b48f9b05ea05ac5eb433f8072066401c820106d20cfc757835d933e0f6c76c83498d061b7219fc7d3007104f6100833f007204f475286e70692066476243498d0e0e741808ebe827b00e42dd8211099a04f4563867f04810cfe01c824306d2254c02a896306021d2456385cb001223c410b432583d2087a100c03904020c9219dc13b00710c962ad803880eb01d468a4205817a3b120c5c41d1795046e2a383cc814b0da47cd40498c420122047c01909b61da426990270316153c4df808e8093176426c80a513ce134c102854f092500e602483251dae3b2408d8ec10a821a2c01c841b0cae1e1c0c284bf1d9e3b5414a8980864b0124764811b1d820db401c411b80923b241cb836707fa188408d8ed71316133472382e50a8a0adc000878d0427429c76a411b86ce0124764803901b2391c17a844304fe35242338ed48093046c0248ebd088e00e410982b903d2087c03e8f7509d220041d78f8b12463512109c0390236012475e8ecd0d0e21c2024c11b06ce00e402484431a8a248c80a82131d9a0ae448a8b911d95084e1b384431a8a248c80a807a809310f422880491bf1046e08d80d9043e1a2c19284af05ea427476284ed04250c9617a843d0dce05ac8038a1305da0d22109c2f5067e09da08dc03902360cec06c8451064a123410943258072046c19d80d90c42158c192421393161c9472284ed04250cee228862107fa0d9c1cb82b7059a000413c85e30f1a13fc34584430b861ba480a86a11246352a192ce3b0b6a392a08dc11b02e303644c58ddc823718841fe836700720e5c04c80010bee036408d898b139e178c3c68959159a1a2c15c88370fde025208dc0d906ce012421e80ff1c96053c2768d290746119c3f98e4910da046a024d02d01fe01240b8867c85770f244ed42138e9e043e11980ab83ea179c31082bb055e26aa03ac41b124d01261b38f9b004a188453188d301561274087807500920d7201cc0391d923aac1928645042637f2192c0391d923aac0e880d90dca391a109c29d1d8100e601c8ea704263a942c184071d5d084e01c862107fa0d9c7538397042637cc228833b1d2618bc11c859f131642743c68e3d05ca0c94756433b8c4200ac0ea859f046606942ef42138072177c07fc62105ea05ac0d282ef14260d2204ccadf04860ad456d8ac701fe09ca01cc33b00723af422383970c8a02746fc81d11d3208e404c8ecd05720b3484e81e915d20c5c54a821304be27b42c08a1b0b423b1a04cc30b086e215c2998ae90c12157c0af87ba807318841fe833b072e16046a281d100723a642ea89cf1d9a14f46fc817708a208e41858db510ae02d404c433b8dc60cec203c2b903d2101a371c1d106761a2c3718ec50a8219148018e008dc719143714749856a090c1418ac70b9607143a1c2d716d50cee31083fd06c60e5c19d81d1000217543b8433b81b2074419d86e51c950cee27683630dca38ec190801906751b9631081a5144e1b94322834315091ca60d28a85144d1c9631085631c950d0e3108343069e093c2dc46e5802a) (q (ReplayFast.packedGroup 6 0x1cc044868b03e201d430f8563099a0b940ea84c50b8617fc1e480d9169e34a20eac1d5214d07c603a861f0ac60902044c08900e701d430f85e9072e3a9c765868317221c9c3c58f871f7e01cc81287bd099a000417282eb0e3e2c1c2388735168502de015802f004202dc34580750c3e0e5c29c89ed000102de03a83971d962e441b8878b1f7e000428f8e42811301d42f4878b00ef03640ff40739d7a2ba48014037989214cc20789e2805701cc01b802f016e022403a861d00563abc5a78076811313b404481f1047610f48168a630a661064406423b898a0e8c3f687f31f46203c1bb89a3189107c61b385b30792110c6a540899d5a2e4406c90151c7a022459240b79d4e3b2c76680b7087a40b4531853308321c1205bc7010bf501ce01b8021005e00ac2e18fbf00e63abc3de8ec480e7170c7df823b102201d403984ed161207c475285e1098a036462483f103fe14cc05b8db284773a9c3de8ebc828f0064214842d075a0fa4063407384763b0a01bc075072e00bc010861f006e3a647508b091d2e00040bb80d90ed2020c71d403780ea187c0108397005e00dc1fe800102ee01cc76680d91c96020c3b44073805e01d40108397006e0ff4000861f02ee175401580190ed21c7420c8147010609047cf9015164a10f4039424181b23922041c61f0105051e03a85e11d96052c3828f79043a14cc56d902d046610f424a8730811310f451384d114c501e61508270806f01d430f802b00420e5c017801904823af40008ec31d8a17545c880d90b6620441e583c1070e0bd40d2858107220c4c0a382190466350c03c8089006e3fa2120c4490482112c766424180562c24120900306a62ba2120c44913362acc21080151b6908ee5848eca805f0084017823b07fa014427d423b81de00ba11bc051011f27c404741d388ca40b2017c051005e074c010833f00a218841fe80010b76133429982e5046e435475b42378bee01441b485e10ba2429c21c41f7933e3ae20e9c6a9005e014475d8051005e1a1c7588ea31702106c75b885b0f1638fa09dcb070a4900be354802e81730ff4000407785763532039d02d0a661c12017c02f004201d402880730002178430f878b09b21f5c0158f87204a01dc7528ead0b76133439389f680ef01d42f0861f09b200ac03b85bb04221e7416d8b750c3628ba03bc6dd1a8624a4150882b0cde1ea2039c58b0aae00aa017c0210ee601d42c5861f00a23a5c00085bb099a178426c853305ca02e2010c1d302760082015c6870d063b62010c077004207dc01582b5005e3acc03985eb127100be01081f7056a00ac15b836900a23a8c75d89151d721a0401786b51d621a5c6d841f78042113a0f8cb090b663a941e38ebe83ab151471e41d3850601ce010807500e63acc06c82511c7d074613f8eb8839b1a1c71241c38d063d820bdc5a9087501f6340858a80ab0ac415481c306f20302010c25100421f5c23f8962804300bc03b80211c4e00ac15a805500fa241c717407d856e38cc22381c700fa02f202ac02100ee0ad40158e1f0be624e2010c283056e00bc03b817b00aa00840d88f591ed607341288440839b042c2a38801079a3e2c1808813080105ee1418055004200bc03b817b08920ad4128852f218e245438d417b8d6e3d540f682b508a204741ce81f71af1015603b817b00aa258a0bdc077005e05ec039802b056a07344838f40839b1a1c11d417b80e63cd2087c2950e1901de03b802f03a101de27a802f8c42262c01740558be617c47a2402f80560ad4266805500ee00bc16b81cc813b09e44bd407d8f6a13f2017c251056a00ac56f8077055e0732010c283005e074c0878e1700420e5c04e82b71e3611241288f251e521cdc78d8e6115da0c5c03e410f80420752055c61f034900860e9802f0042385c15b80ab08a23ca41fe8adf0c4201ec05e90150466043c56385b903e2358a055c2831e4900860e9802101b2262c6f04021856e0a0c0e9802f015605ec010840c82f71a2c11b8f2d1ad605ec798423787be3cac01a8d66841b1a143448f3283a700bc22e81d283eb1a0c6c3407d80fa2de427483370f2d074e128830106c600ac15a8fe103a6172c02a827700ee1d0c5634077856a00ac03b41d3856a00ac46681d30032083203bc24105b201da0eac02f03a30364128852e836f346c6b982d51ad900be017807303a2384a017c283060200ba055c2b503ea02aa05bc2f5105d00be15b802f03aa02dc78b8f1105aa3c4a05bc1d5005e02dc7a08f3f1e6a3d143438737089a06da05bc1d5005e1a2c05b82371e7a0ba47a740b786c602da11bc02f0d1607543d287b506823ce479b8d6d03ce21dc10e8137046608dc54c8b1086831e943da81b10a820b5427f8f47142e0ad406c827912f60d4211dc74d04a22c420eac02f03a23c4c4c588b4832f0364697402f805e07540cb823b06820f8412880d9016108ee01781d5032e08ec27a83e19e4a3c6c794868707c21e94226874d03ae1ed405e8aed031e140e119821d153113d60d882510a0508ee01785f30bf2094415a86af047601dc3c98a8909e907d60fa85a088bf03647344197805e17cc12881970366117c59a82b50cfe168612082768b3f0364789439b897e1064531843d0735166e57d83748ab71fac3fb83c70dae0e8229cc449095d043e2288539073e) (ReplayFast.packedGroup 6 0x35e2040c68b020e0d8c00c814d05e63fc4040415d897e13a4033815d03e502061b180191f3605e46be8d1d058e3de40ef8d7b0baa0ef46b686a509da02042f18d80820f041c1b180191f360534179832506fa0cec1808581059a08e429b81f4864b0534083836300323e6c1798ff1064a077c0bc8d85058e347a192c1791b06347c2ea83bd156635ba083c68b06c6110c08341b7854205ca083c10705e60d8c00c8f9b029a170c7df81790c7206dc0b982a1053a348c2a183248683036412bc21f1a6d041e1b180191f3605340838341072e095a1a0c10706c600647cd814d05e61a2c1a0827104af095c22543418a820d04109909d097a3d221a0c1791b16348421b8d8e820f0d8c00c814d05e60de434580d90162001c17a81e9213a0a8408380e315360d021bcc58100320ef41b18f9b0d1615040bc84ff1a35053645d814d06f20bcc00c836306f63fc46bc437b8626187c1a5437986f20bcc0a6861f074a19e21bcc01906c63fc40a6837105e6187c6bd83790cf1053645d858105e60dc41c886950362081c0a6861f06c60ebc1be83030d0607d42b1809d20623a146eb83cf062e151c502842106f6283a1d7c6950c3e06c43d287a90f6a0a841d78f7d16ad0ebe1c38d82872305341b882f30b020e443458179075e1a2c3d2861f13950ebe00c83631b1e2c247cd8d20874b069417a8233148608620a6c8bb0b020532152c3030d06077c4d98dd6829b0bcc1d2814d1e860a946b7414d809a0bcc1b88713075e0c040fa8683029a375a1d7c6950c3e170c3d28fbf0f6a1d9c0c88279076e0ebc1dc8f75087a17ac30f8213005a41e4457845b0a0e15f432e43b79b06191c6ea43a58b020e921d7c6c303490e1e3da8386874b1a2c1d2861f01b2158c69785eb008d0e960bc82f28723187c2f4838d8ac6102a1c3c7670ea10536210814c86f3069417a8233043208744a443418b8640542c0836300323e6c2ea83411a1236046bf8221154a20c40a5434b8f4a1d9c0308fd90ea10d0641b880f0baa2acc1c68541070e349c3238d9a867f2a344fa83f886771a0c7b443378cca26ca18ac3c10b650c4e3418f5686071a0c7b243018d0638c2179c1ad05e50abe2f481e1079e231c157860685e7191401542e986c63e6a15bc6830d163b2a158c3bf0cc50abe2748654855306b4015429784460bcc060420580a20812141c36b157509c6007856084a316a41db41c38d0e070a122c171074908de52685048193007406441fb86ce3e6a048c0910285071609d8e9882e307ec14b413b838a008206dc0510af500ae01580db0276267c6fc40db805605c46fb802b1bfe2e44015813b1bf201446fa8369046e036a11dc5bb099a14cc2804171805637fc015813b1bf201446fa8683106e221403a861f0ac637742a380a305ca09d41378276827704ec03a861f047504ee0158df5027605c46fb423b805603642b18ddc82e300ac0b8413b8056012c21087131b29036e22180750c3a00ac6f986111a2901de34580da805f13147d4402b804200bc03b8e9900563acc09d8ea704763af42308ec9047209143108ecb18722bcc6a2875f1d8d091675984611d9208e43418eb308c23b2461c8d4511b200b41098ec71d9a17941ab80bc847701dc017813b1d4e00ac75980211d32094413f82f504763b2424089710489094603b802f005604ec75380211d323b2c34182451d92113411d8653148a0bd42c48db4848b3acc1fe878b07721c4c3ea8db484773acc1fe8ae9086e0cea09dc019005e00ac03b882d1d6501de0108077027603640878e3a827701dc010802b1d2a04ec74b86211d3e03640538e3b003206947498233098a118474e868b014e002c1098d3d1d420c544648530827701dc01085411d3e00ac74a813b1d26131459187131b5904ee015802100ee18e474a4077805604ec03b823b1d6e1a2c120c26b122908ee3c589d0827701dc09d827f122a0bd4150863b0d1621d209dc61f08c202da04ec13b206101de03b802b013a1504345823b145a3a8a11dc077013a1a2c225844d087a012c2a087130476170c40885eb20f213a42598421126d08ee75583e31b6d027631c802b00ee027416a8eb6813b00ac03b85411d720ff4345802f0042187c04e8837214e22143d282e504761d9c53f8233077e06f41438078813b15047ef8db080ef01dc345809d1d863a9406c83cb106e1c9c3f783a70b0d027603b802b06ce188404e90ad0d163ae475187270f4a20dc3b387ef01b2161c71f8279034a24744bd409d80ee00ac120868b0f4a1e0c04e8db91d5a109c06c8c391c92352c1228a26813b1a2c23088370fde00841a1872701b2094443a82a104e219042c3809d1b3909c631087291c7909466db86411d5509063458eb91d4619046d84077805601dc31c8eb08477069410d8ae90a0101de03b81ff805a18aa03bc62100560084000817701b238fc0d28a270ed22a140418342805700bc010802b00ee3a6403a839703fe11f4753878b08920ff47218ae90a3e0c0c40084e91f163dec460892307821b346a241ff83fe3af203bc29d00ed07fe1b3861d03e30d2c00041d58a6612ca05bc0d90ac60f2a044c2b9075d01de0158021011201d41cb861f0002178403b80750bc2187c43040778ac601da044c02100ea0e5c1b8800080e71c9c2488586805700ac0178021016e))))) (q (q (q (ReplayFast.packedGroup 6 0xf242218d5681d717b406e85eb0bd2124c77985e11dda3b6c77884c50dd612143ef83aa81bb17ac2f485e10b9a18cc06e80eb02720cf63c580d90b3104e606e85e90b9617342f085eb01d604e406c85631ccd04e606e85e90b9a17842f580eb0272178406c820d8f16398a09cc5cd0bc217a42f580dd01d60404106802b1d5e04e40a78d3e841b03742f485cd0bc217ac075820d066f172c2e4425f8b9a110c3c589ae81d73c4c7918f291e4e03ac1e7857881d70404753869d1e4503762f081010bd617a407580dd1e863db47b28ecb078e077c47c80611ef21f7419e40dd81d617ac06e85e9092617342e581011d7201843d28fd90ece1d4426740dd8bd617a42f085ed0b9a03747b785b30792110c6c640dd8202097c1b680dd03be000206ec8fd0fda3f6427683c7020222a400082a101b9097e34581010b96172476c40eb866e03ac262825f03be1b640ef85cb0c660dfc2b180d90c150dfe2b9878b0bd617842e680d90886223a17fc4431ad9097e26281010bd617a401583331d7610cc6a08a5714dd03ae2f08101066e17ac2f485ed0b9a03ac1bf83e100020f7c0ef83c71eb2097c7c082fe87c3002c1e3810107c23d6475e86eb03be181c17f8841023e09e4849859a87c3002c0808a4100560f7e1e385cb0bf90dfe08085eb0bd217341bf40eb82020df4075837f9d663d140ef88b308861d52075c101078e0dfc32d84c9098e170c80a90930d2203ac358802a81d70f1c1cf843f11a216140ef88b319de03aa1bfc3c70b86424c1ba85c3078e405484988c10d2201847bc8fd90fba0dfc68584991a3d0dfe080874b0d323b3219bc1010bd617a42f083df1d8e3d9c79f868107c2360c0ee83c9038e1ed42e18f7906fe0cda1f0c5cd08850f7e2f585e107be1e2c43943df8bc217a42e583df00ee3d7c1f08b4f1b1d0f8603b8f5f0d0a0aea1efc5e10b9a172c23383cd81b2110c2b18d34876720fc77540c7917a0ecc26b83cd018d0f6620a876b08250f3651785be877b22e420a416d82da093a1dcd01514d6279a1dbc4431a9d0e962c683a48437163430f8b0708e2086410d8275049200fa1d7c9d3099a0bac479861f0bd22c1c1fd84570ced0e9623b8a5904562d421c8c6750cc10e2610f8e88818b084c195406f884e031403743878d0e246c7a240838d16020a1bdc6bd00550c06345830086f3110c0e543498d0e38ca1a1c68b06910cee0a181c2866f07741e4872f168d07d634581f486631a2c4b8432b8d161a1c79443298d163c8a192c1df07dd0c4e35487d086072aa406042f382021a7a173c6871d750b4e34387ce855f1a0c3438f5083971a0c0e5429f84f20a7a126c051049a3ca2152c4490fee20245058818853f12fc0ba41d38a9e074a14bc01b1f35097e7ac8f571ea624fc6bc424585ea086211bc2f503d2284c198422f8296361a0a2c2f5028908a66b782131b1108263438f2c82eb1a0c393817483f7151c7e041f98c3e280a0f9c54b018107062f081c10c2e19cc1f941cb8d0e364a0dfcf9b1c6d06be00d82e68357421c45b417781ca127418f410182ee287c148827306d2005c51b816f05d6040457a41a186d240ba081c369002e137414f81030f4d05de00b829102de10c451b827504e60bc417582a115ea0b4c06082230572069c1be832a820b005c148816f146e28542e285d704ea09cc1758af5020a03f437a4167877e059a0b7c7e7045229f42e385d7034e072c10b827305a207e40df416b8b4e163c1ec416784360a5c10b415582422bd20a6c36720a1051e5ce802502d6096c0aa85550b1e07cc0b740f386ca02ea070cf1b08c23c92068c6ef118102761ff86c6811705c42eb80170652091412f89b10355021621e80818cd2299a02bc08109ca015c23640818bba1394104889b053e183a034ca3d0bba00640d784751fad011600c83631f3601142b683530baa014404781a0808b06b445d801906c63e6c00c8081008a18841be89ed05e60d8c034825301160e2404e808480d318842b184b701b20c0c18082a503be1ebc7c58f7b0fc206ec62a82a10676118403480838d063d0a034c30306fa0abc22181f4808b22ec1b180191f3602043108069085e26fc20a8b69008a022a034c06901060204179862101a21a5419b85c91ba901a6041808105e6188400c85d502ee1c7420c80d10f4a0e1c6c380691a1503461318080810722ec04140458b2201142d880d10ab205443b640458b220fac00c83ad02ce0e3c02280f28117188421789bf082a2da4045822e810700641b18ff101050216310842f137e105438e859108f216c45a44083803202040fd8081029a020c00c8a9105e606c41a1823701c2021420c8146810b0064548855d14c61c742c88b490b5e138c04242378c4210bc4df84150e3a02842c8857516910536041801901020bcc0fd86210baa06c41a181770e3a1064070814781b205e469c80691a0503863108728810700641b18ff101020bcc07081790106036431085c91a69020e0bf80191522022c04140e180322a440bf862106c617542f089ed046e1c740418419085a051c232902d0a66164c333823301c212fc3a381210202222c1df40e1829a05e416384ed01c10b1e06c8d3a829b235423087051ae9020645d8080820f1a2c1894081829a0bcc00c83631f36041c0408f550626389c11c88d50b02) (ReplayFast.packedGroup 6 0xcc1e984bf04f206bc0ba81ea80bf017c02e80210726017c15a805c835f00843cc8a9280bf267c0d782a104be3de47bd81bb03ae017a12fc68303d5017e080802b00a23de40bc8f7b046a017c69041af836207ac0d7827283d707ac12f8021008a383a0f5c10103d6383a12fc2151c4600b40f58e0f020200ac10a8e2300a20c0412f85cb0f4a1ed43b38c390ea2349212fc2151c4601440f58e0f060204040158e1b06ca1e943da87670d6a36643b28e2b0c422a443a8800b1a49085612f8e311c360c042e1901521260854692887f09521f3212fc31306d2386c36e887c842b38c438882f5213a38e41b68b4f1c5506be13c805d02ea12fc25d8533214e0b9413b82a10d0601843d287671fb204040158193043a085202ec0511c0a1aa4708868704be017401581af1c063e1c36e90251a2e0f9414441af80ba00ac00d85dd035e0f4c019829f1c1d017612f86a91c221a1c7c3902500ba0a2611d8e0e80bb097c3548e110d0e01847ec805d0b7613341758279051214cc172819321aa087470683bf15b5017612f805d04e9097e1498d17051e097c7014293851e1604701428f8d52384434380511c0a0da436e8d1716be381c3548e110d0e1a5c6cb425f80a2381449684b509b6383c70584b90d0613a439e406f844201ba108c88905c507ae40a8020816b380c05a8dbc827304e4133889c8307060c5f3419b9df63bdc76e8efd09463ba209cd0070eae2272092c13b033607ac1428b66812f025c0af82ee82270bac146827480cf047c00584bb0272019a086c345003e0aac09281130cda04320e9cb4b1e3506360228d6081a70504007804680c7074c266838304220bac06985b708ae2dd40c6849d0936018c35481250ad20ac2069c38301a628bc10885230a4e018a129c0451ac5044627b82ab0221090e0228d5e841b087412241e193160812036c01d049611a403680ac83ab2b6c18c8534838f08846df41b788863552096c0d91e05030e06c8ef4811313a404440b783ae09e427787a080ff030c4de403585be276433d83550e0623fc294400f80fe011401a800f0c66071a01ac035001e0364121403580fe00d400785c50d1213b42e185b3202a20441e080190746415c21e84bf03aa284201ac6330bda17842f4800f036e071c01a8f091dee2c2470540358c6617b42f4807f001e02dc0e385c5006a3bf42c0812c806b18cc2f685e900fe003c0db81c7006a384414e800e806b2c242c08034838f036414941b780fe17347e340b7816e17b42f0800f00fe17ac2f48e951d363a84015868909da170c80a88c70de234f201ac0351a2d04b62768d530b823bec272832281bb036405cc14b1cb102de0d6807e801f02dc03f800f035a0712007c0b70bda02e477a85e11dfe17a478285eb1dd601fc2e28687038e1ed40078e0908ee087443b80dc801f11245598623001e355206ec6f11aa902e62e684430bda02dc03f82531b86178477f85eb1dd603ac70482211aaa247c44a40b7808a01fe2f4812d020202dc06e80b91d4e3ca4195807e817302dc2f480b90f16117a05cc78b016e083427680dd025a078405c85cb036d083631980b7067902e605b812d020202e475241e18a2a0ff417941b793961fdc463825e81bb02dc2f0820d01b23c8a05bc5eb0bd217842e685cb016e06dc2008f3f01ba3d4c2e18fbf0ac63a043ea851f1baa126471640dd8bc202dc0db85eb1e7e04b406e85cd0b96110c2908d82836f04b406e80b70bd617a40db81bf07be17a42f580b7025a03740db81bf076207b20dfc6871e8906de096833701bb02dc09681010bd2173401580dd06621ac409681010bc202dc76385eb1d66172c05986cf1d7903762f480b7025a040476685e11d8e17ac7598d450e960cc47bc40b7825a04042e580dd005603ac08080b681bb04b40db80dd0bd217842e685cb03c206fc4e5855a837f3d7c345829d07c62a3c0df41e1825a06dc06e85e90bc217342e583df0d160aec2218d8e836f037409685eb0bd217842e58f4b02023aec34585c881bb17ac09681010b9a0a3c2f080dd0d120b840db8eb500563ac452c814f0a82071c1728d410ece3de44f981e107a20ed43f086c10c0d06de2f585e10b960c3c34481b712290b8606e812d051e03ac080802b0bd617842e5830f0306172c4e587eb0bd217842e2894d14a209e410e821915b61964531902d08320ddc25f87ab0d660b843e3856501e90c3e2b18872851f172c2e685e109da1a242d983c914da0f3205cc12d020217ac2f085ed0171090e319878b051d04b609685e90bda172c31980d904860a4c2b18e4d1cb60db401342938b96158c1494243825a037407580d90bd617a42f085ed0b9a17143c58e4d1cb6395472784ed078e110c50a90b31a56090c015412d8bd617a42f085ed0b963b7c7758f051dfe0f1c0968ef5017e01ea096c5e10bda3bfc2f48f050bd63bac343878681d7092c09640dd8bda03740758edf1e060c3c77a85ed0bc23bfc2f58eeb0bd23c143408786861f17b406e80eb1dbe17b478185ed0bd63bac2f08eff0bd23c1434085cb016504e62ba830e81d717b42f080dd0bd2171407581391dca3b9c77084ed06fe17041ea8e9303ae005c809437f8bda17341db433381b2158c72c41398bd217842f681391e0e2cdc78741398bd217842f684c506663c2427685cd2166)) (q (ReplayFast.packedGroup 6 0xd400680d91e0602443bd8696809f013c7788035001a03647818369012212643bd80c38b160082047c12d006a04a409a4069946e0a4472c808f00d204b2047c017011e371c51b8e59006a00347728741083a1ffc7d180c31ab6285433885d71e0d030e51b8e59002e023c6e38035001a3b943a087ff1f4607f478389471de2013e028812c806b00d40278f028027004c04740358c420e0c266853305ca00d40528f0b0332435478740a5899a0bac17886210706184c1b38443085616340bf8a2f01821f5c2938110811f0a440b74035806a371a027c621066500d601a8ee500a23bc41b384431ab602443bd81aa806b006402880a5011d00be01782630d02328c6e181c51dd635543d280610f6a1f74422841f009e0884393814b136600d40c9862d0846078c0f2873b04fa1f62027c737006b1a047c390250f4a1ed411087270326208438f402f84c61a0435b868d00a211840c08dc3038a355401a80610442259c77f400d801a030c74b400d805e3b74006804f1de900ce23b824b02710036006802f1db9003600680db03210036006864f1d2e3ba401980db81b2043c013400d81b6003474b40db82c205d406d8ee882c31a2c0b48ef702c23ba4188865a82c33bdc1b2802302c2066a0b4cefb006605a477441759dee0d941098efd0d1205d46a98b5f03371d8c6e0419182d23bea0bac2dd1ded05a6416802f1dba131434280111b8200bc1f88edc809f01440278ee881df174c0fc404f933e00ce77d804f01de00cc77a40ef81de036c0ac82211b8105660028b5e806703540198ef681df3bec02781590f6a063c0eb819304f203bc005811f0dda21e20accefb009e1e92077c0ef01b63bd2077c6dd1aa5036e6a983c9094a16cc77e891b020e3e2477d40c3942a175c0064033805e3b740288ee90dba354c005801f023e0fdc01983c110f22984540828d02b2019c5738274806705a4017c02f01de3bd2017c02f1dfa006425280c3005a0d8c003402f805e0d4c019402f91763bec0778ef50d0a06b441b87ef06c640c42c08ef91aa600bc3938ef70bc60ae404a40c3818616046a940c39dea3ba427688bb1df61a1400c83630e7a3bdc2ea85c30b6640541e080d9122e009c20c8f9b00420b3c0a589dd041900ce0618026801b06b400684831df5003676e8ef7009e003477a805102863ba477e86dd078e354c3cf88b2801b013c3468edd1dee13140ba82cd033623246a9800d01b600ca0bac04f04f224bc77e82130cb63ba2061c0ef018505a676e805110563ba2027c6850d0205a2017c66b1d2e079c2d1804f005e09e47748efd00a217bc77a870d081505a677e81431de9055e00289f4801300240028006821b106c77a410b80ea3a52064c5cf048e0c6413a400580ba001408682ab019209ca002c5cf000a09dc13a82b3090e0862002c0050b9e002417882eb0182033c1128217023e2c32064c2d905ae032207dc5cd00ba102a06fcedf1dd60f1c77f405d8b9e158a02ace191c2a160c70e40498d160d22017c9790c05008602e8e090042381c0248e0300aa07ac2a0802e80ab0124701802100aa381a024c8bb00bd008602e8e0901be380c010810b1b2e01240f584c502ea09e4284880b04aa14b427385a50b62153407d815682170174704864d0215037e00c81691c0a22ec0f580df1c220174704868b1ef23e2c0c881a9092205d20d4c05d1c1212fc82b8395078210641d084a70e09064602e8e090d1620dc44288bb03d6037c70885c50baa09b206fc8bb0d6e037c0f5405f83d605a402f805d1c12427406c82f51bbd05a645d81eb0a56084c7058e1100ba382434286b70dd6017c06f827100c2381c68b87dd02d2181c1e0805d1c1200b43cd85c51386012a0b4c1d703ce2bac01540df80be384402e8e090d0a1a342308e0d01be382c37580610fba09c468b8169078219ac300416980ba382434280610fba19ac30181d703ce00ac0b4832d0eb9037e0c084610069017e708805d1c1238142c08d17062a0174704868509da1cf470585d500321d1448b84df0832017c703805d1c123e7c7df80a880bf017470484ed1f3e405406c83a31bbe10f42a840498092017c70285c3202a037c48d8e1081bf01747048299169e345a02fc91b1c22017470486891f0e409402f85330a8a377c06f810b821e07aa06fc05d1c121a24262896d217d017e2308e0d21aa2654172827f0e4e07aa010c05d0042382202ac05d1c12150448d8e1100aa0db47df8e0515861c4c6cb405580ba382449d8e10809301743458e08804303646ef40038d522d2c001804900b9000e02f805100420a140d785e703de000c2eb835d02161444291849f07e606a40e7835b01be0a2c02a8ab6821723fc39987028093014402487d10216040401581791a35042e02487d103d60404015805f02f201847c38fa31006409411d8d1d0216348c1b88a311a31042e23d8d1c80930404015805100be0da42e981f9032205e47c385c31a36349c6918803219e1cdc0248d1911d620ac0eb83c10fa60da402f81f91a46014468d8d1d0216111c0a0863d0f2a12aa024c0511a3601241dc8d1c83230144080802b039a097c0ee86c503221a1c70e419193ce0124274828904f21f240c882a10f5e07a47c5889f06bd0a263868b2e84bf1a1c693405f84be0174022805e84bf008402f801b0bba) (q (ReplayFast.packedGroup 6 0x106c42d4057802a1ab40064053813e0a0a009c1a9002a0034009805300ae0504341811a80af005400686830b16101c010405380a61a0c00a800d00ae371434b86451dc5015e029868302ae356436e89211dc5014e00a800d00421a0c2c540138026014c5ad8ee280a71a0c00a812c8027005400680530b7a004a029c015001a10743dc8015001a0b2c1b48015001a3c3403e868100421b740b18d588027004c6e2402f82261634292808b050e2b0415582e2803705fc0ab806c802f18840368062802b049400a85bb099a267c29982e5214e00d200ac015024a005c6e1802f0e263baa00bc015024a005c2138edf0ed2006420c8a630aba16441168621005e2d2477587ad07520e3a00bc015024a005c0e28221005e3bac61c81e11aaa0084441878100f6084c7824017946e0d9c7fc80650c42005c14d820f0446055200ac125099a0bd43108015127a3e8c00d80d908c2395c17282131cb6189486a401b8d16005426682f50c420d9c06c8e4f08860aec69540158036048c31083670d16005447d824505ea06943d2821d0466097430c87b5032603fc13c8021076e027c50988af016a025c06040158036048c31088bb006a07fc06c84cd05ca0bd417882eb002a367c11090a70c7e02e2021c82305990056252862108a610bc00a858d085611942ae83bd01820eb42ba828701f1006e029801b146e23ea00dc01b00ae28dc02140578d16188402b82bb01b228dc0fe8d2a80af015c34586210576053202bc68b078e170c2ff84c5090600d2029c057036a08743108195083228dc06e401b830e014c00d80a6802b1884229842f082a164425280150f5a100c5a4899c802b1884229842f082a164400a83631fe60e3c2ea8353169210442d7833f07b106a64cf8034833f09fc01a416f80ba110a072c31f02ee03942508b7a828f027c0a3416d81620e220b3c61f02cd038602880e082d305040b740f382020f2a029c16901e6014c0b4819f02da00320cfc169151a002c69e86210c521e3c3068ea108323a6c34484d282db2a3400881271b5905a6082802a80a7014476f80a908c218840b4853300a614cc31085451c9a09140d2855f04ba05b20b4c16908c2067c771802d036610f40d3c0bd133243520cfc0511dbe1e5447d40a9801a014476f810501b202a4726419d8c4214820cdceb302023baa0bdc17b00710646310846302c2014a0c0c621016505ee075802a82eb18840df852107b505be06982fc82d7003c2fa40a99d260bd404f827f1b7a2aec01a822101521c9c80f87fe82d3084c773416194c619f42b8817a802f058400b87f482c304040b0816f076605d40b7816902d604042ed8035078e170c84985ff098a004c4a38dc282eb05bc08085d7104e3bfa0b7c16102d205ac08085d702de3bb436e814d829a355a0b7c16102d205ac0808043078e170c0ce9015073617fa0b5c1010bb61a0c01a41698202176c01a86830202176c01a8837110a08ec2eb85dd02c2040476d85c3202a3b842ed85c51dbe05346a783cf0b660e7c773843d205a05ac33e41618bba0412021c0130086088c1138155802e0a4457a8a15011723cc18140439c9e058477480131b7e005c5678535036a2b6c01a8edb01161a0c39384271dda264c777823f00860efc1488154808714d456d808b002e0d344508309034e082c548804301e1058650a85470bba176c76d80350836067a0a8ceeb01b2027c727413f8d7a381401a8683027e027c0948e4f0a8e1d34777858d04de09dc1788634827f00d4341870d1c9e151c13a82eb04e60c9c15580c10e9a1634777413d838a014474a413980520d9418f83bb09420982096c47b0019017e496813d00bd04a618683050b590436343851681b708846e140a19dbe003404f8a3705ea370c0e2827f083a00d4110827504f2036a017c02f1dbe18841b3810d006a246c78286870141037e76f810d006a09fc17a8e53052a0e5c0068651025a3c040948dc30faa07ec591868701be12fc4c08f04825b09fc17290d512363c12094c10d006a09fc17582f10b1a07ca086c683025200340968dc3013e394c086885a825b170c7df841d0faa2aac5818e5300422c4c78041298d0618841b380a18b8618440db402f86c6006445d8f9b006a008434180a10f4a1ed4088800d005e0aa2088c5c31f7e147c55983531ca500be6e18187117600d40178f050442206c16640a1917600d4341801906c63e6c010809f0d6a110c72985c3202a3efc28f800d0c4226fc2178473014215d41de40af849602bc067c6630a3a299a04fc09f05ea033c54d8a2706c2089411583351426030206dc7270c61033e0a882f5028a2a6c2ca85550ade15c4405838b051a089411b4067803e047c1fb800b050e0a3453080c111ca01641e080cf154612fc03340bb852a0af2047c0c1044a0752034c4c50d0a42fa027c367017500d601a804f1cb21e5417a808f1de20144034813f004101a60478ef106ca013c72c802d000e0144781868b006a00342a0879506a601a474f86391dca1d34785861f048a087461c80111ab6371c365875b083a25bc42583ec811f013c72c8353011e3b942b6808f1dca013c72c82f5006a0034781909d1e1e2c240108921028d023e0278e5905ea00d4006808f1e060db484e8f0e811f013c72c8035001a1e2c3478f0a809f013c6e3808f1dca) (ReplayFast.packedGroup 6 0x40c40fc802f1d5a34fc757853b1d5100be0068101002e00bc36e80d51a8d00be34381cb1b760f240fd401b801a04041bd401984962b4401282c3019d005e0068101003200bc00b802b003601d200bc00d008a003400c802f0c42022c1c18533099a0b9404780a50202006c354801700da267c3518837110a1e943da85c317e235a46c98bed1a1e26cc4f98721017e0f141e187390e7607640ed872d0e560e02047c02f0c42022c41b806d110a0da4221899f033213341728621070614cc391823b1b261cdc6c8408b805e022c0068101011e006c354408f8332022e4cf802f00320034045819d06d20de2045c00d133e020602282d280ef25d446e402f8032003408081b100a20da4017802b00ea000430f81f108ee0dc4761821d1d4a1a0c0a586dd084e350c0ab8db2805f00bc040800d031a00bc00684a5008a074a017c081001a00641f3808b1ef223ac0eb882b078201dc047884f133e056400c800d06d235ec0a1879d0932360416d8003061635f401781f8811f21e468440778116004c03b408b933e0cea040c99f0102003203bc99f001a006403b8f5d07ce01f478f4081867605e203ec045001901de006899f00ee1c340f482790542123c5a58d7e80ef267c0068019008a3c7c3628d7f06d2002c7ca81130d52047c0ac81c300ed00660288019001a0404758899f1e761a0c0bc836905fd01de0338af48033267c03b8621001a0404028804500320ebc03e868300da029400b8d070026357a03ec05106d23d44343806d099d006626682e50c420e0c299805100323d3486a80911ea1006626682e50c420e0c29985630032000c3fd86a9001a01443418f7900da3dec03e8fe521aa0a844948d7680fb01441b484431ae5006626682e50c420e0c299800d00a20da40a780190d0605e46b990d51aed006626684710032031a03bc4cd05ca18841c18533001a0404028899f214e3ae2036c34b0019017e028836900b7110c6af4057813e05a2029c23909aa2794190404b9316012c09781e0809701440f08157032100d617582f1011d00662db85bb0a92033400c403385420ab41be8f8c80430bac2664019847a11645b940158c42003434385c3017e3e1c81281a7132a10f41cc8a631342122c20c82a3100e42fa009c0611fb2088421383f103261a6c46e400d802620540064013827600360068483001a043c009801501b2014a009c00d1176015a006c00d0032016a006c0350066004c02f8edf0d06012c00a800d00da0444010406d8066004c02f82e91dbd017e1b5805b8066015e009804b002a037a019c04b072e015c02d810b006a00cc02f8021009600d434280150a72003202fc68500960054006805f01b2395c6cf806d0e0e3932036c363052d017e0258015001a03643428e5710e22484726405b8066015c41c81ad006600d40258015001a017c2eb80d91c9a016c72a405f835a00cc01a835901b2004c00a800d1c9a367c328898c806701b402b805f146e01940258397021600ac378803280db015c51b8e93002a003402f80350a82263202fc09f00ae28dc6d6405b898a1a142e1909301ce02741ce4057806a061c342804b002a00342a08077200603640108053095e0054006804b088e10f401290070ed2092c7714053843e034c72b404b809600b400a805700a60d4406c805a80a70054006804b0ed202a417a8053002a003402d8541030a067a02dc013002a003402d805f00da1f0c2108dc280db00b4025405f809600b4009805b0f86370c00a800d00ae012c0e2806d1aaa01f4729822100be0084441877f0efa1ec43ff8877080a218c77f407d8c6e22ec401803504263f0c782406d80b6012c1b28ffa80bf0bd43ca8139173a096c235820080b7012c016804b1872015c00981c50096004c6aa801501520d9400680a10d6a394c6e180db083a246477f85e512b61ecc0c7863703f606e43ff4057809606b4082404b802a003402b8dbf08420054006801300963baa02bc1510027005400680510026015c496805b027e36fa02dc057035a0054006806500ae004c02884a5027a071c210856d204e044c1a9853314ca102402d8fd680af01440098edb002a267c01a80571b7e003420e81431de61a0437980150ec2003202bc01300a20054006899f027d004e036803500be015c00a800d00fa3b9c34080c300da00d402f80570026187c00a800d14b20b942b18b3d1c9901f600a814280db017c036803100ae004c0288015001a01f42e285d30bb63b841fa8e93040e15fc1e7808b043a063c08a87af087a11243f080210c0a092c040408b802a003423b89d70042230438b87ed0c4e292a03ec05f00da00c402b80130c3e01441b481a103f217447738ee107ea040c74982070afe025c10e83cf002a01f404586270d72192c5034097879e063c18d87af1fb21f8403086bb0c0d022e1e78015001a1c5c4ff802108ee0094607407d801a10d455d89fe80bf0054006864500bd01b600a800d00da017c02b8369076d01b600980570c3e005437b8d4f0ac604d202bc05700da1b7202bc05700db1a0c0d4405780ae008437b806d1aae00543c3800c80db015c01086f70026187c2f084d9006a01f469e868300d901f6009861f0bc2136401a805700421bdc52c8477060e0054006817102ce106c0d18d2a80db004c30f8015001a061c2b1814100c7)))) (q (q (ReplayFast.packedGroup 6 0xe6001841d07fa00340d8819b02021f547c38fd502d21dfc2998145029201c200cc0031e26003434581011d46006478883670c4201b402d401980063c4c34585410032397404f8fdf1b910066001859e802b0034000c0150002000c01c801906561bc40204019800600e400c82530006055c3788dcb1e26108408086f1007e0bd442d8168807f000c52c89df1e4900e60018019020200e47a28d6f02ae1a1c6e7841d0faa3f540b48533170d00e60018019020200fc6a280391d9a055c03786871b6a1b3c763403f8006040401f804102ae0d0c20e8339080201bc001841d0d0e018c7b5406f8006003c23b861f14b2092c1838391011e11bc2b440638316257c3848b028083000c1ed403f8202000c2e190931f0e1fa43bf808d007e01440208d0a80a3027c028403f807e0146031816880831c1c370806e8033000c0808d7903da3af40ab86f11ba63c6c7c3877f007e053c0b48317086a109c0388131113100560008051002a01140208d60802b014400080150032020406c80668103160c02282f514b200fc6b34067800604040d88047016205aa00cc051002a1a2403380810de200646e4408180a2090a033c06502ae1c62028c001002a01440ab8067013e065a033c6890202019a035cb1300e9019e2768a6d00bb036404f805280a3000c00080150d120404028805d1ada13b453680d900a6017e17a814680bb0db40938d0680a3000400a86890202010402884ed01b229b401f805381a605b2028c003007e2c447c388031586225c6d0404181b2009c01fc05d029d00560008015029e173c2e68101071900560808001011a360434580fb008a35ac1f1805e8003000400a806b01fe0b1a00ac00306ce053c6c44001801a00fc0008003002a1a241b380eb0c42053c6b987371f0e433c8128041087a069c3218545046606946974041a05a298c2998419219201a4172827f1ae900560018367029e35ba000c003000200fc02081010bee0d9c075817b029e361400a807b0f02126407f8d0b1a6604c4038404180060dac1b3868909da053c2e19015074610f48168a63093205dc0b0403f807e0114020800306ce013e0a78d6280830d9c0a780d901fe34b201fc367029e0d9c29e8d4f190a04ea000c03f0132013c0358041000235ac0228d5c80030ff4000800d03be000c12986890f4a1ed47f48233031e087456d4041800601ac01f809900a201046a88b371aa90106001803f013201ac1fe804f0002014431080411ade05d40594041800603ac0ef8689166e1e946b987b501fe063c697821d0a8a010429a4051800635dc6c4868b030100fe001806b1b0603fc41e40258006056a00dc02d0c3e0bd40d28245142609241df803f05da054c4bd810901fa051447080f4800b1634008861f122a0a5413f85d3136e138419382eb000a030437f82d1038100662a08fde802f0a04265876f0f95000e4cf8017094a003408083fd004a1e2c0b4801b000601441b484990a8e053c00c843d092e13a47d7402580ce0034028801707fa0204022814305a611ea00dc067004a0144006801707fa006c0408045133e050c0298f328037014400d8017001a0a942c587b50ece022c0488f8104690246006801b1fce022e00b83fd0286019c0068369008a022a040c067004a0034022899f1e5d019e00680510036009400b836900ce05e42c586970006267c0a784991a1d019e4cf8090804b005c00d80510102162c00185c31f7e0034252810107fa019c0b4847b02f202741b48f9b1eea10f401280450886359a012c025001a040430f8477049616e41b780ac8103027400b800d07fa1a340a18080813b0284346809180a2006c00686c50121019e028801700ce162c203800280cf0034033805100361b143468091802e0ff41b4814306f1019e346800d06d2011428d82d30886014400d8017001a05e4203858b1a31017e39f814f09323442028c05f002e0ff40a1800d008a014400d800d002e029413c82730542029c048806702f21a5c04e4091814a09e413982a10122006c0b9800c814f003478a870f1e310296028801b001a02440bc80611fb202947f38f14814b006c00b800d00a21a5c7f3809d9ae205646e8409180a20272033c6871e95017e006809100ce0114028809d094a0034080801707fa017c0b4801b01c6005c028885b0142108405240a18142170a02fc00d00361c3413c848f002e01441b4899f013e017c22182af0d2e341a033c09100a2019c04ec99f055d019e00682a103d209cc13b82e5003601440bc88370b86221404e806706e202840524067894a0034080801707fa05a40288045014a019c6bb810d1ae502966e481591abd02867df90931462005a04ec017001a014434b8b4b0485025e0f482790542064c2818f8c811f178433a865e81170b4c0778208805f1d9c38a401b801a040400b83fd00a200bc03a8045133e3a8c75c86830b863efc00d8db10e822b0c079853305ea03b2017c00d020200ac35e800d02020144017801706d236c4045903105ce1a5c0228ea2811701440068101005e005c25283fd0f1605a401585470c3e092c2dc84770b8a022c330843d148a1a0c0fb402f802e003408083fd00562964178861f049616e423b801b005e022c0a1859c811709a4118402f80360034080807d00560da40a7899f094a005c1fe878b02d2) (q (ReplayFast.packedGroup 6 0x9e428f8d87032635e410e8adb077e1c9c04a4011800600040028d89160e009c00681011a8a00441b386210096133400c8035126a342c6c180130b2d00160138001001a040435b8005002a012c008c03f00a100160018001001a04046a280051706360a002c003000200340808d4500c23f640028d0b0026361c2e98030800b000c000800d020235140138d331a3e3e1c81290cf00c23f642e18fbf202a2f745f0836b0e2600643de84eb061635e46c28621017e008400780050786361c393801115b60d8410e82e5157208bc0c780a30e3e09f413d842503b214fc39d83808023000c008800d04660efc7f48287024200cc0eb82110049009e001800d020200046a282f5013e09fc68580131b0d0006021809f0002170c01b80430f2a3efc013803b024e150400d85ab1a19009e00080370086014c0308fd9004d014e17a800d020200ac0d88a2708c20d8410e825d1572027c1278279065e25ea021c037042600dc0008f87219e1e9406c800d020200ac6898d3b005a014c310804280a7034c12b4043801a11844e58d371a6a08e42f28357205500de0068101000200ac7c390cf0b86204484990150086036402e80471a76000c00c800d020213b42d98b25061623f421e80531a6e223c1b38621006e003c4db8d38808f01847ec804680bb00340008101005603640308fd9008e344a021c00d0202000401580611fb2010c310861f0682011e00680970e19010e0068001020201843ef85630086178c06c804706ce1e340398d38808701847ec810100560c9441e400180060034080805d01d6078400c800100ea2c1c0ea821d0085017600680611fb2017402f8001004e036409390db1a05009e00681011a86342406c8027091a1c3202fc003001a040402680d900be095a02ec6df001a040400c805d00d6154a034c00f0f16102a02ec00d00c6040402e4051800605a442d8d78807f000c20d8d788077049c680403187e212fc03740178076005c00c800d020200c4028803f00d200ac36f868b07e236ca034c00d007200ea01fc00d007600e401d84c500a200c400681011d860a54386803e80a3000c018800d0076005c00c810100d21314038802b0dbe0142038c03b00d20034256817880d3003403486db0e1501a60018031001a00ec00b8019020200ac36f841b00d2014606c80f305ea1c3413f9021056e0f8a01fc031001a0bcc01d403d82f20032018c00d0076005c00c8031020218840f0802b0d1601b201dc003002e0064018800d007600f4310806d15e21de40f0821306fa012457984010c921c4c1a1403d802e0064109803d0006003401d837d02f100f6001800d007600f401f81790e1607b42009093152d00fe00b8050807b000c01d800d002e00641b28031020206c42f280ef15e600f40bc870b007e07b201ec41b007900fe84984f90df2080c1ee83c105420dd4279848e807b00f400b80190bca00ec006803f0e1500f6006803b03ba04ac21e8fbf080900ee001801700320034080802b00521b7c6da803b1d7a107401e83c107a23b1c539843d080a1ffc4018fbf1f463e1c03d8377056e02ec766403d8006005c00c800d020200ec75e802b0dbe36d4001800d02023f048448ae9021e0ada01dc01700320034080802b0dbe00c40388204802f000c0068101072e0f2403b8079010201dc1e4800d03ba00ec491811d124e1fb43fb85670eea3f643b3803d168e063c0dd851905821a4c17d801680770034040807700760f2404283730ace3de43d78b470d260774162803d0ef21dd43df87ed168a06ec1d0831d057e1b242868585010500ee1e4800d00ee0204042837303ba3e2c3bb8f7b0742142c01e803b037613a42868585022e0a84045817d0ad60462045c003162a30da042c1dd07921f8c3f590931f161ddc7bd87b50b860e8401e81bb168e063c349850d0b0a0b0436482fb09e21fe4140408180ee0f2400680810ea6077455187cd070a1f8c2c287771ef600f45a281bb0a260b0418e86c9010713c41538b1f103d0206001807707920e5c006810100f305ec01580751d7a092c0078477043a106c3f28085124d01de1e48077154601dc1e484b1216501de25683c909522432038c46301ca2a72037c427044201dc55640639706003202dc279031203dc07881bb16e201e202bc00b032602dc0c740518426006201fd0930f2100e63458178803300340228003007e00640288f448033000c01f800d0362066c00c8f350c4200e4343806280a3000c01f800d0362066c00c8f3506ce00e4266805b1e822c1c01a8e1f0472246c04188d50911006600180190106246c02840198032106c1fe803f001a00e4080805680a3000c1fe803f001a006401c81011e8a1a1c028405790b6015a031c06d02b235ba01fc68b007d016e10d8038807f00e40068101007e036404f80d3043e39c201fc36700721264310800d020200ac0368367131600fa01cc019001a040401c80631b621a2c03783670c42262c02d406f803200e4031868b0df63732031c0631316018c006810100de3ac417a841d00d20742037c063001a1a2c0bc83e302de35b2031c00300c62c443458f8710062b0c33c4063801a04044e8862106ce1a2c02dc06d007f03642218d2e8073000c01c803f00063cd41b3800d0362066c0bc84888073000c6e780190072000c01fc3870105) (ReplayFast.packedGroup 5 0x5c299855f02be1eec04d8f25046602aa00ac003001a000403e88ed0032170c40887a500260ff408080050056005414e8c2b184e150400f8e1d00aa13b40e485b30c3e12cc21f84450982130c3ed89cb0f8a05e41eb401f80fa004c1fe90db0021005614e82148027000c000807d00263c6c00880030026000403e80051c2a3c6c47680190b86405486d8f21059e1e2c78e40138006003408080050056000403e88ed0c4201b41b38013001603642bc40138f4a1ed400681010056289c10e8012801700042218d2c800b01f40058019000a0054001800d00020404010801f1d4e0be4752402180060034000810100423a9c03480748043000c032800d000204040ee802108ee29643c5821d05d60c5c576823104ca099c1348891015e03bc21e8115065205e2010c003000200340108f1b1e4a111c03f402184fe0bd400840158016001400a8018803f000c006800111da05e200ac003001a04040758075000600340ee800102f208840c188ec800b000c0058019001a0004080801501d601d400f8dcb02f20014195401f800603ac00f4005960e001200fc00d020200e403a40158006002c0068001020200547538179003b0cac48d88ec802b002c006801902020054345803d00ea296406c82f500cd0056006868b160e05e4000800d020201d41d28dae8023036400b400b802a002c00840178002003408080d3043e3992008c003001a00040808011008a358c69f8d050d1608843d280d90f6a34b4009c3a703250046001800d0002011404f89af1ac5001601a84cc8003005c000800d020200140158011002a0034080800b00550046006810116fe00aa002c001000a30e400c4005800a00041cb8011002a002e84e801d02ae0034080814f0016047c58384710b9e03240658b6b00b1004600680110d1604040098169003e008400181ed0a3e11242a388011f5e3e2c7bd80d08043000c008868b001a04040098169003e246c08384490a8e02247d7401f8006012448d83008027000c345800d03620bd43c5870d03d2284c13c8129054225343e481d7003e0c0402480131c59007e00181e905421e2c00680211ea6007c7b1402180061a0c34381e905420bd4509878b001a00847ab80131eb1008600186830d0e007c7b48f6b0daa1e1200fc239005e3f92009c2c90a1e096454c40118f4a1d9c0308fd90b86424c023800d02b2007c005811f00ae016c0b281d710f21e841e08347069e0dd40ae890c800b2d3c000c0010d16000c0008041123607d2000c003001a04040008d450b8601847df8fd90fbe009c69980051b122c1c0088d1f064a360c2f1909d05720b34114891b05d6))) (q (ReplayFast.packedGroup 4 0x3640054011801a00140038c39020207840158a270e1a0874411400780fa00141b2800d0002040400880071d4a1a2c0bc814f1ac1001e001800500fa000406280070022001436f8c39005201f41cb800d000204043d280d90ece04cc0f482a1037a08cc54c80d70da602b2008c01100fa0014000801318723582009c01100fa00140008c391a320b546b34011801a04040158179000601f400280010189001e002802d0006001c006800100fa001408085cb0f2a16a42d88559072e294c0094007800600342d485b1000a00442aa8a5500fa0d941cb80010202001c009c0d90265001e003855f028a0424074897a802311540d94005801a011400a868b002600540068101000a00ac023801080270054002800113162a0c009800d020200140158017122a0a8400081791f1a08e45a78d66802f0034080801306ce03bc002802b02f2000448a82a102e615da00ac0030026003408080050056000400a8f1b06ce005c00f80ef17063c8a00fc003002e00040028e17001a004c1208f24802f000c00080168033246c19540158006000400a80178656246c0094015800600140008e1707fa006400a8aed2005005600180050002385c006878b03d209ac7924013800600140068019000201f4476801307fa170c3048fbf002a1afc70b851f2006) (q (ReplayFast.packedGroup 3 0x1c0008dcb0c66038423087b70f162bb400589510d063f7a005c003000e003403e8005009a0004080802b003a018a003c003002201f4003800d02020004753800b1ac600640bc400b800a2dfc005401180060014005807d000e003408080011d4e0d944768179009d002e001800500fa001c006810100023a9c7928e170472002c47688d51872358a005c003001a01f400080071e4a08e4002800b0bca174c0438f1b089a02f4126400b800601f40008007001a3c9411c81011d4e0014791813705ee3ca421e844d0bde3c6c3108c391316105c128867c800f1a2c0028007187201f400681e1020200ac1b2801102f2) (ReplayFast.packedGroup 2 0x18009001a0404002800708c2003c03e83970002036400d81328013000c0068101000a001c026802b08c2187c319807d0002038470b80091ac607742b18aed042600b41958f79148a1ddc7bd843d0dfa024a004c00500460024001807d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38078 : (runProg 6 (evenMask 217) (s38078,get4 s38078 0) p38078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h54 h61 h69 h74 h75 h85 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s38078 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,Z5374,Z1035,Z1035⟩,⟨(R (R Z1892 u33 33) u53 53),Z6050,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7093,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨(R (R Z1330 u10 10) u25 25),Z5547,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2038 48),Z6364,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2895 49),Z7468,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z546 75),Z4866,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1534 32),Z5739,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2229,Z6713,Z2229,Z2229⟩,⟨Z3099,Z7614,Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5205,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1753,Z5835,Z1753,Z1753⟩,⟨(R u48 Z2404 48),Z6861,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u54 Z1114 54),Z5396,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1934 54),Z6116,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7139,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z333,Z4696,Z333,Z333⟩,⟨Z1360,Z5570,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6420,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2970 u50 50),Z7499,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4921,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1579 32),Z5762,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),Z6742,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u61 (R Z3130 u53 53) 61),Z7746,(R u61 (R Z3130 u53 53) 61),(R u61 (R Z3130 u53 53) 61)⟩⟩,⟨⟨Z926,Z5263,Z926,Z926⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5861,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6937,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3452⟩⟩,⟨⟨⟨Z174,Z3799,Z174,Z174⟩,⟨(R u85 Z1185 85),Z5417,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1980,Z6164,Z1980,Z1980⟩,⟨(R (R Z2810 u51 51) u53 53),Z7403,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z374,Z4768,Z374,Z374⟩,⟨(R u32 Z1419 32),Z5624,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2139,Z6546,Z2139,Z2139⟩,⟨Z3006,Z7542,Z3006,Z3006⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5059,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),Z5788,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u61 Z2312 61),Z6797,(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3236,Z7778,Z3236,Z3236⟩⟩,⟨⟨Z968,Z5291,Z968,Z968⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z6963,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3506⟩⟩,⟨⟨⟨Z192,Z3842,Z192,Z192⟩,⟨(R u96 Z1235 96),Z5499,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2015,Z6322,Z2015,Z2015⟩,⟨Z2836,Z7446,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z498 74),Z4818,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1458 96),Z5704,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2178 74),Z6616,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3047 u121 121),Z7591,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z738,Z5147,Z738,Z738⟩,⟨(R u96 Z1658 96),Z5814,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2348,Z6840,Z2348,Z2348⟩,⟨Z3320,Z7815,Z3320,Z3320⟩⟩,⟨⟨Z999,Z5334,Z999,Z999⟩,⟨Z1852,Z6003,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z7072,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,Z5379,Z1039,Z1039⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6066,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2664,Z7100,Z2664,Z2664⟩⟩,⟨⟨(R Z297 u69 69),Z3880,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1337 89),Z5555,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2045 48),Z6372,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2907 49),Z7475,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u75 Z557 75),Z4877,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1548 96),Z5743,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2235 75),Z6723,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u61 Z3106 61),Z7621,(R u61 Z3106 61),(R u61 Z3106 61)⟩⟩,⟨⟨Z894,Z5227,Z894,Z894⟩,⟨Z1757,Z5845,Z1757,Z1757⟩,⟨(R u48 Z2409 48),Z6867,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1127 85),Z5403,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1951,Z6130,Z1951,Z1951⟩,⟨(R u54 Z2754 54),Z7146,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R Z347 u69 69),Z4720,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u89 Z1388 89),Z5574,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u9 Z2087 9),Z6426,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2992,Z7525,Z2992,Z2992⟩⟩,⟨⟨Z618,Z4971,Z618,Z618⟩,⟨(R u96 Z1600 96),Z5774,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2279 112),Z6779,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u61 Z3165 61),Z7752,(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨(R Z931 u81 81),Z5267,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1798,Z5867,Z1798,Z1798⟩,⟨(R u112 Z2474 112),Z6942,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3462⟩⟩,⟨⟨⟨Z178,Z3813,Z178,Z178⟩,⟨(R u85 Z1189 85),Z5455,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1990,Z6300,Z1990,Z1990⟩,⟨Z2817,Z7408,Z2817,Z2817⟩⟩,⟨⟨Z380,Z4773,Z380,Z380⟩,⟨(R u32 Z1430 32),Z5666,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2153,Z6564,Z2153,Z2153⟩,⟨Z3015,Z7548,Z3015,Z3015⟩⟩,⟨⟨Z671,Z5072,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5794,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2326,Z6802,Z2326,Z2326⟩,⟨(R Z3261 u125 125),Z7784,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z980,Z5305,Z980,Z980⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨(R u113 Z2509 113),Z6992,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩⟩,⟨⟨⟨Z262,Z3852,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5504,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2019,Z6328,Z2019,Z2019⟩,⟨Z2840,Z7451,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z502 74),Z4825,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u61 Z1482 61),Z5713,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨Z2189,Z6638,Z2189,Z2189⟩,⟨Z3052,Z7597,Z3052,Z3052⟩⟩,⟨⟨(R Z749 u11 11),Z5164,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5823,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),Z6845,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,Z7827,Z3331,Z3331⟩⟩,⟨⟨Z1015,Z5338,Z1015,Z1015⟩,⟨Z1858,Z6014,Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z7076,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3704,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1077 85),Z5386,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1919 u69 69),Z6076,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2675,Z7105,Z2675,Z2675⟩⟩,⟨⟨Z309,Z4296,Z309,Z309⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5559,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2058 112),Z6380,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2952,Z7486,Z2952,Z2952⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4899,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1559 96),Z5747,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z6729,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u61 Z3112 61),Z7733,(R u61 Z3112 61),(R u61 Z3112 61)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5233,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1761,Z5853,Z1761,Z1761⟩,⟨(R u112 Z2429 112),Z6878,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3397⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R Z1147 u118 118),Z5408,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1971 u118 118),Z6136,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7155,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z352 u69 69),Z4734,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1397 89),Z5582,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u9 Z2099 9),Z6438,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2996 u121 121),Z7531,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u9 Z625 9),Z5007,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1604 96),Z5778,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),Z6785,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3208 u118 118) u125 125),Z7764,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z936,Z5280,Z936,Z936⟩,⟨Z1808,Z5872,Z1808,Z1808⟩,⟨(R u112 Z2478 112),Z6950,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3491⟩⟩,⟨⟨⟨Z182,Z3821,Z182,Z182⟩,⟨(R u32 Z1203 32),Z5476,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1996,Z6312,Z1996,Z1996⟩,⟨Z2823,Z7415,Z2823,Z2823⟩⟩,⟨⟨Z392,Z4781,Z392,Z392⟩,⟨(R u96 Z1444 96),Z5679,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2166 74),Z6580,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3023 u51 51),Z7554,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u74 Z702 74),Z5104,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1650 96),Z5805,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2336,Z6809,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7794,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z985 u81 81),Z5309,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1834,Z5990,Z1834,Z1834⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7003,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3858,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5508,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2024,Z6340,Z2024,Z2024⟩,⟨Z2865,Z7457,Z2865,Z2865⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4850,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5724,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R Z2212 u11 11),Z6647,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3074,Z7602,Z3074,Z3074⟩⟩,⟨⟨(R u75 Z768 75),Z5183,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5827,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2376 112),Z6850,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3339⟩,⟨⟨Z1021,Z5359,Z1021,Z1021⟩,⟨Z1865,Z6019,Z1865,Z1865⟩,⟨(R u113 Z2616 113),Z7082,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3719,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5391,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨Z2679,Z7133,Z2679,Z2679⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4604,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u74 Z1349 74),Z5563,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2067 112),Z6410,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,Z7494,Z2962,Z2962⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4903,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1575 32),Z5751,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z6738,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u61 Z3121 61),Z7739,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z922,Z5256,Z922,Z922⟩,⟨Z1770,Z5857,Z1770,Z1770⟩,⟨(R u112 Z2433 112),Z6898,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3434⟩⟩,⟨⟨⟨Z161,Z3773,Z161,Z161⟩,⟨Z1167,Z5413,Z1167,Z1167⟩,⟨(R Z1975 u118 118),Z6144,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2797,Z7170,Z2797,Z2797⟩⟩,⟨⟨Z357,Z4757,Z357,Z357⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5586,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6534,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3000,Z7536,Z3000,Z3000⟩⟩,⟨⟨Z647,Z5028,Z647,Z647⟩,⟨(R u32 Z1628 32),Z5784,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u61 Z2305 61),Z6790,(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨(R u61 Z3223 61),Z7772,(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5287,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1813,Z5930,Z1813,Z1813⟩,⟨(R u112 Z2482 112),Z6956,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3500⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,⟨(R u32 Z1219 32),Z5480,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,Z6318,Z2007,Z2007⟩,⟨Z2832,Z7420,Z2832,Z2832⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4796,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1451 96),Z5697,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,Z6596,Z2170,Z2170⟩,⟨Z3035,Z7564,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z714 74),Z5143,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1654 96),Z5810,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2344 u125 125),Z6814,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7801,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z990,Z5323,Z990,Z990⟩,⟨Z1845,Z5998,Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z7020,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩⟩,⟨⟨⟨Z289,Z3862,Z289,Z289⟩,⟨Z1307,Z5526,Z1307,Z1307⟩,⟨Z2028,Z6344,Z2028,Z2028⟩,⟨(R Z2887 u118 118),Z7462,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4859,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5730,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,Z6668,Z2223,Z2223⟩,⟨Z3080,Z7608,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5187,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z5831,Z1749,Z1749⟩,⟨(R u112 Z2386 112),Z6856,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3357⟩,⟨⟨Z1027,Z5364,Z1027,Z1027⟩,⟨Z1869,Z6030,Z1869,Z1869⟩,⟨Z2645,Z7088,Z2645,Z2645⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1036,Z5376,Z1036,Z1036⟩,⟨(R (R Z1893 u5 5) u33 33),Z6052,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7097,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z294 u69 69),Z3869,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1333 u10 10),Z5548,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2039 48),Z6366,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u61 (R u49 Z2898 49) 61),Z7470,(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩⟩,⟨⟨(R u75 Z547 75),Z4871,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1535 32),Z5740,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2230 75),Z6716,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3101,Z7615,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5217,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1754,Z5836,Z1754,Z1754⟩,⟨(R u48 Z2405 48),Z6863,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1122 85),Z5399,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u54 Z1940 54),Z6118,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u54 Z2748 54),Z7142,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z336,Z4708,Z336,Z336⟩,⟨Z1369,Z5571,Z1369,Z1369⟩,⟨(R u112 Z2076 112),Z6421,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2971 u50 50),Z7522,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4926,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1580 32),Z5764,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z6744,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u61 (R Z3131 u53 53) 61),Z7748,(R u61 (R Z3131 u53 53) 61),(R u61 (R Z3131 u53 53) 61)⟩⟩,⟨⟨Z927,Z5264,Z927,Z927⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5863,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6938,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3454⟩⟩,⟨⟨⟨Z175,Z3800,Z175,Z175⟩,⟨(R u85 Z1186 85),Z5427,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1984,Z6294,Z1984,Z1984⟩,⟨(R (R Z2813 u51 51) u53 53),Z7404,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z4770,Z377,Z377⟩,⟨(R u32 Z1420 32),Z5643,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2142,Z6548,Z2142,Z2142⟩,⟨Z3009,Z7543,Z3009,Z3009⟩⟩,⟨⟨(R Z667 u73 73),Z5062,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1643 96),Z5789,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2313,Z6798,Z2313,Z2313⟩,⟨Z3254,Z7779,Z3254,Z3254⟩⟩,⟨⟨Z970,Z5298,Z970,Z970⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6964,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3512⟩⟩,⟨⟨⟨Z193,Z3847,Z193,Z193⟩,⟨(R u96 Z1236 96),Z5500,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z6323,Z2016,Z2016⟩,⟨Z2837,Z7447,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z499 74),Z4820,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1463,Z5706,Z1463,Z1463⟩,⟨(R u74 Z2180 74),Z6620,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3048 u121 121),Z7593,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z739,Z5148,Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5815,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),Z6841,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3322,Z7819,Z3322,Z3322⟩⟩,⟨⟨Z1001,Z5335,Z1001,Z1001⟩,⟨Z1853,Z6004,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z7073,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3684,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1040,Z5380,Z1040,Z1040⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6068,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2668,Z7101,Z2668,Z2668⟩⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1338 89),Z5556,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2047 48),Z6374,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u61 (R u49 Z2910 49) 61),Z7476,(R u61 (R u49 Z2910 49) 61),(R u61 (R u49 Z2910 49) 61)⟩⟩,⟨⟨(R u75 Z558 75),Z4879,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1549 96),Z5744,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2236,Z6724,Z2236,Z2236⟩,⟨(R u61 Z3108 61),Z7627,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5230,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1758,Z5848,Z1758,Z1758⟩,⟨(R u48 Z2410 48),Z6870,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3393⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3762,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1129 85),Z5404,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1954,Z6131,Z1954,Z1954⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7149,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z348 u69 69),Z4724,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5576,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u9 Z2090 9),Z6428,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2993 u121 121),Z7527,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u9 Z619 9),Z4992,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1601 96),Z5775,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2280 112),Z6780,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u61 (R u54 Z3166 54) 61),Z7755,(R u61 (R u54 Z3166 54) 61),(R u61 (R u54 Z3166 54) 61)⟩⟩,⟨⟨(R Z932 u81 81),Z5269,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1799,Z5869,Z1799,Z1799⟩,⟨(R u112 Z2475 112),Z6944,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3467⟩⟩,⟨⟨⟨Z179,Z3816,Z179,Z179⟩,⟨(R u85 Z1190 85),Z5459,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1991,Z6309,Z1991,Z1991⟩,⟨Z2820,Z7409,Z2820,Z2820⟩⟩,⟨⟨Z385,Z4774,Z385,Z385⟩,⟨(R u32 Z1431 32),Z5668,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2159 u10 10),Z6572,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3018,Z7549,Z3018,Z3018⟩⟩,⟨⟨(R Z694 u10 10),Z5078,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1647 96),Z5798,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2328,Z6803,Z2328,Z2328⟩,⟨Z3262,Z7785,Z3262,Z3262⟩⟩,⟨⟨Z981,Z5306,Z981,Z981⟩,⟨Z1824,Z5976,Z1824,Z1824⟩,⟨(R u113 Z2511 113),Z6994,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3569⟩⟩,⟨⟨⟨Z263,Z3854,Z263,Z263⟩,⟨(R u96 Z1245 96),Z5505,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,Z6334,Z2021,Z2021⟩,⟨(R u54 Z2841 54),Z7453,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R u74 Z503 74),Z4839,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5714,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2197,Z6640,Z2197,Z2197⟩,⟨Z3054,Z7598,Z3054,Z3054⟩⟩,⟨⟨(R u75 Z761 75),Z5167,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R u48 Z2362 48),Z6846,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z7828,Z3333,Z3333⟩⟩,⟨⟨Z1016,Z5339,Z1016,Z1016⟩,⟨Z1859,Z6016,Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z7078,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1083 85),Z5387,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1920 u69 69),Z6080,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2676,Z7128,Z2676,Z2676⟩⟩,⟨⟨Z310,Z4512,Z310,Z310⟩,⟨(R u89 Z1342 89),Z5560,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2061 112),Z6388,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2956,Z7491,Z2956,Z2956⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4900,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1560 96),Z5748,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z6733,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u61 Z3115 61),Z7734,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5234,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1762,Z5854,Z1762,Z1762⟩,⟨(R u112 Z2430 112),Z6881,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3399⟩⟩,⟨⟨⟨Z158,Z3767,Z158,Z158⟩,⟨Z1148,Z5409,Z1148,Z1148⟩,⟨Z1972,Z6140,Z1972,Z1972⟩,⟨Z2787,Z7156,Z2787,Z2787⟩⟩,⟨⟨Z353,Z4746,Z353,Z353⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5583,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R Z2104 u33 33),Z6440,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2997 u121 121),Z7532,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z628,Z5010,Z628,Z628⟩,⟨(R u96 Z1605 96),Z5779,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,Z6786,Z2295,Z2295⟩,⟨(R Z3210 u118 118),Z7766,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z941,Z5283,Z941,Z941⟩,⟨Z1809,Z5895,Z1809,Z1809⟩,⟨(R u112 Z2479 112),Z6951,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3495⟩⟩,⟨⟨⟨Z183,Z3822,Z183,Z183⟩,⟨(R u32 Z1209 32),Z5477,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1998,Z6314,Z1998,Z1998⟩,⟨Z2827,Z7416,Z2827,Z2827⟩⟩,⟨⟨Z403,Z4782,Z403,Z403⟩,⟨(R u96 Z1445 96),Z5680,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,Z6588,Z2167,Z2167⟩,⟨(R Z3025 u51 51),Z7555,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u74 Z703 74),Z5137,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1651 96),Z5807,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2339,Z6810,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7797,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z986 u81 81),Z5310,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1839,Z5992,Z1839,Z1839⟩,⟨(R u113 Z2550 113),Z7009,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3614⟩⟩,⟨⟨⟨Z285,Z3859,Z285,Z285⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5513,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2025,Z6341,Z2025,Z2025⟩,⟨Z2872,Z7458,Z2872,Z2872⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4854,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u85 Z1506 85),Z5726,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2217,Z6648,Z2217,Z2217⟩,⟨Z3075,Z7603,Z3075,Z3075⟩⟩,⟨⟨Z774,Z5184,Z774,Z774⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5828,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6852,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3341⟩,⟨⟨Z1023,Z5360,Z1023,Z1023⟩,⟨Z1866,Z6020,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z7085,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5392,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u54 Z1930 54),Z6110,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2680,Z7134,Z2680,Z2680⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4620,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u74 Z1350 74),Z5564,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2070 112),Z6412,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,Z7495,Z2965,Z2965⟩⟩,⟨⟨(R Z590 u11 11),Z4905,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1576 32),Z5757,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),Z6739,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u61 Z3124 61),Z7741,(R u61 Z3124 61),(R u61 Z3124 61)⟩⟩,⟨⟨Z923,Z5257,Z923,Z923⟩,⟨(R (R Z1786 u33 33) u51 51),Z5858,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2434 112),Z6899,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3437⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3774,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1175 85),Z5414,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1976 u118 118),Z6148,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2807,Z7398,Z2807,Z2807⟩⟩,⟨⟨Z359,Z4758,Z359,Z359⟩,⟨(R u75 Z1403 75),Z5597,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6536,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3002,Z7537,Z3002,Z3002⟩⟩,⟨⟨Z654,Z5047,Z654,Z654⟩,⟨(R u32 Z1629 32),Z5785,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u61 Z2307 61),Z6791,(R u61 Z2307 61),(R u61 Z2307 61)⟩,⟨(R u61 Z3224 61),Z7773,(R u61 Z3224 61),(R u61 Z3224 61)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5288,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1814,Z5938,Z1814,Z1814⟩,⟨(R u112 Z2483 112),Z6957,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3501⟩⟩,⟨⟨⟨Z189,Z3829,Z189,Z189⟩,⟨(R u32 Z1221 32),Z5482,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2009,Z6319,Z2009,Z2009⟩,⟨Z2833,Z7421,Z2833,Z2833⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z4803,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u96 Z1452 96),Z5698,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2171 74),Z6602,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3044,Z7588,Z3044,Z3044⟩⟩,⟨⟨(R u74 Z715 74),Z5144,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1655 96),Z5811,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2345 u125 125),Z6815,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7804,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z991,Z5325,Z991,Z991⟩,⟨Z1846,Z6000,Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z7025,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩⟩,⟨⟨⟨Z290,Z3863,Z290,Z290⟩,⟨Z1322,Z5529,Z1322,Z1322⟩,⟨Z2029,Z6350,Z2029,Z2029⟩,⟨(R Z2890 u118 118),Z7464,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 Z543 75),Z4860,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1530 32),Z5731,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2224 75),Z6692,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3086,Z7609,Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5188,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1750,Z5832,Z1750,Z1750⟩,⟨(R u112 Z2387 112),Z6857,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3359⟩,⟨⟨Z1030,Z5369,Z1030,Z1030⟩,⟨Z1870,Z6042,Z1870,Z1870⟩,⟨Z2646,Z7089,Z2646,Z2646⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,Z5377,Z1037,Z1037⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6062,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7098,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z295 u69 69),Z3870,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 Z1335 89),Z5549,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2041 48),Z6368,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2901 49),Z7471,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u75 Z548 75),Z4874,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1546 96),Z5741,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2231 75),Z6721,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3103,Z7616,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5224,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1755,Z5837,Z1755,Z1755⟩,⟨(R u48 Z2406 48),Z6865,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3759,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1124 85),Z5400,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u54 Z1941 54),Z6120,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 Z2749 54),Z7143,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z345,Z4712,Z345,Z345⟩,⟨Z1378,Z5572,Z1378,Z1378⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z2987,Z7523,Z2987,Z2987⟩⟩,⟨⟨(R u75 Z599 75),Z4932,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1582 32),Z5765,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2274 112),Z6745,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,Z7750,Z3158,Z3158⟩⟩,⟨⟨Z929,Z5265,Z929,Z929⟩,⟨Z1796,Z5864,Z1796,Z1796⟩,⟨(R u112 Z2472 112),Z6939,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3456⟩⟩,⟨⟨⟨Z176,Z3810,Z176,Z176⟩,⟨(R u85 Z1187 85),Z5429,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1988,Z6297,Z1988,Z1988⟩,⟨Z2815,Z7405,Z2815,Z2815⟩⟩,⟨⟨Z378,Z4771,Z378,Z378⟩,⟨(R u32 Z1425 32),Z5645,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2144,Z6556,Z2144,Z2144⟩,⟨Z3011,Z7544,Z3011,Z3011⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5068,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z5792,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u61 Z2314 61),Z6799,(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨(R Z3258 u125 125),Z7780,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z971,Z5303,Z971,Z971⟩,⟨Z1820,Z5960,Z1820,Z1820⟩,⟨(R u113 Z2506 113),Z6967,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3515⟩⟩,⟨⟨⟨Z247,Z3849,Z247,Z247⟩,⟨(R u96 Z1238 96),Z5501,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2017,Z6324,Z2017,Z2017⟩,⟨Z2838,Z7449,Z2838,Z2838⟩⟩,⟨⟨(R u74 Z500 74),Z4822,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1466,Z5707,Z1466,Z1466⟩,⟨(R u74 Z2182 74),Z6624,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3049 u121 121),Z7594,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z747 u11 11),Z5160,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5816,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2352 48),Z6842,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,Z7820,Z3326,Z3326⟩⟩,⟨⟨Z1003,Z5336,Z1003,Z1003⟩,⟨Z1854,Z6006,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z7074,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3697,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,Z5381,Z1041,Z1041⟩,⟨Z1899,Z6072,Z1899,Z1899⟩,⟨Z2670,Z7103,Z2670,Z2670⟩⟩,⟨⟨Z300,Z4212,Z300,Z300⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5557,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2048 48),Z6376,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z7477,Z2946,Z2946⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4880,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1556 96),Z5745,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),Z6727,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u61 Z3109 61),Z7628,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5231,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1759,Z5849,Z1759,Z1759⟩,⟨(R u48 Z2411 48),Z6871,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3394⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3763,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1133,Z5405,Z1133,Z1133⟩,⟨Z1955,Z6132,Z1955,Z1955⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7152,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z349 u69 69),Z4732,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 Z1390 89),Z5580,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u9 Z2093 9),Z6434,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2994 u121 121),Z7528,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z621,Z5001,Z621,Z621⟩,⟨(R u96 Z1602 96),Z5776,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2281 112),Z6783,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u61 (R u54 Z3167 54) 61),Z7757,(R u61 (R u54 Z3167 54) 61),(R u61 (R u54 Z3167 54) 61)⟩⟩,⟨⟨(R Z933 u81 81),Z5271,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1800,Z5870,Z1800,Z1800⟩,⟨(R u112 Z2476 112),Z6946,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3488⟩⟩,⟨⟨⟨Z180,Z3817,Z180,Z180⟩,⟨Z1193,Z5464,Z1193,Z1193⟩,⟨Z1993,Z6310,Z1993,Z1993⟩,⟨Z2821,Z7413,Z2821,Z2821⟩⟩,⟨⟨Z389,Z4779,Z389,Z389⟩,⟨(R u32 Z1432 32),Z5669,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2162 u10 10),Z6576,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3020 u51 51),Z7550,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z695,Z5092,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5801,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2330,Z6804,Z2330,Z2330⟩,⟨Z3264,Z7791,Z3264,Z3264⟩⟩,⟨⟨(R Z983 u81 81),Z5307,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1826,Z5978,Z1826,Z1826⟩,⟨(R u113 Z2513 113),Z7001,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩,⟨⟨⟨Z267,Z3855,Z267,Z267⟩,⟨(R u96 Z1247 96),Z5506,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2022,Z6336,Z2022,Z2022⟩,⟨(R u54 Z2843 54),Z7454,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u74 Z504 74),Z4846,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 Z1498 89),Z5720,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2203,Z6644,Z2203,Z2203⟩,⟨Z3056,Z7599,Z3056,Z3056⟩⟩,⟨⟨(R u75 Z762 75),Z5178,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1723,Z5825,Z1723,Z1723⟩,⟨(R u48 Z2364 48),Z6848,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,Z7830,Z3335,Z3335⟩⟩,⟨⟨Z1018,Z5353,Z1018,Z1018⟩,⟨Z1860,Z6017,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z7079,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5388,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1922 u69 69),Z6088,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2677,Z7129,Z2677,Z2677⟩⟩,⟨⟨Z320,Z4520,Z320,Z320⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5561,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2064 112),Z6392,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,Z7492,Z2958,Z2958⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4901,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1573 32),Z5749,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2253 48),Z6734,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u61 Z3117 61),Z7735,(R u61 Z3117 61),(R u61 Z3117 61)⟩⟩,⟨⟨Z920,Z5248,Z920,Z920⟩,⟨Z1763,Z5855,Z1763,Z1763⟩,⟨(R u112 Z2431 112),Z6887,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3401⟩⟩,⟨⟨⟨Z159,Z3769,Z159,Z159⟩,⟨Z1154,Z5411,Z1154,Z1154⟩,⟨(R Z1973 u118 118),Z6142,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2795,Z7159,Z2795,Z2795⟩⟩,⟨⟨Z354,Z4751,Z354,Z354⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5584,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2110,Z6442,Z2110,Z2110⟩,⟨Z2998,Z7533,Z2998,Z2998⟩⟩,⟨⟨(R u9 Z630 9),Z5024,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1606 96),Z5780,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u61 Z2301 61),Z6787,(R u61 Z2301 61),(R u61 Z2301 61)⟩,⟨Z3211,Z7769,Z3211,Z3211⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5284,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1810,Z5914,Z1810,Z1810⟩,⟨(R u112 Z2480 112),Z6952,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3496⟩⟩,⟨⟨⟨Z186,Z3823,Z186,Z186⟩,⟨(R u32 Z1215 32),Z5478,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z6316,Z2004,Z2004⟩,⟨Z2828,Z7417,Z2828,Z2828⟩⟩,⟨⟨Z404,Z4783,Z404,Z404⟩,⟨(R u96 Z1446 96),Z5685,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6590,Z2168,Z2168⟩,⟨Z3031,Z7561,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z704 74),Z5139,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1652 96),Z5808,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2342 u125 125),Z6811,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7799,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z988 u81 81),Z5312,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1843,Z5994,Z1843,Z1843⟩,⟨(R u113 Z2551 113),Z7016,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3615⟩⟩,⟨⟨⟨Z286,Z3860,Z286,Z286⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5522,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2026,Z6342,Z2026,Z2026⟩,⟨Z2873,Z7459,Z2873,Z2873⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4857,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5727,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2218,Z6660,Z2218,Z2218⟩,⟨Z3077,Z7605,Z3077,Z3077⟩⟩,⟨⟨Z777,Z5185,Z777,Z777⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5829,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z6853,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3351⟩,⟨⟨Z1024,Z5362,Z1024,Z1024⟩,⟨Z1867,Z6022,Z1867,Z1867⟩,⟨Z2626,Z7086,Z2626,Z2626⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5393,Z1095,Z1095⟩,⟨Z1931,Z6112,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z7135,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z331,Z4632,Z331,Z331⟩,⟨(R u74 Z1352 74),Z5565,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2071 112),Z6414,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2967 u50 50),Z7497,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R Z591 u10 10),Z4910,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1577 32),Z5759,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),Z6740,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u61 (R Z3126 u53 53) 61),Z7744,(R u61 (R Z3126 u53 53) 61),(R u61 (R Z3126 u53 53) 61)⟩⟩,⟨⟨Z924,Z5259,Z924,Z924⟩,⟨(R (R Z1787 u3 3) u33 33),Z5859,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2435 112),Z6932,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3439⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3793,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1177 85),Z5415,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1977,Z6156,Z1977,Z1977⟩,⟨(R (R Z2808 u51 51) u53 53),Z7401,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z360,Z4759,Z360,Z360⟩,⟨(R u75 Z1406 75),Z5621,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6540,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3003,Z7539,Z3003,Z3003⟩⟩,⟨⟨Z660,Z5053,Z660,Z660⟩,⟨(R u32 Z1631 32),Z5786,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u61 Z2309 61),Z6793,(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨(R u61 Z3225 61),Z7774,(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5289,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1815,Z5942,Z1815,Z1815⟩,⟨(R u112 Z2484 112),Z6961,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3503⟩⟩,⟨⟨⟨Z190,Z3830,Z190,Z190⟩,⟨(R u96 Z1229 96),Z5483,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z6320,Z2010,Z2010⟩,⟨Z2834,Z7444,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z496 74),Z4804,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1456 96),Z5699,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2172 74),Z6604,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3045,Z7589,Z3045,Z3045⟩⟩,⟨⟨Z721,Z5145,Z721,Z721⟩,⟨(R u96 Z1656 96),Z5812,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2346 u125 125),Z6816,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7805,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z992,Z5330,Z992,Z992⟩,⟨Z1847,Z6001,Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z7068,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩⟩,⟨⟨⟨Z291,Z3864,Z291,Z291⟩,⟨Z1325,Z5534,Z1325,Z1325⟩,⟨(R u48 Z2032 48),Z6352,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2891,Z7465,Z2891,Z2891⟩⟩,⟨⟨(R u75 Z544 75),Z4862,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1532 32),Z5734,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2227,Z6696,Z2227,Z2227⟩,⟨Z3092,Z7610,Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5189,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1751,Z5833,Z1751,Z1751⟩,⟨(R u112 Z2389 112),Z6859,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3372⟩,⟨⟨Z1031,Z5370,Z1031,Z1031⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨Z2647,Z7091,Z2647,Z2647⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3668,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1038,Z5378,Z1038,Z1038⟩,⟨(R (R Z1895 u5 5) u53 53),Z6064,(R (R Z1895 u5 5) u53 53),(R (R Z1895 u5 5) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7099,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5554,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2044 48),Z6370,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u61 (R u49 Z2904 49) 61),Z7472,(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩⟩,⟨⟨(R u75 Z555 75),Z4875,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1547 96),Z5742,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2233 75),Z6722,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3104,Z7620,Z3104,Z3104⟩⟩,⟨⟨Z883,Z5225,Z883,Z883⟩,⟨Z1756,Z5844,Z1756,Z1756⟩,⟨(R u48 Z2408 48),Z6866,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1126 85),Z5401,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u54 Z1943 54),Z6129,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2750 54),Z7145,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z346,Z4716,Z346,Z346⟩,⟨(R (R Z1383 u11 11) u25 25),Z5573,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2084,Z6424,Z2084,Z2084⟩,⟨Z2988,Z7524,Z2988,Z2988⟩⟩,⟨⟨(R u75 Z600 75),Z4935,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1599 96),Z5767,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2275 112),Z6746,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u61 (R u54 Z3163 54) 61),Z7751,(R u61 (R u54 Z3163 54) 61),(R u61 (R u54 Z3163 54) 61)⟩⟩,⟨⟨(R Z930 u81 81),Z5266,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1797,Z5866,Z1797,Z1797⟩,⟨(R u112 Z2473 112),Z6940,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3460⟩⟩,⟨⟨⟨Z177,Z3811,Z177,Z177⟩,⟨(R u85 Z1188 85),Z5453,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1989,Z6298,Z1989,Z1989⟩,⟨Z2816,Z7407,Z2816,Z2816⟩⟩,⟨⟨Z379,Z4772,Z379,Z379⟩,⟨(R u32 Z1426 32),Z5649,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2150,Z6560,Z2150,Z2150⟩,⟨Z3012,Z7546,Z3012,Z3012⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5071,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z5793,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u61 Z2315 61),Z6800,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨(R Z3260 u125 125),Z7783,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z972,Z5304,Z972,Z972⟩,⟨Z1821,Z5970,Z1821,Z1821⟩,⟨(R u113 Z2507 113),Z6968,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3564⟩⟩,⟨⟨⟨Z261,Z3850,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5503,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,Z6326,Z2018,Z2018⟩,⟨Z2839,Z7450,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z501 74),Z4823,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u61 Z1476 61),Z5711,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨Z2183,Z6632,Z2183,Z2183⟩,⟨(R Z3051 u121 121),Z7595,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z748,Z5163,Z748,Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5819,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),Z6844,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3328,Z7821,Z3328,Z3328⟩⟩,⟨⟨Z1005,Z5337,Z1005,Z1005⟩,⟨Z1856,Z6008,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z7075,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1070 85),Z5385,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1918,Z6074,Z1918,Z1918⟩,⟨Z2674,Z7104,Z2674,Z2674⟩⟩,⟨⟨Z308,Z4236,Z308,Z308⟩,⟨(R u89 Z1340 89),Z5558,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2050 48),Z6378,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2947,Z7484,Z2947,Z2947⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4882,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1557 96),Z5746,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),Z6728,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u61 Z3111 61),Z7630,(R u61 Z3111 61),(R u61 Z3111 61)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5232,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1760,Z5850,Z1760,Z1760⟩,⟨(R u112 Z2428 112),Z6872,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z5407,Z1138,Z1138⟩,⟨Z1957,Z6134,Z1957,Z1957⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7154,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨(R Z350 u69 69),Z4733,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u75 Z1394 75),Z5581,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u9 Z2096 9),Z6436,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2995 u121 121),Z7529,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z622,Z5003,Z622,Z622⟩,⟨(R u96 Z1603 96),Z5777,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2285 112),Z6784,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3206 u118 118) u125 125),Z7763,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R Z934 u81 81),Z5274,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1801,Z5871,Z1801,Z1801⟩,⟨(R u112 Z2477 112),Z6949,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3489⟩⟩,⟨⟨⟨Z181,Z3820,Z181,Z181⟩,⟨Z1199,Z5473,Z1199,Z1199⟩,⟨Z1994,Z6311,Z1994,Z1994⟩,⟨Z2822,Z7414,Z2822,Z2822⟩⟩,⟨⟨Z391,Z4780,Z391,Z391⟩,⟨(R u96 Z1440 96),Z5671,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6578,Z2164,Z2164⟩,⟨(R Z3021 u51 51),Z7553,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z697 u10 10),Z5103,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1649 96),Z5803,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2332,Z6808,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7792,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z984 u81 81),Z5308,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨(R u113 Z2516 113),Z7002,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3857,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1281 89),Z5507,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2023,Z6338,Z2023,Z2023⟩,⟨(R u54 Z2844 54),Z7455,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u74 Z505 74),Z4848,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u85 Z1500 85),Z5723,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2211 u11 11),Z6645,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3066,Z7601,Z3066,Z3066⟩⟩,⟨⟨Z765,Z5179,Z765,Z765⟩,⟨(R (R Z1733 u33 33) u50 50),Z5826,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6849,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,Z7840,Z3337,Z3337⟩⟩,⟨⟨Z1019,Z5358,Z1019,Z1019⟩,⟨Z1863,Z6018,Z1863,Z1863⟩,⟨(R u113 Z2615 113),Z7080,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3715,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5389,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R Z1923 u69 69),Z6092,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2678,Z7130,Z2678,Z2678⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4572,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u74 Z1347 74),Z5562,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2065 112),Z6396,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,Z7493,Z2959,Z2959⟩⟩,⟨⟨Z565,Z4902,Z565,Z565⟩,⟨(R u32 Z1574 32),Z5750,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),Z6735,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u61 Z3118 61),Z7737,(R u61 Z3118 61),(R u61 Z3118 61)⟩⟩,⟨⟨Z921,Z5255,Z921,Z921⟩,⟨Z1765,Z5856,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6888,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3433⟩⟩,⟨⟨⟨Z160,Z3771,Z160,Z160⟩,⟨Z1165,Z5412,Z1165,Z1165⟩,⟨(R Z1974 u118 118),Z6143,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2796,Z7161,Z2796,Z2796⟩⟩,⟨⟨Z356,Z4752,Z356,Z356⟩,⟨(R u89 Z1401 89),Z5585,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2130 u121 121),Z6444,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2999,Z7535,Z2999,Z2999⟩⟩,⟨⟨Z634,Z5027,Z634,Z634⟩,⟨(R u96 Z1608 96),Z5782,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u61 Z2303 61),Z6789,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨(R u61 Z3222 61),Z7770,(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5286,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1812,Z5922,Z1812,Z1812⟩,⟨(R u112 Z2481 112),Z6955,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3498⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,⟨(R u32 Z1218 32),Z5479,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2006,Z6317,Z2006,Z2006⟩,⟨Z2831,Z7419,Z2831,Z2831⟩⟩,⟨⟨Z405,Z4789,Z405,Z405⟩,⟨(R u96 Z1450 96),Z5692,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2169 74),Z6592,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3032,Z7562,Z3032,Z3032⟩⟩,⟨⟨Z706,Z5140,Z706,Z706⟩,⟨(R u96 Z1653 96),Z5809,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2343,Z6812,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7800,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z989,Z5317,Z989,Z989⟩,⟨Z1844,Z5996,Z1844,Z1844⟩,⟨(R u113 Z2552 113),Z7019,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3616⟩⟩,⟨⟨⟨Z287,Z3861,Z287,Z287⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5524,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2027,Z6343,Z2027,Z2027⟩,⟨Z2876,Z7461,Z2876,Z2876⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4858,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5728,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2219 75),Z6664,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3078,Z7606,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5186,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5830,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z6854,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3352⟩,⟨⟨Z1025,Z5363,Z1025,Z1025⟩,⟨Z1868,Z6024,Z1868,Z1868⟩,⟨Z2628,Z7087,Z2628,Z2628⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3724,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u54 Z1113 54),Z5394,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 Z1932 54),Z6114,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7138,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z332,Z4676,Z332,Z332⟩,⟨(R u74 Z1353 74),Z5568,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2073 112),Z6416,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2968 u50 50),Z7498,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4916,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1578 32),Z5760,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),Z6741,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u61 (R Z3127 u53 53) 61),Z7745,(R u61 (R Z3127 u53 53) 61),(R u61 (R Z3127 u53 53) 61)⟩⟩,⟨⟨Z925,Z5260,Z925,Z925⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5860,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6933,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3451⟩⟩,⟨⟨⟨Z173,Z3794,Z173,Z173⟩,⟨(R u85 Z1178 85),Z5416,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1978,Z6160,Z1978,Z1978⟩,⟨(R (R Z2809 u51 51) u53 53),Z7402,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z372,Z4763,Z372,Z372⟩,⟨(R u32 Z1414 32),Z5622,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,Z6544,Z2136,Z2136⟩,⟨Z3005,Z7540,Z3005,Z3005⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5056,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1636 32),Z5787,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u61 Z2311 61),Z6796,(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨(R u61 Z3226 61),Z7776,(R u61 Z3226 61),(R u61 Z3226 61)⟩⟩,⟨⟨Z967,Z5290,Z967,Z967⟩,⟨Z1817,Z5954,Z1817,Z1817⟩,⟨(R u112 Z2485 112),Z6962,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3505⟩⟩,⟨⟨⟨Z191,Z3831,Z191,Z191⟩,⟨(R u96 Z1232 96),Z5494,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z6321,Z2014,Z2014⟩,⟨Z2835,Z7445,Z2835,Z2835⟩⟩,⟨⟨(R u74 Z497 74),Z4816,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1457 96),Z5702,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2177 74),Z6608,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3046 u121 121),Z7590,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z724,Z5146,Z724,Z724⟩,⟨(R u96 Z1657 96),Z5813,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2347 u125 125),Z6839,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3318,Z7806,Z3318,Z3318⟩⟩,⟨⟨Z993,Z5332,Z993,Z993⟩,⟨Z1848,Z6002,Z1848,Z1848⟩,⟨(R Z2574 u118 118),Z7069,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3620⟩⟩,⟨⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R Z1329 u25 25),Z5543,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2035 48),Z6362,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2892 u118 118),Z7466,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 Z545 75),Z4865,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1533 32),Z5738,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2228 75),Z6704,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3093,Z7612,Z3093,Z3093⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5198,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1752,Z5834,Z1752,Z1752⟩,⟨(R u112 Z2390 112),Z6860,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3375⟩,⟨⟨Z1034,Z5373,Z1034,Z1034⟩,⟨Z1873,Z6048,Z1873,Z1873⟩,⟨Z2648,Z7092,Z2648,Z2648⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38078 ok38078)
