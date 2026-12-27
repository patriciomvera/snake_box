import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s17662 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 84664945688598) (lf 1138821) (lf 1138821)) (lf 8523341855) (lf 2023543) (lf 84664811528218)) (node (node (lf 46182978224149) (lf 1108019656671526934) (lf 46182978224149) (lf 46182978224149)) (lf 8634058123378647646346) (lf 3408153) (lf 127550328438792)) (node (node (lf 57728185999397) (lf 130849266090020) (lf 57728185999397) (lf 57728185999397)) (lf 65427317907539) (lf 918823943845543952) (lf 945832893064970252)) (node (node (lf 134152768102548) (lf 1126010965704917042) (lf 134152768102548) (lf 134152768102548)) (lf 65978214719528) (lf 837769597188259894) (lf 7748515294555805351950))) (node (node (node (lf 319503) (lf 115454224138262) (lf 319503) (lf 319503)) (lf 104466222612656) (lf 66528440295481) (lf 666609712007053320)) (node (node (lf 32437673631771) (lf 909811792090546202) (lf 32437673631771) (lf 32437673631771)) (lf 61028197556295) (lf 3522875) (lf 115454224252936)) (node (node (lf 3020201997) (lf 1108000964973576228) (lf 3020201997) (lf 3020201997)) (lf 8120901657) (lf 774708756574732316) (lf 7453367388276404027404)) (node (node (lf 3825655861) (lf 9224281872839343685702) (lf 3825655861) (lf 3825655861)) (lf 8389238829) (lf 1135019267223158860) (lf 693635709025861652))) (node (node (node (lf 24740957921293) (lf 107756703334422) (lf 24740957921293) (lf 24740957921293)) (lf 8412670172896167502018) (lf 9372081034555501134042) (lf 81365337014280)) (node (node (lf 86322065875085) (lf 9002893898167406329882) (lf 86322065875085) (lf 86322065875085)) (lf 49483795300435) (lf 3359063) (lf 1071984262045827080)) (node (node (lf 1450033) (lf 1098986069003108390) (lf 1450033) (lf 1450033)) (lf 138003407855771) (lf 810740302842593320) (lf 8781316789903305113614)) (node (lf 3959840795) (lf 1080995317913600174) (lf 7526983229984559317008) (lf 891794094777745428))) (node (node (node (lf 927837191354310794) (lf 1126007667169984534) (lf 927837191354310794) (lf 927837191354310794)) (lf 57729259970569) (lf 115457138711704186097745982) (lf 130849265860616)) (node (node (lf 270353) (lf 9224470999834437779482) (lf 270353) (lf 270353)) (lf 46734814781461) (lf 3408249) (lf 76968364261388)) (node (node (lf 3624304691) (lf 1099009158747635750) (lf 3624304691) (lf 3624304691)) (lf 12987084340326780502048) (lf 1144008874291871788) (lf 9002704740385986658318)) (node (lf 4094009373) (lf 68727597867093) (lf 8043618172535514284062) (lf 9002893894868871446548)))) (node (node (node (node (lf 1335435) (lf 909811792090447894) (lf 1335435) (lf 1335435)) (lf 17114325179) (lf 69277286588470) (lf 8657354788)) (node (node (lf 6641530511650192507012) (lf 84665751076890) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 5167996997) (lf 3440925) (lf 107756703236104)) (node (node (lf 89464347826477860678565896) (lf 909834881834975268) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 65426781003799) (lf 734172511369134104) (lf 76969169698828)) (node (node (lf 65424767508519) (lf 1099005860212703282) (lf 65424767508519) (lf 65424767508519)) (lf 136905372803273) (lf 954865386523361338) (lf 81366276554772))) (node (node (node (lf 581671) (lf 135247849357334) (lf 581671) (lf 581671)) (lf 1728707) (lf 136905775554793) (lf 945832893064773640)) (node (node (lf 49481915809819) (lf 1098962979258679322) (lf 49481915809819) (lf 49481915809819)) (lf 131405532717255) (lf 3473729) (lf 891820483057057800)) (node (node (lf 12617883788) (lf 107756703334438) (lf 12617883788) (lf 12617883788)) (lf 50033349713947) (lf 918823944650850332) (lf 9224254819355742208012)) (node (node (lf 8120639513) (lf 9003083080138081812562) (lf 8120639513) (lf 8120639513)) (lf 8322121772) (lf 1117009266760155220) (lf 9002704743684521541652))) (node (node (node (lf 41784394874893) (lf 127550328553494) (lf 41784394874893) (lf 41784394874893)) (lf 8412670172895966150788) (lf 9298289549712696230074) (lf 882786895388639240)) (node (node (lf 12684861589) (lf 8560181047596826542106) (lf 12684861589) (lf 12684861589)) (lf 120410953392339) (lf 3539291) (lf 8559928838321111941132)) (node (node (lf 3288703017) (lf 1098987168514752550) (lf 3288703017) (lf 3288703017)) (lf 1794205) (lf 810742501865848876) (lf 78067741671438)) (node (lf 94905178124558541550665754) (lf 7584211049) (lf 9372026932528314974224) (lf 1071938082556919828))) (node (node (node (lf 97316511015053) (lf 1126008766681628694) (lf 97316511015053) (lf 97316511015053)) (lf 15570903238) (lf 140204511772862) (lf 84664945688584)) (node (node (lf 3489988645) (lf 111055640772644) (lf 3489988645) (lf 3489988645)) (lf 12544308436063486509076) (lf 3375485) (lf 1098955282677153804)) (node (node (lf 31339638579237) (lf 909834881834975282) (lf 31339638579237) (lf 31339638579237)) (lf 1990891) (lf 981880387217866798) (lf 882783596853886990)) (node (lf 12685107373) (lf 68177774944340) (lf 9298077834343338311710) (lf 8560181044298291658772)))) (node (node (node (node (lf 10000375941) (lf 1098962979258581014) (lf 10000375941) (lf 10000375941)) (lf 17114325151) (lf 140204444672183) (lf 107760797122596)) (node (node (lf 5838725143) (lf 945840589646364698) (lf 5838725143) (lf 5838725143)) (lf 5167947789) (lf 3424553) (lf 127550328455176)) (node (node (lf 475180) (lf 1071965570347876388) (lf 475180) (lf 475180)) (lf 16510542034) (lf 837759151089598488) (lf 1044912086343532556)) (node (node (lf 65424633258023) (lf 9002920942854914785348) (lf 65424633258023) (lf 65424633258023)) (lf 1117020815994978472) (lf 1116994973108994106) (lf 891794094777614356))) (node (node (node (lf 40134926082057) (lf 108856349081622) (lf 40134926082057) (lf 40134926082057)) (lf 5100863557) (lf 2056315) (lf 78066802081800)) (node (node (lf 8043618172539944263818) (lf 891797393312727066) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 130855776895118) (lf 3375433) (lf 1071964470836232200)) (node (node (lf 7449485359) (lf 130849266090022) (lf 7449485359) (lf 7449485359)) (lf 14698569931) (lf 1134996726765027356) (lf 9002956940865608237068)) (node (lf 12416622761) (lf 62129856700463) (lf 1080983768276009050) (lf 891794094777729044))) (node (node (node (lf 7527046286980775231620) (lf 137447141163030) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 47284235075655) (lf 8389615677) (lf 1071938082556772360)) (node (node (lf 105014032031887) (lf 9224263834251578359834) (lf 105014032031887) (lf 105014032031887)) (lf 8043744303020015894674) (lf 3490145) (lf 666609713080860684)) (node (node (lf 11879702701) (lf 1044950569250865190) (lf 11879702701) (lf 11879702701)) (lf 2072781) (lf 918828892922937388) (lf 891790796242731022)) (node (lf 137451571470490) (lf 16175136944) (lf 8043591149838238384156) (lf 882786895388885012))) (node (node (node (lf 11812348044) (lf 1107996566926999574) (lf 11812348044) (lf 11812348044)) (lf 49483258363979) (lf 1056893) (lf 909811792090447880)) (node (node (lf 3691323431) (lf 134148203528228) (lf 3691323431) (lf 3691323431)) (lf 134704470319301) (lf 3359103) (lf 7231817308207136849932)) (node (node (lf 64324987412501) (lf 1107993268392067122) (lf 64324987412501) (lf 64324987412501)) (lf 16443580645) (lf 837768497676632116) (lf 945833992576614414)) (node (lf 12684992669) (lf 139104933028021) (lf 9372026949020989390894) (lf 8560199058696801173524)))) (node (node (node (node (lf 188425) (lf 3355738134) (lf 188425) (lf 188425)) (lf 1564849) (lf 1144050111280234678) (lf 115454224154657)) (node (node (lf 84628054252200188107194376) (lf 1125984577425539098) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 13758931085) (lf 3391797) (lf 137447141064712)) (node (node (lf 3020201997) (lf 1071967769371164708) (lf 3020201997) (lf 3020201997)) (lf 5973401625) (lf 981874339165716504) (lf 882782497342373900)) (node (node (lf 135252682408119) (lf 8781695121958818873412) (lf 135252682408119) (lf 135252682408119)) (lf 137454927306954) (lf 954875282128011340) (lf 1098959680723664916))) (node (node (node (lf 10403045515) (lf 130849265991702) (lf 10403045515) (lf 10403045515)) (lf 125907840344261) (lf 69827243499579) (lf 78068681129992)) (node (node (lf 15944730714125) (lf 1098962979258777626) (lf 15944730714125) (lf 15944730714125)) (lf 7583965257) (lf 3457359) (lf 1126008766681628680)) (node (node (lf 7449600047) (lf 909834881834975270) (lf 7449600047) (lf 7449600047)) (lf 14698504347) (lf 918823944785068062) (lf 666610812592488462)) (node (lf 16711622809) (lf 140203907735759) (lf 1135039058432458864) (lf 1098959680723779604))) (node (node (node (lf 5301985295) (lf 1044942872669356054) (lf 5301985295) (lf 5301985295)) (lf 117661167575234) (lf 2089087) (lf 2550317064)) (node (node (lf 12751986830) (lf 9076707896060143026202) (lf 12751986830) (lf 12751986830)) (lf 1744981) (lf 3408241) (lf 7453151215494289850380)) (node (node (lf 16174686381) (lf 1071984262045827110) (lf 16174686381) (lf 16174686381)) (lf 6376087639) (lf 981879287706239020) (lf 7231817309306648477710)) (node (lf 4094124077) (lf 16846348531) (lf 9297933719155262193694) (lf 1044916484390141972))) (node (node (node (lf 115459056894099) (lf 1126015363751493654) (lf 115459056894099) (lf 115459056894099)) (lf 129207314800843) (lf 3482023) (lf 107756703219720)) (node (node (lf 22542605918217) (lf 108856349179940) (lf 22542605918217) (lf 22542605918217)) (lf 16443416725) (lf 756694357259911184) (lf 76968364376076)) (node (node (lf 134702591025301) (lf 1098987168514752562) (lf 134702591025301) (lf 134702591025301)) (lf 1908841) (lf 981883685752750132) (lf 945833992576712718)) (node (lf 4228341807) (lf 9298276040563618382004) (lf 2416189448) (lf 9002956945263654748180))))) (node (node (node (node (node (lf 1204357) (lf 84665750994966) (lf 1204357) (lf 1204357)) (lf 12819325111) (lf 69827109511255) (lf 891797393312587802)) (node (node (lf 46182978256917) (lf 1126034055449444374) (lf 46182978256917) (lf 46182978256917)) (lf 8634058124478159274122) (lf 3424537) (lf 130849265975304)) (node (node (lf 57727112224777) (lf 134148203626532) (lf 57727112224777) (lf 57727112224777)) (lf 52232641470487) (lf 954852740864573456) (lf 1071933684510392332)) (node (node (lf 134153036538004) (lf 1044950569250865202) (lf 134153036538004) (lf 134153036538004)) (lf 61579698176040) (lf 981884785264377910) (lf 9224254820455253835790))) (node (node (node (lf 581647) (lf 127550328438806) (lf 581647) (lf 581647)) (lf 1614019) (lf 113643749955258445950812216) (lf 693631310173929480)) (node (node (lf 50029859676187) (lf 945840589646381082) (lf 50029859676187) (lf 50029859676187)) (lf 61029271330891) (lf 3375425) (lf 127550328553480)) (node (node (lf 103365905588364) (lf 1126015363751493668) (lf 103365905588364) (lf 103365905588364)) (lf 1794139) (lf 810737553593761820) (lf 7748515293456293724172)) (node (node (lf 8120639543) (lf 8560235114981610897478) (lf 8120639543) (lf 8120639543)) (lf 8322416716) (lf 1144026466477916236) (lf 693635709831168020))) (node (node (node (lf 42333143965709) (lf 108856349179926) (lf 42333143965709) (lf 42333143965709)) (lf 7822338331541218279556) (lf 9372081034555501134010) (lf 81366276538376)) (node (node (lf 10537361557) (lf 9224254827052323602458) (lf 10537361557) (lf 10537361557)) (lf 5772050515) (lf 3490135) (lf 1099009158747635720)) (node (node (lf 3288719401) (lf 945864778902454310) (lf 3288719401) (lf 3288719401)) (lf 1794261) (lf 954855490918711336) (lf 9002677718788222386190)) (node (lf 8254873651) (lf 1144046262788145326) (lf 9297870661063897497616) (lf 909808493555662868))) (node (node (node (lf 1187857) (lf 909835981346619414) (lf 1187857) (lf 1187857)) (lf 99135164195684672269221896) (lf 140204578889967) (lf 134148203397128)) (node (node (lf 29140078370853) (lf 3355754532) (lf 29140078370853) (lf 29140078370853)) (lf 64327135158293) (lf 3424633) (lf 882782497342144524)) (node (node (lf 3892740147) (lf 1108016358136594470) (lf 3892740147) (lf 3892740147)) (lf 1925349) (lf 810743601377476654) (lf 9076491716680959082510)) (node (lf 8389107757) (lf 68727597867061) (lf 9297996769550045495326) (lf 9224254823753788719124)))) (node (node (node (node (lf 1335443) (lf 945840589646282774) (lf 1335443) (lf 1335443)) (lf 17114325175) (lf 65978684325942) (lf 3355738145)) (node (node (lf 7822122132367603810436) (lf 882790193923653658) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 42336231399437) (lf 3473693) (lf 108856349081608)) (node (node (lf 12349472937) (lf 945863679390810148) (lf 12349472937) (lf 12349472937)) (lf 103367511432038939215151126) (lf 756694357796782104) (lf 882782497342275596)) (node (node (lf 65424767508503) (lf 1126034055449444402) (lf 65424767508503) (lf 65424767508503)) (lf 136905372803241) (lf 963872585778118714) (lf 81366410772500))) (node (node (node (lf 4899151881) (lf 137447141048342) (lf 4899151881) (lf 4899151881)) (lf 1613893) (lf 136905708437688) (lf 1071933684510195720)) (node (node (lf 120409073901723) (lf 1107970178647638042) (lf 120409073901723) (lf 120409073901723)) (lf 113813078204559) (lf 3506497) (lf 909834881834975240)) (node (node (lf 1433647) (lf 108856349179942) (lf 1433647) (lf 1433647)) (lf 67626072694811) (lf 954852741669879836) (lf 7748542315054057996300)) (node (node (lf 12416639157) (lf 9003083092232709718120) (lf 12416639157) (lf 12416639157)) (lf 1957999) (lf 1135023665269669972) (lf 81366410887188))) (node (node (node (lf 112711552868493) (lf 130849266090006) (lf 112711552868493) (lf 112711552868493)) (lf 1630279) (lf 9372076526007534436538) (lf 891794094777597960)) (node (node (lf 17044242358287) (lf 8781541976481743814682) (lf 17044242358287) (lf 17044242358287)) (lf 120410953375891) (lf 3408225) (lf 9002650696090946486284)) (node (node (lf 7583703085) (lf 945866977925742630) (lf 7583703085) (lf 7583703085)) (lf 1745101) (lf 819749701120606252) (lf 78067875889166)) (node (lf 138001394393243) (lf 111225898279995991730552880) (lf 6641539521041959993372) (lf 1098959680723795988))) (node (node (node (lf 9731948684) (lf 945866977925742614) (lf 9731948684) (lf 9731948684)) (lf 15570903236) (lf 140204511707326) (lf 84665750994952)) (node (node (lf 3490021413) (lf 115454224154660) (lf 3490021413) (lf 3490021413)) (lf 14295916741) (lf 3391869) (lf 1125976880844029964)) (node (node (lf 33538661834789) (lf 945863679390810162) (lf 33538661834789) (lf 33538661834789)) (lf 1925283) (lf 1080959579020197934) (lf 909805195020763150)) (node (lf 12685058221) (lf 65978550091828) (lf 9298086841542593069086) (lf 9002902902068126203924)))) (node (node (node (node (lf 13221601413) (lf 1107970178647539734) (lf 13221601413) (lf 13221601413)) (lf 96718788214909369626001440) (lf 140204310192311) (lf 3355754529)) (node (node (lf 47832447049751) (lf 1071941381091786778) (lf 47832447049751) (lf 47832447049751)) (lf 13758980293) (lf 3522857) (lf 130849265991688)) (node (node (lf 475182) (lf 1107994367903711268) (lf 475182) (lf 475182)) (lf 16510542022) (lf 878304192119652376) (lf 1071933684510408716)) (node (node (lf 65424633258007) (lf 9224281871739832057924) (lf 65424633258007) (lf 65424633258007)) (lf 16846282987) (lf 1135009371618508858) (lf 909808493555531796))) (node (node (node (lf 9597722763) (lf 111055640772630) (lf 9597722763) (lf 9597722763)) (lf 5637734469) (lf 69827377979483) (lf 693632409685573640)) (node (node (lf 8043618171440365453450) (lf 909811792090644506) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 5436465229) (lf 3424585) (lf 1098986069003108360)) (node (node (lf 4228243495) (lf 135247849472038) (lf 4228243495) (lf 4228243495)) (lf 16846119123) (lf 774708756708950046) (lf 9224317869750525509644)) (node (lf 12416622745) (lf 69276749652046) (lf 1117012565295038554) (lf 909808493555646484))) (node (node (node (lf 1171471) (lf 891820483057057814) (lf 1171471) (lf 1171471)) (lf 118211393167559) (lf 14020102025499227619388) (lf 1098959680723648520)) (node (node (lf 10671571086) (lf 7748542322750639390746) (lf 10671571086) (lf 10671571086)) (lf 8929188018558074372242) (lf 3514795) (lf 666609713215078412)) (node (node (lf 11879702673) (lf 1071972167417741350) (lf 11879702673) (lf 11879702673)) (lf 1679517) (lf 927836092177694764) (lf 1098956382188781582)) (node (lf 137451705688218) (lf 16577896691) (lf 9297996768450533867548) (lf 891794094777843732))) (node (node (node (lf 10403094675) (lf 1126010965704917014) (lf 10403094675) (lf 10403094675)) (lf 5235114059) (lf 1056889) (lf 945840589646282760)) (node (node (lf 3691372583) (lf 135247849373732) (lf 3691372583) (lf 3691372583)) (lf 117112149942421) (lf 3383707) (lf 7453178237092054122508)) (node (node (lf 31339638464533) (lf 1126007667169984562) (lf 31339638464533) (lf 31339638464533)) (lf 15638241477) (lf 900818892459933748) (lf 1098956382188912654)) (node (lf 16980091053) (lf 136905641074869) (lf 8043618184630142189620) (lf 9002920916466635718676)))) (node (node (node (node (lf 319497) (lf 107756703219734) (lf 319497) (lf 319497)) (lf 1548473) (lf 2039929) (lf 130849265991713)) (node (node (lf 12349284500) (lf 84665751093274) (lf 12349284500) (lf 12349284500)) (lf 1695823) (lf 3506485) (lf 107756703334408)) (node (node (lf 368677) (lf 1098989367538040868) (lf 368677) (lf 368677)) (lf 5973385289) (lf 1134996726496591896) (lf 909804095509250060)) (node (node (lf 16510288055) (lf 9224471022924181962820) (lf 16510288055) (lf 16510288055)) (lf 8389533773) (lf 981896879892283468) (lf 1107966880112623636))) (node (node (node (lf 13624270987) (lf 134148203528214) (lf 13624270987) (lf 13624270987)) (lf 125908377215173) (lf 68177976049722) (lf 882783596853706760)) (node (node (lf 10478020867438799962132) (lf 1125984577425653786) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 7583965201) (lf 3375445) (lf 1098989367538040840)) (node (node (lf 7449468943) (lf 945863679390810150) (lf 7449468943) (lf 7449468943)) (lf 16846119067) (lf 981874339568369694) (lf 666610813532012558)) (node (lf 1531963) (lf 140203907735727) (lf 1135043456478969976) (lf 1125981278890655764))) (node (node (node (lf 113810124972175) (lf 1071964470836232214) (lf 113810124972175) (lf 113810124972175)) (lf 117661570228418) (lf 69827243729007) (lf 3355623432)) (node (node (lf 270367) (lf 9224281848650087874586) (lf 270367) (lf 270367)) (lf 48933972369477) (lf 3457393) (lf 9002677717688710758412)) (node (node (lf 16174686377) (lf 1099005860212703270) (lf 16174686377) (lf 16174686377)) (lf 6376087583) (lf 1080958479508570156) (lf 7748326143371455447054)) (node (lf 4094124061) (lf 16577880275) (lf 9297942726354516951070) (lf 1098959680723894292))) (node (node (node (lf 1220629) (lf 1071984262045827094) (lf 1220629) (lf 1220629)) (lf 8634058124478226456770) (lf 3514795) (lf 108856349065224)) (node (node (lf 57727112241189) (lf 111055640870948) (lf 57727112241189) (lf 57727112241189)) (lf 134704470204565) (lf 774708755769425936) (lf 76969169682444)) (node (node (lf 134702859460757) (lf 945866977925742642) (lf 134702859460757) (lf 134702859460757)) (lf 66528037642281) (lf 1080962877555081268) (lf 1044913185855258638)) (node (lf 4228341791) (lf 9150688575524852891828) (lf 76968230133772) (lf 8781695095570539806740))))) (node (node (node (node (node (lf 1335429) (lf 882790193923571734) (lf 1335429) (lf 1335429)) (lf 12819325103) (lf 69826975031351) (lf 891797397272313882)) (node (node (lf 99516339658901) (lf 1126035154961088534) (lf 99516339658901) (lf 99516339658901)) (lf 1679437) (lf 3375389) (lf 134148203511816)) (node (node (lf 57728185999369) (lf 137447141163044) (lf 57728185999369) (lf 57728185999369)) (lf 65426781003847) (lf 981874338628845584) (lf 1098955282677268492)) (node (node (lf 1499191) (lf 1098993765584617522) (lf 1499191) (lf 1499191)) (lf 65977744687144) (lf 1135007172595253302) (lf 8560235084195285319694))) (node (node (node (lf 319511) (lf 130849265975318) (lf 319511) (lf 319511)) (lf 1630403) (lf 113643749955258445145505848) (lf 76968229961736)) (node (node (lf 50031738724379) (lf 1044919782924927002) (lf 50031738724379) (lf 50031738724379)) (lf 61028197556239) (lf 3408193) (lf 134148203626504)) (node (node (lf 12617908397) (lf 1126034055449444388) (lf 12617908397) (lf 12617908397)) (lf 52232909905995) (lf 819744752848519196) (lf 8781532961585907662860)) (node (node (lf 3825639465) (lf 9224317901636362715206) (lf 3825639465) (lf 3825639465)) (lf 8322416684) (lf 981901277938794580) (lf 7231817312605183361044))) (node (node (node (lf 42334217805837) (lf 111055640870934) (lf 42334217805837) (lf 42334217805837)) (lf 8412634141899923931268) (lf 9372081034555501002938) (lf 81366410756104)) (node (node (lf 10537361549) (lf 7453376403172240179226) (lf 10537361549) (lf 10537361549)) (lf 6040485971) (lf 3391835) (lf 639588115316588556)) (node (node (lf 3288719377) (lf 1044943972181000230) (lf 3288719377) (lf 3288719377)) (lf 1794253) (lf 981877088682983464) (lf 9076464695083194810382)) (node (lf 67623924949019) (lf 1144045712696787118) (lf 9297933711458680799248) (lf 945837291111497748))) (node (node (node (lf 9346855575561) (lf 945864778902454294) (lf 9346855575561) (lf 9346855575561)) (lf 99135754527527676485861384) (lf 140204578824383) (lf 135247849242632)) (node (node (lf 28590255439909) (lf 107756703236132) (lf 28590255439909) (lf 28590255439909)) (lf 64327135043605) (lf 3449251) (lf 945832893064855564)) (node (node (lf 3892756531) (lf 1108019656671526950) (lf 3892756531) (lf 3892756531)) (lf 1990885) (lf 918829992434565166) (lf 78067876003854)) (node (lf 8389107741) (lf 66528305913909) (lf 7822338308443889827870) (lf 7453376399873705295892)))) (node (node (node (node (lf 1597587) (lf 1044919782924828694) (lf 1597587) (lf 1597587)) (lf 12819226783) (lf 69277219209270) (lf 8657453092)) (node (node (lf 7822230220957683957892) (lf 891797393312612378) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 5167996941) (lf 3490077) (lf 111055640772616)) (node (node (lf 3959808045) (lf 1098986069003108388) (lf 3959808045) (lf 3959808045)) (lf 103367511432038939215052822) (lf 774708756306296856) (lf 891789696731234316)) (node (node (lf 34638307680279) (lf 8781541999571487998020) (lf 34638307680279) (lf 34638307680279)) (lf 1117024664621449416) (lf 981886984287633466) (lf 81367216078868))) (node (node (node (lf 22541666230281) (lf 3355754518) (lf 22541666230281) (lf 22541666230281)) (lf 46734412161093) (lf 136905708339384) (lf 1098955282677071880)) (node (node (lf 8043492070650799079562) (lf 1125984577425555482) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 131405532717199) (lf 3522881) (lf 945863679390810120)) (node (node (lf 3288719399) (lf 115454224252966) (lf 3288719399) (lf 3288719399)) (lf 67626072629275) (lf 981874339434151964) (lf 9002920912068589207564)) (node (lf 12416639129) (lf 69826572574799) (lf 981902377450422358) (lf 81367216193556))) (node (node (node (lf 6346382602072256233604) (lf 134148203626518) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 5839069255) (lf 2072701) (lf 909808493555515400)) (node (node (lf 86441664369572614550798358) (lf 9002902905366661087258) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 133605092909203) (lf 3440993) (lf 666609712141336588)) (node (node (lf 7583703081) (lf 1044946171204288550) (lf 7583703081) (lf 7583703081)) (lf 2072789) (lf 837764099630121004) (lf 78068681195534)) (node (lf 104466222637210) (lf 16175186152) (lf 7526983236581629083676) (lf 1107966880112754708))) (node (node (node (lf 96766755192972) (lf 1071967769371164694) (lf 96766755192972) (lf 96766755192972)) (lf 1663051) (lf 140204243271870) (lf 882790193923571720)) (node (node (lf 30239724216359) (lf 127550328455204) (lf 30239724216359) (lf 30239724216359)) (lf 16443416787) (lf 3416479) (lf 693631310845132812)) (node (node (lf 29140480991253) (lf 1071964470836232242) (lf 29140480991253) (lf 29140480991253)) (lf 1990819) (lf 1135002774548742190) (lf 78068681326606)) (node (lf 12685058205) (lf 68177573347380) (lf 9298239963929923944478) (lf 9076689878363098628116)))) (node (node (node (node (lf 13221666949) (lf 1125984577425457174) (lf 13221666949) (lf 13221666949)) (lf 1564861) (lf 1144050661371822294) (lf 107756703236129)) (node (node (lf 5838921751) (lf 1098962979258662938) (lf 5838921751) (lf 5838921751)) (lf 112713566560397) (lf 3359023) (lf 134148203528200)) (node (node (lf 1417261) (lf 945866977925742628) (lf 1417261) (lf 1417261)) (lf 5973401685) (lf 918823944382414872) (lf 1098955282677284876)) (node (node (lf 65425170161703) (lf 9002956971651933814852) (lf 65425170161703) (lf 65425170161703)) (lf 16040943819) (lf 1144016570873266234) (lf 1044916484389912596))) (node (node (node (lf 10403029131) (lf 115454224154646) (lf 10403029131) (lf 10403029131)) (lf 5637767237) (lf 69827377979451) (lf 78067741605896)) (node (node (lf 8043618172539877081226) (lf 945840589646479386) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 5436465169) (lf 3457353) (lf 909835981346619400)) (node (node (lf 3154436111) (lf 137447141163046) (lf 3154436111) (lf 3154436111)) (lf 14698569883) (lf 837759151492251678) (lf 9224470992137856385036)) (node (lf 16711622837) (lf 69276749652014) (lf 1135026963804553306) (lf 945837291111481364))) (node (node (node (lf 25840603766799) (lf 909834881834975254) (lf 25840603766799) (lf 25840603766799)) (lf 963883583378350274) (lf 16980599029) (lf 84664140349448)) (node (node (lf 12751986842) (lf 8560199061995336056858) (lf 12751986842) (lf 12751986842)) (lf 8929206032956583854226) (lf 3539297) (lf 666609714020384780)) (node (node (lf 16174686383) (lf 1098993765584617510) (lf 16174686383) (lf 16174686383)) (lf 2072733) (lf 954857689941966892) (lf 693632410356760590)) (node (lf 1548349) (lf 16846332147) (lf 7822194193255813709854) (lf 909808493555761172))) (node (node (node (lf 14161191059) (lf 1044950569250865174) (lf 14161191059) (lf 14161191059)) (lf 6040420427) (lf 1056881) (lf 2550431752)) (node (node (lf 29689901285415) (lf 137447141064740) (lf 29689901285415) (lf 29689901285415)) (lf 16443416773) (lf 3408255) (lf 7748326142271943819276)) (node (node (lf 64324987297813) (lf 909835981346619442) (lf 64324987297813) (lf 64324987297813)) (lf 16443547845) (lf 918833290969448500) (lf 1125977980355788814)) (node (lf 1564735) (lf 139104664461525) (lf 9371783759039157452854) (lf 9076707892761608142868)))) (node (node (node (node (lf 581641) (lf 108856349065238) (lf 581641) (lf 581641)) (lf 1548465) (lf 66528440393833) (lf 134148203528225)) (node (node (lf 1507481) (lf 882790193923670042) (lf 1507481) (lf 1507481)) (lf 44535523139655) (lf 3359035) (lf 108856349179912)) (node (node (lf 499757) (lf 1126010965704917028) (lf 499757) (lf 499757)) (lf 8120901717) (lf 734173611149213724) (lf 1098955282677383180)) (node (node (lf 16510337207) (lf 7748542346939895201862) (lf 16510337207) (lf 16510337207)) (lf 8389533741) (lf 1080976071694614604) (lf 1125981278890541076))) (node (node (node (lf 13624369291) (lf 135247849373718) (lf 13624369291) (lf 13624369291)) (lf 125907571875973) (lf 69277487677498) (lf 945833992576417800)) (node (node (lf 10478020867438799962124) (lf 7453367395972985421850) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1728595) (lf 3391829) (lf 1098993765584617480)) (node (node (lf 61026049777679) (lf 1044942872669356070) (lf 61026049777679) (lf 61026049777679)) (lf 138003407855819) (lf 1134996726899245086) (lf 7748299121773691174926)) (node (lf 4094124083) (lf 1144046262788374734) (lf 1144052854756982908) (lf 81367216209940))) (node (node (node (lf 927828394321764490) (lf 1098986069003108374) (lf 927828394321764490) (lf 927828394321764490)) (lf 1646665) (lf 69827243663455) (lf 108856348950536)) (node (node (lf 270365) (lf 9002956948562189631514) (lf 270365) (lf 270365)) (lf 48933972369429) (lf 3482023) (lf 9224038646573628030988)) (node (node (lf 16174686353) (lf 1108013059601661990) (lf 16174686353) (lf 16174686353)) (lf 6376054815) (lf 1116987276527599660) (lf 8559982882616152113166)) (node (lf 8389107771) (lf 16846315731) (lf 6862999530218191224862) (lf 1125981278890770452))) (node (node (node (lf 46731190542357) (lf 1099005860212703254) (lf 46731190542357) (lf 46731190542357)) (lf 8043708269824413548682) (lf 3547567) (lf 111055640756232)) (node (node (lf 57727112241161) (lf 115454224252964) (lf 57727112241161) (lf 57727112241161)) (lf 1761367) (lf 810737552788455440) (lf 882782497342259212)) (node (node (lf 103366442524820) (lf 1044946171204288562) (lf 103366442524820) (lf 103366442524820)) (lf 62129453998121) (lf 1116991674574110772) (lf 1098956382189010958)) (node (lf 8523341883) (lf 9298262528114529304756) (lf 81366276644884) (lf 9224470996535902896148))))) (node (node (node (node (node (lf 1204363) (lf 891797393312530454) (lf 1204363) (lf 1204363)) (lf 12819325087) (lf 69277286588502) (lf 2550431777)) (node (node (lf 117110136316053) (lf 84664945770522) (lf 117110136316053) (lf 117110136316053)) (lf 5436448843) (lf 3391773) (lf 3355754504)) (node (node (lf 89464347826477860678582280) (lf 891820483057057828) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47834326425623) (lf 1134996725959720976) (lf 1125976880844144652)) (node (node (lf 31339772796951) (lf 1126015363751493682) (lf 31339772796951) (lf 31339772796951)) (lf 132506789388489) (lf 918836589504331834) (lf 9224317870850037137422))) (node (node (node (lf 581655) (lf 134148203511830) (lf 581655) (lf 581655)) (lf 1663171) (lf 113643749955257345633878072) (lf 76968364179464)) (node (node (lf 50031738740763) (lf 1071941381091803162) (lf 50031738740763) (lf 50031738740763)) (lf 100949364644900102929432590) (lf 3440961) (lf 137447141163016)) (node (node (lf 11812577420) (lf 1126035154961088548) (lf 11812577420) (lf 11812577420)) (lf 67626072694859) (lf 837759151358033948) (lf 9002893890470824935436)) (node (node (lf 8120639529) (lf 8781695129655400267858) (lf 8120639529) (lf 8120639529)) (lf 7516815404) (lf 1080980469741125716) (lf 7453178241490100633620))) (node (node (node (lf 41784394776589) (lf 115454224252950) (lf 41784394776589) (lf 41784394776589)) (lf 8412670170696942895236) (lf 9372081034554964132026) (lf 81367216062472)) (node (node (lf 10537312397) (lf 7748524308352129875994) (lf 10537312397) (lf 10537312397)) (lf 6040502355) (lf 3440987) (lf 7231763265011608305676)) (node (node (lf 7583703087) (lf 1071965570347876390) (lf 7583703087) (lf 7583703087)) (lf 2072795) (lf 783720904101576748) (lf 693632409685639182)) (node (lf 8254873627) (lf 1974385) (lf 9371729694952907980816) (lf 1044916484390043668))) (node (node (node (lf 82209907429036952849072140) (lf 1098987168514752534) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 128106595147973) (lf 140204511772910) (lf 137447140933640)) (node (node (lf 2953117733) (lf 108856349081636) (lf 2953117733) (lf 2953117733)) (lf 12544182333624451366932) (lf 3506553) (lf 1071933684510277644)) (node (node (lf 1482805) (lf 1126034055449444390) (lf 1482805) (lf 1482805)) (lf 1876131) (lf 954858789453594670) (lf 78068681310222)) (node (lf 12685107381) (lf 68727329169461) (lf 9150503881753393463326) (lf 7748524305053594992660)))) (node (node (node (node (lf 873787397950750852) (lf 1071941381091704854) (lf 873787397950750852) (lf 873787397950750852)) (lf 17114325167) (lf 140204444672215) (lf 107756703219745)) (node (node (lf 3691192343) (lf 909811792090529818) (lf 3691192343) (lf 3691192343)) (lf 5436448837) (lf 3359007) (lf 115454224154632)) (node (node (lf 376876) (lf 909835981346619428) (lf 376876) (lf 376876)) (lf 135804116164807) (lf 810737553325326360) (lf 945832893064986636)) (node (node (lf 30239992635415) (lf 7748542345840383574084) (lf 30239992635415) (lf 30239992635415)) (lf 1080992018976014504) (lf 1080966176089964602) (lf 882786895388655636))) (node (node (node (lf 40134926016521) (lf 107756703236118) (lf 40134926016521) (lf 40134926016521)) (lf 46184589230149) (lf 136905574121656) (lf 666610811518697480)) (node (node (lf 8043618172539944263826) (lf 882790193923768346) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 131405532684431) (lf 3547567) (lf 1044942872669356040)) (node (node (lf 3288719375) (lf 127550328553510) (lf 3288719375) (lf 3288719375)) (lf 12765696389844703002650) (lf 1116982328255512604) (lf 9224281840953506480140)) (node (lf 16711622839) (lf 69826572574767) (lf 1135024764781297750) (lf 882786895388770324))) (node (node (node (lf 7526974222789667537028) (lf 135247849472022) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 5839118407) (lf 8389615733) (lf 945837291111350280)) (node (node (lf 86441664369572614550798350) (lf 9076689881661633511450) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8929206034056162730178) (lf 3473761) (lf 5682263784414951669772)) (node (node (lf 7583703057) (lf 1126010965704917030) (lf 7583703057) (lf 7583703057)) (lf 1745053) (lf 900814494413422636) (lf 882783596853772302)) (node (lf 137451705696443) (lf 16175186096) (lf 6862999529118679597084) (lf 1125981278890672148))) (node (node (node (lf 11812348046) (lf 1098989367538040854) (lf 11812348046) (lf 11812348046)) (lf 50033081294923) (lf 1056895) (lf 891797393312530440)) (node (node (lf 3154452519) (lf 130849265991716) (lf 3154452519) (lf 3154452519)) (lf 14295916693) (lf 3506557) (lf 693631311784656908)) (node (node (lf 64324987412517) (lf 1098986069003108402) (lf 64324987412517) (lf 64324987412517)) (lf 1089999767986520226) (lf 819754099167117364) (lf 891790796242862094)) (node (lf 16980091061) (lf 139104664576213) (lf 8855256905078282829868) (lf 7748542319452104507412)))) (node (node (node (node (lf 122889) (lf 2550431766) (lf 122889) (lf 122889)) (lf 1564857) (lf 1117028513516011702) (lf 108856349081633)) (node (node (lf 84628054252200188107210760) (lf 1107970178647621658) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 13758980237) (lf 3522863) (lf 135247849373704)) (node (node (lf 401453) (lf 1044946171204288548) (lf 401453) (lf 401453)) (lf 8120901719) (lf 954852741401444376) (lf 1107962482066243596)) (node (node (lf 65424633159703) (lf 9224317900536851087428) (lf 65424633159703) (lf 65424633159703)) (lf 16846250187) (lf 954873083104755784) (lf 1071938082556788756))) (node (node (node (lf 13624254603) (lf 127550328455190) (lf 13624254603) (lf 13624254603)) (lf 117111747322053) (lf 68727731871803) (lf 78067875823624)) (node (node (lf 1286173) (lf 1044919782925025306) (lf 1286173) (lf 1286173)) (lf 5436448841) (lf 3359055) (lf 1071965570347876360)) (node (node (lf 7449468967) (lf 891820483057057830) (lf 7449468967) (lf 7449468967)) (lf 16846119115) (lf 878304192522305566) (lf 666610811652964366)) (node (lf 16711622825) (lf 61580100878382) (lf 1144034163059310682) (lf 1071938082556903444))) (node (node (node (lf 43433863553039) (lf 945863679390810134) (lf 43433863553039) (lf 43433863553039)) (lf 113263121064130) (lf 16980549821) (lf 2416099336)) (node (node (lf 104464276209806) (lf 9002920919765170602010) (lf 104464276209806) (lf 104464276209806)) (lf 8929206034056095482002) (lf 3375473) (lf 7231790286609372577804)) (node (node (lf 11879686289) (lf 1126015363751493670) (lf 11879686289) (lf 11879686289)) (lf 1135026967093543068) (lf 963864889196724268) (lf 693632410490978318)) (node (lf 4094124085) (lf 16443662547) (lf 9150359766565317345310) (lf 945837291111596052))) (node (node (node (lf 14161240211) (lf 1098993765584617494) (lf 14161240211) (lf 14161240211)) (lf 6040436811) (lf 3449251) (lf 3355738120)) (node (node (lf 31338833174565) (lf 107756703334436) (lf 31338833174565) (lf 31338833174565)) (lf 14295802005) (lf 734170311808974864) (lf 9224065668171392303116)) (node (node (lf 93091568025198314593222676) (lf 1044943972181000242) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 134155989721284) (lf 954862087988478004) (lf 882783596854001678)) (node (lf 4228341815) (lf 9298276040563618513108) (lf 9298140900131284402234) (lf 9224281845351552991252)))) (node (node (node (node (lf 188431) (lf 111055640756246) (lf 188431) (lf 188431)) (lf 1515697) (lf 66528440295513) (lf 1071972167417741345)) (node (node (lf 1269787) (lf 891797393312628762) (lf 1269787) (lf 1269787)) (lf 61028331806795) (lf 3391803) (lf 111055640870920)) (node (node (lf 368653) (lf 1098993765584617508) (lf 368653) (lf 368653)) (lf 5973385241) (lf 756694358065217564) (lf 1125976880844259340)) (node (node (lf 1515577) (lf 9076707920249398837318) (lf 1515577) (lf 1515577)) (lf 7583932461) (lf 1117004868713644108) (lf 693635708891643924))) (node (node (node (lf 1155085) (lf 137447141064726) (lf 1155085) (lf 1155085)) (lf 117111747289221) (lf 140204578660539) (lf 1098956382188716040)) (node (node (lf 10478020867438799912972) (lf 7748515301152875118618) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 50033618231379) (lf 3424597) (lf 1126015363751493640)) (node (node (lf 91277957943850287122137102) (lf 1071964470836232230) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 120410684874907) (lf 774711505823563816) (lf 8559955861018387841038)) (node (lf 4228341811) (lf 1144046262788374702) (lf 6346391609265000529936) (lf 882786895388786708))) (node (node (node (lf 927837190414786698) (lf 1107993268392067094) (lf 927837190414786698) (lf 927837190414786698)) (lf 57729259987013) (lf 69826975227967) (lf 127550328324104)) (node (node (lf 270361) (lf 9224317877447106904090) (lf 270361) (lf 270361)) (lf 64327135158341) (lf 3539313) (lf 76968230043660)) (node (node (lf 32439284441139) (lf 1126027458379579430) (lf 32439284441139) (lf 32439284441139)) (lf 8523603999) (lf 1135001675037114412) (lf 8781343811501069385742)) (node (lf 8389107765) (lf 2007157) (lf 8043591150937750011934) (lf 7453367392674450538516))) (node (node (node (lf 46732801187861) (lf 1099009158747635734) (lf 46732801187861) (lf 46732801187861)) (lf 8634004080183119200394) (lf 3457297) (lf 115454224138248)) (node (node (lf 57727649128485) (lf 127550328553508) (lf 57727649128485) (lf 57727649128485)) (lf 65426915254355) (lf 837759150552727568) (lf 909804095509135372)) (node (node (lf 134153036562613) (lf 1098989367538040882) (lf 134153036562613) (lf 134153036562613)) (lf 65978214719560) (lf 1135006073083625524) (lf 1125977980355887118)) (node (lf 4228309039) (lf 9298276040562678857908) (lf 81366410862612) (lf 84664811470870))))))
set_option maxRecDepth 524288 in
private def p17662 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb1a262c40d058e1164191844a80b3016408d81110987057c07540598236016408744bf81ba27aa241c4710905026618f8098867f00f419f447f81ba11fa257c03513fd109e2398426884b11cc21240bd81ba02f205dc0dd017502fe06e80be88c311bc230442388e6108a229c47108a5128625784a0892f12bc24b44bb89a6130a25cc4e5097d12ce27284b2895713b4262449f89da127a1b0c4d506c1129e2678360892313341b042138956084a06dc2231369033606d80cc819f036c06740e1844e2822033c0e100cd120611184808813088c4ef42458446091213fc22704fd090e11182428493088c12442d384520b4a168c22905a10b3e11482ce862f11d44d642418446090212cc22504b1095e112825685ab08a416a42d784520b5a13dc22704f50a0e113828284fb089c13e4281844e0a020dfc213094e05a62728490825f1134224405982ca06f40df816102d205bc0b6805902c2059c0b281bb12c20f5409782c3081a102c16382d908b2106c19183fb06c6112a097c309107101660dd812b02360e4c25182fd06020c1417f83090972016419183bf08b2102423984bb025e0c5c11284d1074e09cc26ec3c705360f02268c285050e0a2426e84ad84260d8426884ac89bb185430e85ff06ea0bec4f3431788e60c8c4a4861707aa084c22484ad089a12bc1d484d5050e0c5a25dc3930ee60ba61ea84550891016613b805905d112e612d8830856723b447588e311de0e4c159811303760a9c1638323097210342058459083a112c1ea88f0856723bc15984b98326205a159c12b02ca06ec08684a3054f0c2440b41db83b60a9c4be8a1b11f50a9e0c884bb097212ec0c88919122a245c4de81bb01ea00a407e8021004a0a9c3b582b3058d12ee25d81350256064448c89150ed626f40dd810d0566128e20682c708b20c8c1df42b385fa0c1412d890e83b70acc0ed8983143623f20edc4dd03b6127608d810e83b723fc480860b0c1a043c0898117023a076c0ca81890426128c25684f3095e127426a81c906520b1c13a830105fe0a1c1b041db822606ec08780290042006c01282a703b5137625d84dc89e303b407344bb823612ea26ec135026604b447f89010ece137416384f1032e2062278c90107261834305840d0816108420e84f107aa240a278c45906460c942258461037613c408884f3023a18d6251821289bb0bf4182825b11f112e607a810f01c6058225bc0fb137a043407342b3943a288415984b1804a2082159c191143a26f40dd82b30052008400d802503b62094153c323072618d4206840b08b2107422583d5104d076e16382c504ea09dc18082ff050e0a241cf82a7097212dc26e84f3099e12c4131837f0bf2076a159c9bd0376064450e82b3144b009441242b3821e04d4095839305660c8c1df8459081a0c14184801b0c690efe1c98447089a0e941e383be8c6b0bf431a881d04b7089412d42b3826a0b1c13a827706020c1417f82b305120a6c15384b709e612c4095801b01de098c1c18a23878e0f0212dc2af04b5288650e8a1f804a208a50ec11b13a3043c25dc0ef01cd0ba613a82c704ee0ba41598301060a0a9c4e884ba85d309d416382c505120bfc1744a1b81f6046c073440582ca101416344d7864e09da24ac4d709e6125250cc1c502c903960b780e4942f10742054a15889e0fa219fc33f0505284e08d811094230c8c1634a0f889e10ea506c45b087917c619582c68b93063c0b24405880a10f22e3c28504e50fd6196827487df0fbc1fa836e879711d41e541db88e60c741b0414f81ba076c05280ba828b05142e381470b9105160a781450be1282e06e81e1008202fa504c03704f9281e0d38108813301f404c4067829e0aec0334a0586e20dba246c4d30919280e1ba836e940308941b749f7838e0442241c1e508a627dc211409981be026204bc213012e129c272848293ff0044039800e93fb0dcc1c644cb81ba028c1ad84cb017927ce03989f288ff079405f447988f211fa247c4f3091d279e00a8248890300544f340998132120405f49fb85fa0b0a25ac2d90465124e19382c6890f06ec0884481890e13b424043ff89ba12d21fcc3ff06ca0fe223ec47d092527e601b800e93ef1384275c4ed09d5136e26d84e0816b00e405a45e1819617824fac07713e700e400749f182ea03aa1c5c38b085d27ae1ac89ea862f11cc18b835906c127be109842508ee129a4f6c22504b527ae26580be93d304d438549e786e60922058c3d506dd02be0588007015d27961118343068a0922252c4a50425278e1e483b6848f088c12344e3844a003a268c47d09a911de23b84e289970d8424384ed099512f61ac8315057e0d8417384cb09da12f223dc47b09a20d824f0c4f309e124764918329123912660bb8213093213b425249df86e6091a4eec3d906dd276e0f5817e93b3070449449d789e612724eac39306dd0956112825489b713b424344a988ea0f2c10984db09ba12a24e9c47108ea0e92260c4f30981274627984b6939f0a6c13b49cd82de03aa4e5c22700260a5412449c985be0b124e3c2fd058d2716133838c938707044de49c185be08d24dfc28d04e9020e05c8082937b06440b249bb82de058a4dcc17102c526de1428274936b004c4d849b3838205924d8c033001d26be09b8112935b0ae40a6837d0795) (q (ReplayFast.packedGroup 6 0x9d408983a308b20c8c0dd844d0889095612a8137022606ec201827304ea0a6c191846f07920eb4206819710461206133825688df0e8c1da844d088f1164222c44706d21112201c137021e0e7c4e683b684ab0bf409b830104aa0f2450f425585fa0edc1da829b0806095400d825d06fe1a0222fc26308be00a4488445f84c60af4082837304ce095c14d8273050a0a3412280130e05098e08d810f026e098c153842180521ada1ffc373050a0a341228381802618aa153c0f901cd098e08d810f026e0af4131837304ce095c14d8273050a0a34122801301ce03e431542638236043c09b810584da2902011c0e50046184c0728023054e092c1158105146e23b2082c0e511de0c94304860707920e041ff826304a2045c08e8273053e0412192c325054609da1ffc41f06fe0c6c16142518792098c1c08117023a09421c0c13908be0ed2131c3c90222043c1d283a703f204c40ee8251850e041625684a708420ffc1bf8381020a098a011c11b04a20d8c1b4846f0222043c0fc84eb06f2125401183b1051a129424044eb8236043c02c849507620a344a284a58542128c009801d0c4d12561828309106111be128836309d61294275811b00b2043c1d88285051a11bc00c82c30c4e0b641e5c01304910a763888a090c4d09462fc811b1456044408781f914a20de41b9802307620a1414682c305b20924120801304ba290c3864023928e0b1c1288273074e008c14e81470796125409f4251940e09bc12e825094a32514527c027003a19624a2c94514121a2a521c2a104a128ae2fc8a2b146f0dcc252c26704ae0a6c2524a2b8236043c02c8a2b076309cc1d883a69457016408d811103760a14146846f05860b1c16c832300321a4431383c900260e94124844d06ca1122503c285051a0914389c0130e251da608d8a368bf30c24182883109d70c2417e830108df20dc160ca090cb1039652182c109d600945288a2b14a6047408b80e50862044c0108a4f099a0de43b4825704ba06fc0c88195031207244eb80ff03fb18443078634837f03d4206840b003611bc0fe81a7140e17e40df4a5181ca0c1417e802114a22072515c0250052039452a8135025620741c987691455295609a82fd060a29442784a53804a03941c984dd0512206a528c9ed0ed30a6c157876b0ed113ae52182c1004a13ac0728a4f80522072515c3c508b21034480c191103113ae072826704ae0a6c157802109d607fc36244f1803619ea072c11b0222043c0dd80e50256134422c849f89e21032072c11b021e04d417e830506121394072885305fa27b4157801b0c750396180811b021e04ac08881bb0726127c1e083c7074a11340728373149a112400289e4893f06ec08d8393053609cc13b82850646127c072c3d510ce197442180f901c9127e1b98a4d089200141a682488603099c12c42c194860c0424f82c10c27239c013881685830e4c08d82c1145613163b585fe8583131408d839306e6129414d8901050a09bc1608240898b046c1c9825d098a184c515c29b1202273613782c68c2709443b58936898b046c1c98111098a0f544a4801d01d61a1c0b78694898b06ec240801d01d613140af8686893f0c04521849f0c26095c14d876b11ca184c12b829b06e61292309c25d04ce03fc472449f82361334088810f13a606ec09584d108b2103420381a303f210c407580e703ae057c0a181c90c26127a275c3730026102426cc34b0489129613982851456090224fc49f0949130e18b845309d61362180ca43060a0bfc1808a4f11ce046c272893709860f544a4c92b139a2522261c11b0222120649584c30901293e17e825913da099c524c29b1492046c13984e50222043c4e980eb01ce0a1c30a81d703f2050c0d284ac949b088c1b9836e890324643e0837302c2059c0b7894905f61204525c35107f929263b588e4948f20b40e08800948b11241aa80b294870eac02c83ab04da0af4520c43103b528fe08f828d146f28dc51ec32304e928ee0b38a39823603aa160c2d9058128de08883a9037604ba51ac289146709cc14d8a3184ae097407f4a2f883a0faa516c289138128ae16c82c294530a24513c32904e9288e0b8816089c31384275845294430a641244a098236277a501c16707f527fe1828309103927ae14489e785c208d24efc10301cd139614484e50469273e26684ed84ee0bf427649b584ae26b612e823093070abc12b44dd821e09cc1d3812b09b924660b68160922f0b8c1614901821e0e9c0958a2291ff0b84161477382de05823b5c28904e5187601a80130446003a30bc22307aa280a306c2df0585182e0dd84c48bff24dc013882e89e7101c1bf8459078e0ef2276c29b13d9139615f827489ab0a2411a43e9823e0a341d442b3883a0fa41cd837e80b3016415e82b289a727b414d827289470944139825d050a0912250c193106d0d8601a8073018202ca0ffc28d04e503fe144823080b30164218811b0942043c08889d303fe0d84266892f0c2603ac0ff81a103ae07244eb863501fe039a1b0c30505fe0c24180883105fa0d82250c11b00b2043c088812b03761284251893089a30e4c1df83c50646273a250c305061220c418082ff05fa046c087811103f2274c1b0c0eb0862075c30989ed053609dc1398329050e07242508360899f059c07544cd8652) (ReplayFast.packedGroup 6 0x8a41c9836f000a1da414282eb049104fe50e81319286007434740f7815e046c09f8131054e07f4210404982360a34024804707d2039c13983a701ba079415a80fb01ee12a2201c313059d0fbe0eb82d483fb046c0878111037607f41f743ff8eb207043bb43ef82360a9c50d86ae8747070434d40b5872602d4221438785a60bf420681910d350dde16782fd081a065c0c8884083fb0ccc0fe42b98572036c1bb437b85720ddc00980db06ce09121bbc62113e218b215cc63f13e218ba0fec12b077e11640fe82fd01e61032098c13105710ace17982f105650d8603b88a7038224c2098c0af027e17fc08d839307ba28fc1ac8769050a04c413143598026039c38881030c4d04c61c983dd02360444087812b03760d641e083c702610d661c98401053609dc19182dd862605161ee822901a20b3c005823b06dd04fe057802304aa286c4d1802710e902d622683c3078e0e92057c145016a046c011813f015e0b7450e893e85bb0dcc1338257053609cc1ff82a7140d02be05782dc864b0064344430186e6099c5268257000a036614d85c7048902be08d8111021e06ec09580af09a20a9c22c840d032e064432d40af83760f741c9830104ae0abc192833308961124232835501b202bc197c9d911390c961ee8a4d000a0bac204430187ba0e4c112825307820e1c1b78333001611241a682d485bb0e4c08d8111021e06ec09584d109ba1164142828d080e106c17382a70602095c15783b913fa0b72180c2670d590b9e49d870f06e6099c0098244827f04fc15c811b054e286c36042b992b2282434942b392c227c43e4413f828a02d409f83930236044408781bb02560f041e382b307ba04c6199813108910ace200831084ab2544504868e827f0abc129829b0726046c088810f037604ac12a813f09a211642068407056604d40cb874e856724f420e82e6827f0f7408d81110376043c1398277050a0a34191844b0892116422683a5080e039c1bd813f0563004c131c2eb0485095608d810f025604440dd802305ba09cc2688285051a116420382b912a21c3c20e801312aa0dd412241458236008c4f6814506020cba0a2c25904ba27b414d80b50236043c13982770646051412a83dd05620b3c13189f10565051614d82770646046c087812b022206ec1c983bf08b2101c0a283dd064905161578393053609dc19181bb004609b41ac8145083a1e1409a895086b306ec218800900160db40ed892d148a070445140b58236008c17e80b5060227b4197c3590222043c0dd832e86b324fc15386b0865f0e4c15782dd07ba0ccc192c2cf05ff0d3422442e792820ccc17442dd927604d43c040b585fa02d426942b385b20bcc15942b1927e286c4cc429f85e20b4c0ebc003049102d6136802305fa27b414d82770646096408d8111086202d40eb800b01a2076c45181c11259075e14d827706460974143811b13a60bf401181d713e20ac414f83dd059e0b5c03a82d905670acc3fd429f934e187c14f42b187be0c8c12e82fd044a0e4c15782b107ba0b3c1b7823b06ed0ac608d89f1050e043c01182b1057304d450d87848563254430c829f897a0aca0ebc29b04ee0c8c08d81110376043c011814503ae0954131c2cf04c60bc43618a091355098e4b6893f096e266212ac02312a6286c4d341d787ba0f544d44145853609dc191822502360e4c15781d7054e04d431f83d50c2e11240a2878083af075c4aa894103fb0f7417582ce83af0f5430b8449127605161f782ce81a30f7416b40b585fa27b414d82770646046c08881bb016a0dac004800b06da291205ac43100460bf44f6829b04ee0d6408d8111021e07e404f832f095613d423084c70972132424b832304b20974146812b037602d426882af03ae11944f880d1027e0acc18a82e6827f1b2409a871081a303640fe40b58256046c011826d08020f3412a82b100a602d4068805b08da051407380ef027d0956218807703b6254a0ebc2fd13da0a6c13b83230236043c095811103760e4c26882af08ca03640fe81d70c2e27a436341fd818a02ba0ebc715026a1b2a0e4c19302c901661c98058832b0a2440d818b803219e20c4c2a104e505ce40e80190cf5050e41180190d0104c622683a481cb0f241c1405987aa2812011c14300460164098843101ca289409b8173099a09d4139810f02260c8c08b811f023a06ec2378475075a10340c88195031207244eb81fd0c6a23fc30085fb06c217f20b9c2fd09a612920a1c059004604c41448139803619e2098c0590236043c08881bb026209d41d48323089a111422c849f00b204c4139811b0536043c09b802301ca0bf418284e513da2632098c11b00b2043c09b82a70046039414486b080b3008c072843100b223bc303860911ca0a243b582a3053e205c18482c305b60b7c248847b08ee13bc09883c9075a1034203818b084d04c61d383a3023a114a02cc02301ca046c02c810f07620a24098893705421312098c11b021e0a2430a828d0e160a1c08881bb026204e44e983250286133444e81730f7e28441b04173858603ac16e817303ae12b20a1c32505fa0bfc52489ec80b3046c02c861b127e0de41448a13021e07e407580e704620e9c0eb81a502860ae4254402381ca008c131845f04aa125420184a584e60a84278449584aa27fa1dac3c9076a))) (q (q (ReplayFast.packedGroup 6 0x9fa248c395055a09fa135c26b04b111d610880d6877b0ef41e2815582aa0f42237c261046111b6128871a8827082c209846888cb06e404d445f82ba01c2225c34506960b52037c051009e055c03741d3811a022c0d9809c83a3070c0e387a28307074410a81d28303060c10d8180888b0a141d444218646271a20fc2e30589101e1008460880702f40338479091509c6138829b138e27b21ffc111074210ea1e5c32905890f1e0d3842687830e8407543bf806a030402843b586fa039a1d6c30505850e960c9840a8747116c20343878386044a1c2c28504610e0609b810e86f704640734377838605921b0c3c9074d0d661ee834100ee0b52197c15300e106fe00d81be8603006c33642ff93d61e2a179c25d04b10b9e00c868e85bb212400c86a285730c2416142b5823e0442159c84b004a24c2068c34100ee0342158c1e703990a9e11489f4854b035403042a3883a0e12150c19102c1098e08f810e84a30a34144871883fb0b7c3e541f9851a0a2438541bf804a19720dec02510a5067600d865c832b0ca44e74173913e01cc3e0414386460b12098c68b003220c2082c2e509a902be08f804680930b0c12e82fd04b1008e0a18049020a008c1ee80af026209cc13a82a10646241c26a82d902e60b52098c143026105ce03b81fc828701240828023015e050c087817304e609d4150832311ce0a9c03b81bd03f105ce1cf83b7054205ca0a1c049020a02bc09b8612826302bc0ca412d85fa1032082c02307ba02bc0248131025a09cc13a829b0646041408981bb08de0eb40a182a501a20bf420681971201050e51888e4820b09d41918137020a098c472412d82620124057828911ca04dc089810f022e04741cf83b705360a8c09689ed10360bf40cb81be825b0a243078611049604b2098c049015e06740988273076a0a6c24081428263008c057813104a20a9603b802503f1094601180f785d603da098c049033a043c1cf83b7054a008c0578765020a04c20cec04900460f74057813702761d94082813104ea0c8c11d4131851a1be406d836705d60672096c25704a2097420f837e804702bc01188eb015e008c25840af809202bc08d810f07620a2409b80b5864a20ba057c1310092046c0878137022202d409680ae854f0f7411dc2eb05a902be08d810f02360ec41468285027604dc05783dd06e608ec150827706460b5406882f305e20bf42518005003a0ae211dc70d00260ad2057c11b07620a34142813b026e046c1ac83dd128a0a8413b832305aa034417982f105fa02bc2518a0904760dea05ac1310092046c0878137022202d4096c077148e006406cc66903821a1a05ac11b021e0ec4146813707ba046c096837304ce036405a8013002a0bc4075871502ea1b4a096c11b025a282407b82f305e219144f88694825b03dc09682f10f8e27c44ad41318092046c0878137004604c4024811b021e0ec4144828d050a04dc01182e704a904e6144813884c70b5411cc2d909a907f640e81bd911a03b447c40f787ba03da06cc37304ce036412b419d87ba00140058249068a0b520cdc19d042e066a024c1bd005201220fcc7ff1386206205ac2d504820c8c4db4049837a02d402484f083b707044dc41bd816a0124309413984ea0c8c16a82d90469041603b8887102e238c076c193136502d651a80b500920414512813907ba0e4c51f8225060203b4139827505360c8c12b89ed04ba0bf450f84f3083a076c0de8239046e0dbc00582d483b7009436f41bd80260bac1248375028b009441340ed87ba0e4c51f828501da008412b82af05621b12076c3dd072628fc1808285143e09740a289ed05fa13cc20e80ed073e0e0c07e86850c4a0dd417883ca81db0e4c088810f037604ac268845907820f1c20680ed070505161c9829b04a609dc1918144820b008c485826d08620414139829b04ae099c0ed410580460a141468701002604141b98267048902d602488ef016a28d4472414780ea0bbc16a40b5804623ac1ee8393016a23b451f86f90026051c0de82730536095c4f6825d05fa13cc20e82eb053223c41ba8248837b0a141cf826304ba0dfc20e88f106ea0bc41244147804623ac1ee8393016a23b451f86f90026044426e81bb050a098c12e833305d2051447882fd04a604fe20e84f2825b0f7403a82f301ef0ccc16a40b586e6099c526800505d6091a024c4310236012414483a9074e08c411a80eb01ce077c1f384c2815f256c075816f125d012601180af01ee04fc08d8401028e044408781f9025a01240de80b50052263205ac11b022206ec15380b503fa0d041d1866c83fb0e4c1ee82fe816b046c0878135025604440dd83dd03fa0c8c1a08277053602d422c8465070e001c06a806107fd07f61ee83bf08b20dda0dec11b054e0f741b981bd070207f41428275074e0c8c1e38403046e0bc41c7838d050f06dc21541fd86e6092417982f10ca227c436141bd86e60f7411483930ed20dbc1428005048a0ccc16e4147804602bc07b813f07ba0de408d81fd127e18541c98111021e1da40dd812b03f20a1c159832f01a20efc22482fd08b21134203840d074a068c0a384a9037a24a2197c11b02220d0419742b380ee0cba0fec3dd02360dcc0fe82b302220d8416a832304ea0a14146871304910ad61b9824905e225220fec37307ba) (ReplayFast.packedGroup 6 0x1d5a33cc1010bfa252c4a18621003e1dc2326c07300ee1fbc310873c8c07221c03987aa820304044f586028c430d8c117c00709e9050e16182c505fa0c8c12c828104ba0a1411741018202050c30182890f5a01cc51388888287050c24c8602831b063445846038c06188408084948c43040400f8609804a0d8c00384f50ed9181e012889a8c0b007c3b64603820217e62fe85c9804a24aa20fc0250f79050e08081430512107c0398a27145a1b2220fc143020228b43b741438202107c08085f9092a040430185c90285180e1b18007003e13d43be45f986c6001c1b8897d003e13d43bd45c98556139e00f8620883f17f41b1841f12f20b7c08e8974892b006434f441f8bfa0dc44bb418d80e61f4a080c10113d60404144818d092a107c27384f3804a221a273c073094b00943d5441f8202107c24cc2890769063620f8101051228a42fe83b50319107e0808a2d004a040425284990512107a252c101145a009403987c709330dc423d4495865209c223dc0190d29107e51388a4831b1ec4039888c82030d8c003810105be063411a8285094a0c8c14085fd0092107c4dc81c3134106360c6810105be185c2fe87e500e623142ee82c2882f006435a43b3883a0c241d2418d82020b7c33c418780e61d82080c5fd020219ec0c38049121d061e35b810080930b8402486ac823b001c06f4101820204742e581c10b9223a208ec10106c6172c1d98303082e0704358816502c626bc08b811d031a061c30386090931105e47781c10b910ece2fe81c10b92239a072c10301c90406381810107660ede44780730f650ece1d98073141219c21d9ca090c9904062fe8365000e040420b888d08f6224c1e483b706460b1c17e830904b227b444b825d05360dfc1d9841b08b210521dbc3c906c60a0c14d82ab076e1d5220bc5fd06c6001c03987b10ba21edc19c83c906c60a0c14d82ab076e1ce2080c365082e040424a83c9004a1cfc19182c705fa0c2412c89ed04ba0a6c1bf83b30836116420a88aa892b11ec1b183b5050a125400f874088f70d8c181c0070ba104062fe80070c06181439f83230bf2232c1e484f305b60b1c1848303076a0a3c116847b01ca0dfc27381008bf30d8c00383b5050a09fc156801f0bf1105e19c873e8417105c105846a8e7f0d8c0038281050a0ed608d83b48e0717f41b180070e061cfc1b8875d119a007c27a87608ebb0dc42fe8363000e01cc3f584f3003e13d4275473f8bfa0d8c003873f1192007c27a875c8e7f17f41b1800700e61fa400f873f09eb125415584f48f1b25ec03a87d48f0b1e340398802835f06bc2174779908e01dc4014777908e01d43c6476f8fb20dc43ed46c991720dc445b41db83b6186a20fc17105c60d941b1841f0d9226e23b4c07710ad1d7e42b80750f1d1d463c5807310011d063a080730ebd1d0e3a1807500e6228a3a1c7c500ee1e8238cc7ff00ee2082385c91500ee223a381c70b00e61c0a266c4cd00ea01cc46944cd8fde01dc3d342778f2a01cc406424f865209dc12784cc8e2b1e4c03988088e271e2403a88208e1b0b7c1e541018202108a385c8d706e22352381c7f306e21fc237cc16f14711b7e014882c8c37206c26fc375104d11f61488230849b0b84119824d05850c5e195861a820f0c5c083847d09bd1116140844d088919263c780190c911b2e0b680e88d37006434d46c9837604be191812f07d91b0e08d89f68d73230c0e089728d6f05b451c46b1838204421dec36307790f0616f83c082870b7c0a145fd803a00a401386588bf317f42fc43b5876a08c21c1c9df070608c2356c2e1046502060ba82e501011a8e0ba8a388d03006435c43b5876a0e9a331c027003a198a33dc2e10cf1083610680d48287001c1b1814287070e7c1c14679800e13ca32ec21f04360492328c157024918fe0f581248c6b06d4217462f8366022a2f9c0c70115177e06380508bbb070404a81648b9f1de416f877c8b97070450944dd8b9e13742e580a50bbd137605384dc8b9f173c2f980a30bb918b60e089ba83130a240c443f585120fd2315c46308811896063808c878305bc1e046218c42006c01286308c431d2c00c86368c3f0d0c1a582808c37113c0e2843a8bf317e43b74619855227b230bc9fb05e51856012874c85e70bcc1194613804a20521e0c23507820fb2308c1c31425183e0e189ba8c030fac17e81850bff106c20b45fd8052009c3a545fb838a058a2fcc0250ea1174615485c784fe13d61a2828289e70d8c06f4089813a02220a1c143050513ae16f82e10e85037e162823506460a14140409781be025a261c0df098512e601b84b8894f0e4c4ee429f86ea0a7a1dfc011077d0e2e01b84a6835b06b404d433f84520cfa0dbc1b70715139610884688353087c10e817c812f0c840d4809689c30f741b744dd81421742269c0370501134608c80ea89930f6c18782d6898f0dc4214838c898b0c9c13a44c383520c844f7440786be101a25ec4e1084d12e614a801313ca0a0225bc34505d112b625687b905c22432256c2df05c61eba1dbc13b076d12ae09385508953004c51044a7852a09f2252c2e10589128e18789ec893f0e54141438f84ce0dcc1c74201817603342478484819f0d7c10080ce82530794229402b810200ac1194127824e0874094449786560b1224ac03b0556)) (q (ReplayFast.packedGroup 6 0x58c226843a876f1a7400c8842876b00a441f437f86562682181c0190d0d0b3630f83fc85971104224820903990ace2ee85f084e30c9c2768492845f0ca44a741a182ae18fa0bbc2e1023904ee11781a102760204006800b04e205dc27082cd05660b2c08d8111004a071c49a42cb876e20b2138c22f146a1ac20bbc1a10e0605da0d0c1a100ee08bc15e86068343068411786790ef108be09d86b702ed0686024817782ee068403a8007045e0af43bb801f0e760aac12b89ed04ba0b2c228422f82ee068415e83b4834305dc39b827107f208bc0058081001a0dbc0bb81a106060fec08e802106fd0fee117860487f30c0c0d08a2902ee1252181c1a1145205dc4168845027605dc1fd830307f10fee1ca83f990960ede08d8380876b28d43c6437f8122173c1ea877e858f071c5064271834228a40bb8271072e0b1c00c86a701230cac0e385f1012202a2163c397072a04ec0bb808110962144195845d038e125c2f8884d141a0bf41bf884f13da0fec424427182ee1ac20d0c1770caa12ea0bbc68302ee04ec2e58742830f0aac4f641778bc205dc012813b02ee28d438a811b0702126a0bbc3b50276001c0bb8a3509d60f040c3811c82ef04ec08d800b010200341da836f02ee001c1ea875103260c240b08167146a1b2415c83a504e20b6420d82c707f20c8c22241778bc2180c0d08a3502ee129400384f5003e0eda0d0c13b0b9604ec0058081001a0dbc1e983d9146a068408e800b010200341b783d3000e0b7c0c3c4f5030e007c33f41a184e2183c0d046038c061a0e09d85cb0cab28d432a813b02360e04012849a8cab009438a4603876a17862e5813a87f70da4263842904a6082e1058414876b04ec51a84eb072e184445680730f9d0dfe16c811b06d20f241da80eb045a059c1fd837e89d71f0c03988a0830f0b7c0c384ea898f10a426383918722056c1e743fb88360fea252c81300e61e6a1dbc74500e61d8a0a1c41b140504ee0a188e3102e180c0e0813b039223ca09dc14311c6180c0e08817010204ec1db809f001a002c200843d11ea060c195845d094a0dbc2f882fd13da0aac13c80d30bc21d92301c14302760124301406f869e01ba320c019107117ee00b865889771ef4039889a894b23cc1e988f0876f12ec2528a35076d0c5e1e98316897704ec514814311d1126e00385d105b5117616f849688a30e1413e443d872e277218bc42907f50c3632080730ca90b6e3cb8073101d09c646d80730fed068646b80730fe505de46c80730fe9050e2528271004a05dc0a1863282ef001c2e88824828712940128819027609c4125814310560cac18b81c5092e17ec50c85f1080a10f421d82db034211742288177061a12ec24d4143810200340058007072e0dbc1ea882705be050a138c4a50276009440f828904e20ca431944a5809204ee252813b104113ce14b833904f91296047813b82761c4c09d8075094904ee040813b09e60b3434188248d5b198400d8838859b003400582a9072a0b344f646838276006434144f38d5a13cc38c470b86ee2052279c6ad00ee13ca12cc01904b10b36166836e8df3070c456413b82761be234ac82d096b006c32d4259804a1a1a09dc00b001a020412c84e1096a04ea12cc6ad00ee0964303c6070ef1193632688010cd3006c32a464d804a133600c866884b31ab4385828900ee020438c8695099a064c5118161112a059c26a823107ae0b6412e864d07f6096444c841b05fa0e8a34ac30f0d291cfe00c80250d191cf641e86658036199239cc019004a1a5a356ca350d5a126447447378cf21dda216c3fd07ee06d42164703813e01ec03c45d1872a174225ac00b001a02041ed830f06de09644f6825d04f212d41674695935a0962080c30f0201113622686948df3206400c86768d63125442246ad946a23ea09dc6ad0d621c6409d86c983260dda358c1c1039226f440b44e1872e1382356c4cd093223ca34ac16707f91936011870b01da207a266c92100ee225a09dc89900ee248a040c5fd027602042668791108601cc13b88068c13219403a8790899b13342fe808102761adc42144cd8bfa020409d881c84ef172c40e413b8276020451a88450c421d34010882c8277193404084cd0c1204ec13b83710df219fe40880730f3104ee3268081099a18241b18007076a0a1414487150c420c0c13f829b0cfe01cc39b813b0f2d19fe3a3813b101d193604084cd0c1218ce3c480730ffd182635b8049099a020438c45f9861e0962266c4990b96020440b4499838205940798112883f172c40f413d827a278a040c0250101040608089ec810302042fe88e7146a007c04085fd0eca239c31088e8827704ec4f1408f803219fa040c499099a041404780750102107a266c01f099a020400c869f0c4218e2266c0810bf1040614d876a811f040433c80818932020403b862d003e182400c808f146a19c2047c6210c65020624c862d093218240408a3502021adc26640818932007c304810104da18843ad87730c9a023c04046098c5a17f400c866f020217f403b80730d6e1f9a24cc695146a182424c84948c131a5400f84990c111a5624c85f88cf70ccc17682ce8933172c24c4679804a24b224cc0250cf219ec45483710932229233dc10100ee25541b8849912a119e62fe867900ee227c4508621003e) (ReplayFast.packedGroup 6 0x2c16a8217043e067c0d881b3035605e40e780b3005a156428c85a50b3614b403e80450db2025e14486d6805b00140048051080a08bc01685210a5e147c28485250a4e11cc0a480f901f607dc0ec84c3032e025a016c071045e101401684fb0a02140c27b84f903c2011407c8098805b0d9c0028249082e08bc20280b7013a02e42c485170a8602940168622817301f4170850b01f218a205bc0410086154204ec6d90dba0cb43674067813a019c1a88355034102760f58087001600140c089db043e06cc2f9812280cf07ac043836d06ce0fdc0da817d00ce0c8c04e830d024d027604381eb06da0d9c1fb81b502fa00140058353013a022a033c067016e0d4c1a2852c816f07ac1b6808706ce0fdc0da817d024e031c05c406783d60db4043836707ee06d40be807b07be02dc03385b5068a0682033c0b7063207ac005800908fe122c24681270c7e11e427780b90432055c0a8815902520d1428285690b6210c403381cf00a6015405980d70a750c6601f812685d3035421d4087869e0d2c04381a1824e02e60028009009e06840284087869e0ba4290834d0abe0d2c2a8836b000a002402883430c3e002c1cd855b010e06040d483f3098e0bb41e7831905220a343ef89090172284c45e81bb01650c6618c828f0dfd0c662af839b0ab615641b6836b051209bc3918553064e0ee42208728851f0db41b5871b0c22284c39781bb0891021e1a782e90a420d342af81e508e20d0c2ac834b0aa20014004805106d6187c03d82f905ee0bbc043850d06420a3c2af839b0ab615641b6836b03f20a2413787270aa6113c1c087290e4a0ee4220428f8e5a1c84395860d051e0c6425f432186da0dac148828d12122644509844f037611244c942e9800a00241a7834b00a20d0c1b5861f02ce0ba40c082f705de047c005800902361c0437e87050dfe1bec38686ed081202ca174c2f903520fcc26383df069a0d2c0028009069e014426c81e109c216842dd8045073e16e41e8837905d2079c0be8217033e06cc0e6851b013e0c8405e84db084d0ba61a1834d0b6a0d2c2d082ed069e0dac004861f00160ba40598593082e029414486f289c30d2c1a6834f09b2078417c81a905da0fcc1ef836b000a002402883430c3e002c1d0839d0b36167c2ce83d106f213840f382e90166161c2028437014a048437b44e182fa085c0cf81b30a2a0c8425e8431086e073c2c344d98a620e8429444c786da00141b382f504920d441fb42b1829e02ec2a6809f040e0ac225dc49b0cee1a140b88642894b19c433e86bb0c5a1a7a24dc49b0d4a05d4323449b82de05b4329449791be070c45a4495872e0242169c34305a5124e19489be89230f74167445d82de114608180e8847f000c11f441b8022106a226c03b092110260dd8162847f08fc16a43d984ce10221dac3d9076911160e381c311110dfe22288c506fe2672222c445134a0cb4463444586520c9c468443d82a60f0a007c5110a26003a21dc5350a6e003a20fc2ed07f1106e01b82970bbd105e20b841b06520cac4c9441b932e0cb44c74417918622fc19388bc880b101444c8891064e223a202c91d065a0cac48a422f845e255c451832d129508be117832b064e2282117c22f11590fee227889483fb07f449d894105c61efa0fec3fb03fa1f121fdc2e505c225521fcc3d705a90ed61c9862a875b0b842aa430d818e0d5a183c183039e081c0564305881e0c4216dc4d9048d0ae62b58547073a15b2159c03509e50a7e1ee867a84ef089c21e425f8ed22012127c37107f509361eb829e831b08944d84189804a03b4058417780321a4208ec0190d1502c600c8696812b006434c4091807613d200ec01d012a04740bb809105c227ac1d6887081230204006800b0122129c04a80b1023a05dc126871503120b6a0bbc13b01620254202811d13d6218a08ec11d003b02c404a813b003a1012058c17702760254058884282ef02c404a86de816302540bb809101620e5c127841e816305dc12f85cb012a0244040800d00160634058882684bf172c04a80910102003400589dd10510636182860c82ef04ec13b8095804e05dc04a813b13d6105a0bbc13b04be10ea04ac09504be04ec0c6811d81220e5c0bb409581220e5c0bb8091072e097c09d8081023a0b7c15983d5012a0fe418481930c16072212fc0270122097c1cb813b003228a435a425f804e097c048813b0102003400582b905be02c44bc42b980160034040809113ba0ae409d83cb023a267a12fc5cb0276097c076891284bf02440408095801a002c4ee40918122025409d83b510d102560138307012304ec04a830d10860244170808113d621140bb8369072a0b0c17e83050466213c12e825f1092082c263841b142a2132186c30d049a0242186c0950276184440e4095804e025409d85c8812b02441708095058502462228091089a007600e830c889b009c222c13b0122101421dc0190cde01cc3254095812a0dda202c80700e61e421fcc8cf00e61fb2159c8cd00e61faa048c2b302760244434802701220c1e09d86808567009c1da809181220acc36f83070be10ace04882b3004e10ec0e2832b010210141fc883c85670cac4e482b2887700a404842b38cc6024609d82b30122210a1fcc3d307f20b12159c13b09320acc41843fb87a610a41fb43f985b2)))) (q (q (q (ReplayFast.packedGroup 6 0x10c409484ef091a0e742ce811f017e01ec0d483cf077604342b2405586da0dac22183a10b0e168c21a811f02b5014e016808b0172136405c81e70132073c1028209043200b4043808b06ae060c055809f06da0d9c04283f7036a05f403d80050012019c02881e101761214247810b074216f429e856d019e014c02a806d0a0d042e2d185390aca033c029805500da140205cc1e70132073c1018209043207d4016808701160d5c0c180ab066a027c1b68367010a0fdc0da817d00f6019c2a8855f0a42152c2b0853303ca0d7c1cd82010ab6024c1e8855708520c4204cc1e700ce00b4043808b06ae02141ef8431087e0cec0e68219040e081404c855f0a4215842998547025213a44f0840707560ebc1e7855a8133047c0f3802d010e022c1ab833b039a081c10c81f5087e10c41b68367010a0fdc0da817d00f60f7c26c81e1017e121424689e109de026409485a081330e7c1d085b90b7a14f41e7835f07561182045c36d005a021c1b3808507ee06d4033816706d607b41a9834902fa030c063808b039a060c104844081170dac1b684490116065c2a6408b86da002c16a8367000a0924045855f021602e2045c36706da002c16a80050492022c04c80b881170dac004828106da002c16a855901d61012042c02d00ce021c1b6800b00120dac0c0808b03da0d4c1a480c3018e02140bf82d50502085c0cf81b50362073422481230abe156428685550a9a157429f822f080a10dc18f81dd07c203ec25e412386d60db4224800b05aa0d9c0028249032e02e404c810b86d6002414085b50242101205cc36b00120a040ad80b90b4216d4202841705120a3a05cc3a1086e166a04cc36b00120a0409083a1080a166a045c181005a019c043836d001600141b5808b036605fc10e81e70132112422183450172157c2d08593073e16e41e783bb021a15b205cc00500ce0dac04381810016022c0d9817f03ce0db4016809908920d1419d80b903aa085403d810b09de123423f80bb0282011409185868283153405080d50a65042e1b58067005a021c0c080050016022c0d9817f03ce0db404c8449068a110c21880b9043a04a40a085510aaa0e6c1f0855b0aba042c1e7414187420e742cc859d07c20f3c2cf810b88c610aa04cc0b90132021c0c080050016022c0d9817f03ce075410e807b005a019c1b3810b13ca12a42da85590b1a01c42828041141612340ad84ef029d042e05c8099010e0604002800b011606cc0bf81e7042a00b4033800902160d142da80b30ab2163406a853b01420502085c08703020014005808b036605fc0f3802d00ce0024028810b032e047c0bcc17902b5065e2c983a10b0d05e608d81c30df5053e227814e82b7046c383414f88a6070c38e410b80ce00b4002800900a202e404381810016022c0d9817f03aa087403d85510abe15541cd855b07a20f3c1bc814b017e122423b814f045a153c08583890a7e157418e83e1078d053e393844f0e51052e2a8804305220a3427d806d089a264c4b486111211048e05080d50a7102e604c802d00ce1484296834509b10276052812305be125a04cc0090016021c0c08005011606cc0bf81e7064602cc1b5836d005a11241ab821500ce026404e80b90aaa16ac2c480a5086e035a05cc1b308560dac0bf81e706da00b41918449010e002c16a80670172157c2c980a5092e035c15f84390b5e103c2de40b9836618d41b5817f03ce0db401683230892021c005821500ce001400480b90a9a050405182e88283035c08d83fa81730db4005832305aa00140528123086e125c45682df11860f6414980a780520dfa04ec00900160c8c059836b06da112429085310a4e10dc05380d68133002400580870302001404581b302fe079c19180b300f600b404c809d0a5e14c41f0852a813b021c01681e7013a0dac1b683230892002c16a81d5043a085403380dd014a053c244848d08ee02e42af85bb0b5611cc18e80d7087216f42348401092e0afc2d784130b0a068c0fb8213084a052c1bc83d10b71035e08d8898817310dc44c811b0aaa0f842ae409d8b2616441f085888133002400580870302001404581b302fe079c19180b306d60db4016844906ae075410e821500ce026414b80b9024615342c985910b1211c418e80d70b2a10cc04e40d780120dac191828308d60ab41dc806d01ae163c27f8535057601042654123814a23840e188b881730dac1b68323089214842988527086e027649281210e690266004800b064602cc1b5836d08920b5420280990172002c002800901460294174409991ae237419388e0805b021c005800503de0d5401681810c5e05fa016c34706d600241a8828106da021c00582d506aa07bc033816707be0fc422a802d02fa01ec04c8123013a02b410380b2813b060c202809d045d048e1b6808700160d1c16a835108aa019c0f7835507be0fc4016817d00f602641b580090502073c059822f080a059c04ec09d0173046c29040a7814e035428e409d823615542ae854d063a053c244847701d2069c07d8426813315642d985a50b3614b40f0831d008a037405f8489091a11dc04e81cf0132163204ec47303ea086408585450292069c10940998442050404c81a70a8a056c1cf85b0813311cc109842303ee10040cc8582805b0014004805106d60a041b3824906da) (ReplayFast.packedGroup 6 0x15e40598449014a10dc45d4085800a0d9c05080850176046c255825104920bd417b871d02ea1b5205dc121051a12aa042c0a106da002c002800906d6031c04280bb00f605d416c8343069e01440278157024a07a40598449019a0bd4176836d06d6112406784d5115d033e05c83cb130d033604e898b01730cb405c40c7800a00241aa8051009e07cc32840bb81420d9c0028249001e0db4005808507fa05d44b782890b320b8403f89850a520d2416a40a1801e0db40058367050a112c1a88353069602141fe8175130a046c04581270532279c4b7408b8aaa01fc2904067810a05d4007836d00160d9c033834b08960ff44c2897f02360a4c14b896f024e0eb2033c08502ea003c1b6800b000a0d9c004836b01160284027805102ae04940f4806707fa0bb4166834312f61124059898111660cac05cc1c70b19019e0ba807b06ce00241b5897f0c3e272c056828112de262c1988339130a027417080668143003c1b6836706d60d3c1a483fd09a625fa045c08502ea003c1b6836700120dac04583fd05ea0b344b4871b02360a44255408b800a0d9c004836b12fe1c7408d861f09560924148896e810b003c005800506ce00241b5808b010a023406383530692049c1248281014209444b482910e35028608d8550810b003c1b6836701160ff43ed811b0142113c1f380850aaa049c25487d1015a1f5405d8289068a1662056c00906d60a5c19b82808143003c1b6836707fa1f6c00585ab0abe049c25487d105be1f5c22582d50b420cc414487d4811700241b582d90c3e0d0c050808b0faa13543e882eb01721f5c22783270b69022e2188343069e0d2c1b580090c3e002c17c82f705de02b422785a10b6a03344bd811b0656157c459808b01650336144832712d502b64b7897f130a0a24193859a814302841a1836d06d602ec17c80ad131502ee1b6836b0fba02b608d80ac81730bd417b87da81430d0c1b5836d07be046c05080ad010902861a1836b0012187c16c82f702360db41b580a1130202b624384488143046c26a892912e60e04011896d076a25c204ec7a902da22e2049c57906da002c004836b0ae21124059809d082d022e0f48052810f056409240858fba05bc3fe406d83a21634196832b0fdd019e0e3858880ab001400481e9024e19440274053801600241834043801e0db41b383fd000a09241ab833503f900b6181882c801f003c08d8052801f024c036805500860dac042800f096e079c1b6802d010e0d9c1fb81b5068a110410482210116019c00280090df60134034815d02a61d9c09a82b88127059c021836b010a003c20484b680db010c1b58085001e12dc0dd816702c6238a02ac11f00a5003e029811f0012002c0458043068a0154059836d089600b40438367010a0fdc00785310b56164c2da80a5092e01b415f84390b5e0c142de400f8116010c1a28055010e024c00785890b4a029421b806c81270024005808b00860d1402a80b300a60db422585270a5a02e414b80ce80db0024005808b00860d1402a80b301ae014a007c05303c6010c1a2836d005a021c1b3808507ee06d400780ad00da05f410a80bb086e10d429d85b703f6028423480bd081e104424285ad0b06123c1ae8093019902ee1b6802d010e0d9c04283f7036a003c056806d02fa085402981e30116010c1a280550b1a14d4219835b0146165405e8469090a100420784110982162c2c082bf01260c54185406d8012002c0458043068a0154059805306da112c016808706ce02141fb81b500ce05ec1ce80bb0b1a14d4051806d0836033e08d8404817700140048437086a16c429d85b7014201b4026815d0442083c0868568815b003c004800b0116010c1a280550166014c1b6802d010e0d9c04283f7036a02b40bd839d019e10dc21a85b1017616da067c0090016022c021834500aa02cc1b6802d010e0d9c04283f7036a16342c784330b2a02ee23a84e50422093c110846b02aa05741dc805e815b0024005808b00860d1402a80b306da00b40438367010a0fdc0da817d042a0352007c05303c6022c021834500aa0db4016808706ce02141fb81b507be04a4277848d017a02fc03d807d001e026c28c400f8016001400480a508ca003a029c043068a022c01680670abe02b402940558016002402a40ad80ce00b42af808b0a42079402183450ab20db40438367010a0fdc0da83df001600241b58431096e110409481e7041213bc0be81cd091a01ec15880ac80a7002c00480530a9a01560f3830680a71564290800b001206ec05284370166184c4564043811600b40338087000a0d9c004824906ae014402980550aa2157c290854d0176010c27d80cf0736156c0ae814b079d033e19b833b05220a344b481c1117902ee033802d00aa157c045852103ca014c2a680870aaa15441b38005001201441ab824906da02141fb83df017610c409484ef091a02fc03d807d08ca143205dc1e50172027c19c80bd091a13bc22981c308d902e605c871f03821bda05cc1c703861bba02ac05306ce019c01680050012022c028808706ae092402a85310b42164c02280ab06720cdc03681c702b502ae08d80998dfa0a2437f406d82361bb202ac05500a60e8404580050012019c028811f02f2161a02ac0530742161c0458529005a02141ef80050012019c028805503c6)) (q (ReplayFast.packedGroup 6 0x10ac2aa83b5079e02961ce85a68143003c002800b00fa0234021808506da0d9c1fe807f0952025c03683230142162405280a711fa272447b40a782e207043cf40a5808602140078005001601f4046836d06ce0ff403f84a9012e02842c483450b3201b419d8339014a05c40e187ba814b23ec14488f681430014004807f00fa0d1402a8050813b01b402188e302e21eaa042c06d00860db400582d5066a0ccc0c180930b260f9c2c4407f801e0014005807d011a01fc0078005001601f40468085024e047c2aa407f80da010c1f3853100fe049c050855e811716d41f385a480fb0db4007836707fa01b4021800b000a00241b583530692092414082d500fa242c47b890d121205c43d7808b01861bf4249888a81331c14042c06d00861b440b886fa80fb0db4005834905aa0dac004835305020d9c0028249001e0ff4036804300fa23ec48d891502e20b7c3d9859901160a4404c407d86da002c1a482d506ce00141a98249001e0ff40368043051216842cd859907ce025c48f80c306522252036c06d0086003c1b6800b000a0d9c004836b06a20d1c1a6835504920a042bc82d50aee023404b845508ae101402980b280db010c007836d001600141b3800906d601b41fe857700fa0d4c1a48249050215e416a809701860324165840480fb003c036857706da0d9c1fe8043001600140468085013a01f44f28333012d01f60368085013a10c4007800500160234291857706da0d9c1fe857f00860b541ab80970532049c2a480a100fa143c021800f035a026c2b7819f037215f41f0831d090623c40c889028143047c368409d801e0014005808d0aee0db41b383fd0afe010c0c1809d05aa014c10d80a10f76249417189228143003c002800b011a148c2bb80430136143c03e844f0f710276021800506ce279419a8096810b003c002800b00da02342bb836d06ce0ff40218571010a279404b8333066a024e2228092812f12b4485891f05ca1ed2049c90503822262042c00f0ae2148c2bf804306da002c004836b0af202cc22480a5086e2262036c043001e0db4005800906d60d0c1a7806d0ae2028405984490382070c44c406d801e15fc007834f069615d402a83a10a91019e1b6800b00120dac05984490809010e007836d001600141b3800906d6019c03680850afe046c2a4812700860d0c1a5834f0c3e15e42ba804f0736055c2bd812507a207a42b880b3089207040e188db115a0a24461824505d6099c053404380da003c042811b0a92049c01f857f06da002c1b383fd0aee022c25480430aea0d14225835300960a5c0fe852309fa079404981e9024a08640a88159039a158c2bd809f026a100a021c36700da003c042811b0a92049c254808b0aee0db41fe803f0afe019c142839b0af605641e8812506f207540f881e90a4615c40e081c3017a122424684b309de04a41f0857d036e0e242a08573045a0c6c15b826501f2010c44e408580da003c002836700120dac1a88347069a031c2ba82810492049c2a48121015501b6033836d001601b41a8800f06ce0d2c1fe800506a602341a2811b02de002c00485cb013a121c059406d80ce05b40b7800f06da00141b38085018e025c036824907fa022c3f08289147a019c0b7836d018e003c1b383fd000a09240b6808b0fc20a24005835705aa166c06287f906520272036c097010a031c1b6800500120dac16c8343069e01440278157024a07a422484d50012002c1a78343016609b4033816d015a0bd417c82ed0fc601b43d240ad8012002c1a78343016609b4033816d02de02b417b82eb0ffa01b404e40ad933602e44604097810a031c033816d02de0db4005800500120dac04b8343069e187c028804f02ae04940f480b3089202b4004800b069e0d0c059836b0c3e0be417687a700da1fda056c5cb11ad025e04280c700ce05b40b7800f06da0d9c1b583fd01161fcc26983390b960272045c00f0016001431240858236019c0b6816f001e0db4005800506ce00241b581270956022c2af839b0ab6025c042824907fa02dc1488991015a1f8205bc00f00160014004836b0e5a1b6c056c28106920232042c4ab00120dac30f80ad04560a4404282f90e5902b6093834f0a420dac004861f015a02dc22f84fa815b1cb439082fb0db1025e093811b0956019c0b6808b0abe0e6c2ad816b02de003c05d8289012e0d0c1a785590a4209bc05f8553091a13bc0948431038610cc2a6856104120ee4235409786da00141b3824907fa1c9a045c00f001600141b3800906d60d1c1a683550502092404680850176025a042c6d905221f7a033c00f00160014004836b010a02b40338351068e0d341aa80c70502023409387d50236022a056c085001e0db4005800506ce02b41a8835306960ff42bb808d023615240938297053225a43ea82e512fd02b600780ad018e049c08d8548815b003c2ba808506da002c00283670afe0e6c1d0857b0a9205640938125043607c40f4852301420d0c4f283fd0aee023406687d50fa21f6c0568331089e0b7c4c340cd801e01f404d850e810b0214007811b0a9203341a2835106a6121c05040cd824e003c1b6800b000a0d9c2ba80c7051215fc1cd857b02b204940f881e901420d0c4f283fd0aee02343e8896f05c6113c4b5833312e502862b885230afe0db4005800906d6) (ReplayFast.packedGroup 6 0x17f440e863306e6208c0ca8817103e1884064829b027a1d22083c36502e20b8c5118601122d03ee04f802501f3006433a40a7889e176204fc09f014e17f41db409f81f2027c05380fb0cd601cc32340fb81f2029c04383750d461a9207cc09f014e03e400c878481f3046c053808706ea0dcc50489f11311035600b80d4813f046c04f80a7010e0dd407c86a513e2191a07cc019014e021c1b98a091091027e053808706e60b740538075010e03e406a8621013e0dd450484a5032a1a8207cc0a7010e0dcc00f88491412196a010c4e700421d2c00d86308043008400f85fa81bb009425a40d58c2a1db2053c0a701aa03740b780fb01d1029e06a862d014e01cc03d84cd0ea1037606e808706e605dc41b40dd804a021c1b9801b0cbd0356043837506e603544ad802510f90356043837501aa035e23d883a81ab03ec06a86cb010e0dd4012867e81ab03ec043837501aa009443b80750d961e6206ac025010e0dd42fe800710ce065443785d10c42032443f8753053604f2066c36506c604bc16240a7810e0dd435b87cb02de0dcc3e384510c890296058883c810f021c08480210149021e04380a5810202d2043c081022a029404380810d6e03e2052c0870102045c05280250c35029604080a5031e288c0b280dd0382048a052c25f03820332043c087010217f40de4087814a065404380a701f60354040830081ab01cc06e86cb020d029e04380a701aa042c040807301ae201206ac0d506e2020406b885c814f065405240878252009404083651082201430d807301ba029c5118171010e0b0c0c283eb10be0bf42ff4129814a02042fe8025032a214a052c081025218840528854825302042fe8853004a24da091c07300ea22fa084c0810e9e020408441078102041c420411781020456012884082171a8c06e4109803218ea06bc0d7020f020434d40f9804a1d7a06ec0810c91035e06a80dd01ae01dc1b88081003203e433640dd81ba063c040832481bb03541b8808101ae03743b9899481bb020406a80d701ba01cc1b8877312321f8206ec01901b903e631686b281bb0374040801f0c75037606e80810c4219b40ca86aa81bb02042fe86a881af02040c540d58102216400c86ae819f007c3c040cd908226e43af40c986c6001c2e340c787220e32026c2f1009901561ee805480ff0dcc03f40c586e20c5a046c3db0119030e001809a817b046c05e40bf804620ca05ec11f0d8902ee00182da817300ec2e840b7851a0d82056c37d020d026e133809a80bb0174106805e8157209c40c81710f11029e17182df0f1d002605380090d25029e07c80fb0d810296012893881430d0c13d4097889e025a04ec00706ca0cc416a409b86e60b6a04cc37505e20f5c120823f048d025e06585e281270f7411489d4811b000c033c30f00cd022e13385f8810f05c4150407f84ce01fa042c119021d01fe00a82f7048d01f6438830f10c501b61b2806785a60b5a02ac33d05a9014e1e289ed08b204b2026c37507ae0fba025c2eb009a012c129805307de0f6c189405385d6012c026825306e609a2026c2430482000c1b282d480970b3c168836503ad01161b989c5050e0e3a021c15d087900fe08d811f0dd900c61de8248801f047c1f484370221002e4e58343071500264ac810311dd00160228005001600fc1b58009001e187c1a5806d0086047c018855105ee0a340264045801e001417a8031801600fc1b58009001e187c1a58043023e1544148828d121100161b5800f0696002c01f800500120d3c028861f05b2010c37f803109aa1bf2018c0050012003c1a5834f001600fc028804305ea0bdc04c400b801e0d0c0188045009602e4005800f0686107c177836b0012187c0368043009b23ec3d981711235012e005800f068600c420f82ef06da0dac1a6844900da010c48287bb02e22492022c00b001e0d0c018841f05de00241a780b300da010c444889502e21e7a01fc00f069e0d2c02a403186d60024007861f069e0d341a1804306da002c059844900ce024c2c6400f8086003c1b6800b000a0d9c0188351068e0d5412482d5011a00fc04b80450aaa031c093404580620d440218367000a0924007800b06aa02341b6834705aa00fc04b85990a56002408a804500a2026201fc36d001600c41a382d506d600241a8828106ce001412483550086115422b80c700a6049c05984050a5a166c2ac8045015500c6007836d06ce0ff40218031028a23c2018c00f000a002c03e808d06da0d9c1fe806d0086021403f84a9012e16ac050835701160a5c033804b00a607a42aa80a506da003c1b383fd00860214002800b00fa023403f84a9012e01b42d583e30b5202840458357052e019c0258053043610bc1bc81e90aaa077c295803f014e027c05e848902d206dc1c485430b2e06940a481090062026c28b404b80da010c042800f000a002c03e808d06da0d9c1fe807f0952025c2d581df0a5600fc053809f017a1234050808b06ae0a5c033809d07c616a406e847100120dac22081cb0096169c0db8543034a021c026855502ba045c1e78213077604cc2b3404b807e0e742aa804b024a140c0a88403026a159a053c043010a01f403680a1011601fc1ab829700ce003c002800b011a0db41b383fd0952025c2d583e30b520dac20284410412073410e821b03d2))) (q (q (ReplayFast.packedGroup 6 0x20ca022c021005a260c12e8071017e011407a803906b202cc16c81bb004a08cc4de885e81eb0114010825b05fa009433280ed832226f40e080f4808b00841c9825b05fa260c12e82af027e03b401c80b30376011209fc83d106e04fc41d40ed804203b4058410988ba1a5a076c00104b60bf40768023129903b60c98165142e070445440bf825a193405f8a1d021102fe01680010c9a070402280bf107901160e480b0805b011401684b504b2011602280ed028201dc0658155009a0544012815282a3009409b8150828303b450e864d0213009408440ed808a03b40aa804d0282056604a80b08283050441b415585d60d62076c04502b22004076804d107503b60e0815a81a3064c0768161115205c43d04045808a1a540128303008b034402286ac81ef270c407404581a21cf4010815501a2011409b8039003626bc1c381bb0cce02ce03b834106b20d3c059404582aa01dc068882f106e04b441d841d01ee20fc0e1804507460c8c17e82d105b20bca07bc35905b203dc40b415581a205544098499107905560aa89c30cd10556400882f038205540aec83b02b726ec40b415587ae0554053883281a3056c01280b1004200e40ae803f80ee03441a082fd032605940dd80b306aa00fa0acc159031222aa0aec025012b064c1bb809482b71ce40acc02501da13320aac3d7004200ec155809106c60cc4176827d06a210b20a9c87b10fe198422e882482a30e1c042c82b010a1baa02ac0550041053e4418a230f390156155809106d2015201fc193039200fc206414d842e11aa0a5c86f14461e4a0a4c13b10a9051e0e189ae807b00f402640b9873202e2080c1011081051604086e68283205c41d845d0cb103de0b78a2e80e301c403d80f6827b28d442040bb80f602ea056c14d015904e606180f6825f01dc0974135812a20fa022ca0d107901060228041079e087c2154133865a0b1a097c335047504b603b8335083d035606a8639003e196a094ca1d0247006c0128656822f065432641158c12030c3af813b0c1103c6078864e821b0a6c0ff407d84b601f4435410b8b961932050c3d5014103a6074816081e305b436580f102c103be08c80ee81d303c407440d387ba034a084c9c31051041e0148021143a0e5c04884f081f7004403740ef81ce03bc13140e584ba039207ac813101a285c40840d38666051a035c027113d012e18789ed066601ac02540578022034a002c00500ad01be002806e81b700144f940d3800a0632067c00504ed01660028058819b001415340cb800a1872063c005095d031600284e2817b001406d40b9800a0dba02ec239019900f6133837305e200f41a28240809b013402e40a9821a03d2053c13b0271028e16c80c481430014050405d80ba0d14126404d861e0bc4026406787b6019a050c3711401027640480190ce10266199841e812f070437c4093882a06bc20c4071800a024a035c3db09920b3c03d823701750196199849080bb0bc41eb82ce80af002c009806e80ab00ec198827d052e112c03b8030809b0dd41eb842d06a20d1c026404184ce0dcc063403f8376111a01ec267013100c602e8071065e086415240018002015415480b9006200fc24f803d0c320bf402b806500d617c4020406b803e1e0a032c8610be2201202bc2a9072a0a4c13d403f807e1862020c805003e1d6201fc421000100c600082a9006218641ca842104f500c6154803e800301542e8803d000200c4154825704ba00dc020847d00ad0106020823080af1ccc36186f480830a44380403f850a26d2018c2a9072a095c12e8331070a09ea000c03100ae00fc000833105520e5419f880500aa218408380b904f60fe4069818300822174227835306a2178c2e980a30bed015e154839500ae015413f803d006e00c443c86e51016047c4fb405780620a4c42b403f85520e5430c82c9069609ea018c031007e000617580010ba202741498248807f0aa41ca803f066209ea01fc29701720e54154833f01a60154083834506960fe41a8803f00831ae40e381c3115d00fe01f82b50e5100fe01f82b50d8d00fe0c182b50de2025c3934031817200c414980ce806301541548395017209fc13d803d064600c445f8781132e032c0e380a880630aa41ca827b00aa09fc30c834706860d24188803d0172034c01b800101f62794018806b06ea103c093803f0d7e18f433986290d7a032c08f80a6807f00fc3c3875b017a27da01fc1270082032c46f86f511ba00fc032844f0b89010605080570b8217942e685e90bce01041f08730814317542eb85d90b7e0f84032873080af0e7c1d085eb0b8617b402b81550bb501561ca82a9020e18640508055066e09ec1a883b50621041e00385d081430aa41ca834b0141000600085d081f70aa424040e184ce260a066c4cf0189032614483a8813f0cb4507406d80f601b2043c005094d01b6187806c81030a2c519406180720182037c22713f1002e03d8003000e0a544e5800b01c20aac037400b80f612e413c800a80f7021c1b9809f01f6208c07d809f103201ec04f80fb0e320204064407b819201ec07d809f010e0dd405580c9013e033407d809f09be021a066c16303760b8c517810707da03342278926810302040ed40c981f6027c2fe80070e2618cc40e80c9104a17440ca881e819303ec043809f0e26) (ReplayFast.packedGroup 6 0x4015401d8002032a009c0131145000e00180c880271c3c00887c4801b000405e400b800200e4062400380ba08d407583e701ad00060128013003a012c192803d00b6014402580570066000c0cd88f3002e010c000800b12c60f3438b812702360f2426882b502be17ba001c04b0006035c01a803300a2012c02b801300f6003430780550d32033c04380090e7d00d602580f90025000e025801301f20f4c03d800305ea092451d8034807b012c028805b0066009400983b301ae0184021803d06d2014a030c01300661004028804b002e03e202dc04b00ae05dc009403d80260094184803300f60b0c16c803c80a3012c028803311ce172c35b817280af0144009804b0006015c04d811c80af012c012801d064a004a019c04b0606004a012c013004a015c0098033004e001c473403380ae016c019801280b7015c03b80070026172c03540578026012c17340558032004a028c0270025012e01280138252004a00fc01f1059004e40b882d0b961adc3a84009808e004c08d824b053a0dec00480b700961a42023c687141224ba01fc007007d00b614d8047021e018c095802d0041013e32280190f1500ce0038032806b0d2c5254011818201cc01a83bf0022013a01ac07300a207ac0608011009e00d2028c0730182004432e8088809f0d2c0e94035824a030401a8011009e055c1df404b8032007a019c027125500b601c805e803f20c4016801f106e0b0440b402d905e20c40038835102e19640168833002e0a2408d846f106e01744e0883a805b1844025883e803f00840618481055620cc05e810d0dc1004e02c8057005a007c320805900ae00b400f80350026031404d80bb01ca006441b401f823600d40098659003e18dc0288055093603aa016c0210026001c01980c5005a0bdc03c405780b2015c112810b0042031c02d801b003220cc17f882e80b70aac1594057800e1a3c32c8689003a007c31b80570d6e191202cca4f0261015617a802c80a70244010400f851a003a014c029000e06fa007c00f04e9014611280da809b0e5c050404b892a008200ac1c305690016111801501b60012016c0130059011611581f88083048414880468063040c1308382800b0aac01d8005006100fe18889ec805b031403d84a88057004c0374017943a0294015801709020a6c011802d0036135c0204017805a005c0b686cb02c2040c2504017804600ac00b801b04e208943ba87cf002a036c08b4017802e00b6011801b04e21a62015ca1d016a006c112802b032a193430b82e1005a00fc519801905161b8201fc0c70f9e070c19383ff098900b611286450102031c313402b816a00b400d8225032a1934015803f03f228ca01fc0c700461f32016c0230d2d00ae0b682e10055006e003801b1042001c047801b807e011400d802c808b001c112868f01de18a406380f0807f001c08588eb000e12c2016c007003220d2003c021005a0c3c1ed825b000e061c01f4007805a0c3c010829f00ce02340668187000e0114045814900321292022c04b0059001e010802d061e061c1ed825b000e00fe112806d0171001e0948021005a0c3c04680cd0c9a019c03a8045053e022c03282d9057a092c0038051022a0134041803e80a30084016808d019a006433a80d91425001e010802d061e0234066864d00ce01d4022829f0302128c032834b069e0ccc003804f00a2016c034812503d2137425d8019009b00b4187808b053e019c03a82bd04960454055816d02010116010802d061e096c1ed804b04160114026826a80970c3c025826a808b024c0a6842e80871a3400c88328083006441f403f8dc61b3408286e8807b064c0b08143074900b60168695004a0c0c016c03d005a0104332402d805a008401f80e11306097401e804104b6064402182fd016604b404f840a8087089402c8a1d01a602ac0b04041804a00f60528021007e260c12e802d01c2015401e883301fe20ba01fc03f0082010c3324041807e00b402a819100860114029812d00820184436814710e501861128061026e216c43f8a230f2e031c0a2406186ee053c063808480a700fc021804508ce066c0c180f70322270c40a81c308b617d2022c0550322011409680d30046052a022c0550046270c04e4043804a00fe052802d007a20e401f883f0086070c096815c80870154419803f107e04cc400403f80aa20cc1ee8139014e20ba01ec02d012a008401e8039007d00f601e809901a6034201ec13902760c92016c021005a260c12e803d008620b44278849008a213415180fd0cb501160008845009a04f2021c259007b00b401082af008a00f404b80b100fa00e402988850386044c095806100be139402183d10785014e0c8802104b60bf44c182af081602fc097836900a604ac03840bf84ba027e1bb816110c2220c1f2823280fb008412d82fd00020af412580ed00fa22144098881038a027a058c025012f011401e8021005a096c17e898304ba00041578097016204fc4198369025e28d441740b18162064c205837712be10744b34097808a00f40168001012e02fc40088331076027c41f40bf817e25944ae810911e502fe04b81c8807b04b401e407180360e1c333403d805a01140008071007a008415e824b004a02cc03e885f110a0fd440940b38322270c3854071807a00040ac882f146a)) (q (ReplayFast.packedGroup 4 0x405a40038042293c014800d000a010c00f8003055e002403f8303005a1adc3694003949e00a40028043000e045c5278029000e000c00280430902002412b800d0446002c11e8087026a131400c802a800f001c5278029003624b2001c00300860016012800f0d6e00845278029000a125436980150269003e527802900420aac24080468007293c014811b002e24cc01181350222003c013801d0e11000600086b7009e00cc00080130782035c02c811b005e004431380310e2200d402180450006005a01ac0eb02ce00841558617014600fa019c10b0003046c00081350066009c088403380b200bc3848013002201243de400180b2004c00080d7145a010c1cb809101a9000602c802f0e12046c115800100860a24011803300ba24ca000c04d0001004e003802f125a001c009402f823e00d414880eb04620e9c07381a5015a00bc05740358522047c02c803500860ec424e4035804200ec15582630256017c031804080030004083803700720e5c05a80350f8e28243224039800e041c12a40138d6e172c009402d82320a342e58273005a1932014c1bf026100661258019003d009e0e181c71135001e0148027000e1a2c00c8038804f009c01cc5fd003e001c0ce403585c2037a019c68708de24ba015c28d0c4d000600080fa804b) (ReplayFast.packedGroup 1 0x180050002001c074800901c602a40b240098006000400280e901e6057c089400780022744001400581ba00060008003824603e440b40018006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17662 : (runProg 6 (evenMask 217) (s17662,get4 s17662 0) p17662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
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
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h82 h83 h85 h89 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s17662 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7294 u75 75) u83 83),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u32 Z1582 32),Z2999,(R Z6293 u82 82)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z7395 u75 75),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,Z1922,Z3433,(R (R Z6800 u68 68) u82 82)⟩,⟨⟨Z1004,(R (R Z7518 u82 82) u89 89),Z1004,Z1004⟩,Z2201,Z4014,(R Z6952 u82 82)⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R Z7711 u89 89),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4470,Z7130⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z7313 u75 75) u82 82),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3061,(R Z6714 u68 68)⟩,⟨⟨Z621,(R Z7415 u83 83),Z621,Z621⟩,Z1989,Z3596,(R (R Z6832 u68 68) u89 89)⟩,⟨⟨(R u54 Z1114 54),(R Z7550 u82 82),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u48 Z2261 48),Z4130,Z6993⟩,⟨⟨(R u32 Z1414 32),Z7775,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u54 Z2754 54),Z4614,(R Z7189 u83 83)⟩⟩,⟨⟨⟨Z261,(R (R Z7343 u75 75) u89 89),Z261,Z261⟩,Z1759,Z3152,(R (R Z6748 u68 68) u75 75)⟩,⟨⟨Z702,Z7450,Z702,Z702⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),Z3716,(R Z6870 u68 68)⟩,⟨⟨Z1201,(R Z7594 u83 83),Z1201,Z1201⟩,Z2340,Z4262,Z7049⟩,⟨(R u21 Z1483 21),(R Z2836 u115 115),Z4775,(R Z7218 u83 83)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z7361 u75 75),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1834,Z3235,(R (R Z6775 u68 68) u75 75)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7487,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2145,Z3859,(R (R Z6919 u75 75) u83 83)⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7627 u83 83),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 (R Z2471 u46 46) 48),Z4366,Z7079⟩,⟨(R u32 Z1533 32),Z2958,Z5263,Z7254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7299 u75 75),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1602 96),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R Z6351 u82 82) u83 83)⟩,⟨⟨Z506,(R (R Z7400 u82 82) u89 89),Z506,Z506⟩,(R u54 Z1930 54),Z3454,(R (R Z6808 u68 68) u83 83)⟩,⟨⟨Z1015,(R Z7523 u82 82),Z1015,Z1015⟩,Z2205,Z4050,(R (R Z6960 u83 83) u89 89)⟩,⟨⟨Z1369,(R Z7720 u89 89),Z1369,Z1369⟩,Z2671,Z4526,(R (R Z7174 u75 75) u82 82)⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R Z7318 u75 75) u82 82),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R u113 (R u65 Z1705 65) 113),Z3080,(R Z6724 u68 68)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z7420 u83 83),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,Z2015,Z3617,(R Z6839 u68 68)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z7578 u83 83) u89 89),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2313,Z4154,Z7000⟩,⟨⟨(R u32 Z1432 32),Z7827,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4662,Z7199⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R (R Z7347 u75 75) u89 89),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,Z1763,Z3156,(R Z6754 u68 68)⟩,⟨⟨(R u110 Z716 110),Z7455,(R u110 Z716 110),(R u110 Z716 110)⟩,Z2110,Z3741,Z6895⟩,⟨⟨(R u32 Z1212 32),(R Z7602 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 (R u110 Z2378 110) 112),Z4318,(R (R Z7054 u75 75) u82 82)⟩,⟨Z1489,(R u54 Z2841 54),Z4900,(R Z7223 u83 83)⟩⟩,⟨⟨⟨Z382,(R Z7369 u75 75),Z382,Z382⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z3260 u111 111) u128 128),(R (R Z6780 u68 68) u83 83)⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z7493 u82 82) u83 83),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,(R Z2162 u46 46),Z3873,(R Z6929 u75 75)⟩,⟨⟨Z1309,(R Z7689 u89 89),Z1309,Z1309⟩,(R u113 Z2515 113),Z4402,(R Z7085 u82 82)⟩,⟨(R u96 Z1547 96),(R (R (R Z2967 u50 50) u57 57) u186 186),Z5283,Z7259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z7304 u75 75),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1608 96),Z3032,(R Z6363 u82 82)⟩,⟨⟨(R u3 Z530 3),(R Z7404 u82 82),(R u3 Z530 3),(R u3 Z530 3)⟩,(R u54 Z1943 54),Z3510,(R (R Z6812 u68 68) u83 83)⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z7535 u82 82),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z4078,(R Z6965 u83 83)⟩,⟨⟨Z1375,Z7745,Z1375,Z1375⟩,(R Z2678 u115 115),Z4542,(R Z7179 u75 75)⟩⟩,⟨⟨⟨Z161,(R (R Z7323 u75 75) u83 83),Z161,Z161⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z3105,(R (R Z6732 u68 68) u75 75)⟩,⟨⟨Z668,(R Z7435 u89 89),Z668,Z668⟩,(R (R Z2027 u104 104) u111 111),Z3652,(R Z6844 u68 68)⟩,⟨⟨(R u21 Z1152 21),(R (R Z7584 u83 83) u89 89),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u110 Z2326 110),Z4182,Z7019⟩,⟨(R u96 Z1450 96),Z2797,Z4694,(R Z7206 u82 82)⟩⟩,⟨⟨⟨Z298,(R (R Z7352 u75 75) u89 89),Z298,Z298⟩,(R (R (R Z1786 u33 33) u51 51) u163 163),(R u54 Z3167 54),(R Z6760 u68 68)⟩,⟨⟨Z764,Z7460,Z764,Z764⟩,Z2131,Z3762,(R Z6903 u82 82)⟩,⟨⟨(R u96 Z1229 96),(R Z7612 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u110 Z2388 110) 112),Z4334,(R Z7059 u75 75)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R (R Z2892 u104 104) u118 118) u128 128),Z5122,(R Z7238 u89 89)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),(R Z7375 u75 75),(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,(R (R (R Z1892 u33 33) u53 53) u165 165),(R u48 (R u32 Z3280 32) 48),(R Z6785 u68 68)⟩,⟨⟨(R u3 Z944 3),(R (R Z7498 u82 82) u83 83),(R u3 Z944 3),(R u3 Z944 3)⟩,Z2170,Z3880,Z6936⟩,⟨⟨Z1317,(R Z7695 u89 89),Z1317,Z1317⟩,(R u113 Z2550 113),Z4426,(R Z7100 u83 83)⟩,⟨(R u96 Z1559 96),Z2985,Z5583,Z7266⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R (R (R Z7309 u75 75) u82 82) u89 89),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,(R u96 Z1645 96),(R Z3051 u115 115),(R Z6421 u83 83)⟩,⟨⟨Z591,(R Z7410 u82 82),Z591,Z591⟩,(R u110 Z1968 110),Z3564,(R (R Z6817 u68 68) u83 83)⟩,⟨⟨(R u21 Z1101 21),(R Z7542 u82 82),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u48 Z2249 48),Z4102,(R Z6982 u89 89)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z7755,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R (R Z2731 u85 85) u118 118),Z4594,(R Z7185 u75 75)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7328 u75 75) u83 83),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1750,Z3121,(R (R Z6737 u68 68) u89 89)⟩,⟨⟨Z676,(R Z7441 u89 89),Z676,Z676⟩,(R u48 Z2047 48),Z3684,(R Z6855 u68 68)⟩,⟨⟨(R u21 Z1163 21),(R Z7589 u83 83),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u110 Z2330 110),Z4218,(R Z7039 u82 82)⟩,⟨(R u96 Z1458 96),Z2821,Z4714,(R Z7212 u82 82)⟩⟩,⟨⟨⟨(R u3 Z319 3),(R Z7356 u75 75),(R u3 Z319 3),(R u3 Z319 3)⟩,(R (R Z1815 u67 67) u115 115),Z3211,(R (R (R Z6766 u68 68) u75 75) u83 83)⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),Z7466,(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,Z2136,Z3827,Z6909⟩,⟨⟨(R u96 Z1242 96),(R Z7619 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2402 48),Z4350,Z7072⟩,⟨(R u32 Z1521 32),(R u113 Z2930 113),Z5220,(R Z7242 u89 89)⟩⟩,⟨⟨⟨(R (R Z455 u75 75) u89 89),(R Z7382 u75 75),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,Z1911,Z3335,(R (R Z6796 u68 68) u82 82)⟩,⟨⟨Z992,(R (R Z7513 u82 82) u89 89),Z992,Z992⟩,(R u110 Z2181 110),Z3986,(R (R Z6946 u82 82) u83 83)⟩,⟨⟨Z1349,(R Z7702 u89 89),Z1349,Z1349⟩,Z2628,Z4450,(R Z7121 u89 89)⟩,⟨(R u32 Z1574 32),Z2995,(R (R Z5973 u68 68) u82 82),Z7275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7296 u75 75) u89 89),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1599 96),Z3005,Z6313⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z7396 u75 75),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,Z1923,Z3434,(R (R Z6802 u68 68) u82 82)⟩,⟨⟨Z1005,(R (R Z7519 u82 82) u89 89),Z1005,Z1005⟩,Z2202,Z4022,(R Z6955 u82 82)⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z7712 u89 89),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4494,Z7136⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R Z7314 u75 75) u82 82),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R u113 (R u65 Z1695 65) 113),Z3075,(R Z6716 u68 68)⟩,⟨⟨Z622,(R Z7416 u83 83),Z622,Z622⟩,Z1991,Z3614,(R (R Z6833 u68 68) u89 89)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7551 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2295,Z4138,Z6994⟩,⟨⟨(R u32 Z1420 32),Z7776,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4618,(R Z7191 u89 89)⟩⟩,⟨⟨⟨Z262,(R (R Z7344 u75 75) u89 89),Z262,Z262⟩,Z1760,Z3153,(R (R Z6750 u68 68) u82 82)⟩,⟨⟨(R u110 Z704 110),Z7452,(R u110 Z704 110),(R u110 Z704 110)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3722,(R Z6878 u68 68)⟩,⟨⟨(R u32 Z1206 32),(R Z7598 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 (R u110 Z2375 110) 112),Z4286,Z7050⟩,⟨(R u21 Z1484 21),(R Z2838 u115 115),Z4782,(R Z7219 u83 83)⟩⟩,⟨⟨⟨Z353,(R Z7362 u75 75),Z353,Z353⟩,Z1840,Z3248,(R (R Z6776 u68 68) u75 75)⟩,⟨⟨Z894,(R (R (R Z7490 u82 82) u83 83) u89 89),Z894,Z894⟩,Z2146,Z3860,(R Z6922 u75 75)⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7628 u83 83),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R u113 Z2507 113),Z4370,Z7080⟩,⟨(R u32 Z1534 32),Z2959,Z5266,Z7256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7300 u75 75),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1605 96),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z6357 u82 82) u89 89)⟩,⟨⟨Z507,(R Z7401 u82 82),Z507,Z507⟩,Z1931,Z3455,(R (R Z6809 u68 68) u83 83)⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R Z7524 u82 82),(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,Z2212,Z4058,(R Z6961 u83 83)⟩,⟨⟨Z1370,(R Z7731 u89 89),Z1370,Z1370⟩,Z2672,Z4530,(R (R Z7175 u75 75) u83 83)⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R Z7319 u75 75) u82 82),(R u3 Z150 3),(R u3 Z150 3)⟩,Z1712,(R (R Z3101 u108 108) u128 128),(R Z6727 u68 68)⟩,⟨⟨Z660,(R Z7421 u83 83),Z660,Z660⟩,Z2016,Z3618,(R Z6840 u68 68)⟩,⟨⟨Z1148,(R (R Z7579 u83 83) u89 89),Z1148,Z1148⟩,Z2314,Z4162,Z7009⟩,⟨⟨(R u96 Z1440 96),Z7837,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2787,Z4666,(R (R Z7202 u82 82) u83 83)⟩⟩,⟨⟨⟨Z289,(R (R Z7349 u75 75) u89 89),Z289,Z289⟩,Z1765,Z3157,(R Z6755 u68 68)⟩,⟨⟨Z735,Z7457,Z735,Z735⟩,Z2122,Z3759,Z6898⟩,⟨⟨(R u32 Z1216 32),(R Z7605 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 (R u110 Z2385 110) 112),Z4322,(R (R Z7055 u75 75) u83 83)⟩,⟨Z1502,Z2865,Z5060,(R Z7224 u83 83)⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z7370 u75 75),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z3261 u111 111) u128 128),(R (R Z6782 u68 68) u89 89)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z7494 u82 82) u83 83),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,(R u110 Z2167 110),Z3874,(R Z6931 u75 75)⟩,⟨⟨Z1312,(R Z7690 u89 89),Z1312,Z1312⟩,(R u113 Z2517 113),Z4406,(R Z7087 u82 82)⟩,⟨(R u96 Z1556 96),(R (R (R Z2970 u50 50) u57 57) u186 186),Z5290,Z7262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7305 u75 75),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1642 32),Z3044,(R (R Z6405 u83 83) u89 89)⟩,⟨⟨Z531,(R Z7407 u82 82),Z531,Z531⟩,(R u110 Z1955 110),Z3515,(R (R Z6814 u68 68) u83 83)⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z7537 u82 82),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R (R (R Z2240 u75 75) u108 108) u111 111),Z4080,(R Z6967 u83 83)⟩,⟨⟨Z1376,Z7747,Z1376,Z1376⟩,(R u113 Z2718 113),Z4546,(R Z7180 u75 75)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7324 u75 75) u83 83),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z3108,(R Z6733 u68 68)⟩,⟨⟨Z669,(R Z7436 u89 89),Z669,Z669⟩,(R u48 Z2032 48),Z3654,(R Z6845 u68 68)⟩,⟨⟨(R u21 Z1159 21),(R (R Z7586 u83 83) u89 89),(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u110 Z2327 110),Z4194,Z7021⟩,⟨(R u96 Z1451 96),(R (R (R Z2808 u51 51) u53 53) u183 183),Z4698,(R Z7207 u82 82)⟩⟩,⟨⟨⟨Z300,(R Z7353 u75 75),Z300,Z300⟩,Z1796,(R Z3181 u46 46),(R Z6761 u68 68)⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),Z7461,(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,Z2133,Z3763,(R Z6904 u83 83)⟩,⟨⟨(R u96 Z1235 96),(R Z7614 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 (R u110 Z2389 110) 112),Z4338,(R Z7065 u75 75)⟩,⟨(R (R Z1518 u85 85) u89 89),(R u113 Z2921 113),Z5146,(R Z7239 u89 89)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z7376 u75 75),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R u48 (R u32 Z3283 32) 48),(R Z6786 u68 68)⟩,⟨⟨(R u3 Z953 3),(R (R Z7499 u82 82) u83 83),(R u3 Z953 3),(R u3 Z953 3)⟩,Z2171,Z3881,Z6938⟩,⟨⟨Z1321,(R Z7696 u89 89),Z1321,Z1321⟩,(R u113 Z2551 113),Z4430,(R Z7104 u83 83)⟩,⟨(R u96 Z1560 96),Z2988,Z5603,Z7269⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R Z7310 u75 75) u82 82),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,(R u96 Z1648 96),Z3052,(R Z6433 u83 83)⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R (R Z7412 u83 83) u89 89),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,Z1977,Z3569,(R (R Z6829 u68 68) u89 89)⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),(R Z7543 u82 82),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,(R u48 Z2253 48),Z4114,(R Z6984 u89 89)⟩,⟨⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z7767,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,(R u54 Z2748 54),Z4602,(R Z7186 u75 75)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7329 u75 75) u83 83),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1752,(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6738 u68 68)⟩,⟨⟨(R Z694 u46 46),(R Z7443 u89 89),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u48 Z2050 48),Z3707,(R Z6860 u68 68)⟩,⟨⟨(R u21 Z1164 21),(R Z7590 u83 83),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u110 Z2331 110),Z4234,(R Z7042 u89 89)⟩,⟨Z1466,Z2822,Z4722,(R Z7214 u82 82)⟩⟩,⟨⟨⟨Z335,(R Z7358 u75 75),Z335,Z335⟩,(R (R Z1817 u67 67) u115 115),Z3222,(R (R (R Z6768 u68 68) u75 75) u89 89)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7467,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2138,Z3829,Z6914⟩,⟨⟨(R u96 Z1245 96),(R Z7620 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2405 48),Z4354,Z7075⟩,⟨(R u32 Z1522 32),(R u113 Z2933 113),Z5233,(R Z7245 u89 89)⟩⟩,⟨⟨⟨Z459,(R Z7384 u75 75),Z459,Z459⟩,Z1918,Z3337,(R (R Z6797 u68 68) u82 82)⟩,⟨⟨Z993,(R (R Z7514 u82 82) u89 89),Z993,Z993⟩,Z2182,Z3990,(R (R Z6948 u82 82) u89 89)⟩,⟨⟨Z1352,(R Z7705 u89 89),Z1352,Z1352⟩,Z2646,Z4454,(R Z7122 u89 89)⟩,⟨(R u32 Z1575 32),Z2996,(R Z6045 u82 82),Z7279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7297 u75 75),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z1600 96),Z3018,Z6315⟩,⟨⟨Z497,(R Z7397 u75 75),Z497,Z497⟩,Z1924,Z3451,(R (R Z6803 u68 68) u82 82)⟩,⟨⟨Z1009,(R (R Z7521 u82 82) u89 89),Z1009,Z1009⟩,Z2203,Z4030,(R Z6956 u82 82)⟩,⟨⟨Z1360,(R Z7715 u89 89),Z1360,Z1360⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4506,Z7152⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R Z7316 u75 75) u82 82),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,(R u113 (R u65 Z1701 65) 113),Z3077,(R (R Z6717 u68 68) u82 82)⟩,⟨⟨Z628,(R Z7417 u83 83),Z628,Z628⟩,Z1993,Z3615,(R (R Z6836 u68 68) u89 89)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7565 u82 82),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2306,Z4142,Z6997⟩,⟨⟨(R u32 Z1424 32),Z7781,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4654,Z7192⟩⟩,⟨⟨⟨Z267,(R (R Z7345 u75 75) u89 89),Z267,Z267⟩,Z1761,Z3154,(R (R Z6751 u68 68) u83 83)⟩,⟨⟨(R u110 Z706 110),Z7453,(R u110 Z706 110),(R u110 Z706 110)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3735,(R Z6887 u82 82)⟩,⟨⟨(R u32 Z1209 32),(R Z7599 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 (R u110 Z2376 110) 112),Z4294,Z7051⟩,⟨Z1485,(R Z2839 u115 115),Z4811,(R Z7220 u83 83)⟩⟩,⟨⟨⟨Z354,(R Z7363 u75 75),Z354,Z354⟩,Z1844,Z3252,(R (R Z6777 u68 68) u75 75)⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R (R Z7491 u82 82) u83 83),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,Z2156,Z3861,(R Z6925 u75 75)⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z7630 u83 83),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R u113 Z2508 113),Z4386,(R (R Z7082 u82 82) u83 83)⟩,⟨(R u32 Z1535 32),Z2962,Z5278,Z7257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7301 u75 75),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1606 96),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z6359 u82 82) u89 89)⟩,⟨⟨Z510,(R Z7402 u82 82),Z510,Z510⟩,(R u54 Z1934 54),Z3456,(R (R Z6810 u68 68) u83 83)⟩,⟨⟨(R u21 Z1044 21),(R Z7528 u82 82),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2214,Z4062,(R Z6962 u83 83)⟩,⟨⟨Z1372,Z7737,Z1372,Z1372⟩,(R Z2675 u115 115),Z4534,(R (R Z7177 u75 75) u89 89)⟩⟩,⟨⟨⟨Z158,(R (R (R Z7321 u75 75) u83 83) u89 89),Z158,Z158⟩,Z1723,(R (R Z3103 u108 108) u128 128),(R Z6728 u68 68)⟩,⟨⟨Z666,(R Z7422 u83 83),Z666,Z666⟩,Z2019,Z3619,(R Z6841 u68 68)⟩,⟨⟨(R u21 Z1149 21),(R (R Z7581 u83 83) u89 89),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2315,Z4170,Z7013⟩,⟨(R u96 Z1445 96),Z2795,Z4674,(R (R Z7204 u82 82) u89 89)⟩⟩,⟨⟨⟨Z294,(R (R Z7350 u75 75) u89 89),Z294,Z294⟩,(R u3 Z1774 3),Z3158,(R Z6756 u68 68)⟩,⟨⟨Z747,Z7458,Z747,Z747⟩,Z2125,Z3760,(R Z6901 u75 75)⟩,⟨⟨(R u32 Z1219 32),(R Z7606 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 (R u110 Z2386 110) 112),Z4326,(R (R Z7057 u75 75) u89 89)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z2887 u104 104) u118 118) u128 128),Z5064,(R Z7225 u83 83)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z7373 u75 75),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1871,(R (R Z3262 u111 111) u128 128),(R Z6783 u68 68)⟩,⟨⟨Z941,(R (R Z7495 u82 82) u83 83),Z941,Z941⟩,(R u110 Z2168 110),Z3875,(R Z6932 u82 82)⟩,⟨⟨Z1315,(R Z7693 u89 89),Z1315,Z1315⟩,(R u113 Z2519 113),Z4414,(R (R Z7096 u83 83) u89 89)⟩,⟨(R u96 Z1557 96),(R (R (R Z2971 u50 50) u57 57) u186 186),Z5308,Z7263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z7306 u75 75),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1643 96),(R Z3046 u115 115),(R Z6409 u83 83)⟩,⟨⟨(R u3 Z532 3),(R Z7408 u82 82),(R u3 Z532 3),(R u3 Z532 3)⟩,Z1957,Z3536,(R (R Z6815 u68 68) u83 83)⟩,⟨⟨Z1095,(R Z7539 u82 82),Z1095,Z1095⟩,(R u48 Z2243 48),Z4086,(R Z6968 u83 83)⟩,⟨⟨Z1378,Z7751,Z1378,Z1378⟩,(R u113 Z2719 113),Z4550,(R Z7182 u75 75)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7325 u75 75) u83 83),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z3109,(R (R Z6734 u68 68) u82 82)⟩,⟨⟨Z670,(R Z7437 u89 89),Z670,Z670⟩,(R u48 Z2039 48),Z3656,(R Z6848 u68 68)⟩,⟨⟨(R u21 Z1160 21),(R (R Z7587 u83 83) u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u110 Z2328 110),Z4210,Z7035⟩,⟨(R u96 Z1452 96),(R (R (R Z2809 u51 51) u53 53) u183 183),Z4702,(R Z7208 u82 82)⟩⟩,⟨⟨⟨Z308,(R Z7354 u75 75),Z308,Z308⟩,(R Z1812 u115 115),(R u110 Z3190 110),(R (R Z6764 u68 68) u75 75)⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),Z7462,(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,Z2134,Z3764,(R Z6906 u89 89)⟩,⟨⟨(R u96 Z1236 96),(R Z7615 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 (R u110 Z2390 110) 112),Z4342,(R Z7068 u82 82)⟩,⟨Z1519,(R u113 Z2924 113),Z5215,(R Z7240 u89 89)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z7377 u75 75),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R u48 (R u32 Z3284 32) 48),(R (R (R Z6793 u68 68) u82 82) u83 83)⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R Z7500 u82 82) u83 83),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,(R u110 Z2179 110),Z3882,Z6939⟩,⟨⟨Z1327,(R Z7697 u89 89),Z1327,Z1327⟩,(R u113 Z2556 113),Z4434,(R Z7106 u83 83)⟩,⟨Z1572,Z2989,Z5662,Z7270⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R Z7311 u75 75) u82 82),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,(R u96 Z1649 96),Z3054,(R Z6437 u83 83)⟩,⟨⟨(R (R (R (R Z616 u68 68) u75 75) u80 80) u108 108),(R Z7413 u83 83),(R (R (R (R Z616 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z616 u68 68) u75 75) u80 80) u108 108)⟩,Z1978,Z3589,(R (R Z6830 u68 68) u89 89)⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),(R Z7545 u82 82),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,(R u48 Z2254 48),Z4122,(R Z6989 u89 89)⟩,⟨⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z7769,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,(R u54 Z2749 54),Z4606,(R Z7187 u75 75)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7330 u75 75) u83 83),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1754,(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6741 u68 68)⟩,⟨⟨(R Z695 u46 46),Z7445,(R Z695 u46 46),(R Z695 u46 46)⟩,Z2083,Z3708,(R Z6866 u68 68)⟩,⟨⟨Z1167,(R Z7591 u83 83),Z1167,Z1167⟩,Z2338,Z4246,Z7046⟩,⟨(R u21 Z1471 21),(R Z2834 u115 115),Z4730,(R (R Z7216 u83 83) u89 89)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z7359 u75 75),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1818,Z3225,(R (R Z6770 u68 68) u75 75)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7471,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2140,Z3830,Z6916⟩,⟨⟨(R u96 Z1247 96),(R Z7621 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2408 48),Z4358,Z7076⟩,⟨(R u32 Z1523 32),(R u113 Z2936 113),Z5236,(R Z7247 u89 89)⟩⟩,⟨⟨⟨Z472,(R Z7385 u75 75),Z472,Z472⟩,Z1919,Z3339,(R (R Z6798 u68 68) u82 82)⟩,⟨⟨Z999,(R (R Z7515 u82 82) u89 89),Z999,Z999⟩,Z2189,Z3998,(R Z6949 u82 82)⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z7706 u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2647,Z4458,(R Z7125 u89 89)⟩,⟨(R u32 Z1576 32),Z2997,(R Z6177 u82 82),Z7291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z7298 u75 75),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1601 96),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z6349 u82 82) u83 83)⟩,⟨⟨Z501,(R (R Z7398 u82 82) u83 83),Z501,Z501⟩,(R u54 Z1927 54),Z3452,(R (R (R Z6807 u68 68) u83 83) u89 89)⟩,⟨⟨Z1014,(R Z7522 u82 82),Z1014,Z1014⟩,Z2204,Z4042,(R Z6958 u82 82)⟩,⟨⟨Z1363,(R Z7717 u89 89),Z1363,Z1363⟩,Z2666,Z4518,Z7157⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R (R Z7317 u75 75) u82 82),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,(R u113 (R u65 Z1704 65) 113),Z3078,(R (R Z6718 u68 68) u83 83)⟩,⟨⟨Z634,(R Z7419 u83 83),Z634,Z634⟩,Z2002,Z3616,(R (R Z6838 u68 68) u89 89)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z7566 u82 82),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2312,Z4146,Z6998⟩,⟨⟨(R u32 Z1431 32),Z7819,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4658,Z7194⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R (R Z7346 u75 75) u89 89),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,Z1762,Z3155,(R (R Z6753 u68 68) u89 89)⟩,⟨⟨(R u110 Z715 110),Z7454,(R u110 Z715 110),(R u110 Z715 110)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3737,Z6891⟩,⟨⟨(R u32 Z1210 32),(R Z7601 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 (R u110 Z2377 110) 112),Z4314,(R Z7053 u75 75)⟩,⟨(R u21 Z1486 21),Z2840,Z4825,(R Z7221 u83 83)⟩⟩,⟨⟨⟨Z377,(R Z7367 u75 75),Z377,Z377⟩,Z1847,(R (R Z3258 u111 111) u128 128),(R (R Z6778 u68 68) u75 75)⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R Z7492 u82 82) u83 83),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,(R Z2158 u46 46),Z3863,(R Z6928 u75 75)⟩,⟨⟨Z1307,(R Z7631 u83 83),Z1307,Z1307⟩,(R u113 Z2510 113),Z4394,(R (R Z7084 u82 82) u89 89)⟩,⟨(R u96 Z1546 96),Z2965,Z5282,Z7258⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z7303 u75 75),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R u96 Z1607 96),Z3031,(R Z6361 u82 82)⟩,⟨⟨(R u3 Z520 3),(R Z7403 u82 82),(R u3 Z520 3),(R u3 Z520 3)⟩,(R u54 Z1936 54),Z3460,(R (R Z6811 u68 68) u83 83)⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z7531 u82 82),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2229,Z4070,(R Z6964 u83 83)⟩,⟨⟨Z1374,Z7741,Z1374,Z1374⟩,(R Z2677 u115 115),Z4538,(R Z7178 u75 75)⟩⟩,⟨⟨⟨Z160,(R (R Z7322 u75 75) u83 83),Z160,Z160⟩,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z3104 u108 108) u128 128),(R Z6731 u68 68)⟩,⟨⟨Z667,(R Z7434 u89 89),Z667,Z667⟩,Z2022,Z3620,(R Z6842 u68 68)⟩,⟨⟨(R u21 Z1151 21),(R (R Z7582 u83 83) u89 89),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2318 u46 46),Z4178,Z7015⟩,⟨(R u96 Z1446 96),Z2796,Z4686,(R Z7205 u82 82)⟩⟩,⟨⟨⟨Z295,(R (R Z7351 u75 75) u89 89),Z295,Z295⟩,(R u3 Z1783 3),(R u54 Z3163 54),(R Z6757 u68 68)⟩,⟨⟨Z748,Z7459,Z748,Z748⟩,Z2130,Z3761,Z6902⟩,⟨⟨(R u32 Z1221 32),(R Z7611 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 (R u110 Z2387 110) 112),Z4330,(R Z7058 u75 75)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z2890 u104 104) u118 118) u128 128),Z5116,(R Z7226 u83 83)⟩⟩,⟨⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),(R Z7374 u75 75),(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,Z1873,(R u48 (R u32 Z3274 32) 48),(R Z6784 u68 68)⟩,⟨⟨(R u3 Z942 3),(R (R Z7497 u82 82) u83 83),(R u3 Z942 3),(R u3 Z942 3)⟩,(R u110 Z2169 110),Z3878,(R Z6935 u89 89)⟩,⟨⟨Z1316,(R Z7694 u89 89),Z1316,Z1316⟩,(R (R u113 Z2521 113) u115 115),Z4422,(R Z7098 u83 83)⟩,⟨(R u96 Z1558 96),Z2978,Z5450,Z7265⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R (R Z7307 u75 75) u82 82) u83 83),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,(R u96 Z1644 96),(R Z3049 u115 115),(R Z6413 u83 83)⟩,⟨⟨Z590,(R Z7409 u82 82),Z590,Z590⟩,(R u110 Z1959 110),Z3543,(R (R Z6816 u68 68) u83 83)⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R Z7540 u82 82),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,(R u48 Z2248 48),Z4094,(R Z6969 u83 83)⟩,⟨⟨Z1380,Z7753,Z1380,Z1380⟩,(R u113 Z2724 113),Z4562,(R Z7184 u75 75)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7326 u75 75) u83 83),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1749,Z3115,(R (R Z6735 u68 68) u83 83)⟩,⟨⟨Z671,(R Z7438 u89 89),Z671,Z671⟩,(R u48 Z2041 48),Z3680,(R Z6852 u68 68)⟩,⟨⟨(R u21 Z1161 21),(R Z7588 u83 83),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u110 Z2329 110),Z4212,(R Z7037 u75 75)⟩,⟨(R u96 Z1457 96),(R (R (R Z2810 u51 51) u53 53) u183 183),Z4706,(R Z7211 u82 82)⟩⟩,⟨⟨⟨Z310,(R Z7355 u75 75),Z310,Z310⟩,(R (R Z1814 u67 67) u115 115),(R u110 Z3203 110),(R (R (R Z6765 u68 68) u75 75) u82 82)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7465,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z2135,Z3826,Z6907⟩,⟨⟨(R u96 Z1241 96),(R Z7617 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u110 Z2399 110),Z4346,(R Z7069 u83 83)⟩,⟨(R u32 Z1520 32),(R u113 Z2927 113),Z5219,(R Z7241 u89 89)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z7380 u75 75),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3333,(R (R (R Z6795 u68 68) u82 82) u89 89)⟩,⟨⟨Z991,(R (R Z7512 u82 82) u89 89),Z991,Z991⟩,(R u110 Z2180 110),Z3974,Z6945⟩,⟨⟨Z1333,(R Z7699 u89 89),Z1333,Z1333⟩,(R (R Z2574 u82 82) u118 118),Z4442,(R Z7118 u89 89)⟩,⟨(R u32 Z1573 32),Z2993,Z5745,Z7271⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R Z7312 u75 75) u82 82),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,(R u96 Z1652 96),Z3060,Z6637⟩,⟨⟨Z618,(R Z7414 u83 83),Z618,Z618⟩,Z1980,Z3591,(R (R Z6831 u68 68) u89 89)⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z7549 u82 82),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,(R u48 Z2255 48),Z4126,(R Z6991 u89 89)⟩,⟨⟨Z1413,Z7774,Z1413,Z1413⟩,(R u54 Z2750 54),Z4610,(R Z7188 u82 82)⟩⟩,⟨⟨⟨Z247,(R (R Z7331 u75 75) u83 83),Z247,Z247⟩,Z1756,Z3147,(R Z6745 u68 68)⟩,⟨⟨(R Z697 u46 46),Z7446,(R Z697 u46 46),(R Z697 u46 46)⟩,Z2084,Z3710,(R Z6868 u68 68)⟩,⟨⟨Z1173,(R Z7593 u83 83),Z1173,Z1173⟩,Z2339,Z4254,Z7047⟩,⟨(R u21 Z1477 21),(R Z2835 u115 115),Z4769,(R Z7217 u83 83)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z7360 u75 75),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1821,Z3229,(R (R Z6773 u68 68) u75 75)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7473,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2144,Z3832,(R (R Z6918 u75 75) u82 82)⟩,⟨⟨Z1255,(R Z7622 u83 83),Z1255,Z1255⟩,(R u48 Z2411 48),Z4362,Z7078⟩,⟨(R u32 Z1532 32),Z2946,Z5242,Z7249⟩⟩,⟨⟨⟨Z478,(R Z7392 u75 75),Z478,Z478⟩,Z1920,Z3395,(R (R Z6799 u68 68) u82 82)⟩,⟨⟨Z1002,(R (R Z7516 u82 82) u89 89),Z1002,Z1002⟩,Z2192,Z4006,(R Z6951 u82 82)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7709 u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4462,(R Z7127 u89 89)⟩,⟨(R u32 Z1577 32),Z2998,(R Z6181 u83 83),(R (R Z7293 u75 75) u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17662 ok17662)
