import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s34443 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3211631) (lf 9224471005331995918372) (lf 1138821)) (node (lf 846773498580074636) (lf 6715398548333900709904) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 7527091336166825705524) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 1107960283043086344) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 25840603766799) (lf 734172511369134104) (lf 107759522054194) (lf 25840603766799)) (node (lf 11437512784544570728498) (lf 8855337958876459368472) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1540295950055702615) (lf 9150666037728258162766) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 113643749955258445145505848) (lf 693632411296284686) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416393353) (lf 1134999476013858856) (lf 12416393353) (lf 12416393353)) (node (lf 4228341815) (lf 9371927861033094037534) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 127550328414228) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 1107970178647539732) (lf 1056893) (lf 1056893))) (node (node (lf 160531650773029) (lf 1080973872671359048) (lf 160531650773029) (lf 160531650773029)) (node (lf 117661570236615) (lf 7379508371979579588652) (lf 117661570236615) (lf 117661570236615)) (node (lf 1908965) (lf 1157562558757945448) (lf 1908965) (lf 1908965)) (node (lf 3522871) (lf 9224110711864247484442) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188989886728896521) (lf 3162487) (lf 1098969576328544294) (lf 1188989886728896521)) (node (lf 3288719377) (lf 7527172381168909221904) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 7822338321638029361206) (lf 122609439694991) (lf 122609439694991)) (node (lf 8255348851) (lf 639588120282644492) (lf 8255348851) (lf 8255348851))) (node (node (lf 783713206245908618) (lf 1134996726496591896) (lf 1108013059601662002) (lf 783713206245908618)) (node (lf 3825541145) (lf 7895963154052764991516) (lf 3825541145) (lf 3825541145)) (node (lf 16577716439) (lf 630578723279699976) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979507) (lf 7453232281387094294542) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 120407194820747) (lf 900815593925050414) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325175) (lf 9150368779262130241576) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 882795695575695396) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 1044926379994693652) (lf 3326217) (lf 3326217))) (node (node (lf 161631833489447) (lf 1117009266760155220) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035271) (lf 8855355984270085161004) (lf 128107132035271) (lf 128107132035271)) (node (lf 1108013067185733798) (lf 639585917232857096) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3342661) (lf 909811792090644506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 13288128562) (lf 9597722763)) (node (lf 16174686377) (lf 7379400274593406222360) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 9371873833230728282170) (lf 7583965257) (lf 7583965257)) (node (lf 136905641205973) (lf 9076545758776975998988) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697059465) (lf 1116982328255512604) (lf 9076843028238220197958) (lf 114908697059465)) (node (lf 94905178124558541550665754) (lf 7600896313666168111132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 141296639574028) (lf 14564384921) (lf 14564384921)) (node (lf 1135045110511911098) (lf 909805195020877838) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 990879889489084556) (lf 963869287243235380) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1548465) (lf 7600959370658021179432) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 17248600134) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 7382384660) (lf 3375389) (lf 3375389))) (node (node (lf 89464347826477860678565896) (lf 6420151563962208682000) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 7600878309163263246382) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 1125974681820758024) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457357) (lf 9076545771971115532324) (lf 3457357) (lf 3457357)))) (node (node (node (lf 95117487743109) (lf 756694357259911184) (lf 13556891722) (lf 95117487743109)) (node (lf 64324987297813) (lf 7822194189957278826520) (lf 64324987297813) (lf 64324987297813)) (node (lf 1753300) (lf 9298239987019668127816) (lf 1753300) (lf 1753300)) (node (lf 140204444672231) (lf 693632409685622798) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 46731190542357) (lf 1116982328389730334) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 9372026939125384740892) (lf 4094074909) (lf 4094074909)) (node (lf 16846151899) (lf 1157533965415399438) (lf 16846151899) (lf 16846151899)) (node (lf 69827243729007) (lf 9224281842053018107918) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14966579343) (lf 1144014371850010678) (lf 14966579343) (lf 14966579343)) (node (lf 112713432342661) (lf 7896161319033439420456) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810649) (lf 107760797466692) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 1107996566926999572) (lf 3211559) (lf 3211559))) (node (node (lf 6789194545579406164104) (lf 7379454313390888255504) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 8855364992568851546158) (lf 1679437) (lf 1679437)) (node (lf 16175161517) (lf 7305658325498614562824) (lf 16175161517) (lf 16175161517)) (node (lf 3375457) (lf 1125990074983792676) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 9463472261) (lf 3375473) (lf 108862791794726) (lf 9463472261)) (node (lf 61026049777679) (lf 8855220860888101011472) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 7527172400960118521908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 891787500392595464) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1216014782356914191) (lf 783715955561054232) (lf 909835981346619442) (lf 1216014782356914191)) (node (lf 12819292327) (lf 8855364980474223640600) (lf 12819292327) (lf 12819292327)) (node (lf 1777879) (lf 9372062995410194464846) (lf 1777879) (lf 1777879)) (node (lf 136905775554745) (lf 6125057700878335901710) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 819749701120606252) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 6641602578033813061672) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 141303753916436) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 882795691481792532) (lf 2105597) (lf 2105597))) (node (node (lf 125905692598437) (lf 927853684363739212) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 7379517379178834346028) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 1157562559697469558) (lf 2007269) (lf 2007269)) (node (lf 3522875) (lf 9076545766473557393434) (lf 3522875) (lf 3522875)))) (node (node (node (lf 92919001325701) (lf 3309943) (lf 9076680881059448520742) (lf 92919001325701)) (node (lf 7583703085) (lf 9298059812248247402512) (lf 7583703085) (lf 7583703085)) (node (lf 936862535504150670) (lf 8855392018564662329398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8255332403) (lf 747674506507747340) (lf 8255332403) (lf 8255332403))) (node (node (lf 927837191354310794) (lf 774708756574732316) (lf 137447141654578) (lf 927837191354310794)) (node (lf 12416639145) (lf 6641602571436743295004) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 738665108095639560) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 9224119712466432475150) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981871590655615114) (lf 963865988708352046) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9371806279240076607646) (lf 7527082322370501181480) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604055) (lf 1157552658589745188) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 13153894420) (lf 3375377) (lf 3375377))) (node (node (lf 819750800968704162) (lf 1117010366271782998) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 128106595147913) (lf 8043735273822407524396) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 693629111150739464) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293511) (lf 1125984577425653786) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624270987) (lf 3506557) (lf 16375513138) (lf 13624270987)) (node (lf 3691421747) (lf 9297870665461944008728) (lf 3691421747) (lf 3691421747)) (node (lf 14027448521) (lf 9372080998813587701818) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982748852) (lf 9396142092) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 114910844559497) (lf 774708756708950046) (lf 9224480033421971603530) (lf 114910844559497)) (node (lf 104466222637210) (lf 9298059818845317169180) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885001) (lf 17248124940) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227619388) (lf 1107963581577969678) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1302559) (lf 1135006073083625524) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 9298059825442386935848) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 17248977012) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 891820483057057812) (lf 3490077) (lf 3490077))) (node (node (lf 128104447402149) (lf 7526956208386795044880) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246156383649867) (lf 9371765740242601426990) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8855486620552901755048) (lf 90169080578056) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375445) (lf 108862657576996) (lf 3375445) (lf 3375445)))) (node (node (node (lf 112711552868493) (lf 819744752043212816) (lf 15570157672) (lf 112711552868493)) (node (lf 134702591025317) (lf 7527055291976643887128) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045637) (lf 9371873843126332932172) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775440055) (lf 78068681179150) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14429708441) (lf 783718705078321192) (lf 14429708441) (lf 14429708441)) (node (lf 8389107741) (lf 7379454321087469649950) (lf 8389107741) (lf 8389107741)) (node (lf 16846119115) (lf 141296774529038) (lf 16846119115) (lf 16846119115)) (node (lf 115457138711704186634616894) (lf 1107963581578461198) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270365) (lf 954865386523361338) (lf 270365) (lf 270365)) (node (lf 1026932878649892996) (lf 9371900844932887904296) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2105561) (lf 1157536168196784198) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 135247849963540) (lf 3424553) (lf 3424553))) (node (node (lf 8560118009301034123400) (lf 7895963147455695224848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249052440094493458444) (lf 8855392014166615818286) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517037) (lf 9076545756577952743432) (lf 16980517037) (lf 16980517037)) (node (lf 3490145) (lf 8560181053094384680996) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 13221601413) (lf 3482023) (lf 134151559610406) (lf 13221601413)) (node (lf 104465417232550) (lf 7527082309176361648144) (lf 104465417232550) (lf 104465417232550)) (node (lf 61028197556239) (lf 9371846808334429126708) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323012656) (lf 9003056017858387312648) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113809185431691) (lf 900809545872900120) (lf 1107994367903711282) (lf 113809185431691)) (node (lf 1515577) (lf 9372026936926361485336) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 9372081013107238862932) (lf 14967038151) (lf 14967038151)) (node (lf 136905641238713) (lf 8560027918612425900046) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50031738724379) (lf 927836092177694764) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 7895981175048344272936) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1157552657918656538) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 90167335747604) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 954876381639639118) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 7527172396562072010796) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 630578717978099720) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 111061009776666) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 909818391576526886) (lf 110511187435657)) (node (lf 11879702701) (lf 9371873810140984098832) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 9372026953419035902006) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 1044912086343385100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361898509) (lf 837759151358033948) (lf 1044942873072304196) (lf 44531361898509)) (node (lf 12416622745) (lf 8855220867485170778140) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 17248092168) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 111060204470286) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 15944730714125) (lf 1135002774548742190) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056817) (lf 7379517376979811090472) (lf 1056817) (lf 1056817)) (node (lf 8523603999) (lf 882796790993436705) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 901140) (lf 3490065) (lf 3490065))) (node (node (lf 1384489) (lf 1117024659922944112) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 9372080991117006307372) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 74770146295816) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490121) (lf 1107970178648227866) (lf 3490121) (lf 3490121)))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 127556503011396) (lf 24740957921293)) (node (lf 7717969971) (lf 7822176175558769311768) (lf 7717969971) (lf 7717969971)) (node (lf 16174948557) (lf 9150512912042392404040) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 891789696731332620) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 837759151492251678) (lf 9224480049914646020200) (lf 7674638256168252833928)) (node (lf 137451571470490) (lf 7822347314543632957468) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072629275) (lf 141296640311308) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599029) (lf 9002893891570336563214) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572614550798350) (lf 918834390481076278) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 7896125290236420390952) (lf 2105505) (lf 2105505)) (node (lf 778273) (lf 141303619682354) (lf 778273) (lf 778273)) (node (lf 3490079) (lf 1098986069003108372) (lf 3490079) (lf 3490079))) (node (node (lf 128105521160359) (lf 9371630615761105649680) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813212455051) (lf 7822320302841473335342) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925227) (lf 7453223270889304653832) (lf 1925227) (lf 1925227)) (node (lf 3490133) (lf 134151425392676) (lf 3490133) (lf 3490133)))) (node (node (node (lf 112711552966797) (lf 927831143100301328) (lf 16509747310) (lf 112711552966797)) (node (lf 134153036562613) (lf 7379508360984463310872) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726248130400518164) (lf 9371927886321861476428) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371723990) (lf 1044913185855012878) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14362591384) (lf 900812295390167080) (lf 14362591384) (lf 14362591384)) (node (lf 16980091067) (lf 9297915704756752678942) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 91270269943828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889919) (lf 738675003700232212) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1319069) (lf 1116994973108994106) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 9372062974519473537064) (lf 47834058006599) (lf 47834058006599)) (node (lf 23757471850) (lf 1157562556476244038) (lf 23757471850) (lf 23757471850)) (node (lf 3391789) (lf 1126035154961088532) (lf 3391789) (lf 3391789))) (node (node (lf 11068316686594672459788) (lf 6641602564839673528336) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082829) (lf 9371909855430677545006) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063198040268) (lf 9127706632) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3195235) (lf 909817292064899108) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 22541666230281) (lf 3195253) (lf 891803990382493734) (lf 22541666230281)) (node (lf 104465350049934) (lf 7379517363785671557136) (lf 104465350049934) (lf 104465350049934)) (node (lf 114912858300615) (lf 9371900851529957670964) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175145137) (lf 9224479997138087886856) (lf 16175145137) (lf 16175145137))) (node (node (lf 96217938911371) (lf 963859940656201752) (lf 1107996566926999602) (lf 96217938911371)) (node (lf 8120639543) (lf 9371657643955939688476) (lf 8120639543) (lf 8120639543)) (node (lf 1761479) (lf 9372063014101892137072) (lf 1761479) (lf 1761479)) (node (lf 9445854497302812229816) (lf 9224110705267177717774) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 1144008874291871788) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 7527055300772736909352) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 747687706754334756) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 91262820859924) (lf 3482023) (lf 3482023))) (node (node (lf 8412526040113556504708) (lf 1117005968225271886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 7600977387255553949740) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 5682236760618164142088) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 135250265948186) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900803498022609028) (lf 3187075) (lf 1098969576329035814) (lf 900803498022609028)) (node (lf 11879686313) (lf 9372026932528314974224) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 9371864826031473524794) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272185396) (lf 738667312084975628) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 82209907429036952849072136) (lf 954852741669879836) (lf 9224480030123436720196) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 7527082315773431414812) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 1157552656710696968) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663447770) (lf 135249460641806) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 85837127663781805736280076) (lf 900818892459933748) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 9297978760649094119464) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 409633) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 107756703334420) (lf 3424537) (lf 3424537))) (node (node (lf 26940786647049) (lf 1144052854756982908) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 7822230230848925761582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 1044909887320129544) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244363) (lf 7231871364596804927524) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1207006484530069517) (lf 3539327) (lf 137452107808836) (lf 1207006484530069517)) (node (lf 29140480991253) (lf 9371702677753190219800) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 9150539933640156676168) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 891789699415851020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3556974613) (lf 954852741804097566) (lf 3556974613) (lf 3556974613)) (node (lf 4094124077) (lf 9298113862040845713436) (lf 4094124077) (lf 4094124077)) (node (lf 16846135515) (lf 1157509776159227918) (lf 16846135515) (lf 16846135515)) (node (lf 16980549853) (lf 891790798927478798) (lf 16980549853) (lf 16980549853))) (node (node (lf 14966579355) (lf 981884785264377910) (lf 14966579355) (lf 14966579355)) (node (lf 178125984563269) (lf 8855364989270316662824) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827037) (lf 1157533969039278148) (lf 1827037) (lf 1827037)) (node (lf 3260709) (lf 108859033698324) (lf 3260709) (lf 3260709))) (node (node (lf 128105521160357) (lf 9297861653864642740240) (lf 128105521160357) (lf 128105521160357)) (node (lf 981897982156300426) (lf 9371846805035894243374) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056427) (lf 9076536749378697986056) (lf 2056427) (lf 2056427)) (node (lf 3359067) (lf 909817289648783396) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7527046286980976582794) (lf 1080953530431176720) (lf 137455463252086) (lf 7527046286980976582794)) (node (lf 1499191) (lf 9371765728147973521432) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 8855392031758801862734) (lf 16443482325) (lf 16443482325)) (node (lf 1144050110474928310) (lf 1125977980355641358) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1253401) (lf 963862690173468712) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 8855337962174994251806) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 2105364) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118423230) (lf 891797393312530452) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1368227) (lf 927851485340483656) (lf 1368227) (lf 1368227)) (node (lf 118211393167559) (lf 7822203208151649861676) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 1157560357721391178) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 7305649328194964455450) (lf 3424565) (lf 3424565))) (node (node (lf 11879686285) (lf 7822194185559232315408) (lf 11879686285) (lf 11879686285)) (node (lf 14832738507) (lf 9372026949020989390894) (lf 14832738507) (lf 14832738507)) (node (lf 1135035764260307116) (lf 909801896485994504) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 3342691) (lf 1044925280886259748) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 1335429) (lf 3244399) (lf 9224480012531250675748) (lf 1335429)) (node (lf 1433647) (lf 7379481334988652527632) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 7822239241346715402292) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574767) (lf 1125974681821003784) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43432789811215) (lf 734173610880778264) (lf 1098986069003108402) (lf 43432789811215)) (node (lf 11437512784544570728486) (lf 9298059816646293913624) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1540295949653041222) (lf 9298239990318203011150) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 113643749955257345633878072) (lf 7305604285601620901902) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14563877001) (lf 1144006675268616232) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 9298239963929923944478) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 141302814277652) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 747687700647411732) (lf 1056889) (lf 1056889))) (node (node (lf 160532187643941) (lf 1117002669690388552) (lf 160532187643941) (lf 160532187643941)) (node (lf 126457663258823) (lf 7527082324569524437036) (lf 126457663258823) (lf 126457663258823)) (node (lf 16443580645) (lf 141303619682414) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 91269800181786) (lf 3359035) (lf 3359035)))) (node (node (node (lf 84122371432581) (lf 3211639) (lf 1107976775717503014) (lf 84122371432581)) (node (lf 7583703087) (lf 7822320286348798918672) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 9371864823832450269238) (lf 122609439662223) (lf 122609439662223)) (node (lf 7852679219) (lf 9076437672385918910476) (lf 7852679219) (lf 7852679219))) (node (node (lf 927828394321764490) (lf 1144003925751349272) (lf 1126027458379579442) (lf 927828394321764490)) (node (lf 8120639529) (lf 9297915703657241051164) (lf 8120639529) (lf 8120639529)) (node (lf 16577650887) (lf 1157502079175065608) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979483) (lf 8560036925811680657422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073901723) (lf 918829992434565166) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 9297942731852075089960) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 891802890870751265) (lf 8523604059) (lf 8523604059)) (node (lf 3326221) (lf 91266847391764) (lf 3326221) (lf 3326221))) (node (node (lf 161631833538599) (lf 1135023665269669972) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614601) (lf 9371864818334892130348) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 7453124191697502322696) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 1044919782925025306) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10403029131) (lf 3416479) (lf 13556596786) (lf 10403029131)) (node (lf 16174686353) (lf 8855139800492854706200) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 9371927876426256826426) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 9224119711366920847372) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114910844559503) (lf 1134996726765027356) (lf 1044946171607187530) (lf 114910844559503)) (node (lf 11585104751533025091610) (lf 9371783744745506291740) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368585) (lf 738678858970333196) (lf 14564368585) (lf 14564368585)) (node (lf 1144052309766652090) (lf 1044913185855258638) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 990895282853224602) (lf 981883685752750132) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 7822320299542938452008) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 17248632906) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 134148203626516) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824421) (lf 6641512492847125954576) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081294923) (lf 7822239238048180518958) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 84671522357256) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490125) (lf 9224119724561060380708) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112709673787525) (lf 774708755769425936) (lf 134153975529546) (lf 112709673787525)) (node (lf 93091568025198314593337380) (lf 7895981166252251250712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1786068) (lf 9372026963314640552008) (lf 1786068) (lf 1786068)) (node (lf 140204444672215) (lf 738668406630416398) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46732801155093) (lf 1134996726899245086) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107765) (lf 9372062967922403770396) (lf 8389107765) (lf 8389107765)) (node (lf 14967070875) (lf 1157536164438687758) (lf 14967070875) (lf 14967070875)) (node (lf 69827243663423) (lf 1044913186258354190) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 122608365592719) (lf 900822190994817082) (lf 122608365592719) (lf 122608365592719)) (node (lf 117111478853765) (lf 8043735271623384268840) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810641) (lf 1157559257807093828) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 1126010965704917012) (lf 3227943) (lf 3227943))) (node (node (lf 8560118009301034123428) (lf 7527028265980833103888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 9150512897748741242926) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772262573) (lf 7453232278088559411208) (lf 15772262573) (lf 15772262573)) (node (lf 3408225) (lf 8560172045895129923620) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 11074084997) (lf 3408241) (lf 111061815083046) (lf 11074084997)) (node (lf 97318524477583) (lf 9371729694952907980816) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 7600959377255090946100) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 8560199052099731406856) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1216014783430656015) (lf 810737553325326360) (lf 1044943972181000242) (lf 1216014783430656015)) (node (lf 16577454263) (lf 9371873814539030609944) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415303) (lf 9372081009808703979598) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 90169483231246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2080612379) (lf 837764099630121004) (lf 2080612379) (lf 2080612379)) (node (lf 4228309023) (lf 7379472340983537303592) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1157516374034399258) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 891802890870751252) (lf 2105593) (lf 2105593))) (node (node (lf 99517145063557) (lf 1080976071694614604) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 7527091331768779194412) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876165) (lf 630578715964833800) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 10335174682) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370117) (lf 3375481) (lf 8560181054193896308774) (lf 110511187370117)) (node (lf 3288670225) (lf 9371846788543219826704) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728590) (lf 9298113876334496874550) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2007157) (lf 9395404812) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 783715955829489692) (lf 1108019656671526962) (lf 1187857)) (node (lf 12416639129) (lf 7379472334386467536924) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 738665114336788488) (lf 8120901719) (lf 8120901719)) (node (lf 114248139087094465260372026) (lf 9529868302) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 981886983952629915) (lf 981880387217866798) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516145) (lf 7822230227550390878248) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 1157559255659610148) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 13288128532) (lf 3408145) (lf 3408145))) (node (node (lf 1035923583082487970) (lf 1135024764781297750) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 128107132035269) (lf 9371900847131911159852) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 738665108095533064) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342663) (lf 891797395997245466) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624369291) (lf 3539325) (lf 16509747250) (lf 13624369291)) (node (lf 7717953587) (lf 6346436649659320827928) (lf 7717953587) (lf 7717953587)) (node (lf 16174948559) (lf 7822338331533634011208) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982617780) (lf 134149814779916) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674566190327676371080) (lf 783715955963707422) (lf 1099005860212752488) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 7822338307344378200092) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564270233) (lf 141296639819788) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 1125977980355887118) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551816850933027127310) (lf 1144013272338382900) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 2105529) (lf 9371846801737359360040) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 17248993398) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 909834881834975252) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824393) (lf 7600743184681767469072) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246157188956235) (lf 7600896323561772761134) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 9150634525732254580904) (lf 738665109035188232) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391829) (lf 111061680865316) (lf 3391829) (lf 3391829)))) (node (node (node (lf 95118293049477) (lf 837759150552727568) (lf 135255500439656) (lf 95118293049477)) (node (lf 134702859460773) (lf 7600842268271616311320) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 9298113888429124780108) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775308983) (lf 882783596853755918) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14429905049) (lf 810740302842593320) (lf 14429905049) (lf 14429905049)) (node (lf 12685107381) (lf 7527028273677414498334) (lf 12685107381) (lf 12685107381)) (node (lf 14698504347) (lf 1157559254183215118) (lf 14698504347) (lf 14698504347)) (node (lf 115457138711704186097745982) (lf 1125977980356378638) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270361) (lf 963872585778118714) (lf 270361) (lf 270361)) (node (lf 1026937276696404100) (lf 9371927866530652176424) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105553) (lf 1157552660871446598) (lf 2105553) (lf 2105553)) (node (lf 3457321) (lf 137447141654548) (lf 3457321) (lf 3457321))) (node (node (lf 8560118009301034107016) (lf 8855193839290336739344) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249052440094493409292) (lf 9298113871936450363438) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16174915757) (lf 9127215112) (lf 16174915757) (lf 16174915757)) (node (lf 3514795) (lf 891802893555384356) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 13221798021) (lf 3506545) (lf 135251071254566) (lf 13221798021)) (node (lf 96768768655502) (lf 7822230214356251344912) (lf 96768768655502) (lf 96768768655502)) (node (lf 52232104501263) (lf 7822338320538517733428) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225898279995991730552880) (lf 9076842994153359736840) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 96217938927759) (lf 918823944382414872) (lf 1044946171204288562) (lf 96217938927759)) (node (lf 3825655861) (lf 9372080980121890029592) (lf 3825655861) (lf 3825655861)) (node (lf 16577716439) (lf 9372026971011221946454) (lf 16577716439) (lf 16577716439)) (node (lf 136905641107641) (lf 738668411596603406) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959676955) (lf 963864889196724268) (lf 3959676955) (lf 3959676955)) (node (lf 8523341855) (lf 9371720700947792756776) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 141297579835418) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 1098968476816801812) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113757855906) (lf 963883580894396494) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135164195684672269221896) (lf 7822320301741961707564) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 7231754255613330292744) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 127553684439066) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 9224281855247157641254) (lf 110512261177481)) (node (lf 11879702697) (lf 8855391997673941401616) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 9372062982216054931510) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 1098955282677137420) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854089) (lf 900809546141335580) (lf 9076843027138708570180) (lf 26939175854089)) (node (lf 16711622837) (lf 9297942725255005323292) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 882780302412906504) (lf 5973385241) (lf 5973385241)) (node (lf 140204578791643) (lf 127552879132686) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 33537050976269) (lf 1144009973803499566) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788214909369626001440) (lf 7527091329569755938856) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 882796795087323174) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 16375513108) (lf 3522833) (lf 3522833))) (node (node (lf 22542605918217) (lf 1144046257687216240) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 7379508373079091216430) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 882780298318872584) (lf 132506789404841) (lf 132506789404841)) (node (lf 3539273) (lf 9224480007033692536858) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42333143965709) (lf 3441023) (lf 13154238532) (lf 42333143965709)) (node (lf 1482805) (lf 7895963151853741735960) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 9298086864632337252424) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 76973196328972) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 221205) (lf 900809546275553310) (lf 1126034055449444462) (lf 221205)) (node (lf 137451705688218) (lf 8855364982673246896156) (lf 137451705688218) (lf 137451705688218)) (node (lf 12765696389844770185242) (lf 1157559254048997388) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139105067245757) (lf 9076680867865308987406) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960982613844549646) (lf 927841589735833654) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9445588753034933305504) (lf 8043699242826365239336) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 141303753916466) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 1107993268392067092) (lf 3522847) (lf 3522847))) (node (node (lf 128104447402121) (lf 6641530507245635469328) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410282221707) (lf 8855337970971087274030) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255299691) (lf 8560027915313891016712) (lf 8255299691) (lf 8255299691)) (node (lf 3539285) (lf 135250937036836) (lf 3539285) (lf 3539285)))) (node (node (node (lf 6346382602072256233604) (lf 954852740864573456) (lf 16778215534) (lf 6346382602072256233604)) (node (lf 134152768102564) (lf 7527082313574408159256) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564368581) (lf 9372026965513663807564) (lf 14564368581) (lf 14564368581)) (node (lf 1144050661371723958) (lf 78072707710990) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 117659959279768) (lf 918826693899681832) (lf 117659959279768) (lf 117659959279768)) (node (lf 12685058221) (lf 7527082316872943042590) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 141298384551956) (lf 1810525) (lf 1810525)) (node (lf 140204310257855) (lf 747682203089190932) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319065) (lf 1135009371618508858) (lf 1319065) (lf 1319065)) (node (lf 179225630408775) (lf 9372080988917983051816) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892581) (lf 1157552661139882058) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 6125057707475405668378) (lf 3457325) (lf 3457325))) (node (node (lf 1351112876781576228) (lf 6715389541134645952528) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 121509793849541) (lf 9371927869829187059758) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063198040236) (lf 137448081276936) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3228003) (lf 9002920925262728740900) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 40133852274697) (lf 3277173) (lf 909818389160411174) (lf 40133852274697)) (node (lf 1450033) (lf 7527091316375616405520) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 9372026952319524274228) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174948529) (lf 5682236762817187397644) (lf 16174948529) (lf 16174948529))) (node (node (lf 113810124955787) (lf 981874339165716504) (lf 1126010965704917042) (lf 113810124955787)) (node (lf 3825639465) (lf 7527028272577902870556) (lf 3825639465) (lf 3825639465)) (node (lf 2023639) (lf 9372081028500401651824) (lf 2023639) (lf 2023639)) (node (lf 9445854497302006923448) (lf 91268994875406) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194837147) (lf 810743601377476654) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 7600842277067709333544) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 1157516374705487908) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 882796790993436692) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1135020366734786638) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 7822338316140471222316) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 6051171642093026263048) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 137449289236506) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900812294115631236) (lf 3219847) (lf 1125991174495911974) (lf 900812294115631236)) (node (lf 11879686289) (lf 9372062961325334003728) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 8043708259921224646714) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101522781667380) (lf 9002749775282748817420) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 82209907429036952849055752) (lf 963859940924637212) (lf 8560199086184591867974) (lf 82209907429036952849055752)) (node (lf 9150418326558640242840) (lf 8855256896282189807644) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384981) (lf 141296371875848) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663447738) (lf 137448483930126) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 85837127663781805736230924) (lf 918833290969448500) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 9371765736944066543656) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 1318962) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 108856349179924) (lf 3473689) (lf 3473689))) (node (node (lf 57727112224777) (lf 5829855753602429288464) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 9371756733043346669614) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 74774172827656) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293515) (lf 7305658340891777351716) (lf 3293515) (lf 3293515)))) (node (node (node (lf 95117487743115) (lf 734170311808974864) (lf 111063962566726) (lf 95117487743115)) (node (lf 64324987412517) (lf 6641602569237720039448) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855378520966094717072) (lf 9298113886230101524552) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13798732086666477846614) (lf 9076707888363561631756) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 5704458261) (lf 963859941058854942) (lf 5704458261) (lf 5704458261)) (node (lf 4094124061) (lf 8855401011470265925660) (lf 4094124061) (lf 4094124061)) (node (lf 14832853147) (lf 738668412871671822) (lf 14832853147) (lf 14832853147)) (node (lf 16980549821) (lf 8560199055398266290190) (lf 16980549821) (lf 16980549821))) (node (node (lf 122606218076303) (lf 1080963977066709046) (lf 122606218076303) (lf 122606218076303)) (node (lf 178126521434181) (lf 9150512894450206359592) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 1044942874347372612) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 1098987168514752532) (lf 3309861) (lf 3309861))) (node (node (lf 128104447385737) (lf 6198817656675055681552) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053955576194228362) (lf 7822338317239982850094) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1925323) (lf 9224110701968642834440) (lf 1925323) (lf 1925323)) (node (lf 3391835) (lf 1044925280483164196) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7527046286980775231620) (lf 1116982327450206224) (lf 891820483057057842) (lf 7527046286980775231620)) (node (lf 34638307680295) (lf 7527172385566955733016) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416773) (lf 8855419053356566134862) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 6051225688587089690638) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028833030774804) (lf 981877088682983464) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091053) (lf 9298059819944828796958) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 17247387668) (lf 6241869853) (lf 6241869853)) (node (lf 1153061708849987774) (lf 909811792090447892) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1351717) (lf 954873083104755784) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 9371729710346070769708) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 141302814326888) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 738675008666370074) (lf 3506485) (lf 3506485))) (node (node (lf 12684992677) (lf 7895981161854204739600) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849485) (lf 9372062977818008420398) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039062795190444) (lf 1044909887320375304) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 3178857) (lf 9076843009546522525732) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 1335435) (lf 3285391) (lf 11140481062) (lf 1335435)) (node (lf 26941189316623) (lf 7527055287578597376016) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758931085) (lf 7896026217641687826484) (lf 13758931085) (lf 13758931085)) (node (lf 62129856700463) (lf 8560172030501967134728) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863553039) (lf 756694357796782104) (lf 1107993268392067122) (lf 43433863553039)) (node (lf 12416639143) (lf 9371846792941266337816) (lf 12416639143) (lf 12416639143)) (node (lf 12618104422856315822150) (lf 9372026966613175435342) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775554793) (lf 7453178238191565750286) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14564139161) (lf 783720904101576748) (lf 14564139161) (lf 14564139161)) (node (lf 4228341791) (lf 9372026940224896368670) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 17247879188) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 11006148628) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 1135017068199903304) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200129735) (lf 7822230229749414133804) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638241477) (lf 141304022384750) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 747682203894595610) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 1125991174495420454) (lf 92918464454789)) (node (lf 3288703017) (lf 7896107262643771342864) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378728646) (lf 9298086854736732602422) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8255365235) (lf 693631310173995020) (lf 8255365235) (lf 8255365235))) (node (node (lf 927837190414786698) (lf 734173611149213724) (lf 134148204118066) (lf 927837190414786698)) (node (lf 8120639513) (lf 9371702679952213475356) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 1157503178686709768) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 747675610851360782) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073868939) (lf 927837191689322542) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325167) (lf 9371729708147047514152) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 1157536165915082788) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 1098969576328445972) (lf 3211535) (lf 3211535))) (node (node (lf 100617059377319) (lf 1144030864524427348) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 7822347323339725979692) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 8559928836122088685576) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 84669777723418) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624254603) (lf 3441021) (lf 15570108466) (lf 13624254603)) (node (lf 8855234388183685070992) (lf 6420178589958019465240) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 9372026955618059157562) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 9395650572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 1144003926019784732) (lf 9076843030437243453514) (lf 114908697043081)) (node (lf 138001394393243) (lf 7822320292945868685340) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885013) (lf 1157515273583230988) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 78072707956750) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939724) (lf 1080962877555081268) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 7896107275837910876200) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 17248878696) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 135247849472020) (lf 3440925) (lf 3440925))) (node (node (lf 101716168335525) (lf 6715299469142098378768) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829174317131) (lf 7896026214343152943150) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150666052579048063176) (lf 693629112761401352) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359055) (lf 11006263332) (lf 3359055) (lf 3359055)))) (node (node (node (lf 95118293082253) (lf 783715955024183312) (lf 135253487173706) (lf 95118293082253)) (node (lf 93091568025198314593337364) (lf 9371720692151699734552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1786070) (lf 9372062992111659581512) (lf 1786070) (lf 1786070)) (node (lf 140204444672183) (lf 747675606019375118) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46732801187861) (lf 1144003926154002462) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 9372080982320913285148) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 1157552657113350158) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186634747998) (lf 9076842997451894620174) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8191210140627843104910) (lf 918836589504331834) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 8855392010868080934952) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105565) (lf 1157560357318737988) (lf 2105565) (lf 2105565)) (node (lf 3309863) (lf 1099005860212703252) (lf 3309863) (lf 3309863))) (node (node (lf 8560081976655523119240) (lf 7600815242275805528080) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388872717) (lf 9298086850338686091310) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517093) (lf 8560036922513145774088) (lf 16980517093) (lf 16980517093)) (node (lf 3440993) (lf 882795694300626980) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 13221568645) (lf 3441009) (lf 127554489745446) (lf 13221568645)) (node (lf 105015105872015) (lf 6715425569931664982032) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 7822320306140008218676) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584176538449985582) (lf 909801898902110216) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1216014783430770703) (lf 819744752580083736) (lf 108859033698354) (lf 1216014783430770703)) (node (lf 16577388711) (lf 8855401009271242670104) (lf 16577388711) (lf 16577388711)) (node (lf 14564384967) (lf 9298239993616737894484) (lf 14564384967) (lf 14564384967)) (node (lf 136905775325369) (lf 738668407570071566) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 32437673631771) (lf 900814494413422636) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 7527046293573482151976) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 17248239642) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 909817289648668692) (lf 2105585) (lf 2105585))) (node (node (lf 125906229469349) (lf 1117004868713644108) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 7822239236948668891180) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876133) (lf 6051162634893771505672) (lf 1876133) (lf 1876133)) (node (lf 3375425) (lf 107762474844186) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261111941) (lf 3408249) (lf 9076689888258703278118) (lf 110512261111941)) (node (lf 7583703081) (lf 9371864802941729341456) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378695822) (lf 9371900852629469298742) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528306159669) (lf 76969169551372) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9346855575561) (lf 810737553593761820) (lf 1126034055449444402) (lf 9346855575561)) (node (lf 16711622839) (lf 7822194192156302082076) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 1157515273314795528) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140443) (lf 107761669537806) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 981886983818403978) (lf 1080959579020197934) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 466993) (lf 7896017203845363302440) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 11141390374) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 13556596756) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981128999074) (lf 1144031964036055126) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455598217) (lf 9371909854331165917228) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098088) (lf 747672307484491784) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424585) (lf 1044919783328120858) (lf 3424585) (lf 3424585)))) (node (node (node (lf 909811796654784651) (lf 3359103) (lf 16778215474) (lf 909811796654784651)) (node (lf 3959873587) (lf 7379454317788934766616) (lf 3959873587) (lf 3959873587)) (node (lf 14027448465) (lf 9371864833728054919240) (lf 14027448465) (lf 14027448465)) (node (lf 1117027413064843444) (lf 135249326424076) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 7674638256168252850316) (lf 810737553727979550) (lf 1108013059601711208) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 9298077833243826683932) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 882782501436162060) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227422780) (lf 8560172033800502018062) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10551960966121102983182) (lf 837769597188259894) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1450145) (lf 7600977385056530694184) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 17249026170) (lf 778321) (lf 778321)) (node (lf 3408159) (lf 1044942872669356052) (lf 3408159) (lf 3408159))) (node (node (lf 128104984289447) (lf 7822104113566684741648) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486246157188972619) (lf 9371783754641110941742) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9150666052579047833768) (lf 7231862342004387381256) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424597) (lf 127554355527716) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112710479093893) (lf 900809545336029200) (lf 137454523727976) (lf 112710479093893)) (node (lf 103366442524836) (lf 8855220865286147522584) (lf 103366442524836) (lf 103366442524836)) (node (lf 12544308438262711230532) (lf 9371900864724097204300) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310323415) (lf 891790796242714638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429905055) (lf 819747502097350696) (lf 14429905055) (lf 14429905055)) (node (lf 12685107373) (lf 7822176178857304195102) (lf 12685107373) (lf 12685107373)) (node (lf 16846119067) (lf 141297579147284) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711701987074490430) (lf 9076897040647423164430) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270353) (lf 981886984287633466) (lf 270353) (lf 270353)) (node (lf 1026937276964839556) (lf 9298239969427482083368) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9445732885817342951584) (lf 141300532625478) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506473) (lf 1108019656671526932) (lf 3506473) (lf 3506473))) (node (node (lf 1417261) (lf 9371702673355143708688) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9371900848231422787630) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980418765) (lf 111059801817096) (lf 16980418765) (lf 16980418765)) (node (lf 3539297) (lf 9002902910864219226148) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 882795696314450053) (lf 3539313) (lf 137450094542886) (lf 882795696314450053)) (node (lf 104465417232526) (lf 7896017190651223769104) (lf 104465417232526) (lf 104465417232526)) (node (lf 61028197523471) (lf 8043699249423435006004) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161131920359472) (lf 9224416946743304585224) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 113810124972175) (lf 927831143637172248) (lf 111058056986674) (lf 113810124972175)) (node (lf 3825655849) (lf 7822131141761518780444) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 9372081014206750490710) (lf 1827031) (lf 1827031)) (node (lf 9445854497302812360920) (lf 9002749776382260445198) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107160603) (lf 1080958479508570156) (lf 6107160603) (lf 6107160603)) (node (lf 12819325111) (lf 6715398561528040243240) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1157562553523453978) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 1125990074983677972) (lf 3416479) (lf 3416479))) (node (node (lf 8412490009117514285188) (lf 981897979403911246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 7896107278036934131756) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 7305541231908302716936) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 10335666202) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 1044926380397887526) (lf 110512261243017)) (node (lf 11879702673) (lf 9298113855443775946768) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 9372080996614564446262) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 693631311784656908) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907356971112272592904) (lf 918823944650850332) (lf 9076897070334237114436) (lf 82209907356971112272592904)) (node (lf 12416524441) (lf 9371729701549977747484) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 1157532865501102088) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 9530359822) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85835946946058649289785356) (lf 819754099167117364) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564861) (lf 7822239234749645635624) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 1157552658723962918) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 16509747220) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241189) (lf 1135043456478969976) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 7527082325669036064814) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 891787497707831304) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162443) (lf 91270471270436) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 134153572876356) (lf 42334217707533)) (node (lf 31339638579237) (lf 8855193843688383250456) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 9371873840927309676616) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 1098955282677383180) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 417813) (lf 918823944785068062) (lf 1126035154961088622) (lf 417813)) (node (lf 1548349) (lf 9371873816738053865500) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1157560353560641548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599005) (lf 9224254820455253835790) (lf 16980599005) (lf 16980599005))) (node (node (lf 10671579279) (lf 954863187500105782) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 9371864816135868874792) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 141304022384690) (lf 729169) (lf 729169)) (node (lf 3178789) (lf 1126007667169984532) (lf 3178789) (lf 3178789))) (node (node (lf 97318121808009) (lf 7822122127965194256400) (lf 97318121808009) (lf 97318121808009)) (node (lf 129206375243915) (lf 9150485876150976970798) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449960523) (lf 738665113061720072) (lf 7449960523) (lf 7449960523)) (node (lf 3359063) (lf 137449960325156) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7526974222789667537028) (lf 963859940119330832) (lf 135256305746036) (lf 7526974222789667537028)) (node (lf 134153036538020) (lf 7822230218754297856024) (lf 134153036538020) (lf 134153036538020)) (node (lf 16443449557) (lf 9372062994310682837068) (lf 16443449557) (lf 16443449557)) (node (lf 1144050661371592886) (lf 1098956382188765198) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14362787992) (lf 927833893154439208) (lf 14362787992) (lf 14362787992)) (node (lf 12685058205) (lf 7379517371482252951582) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 270356) (lf 6241869909) (lf 6241869909)) (node (lf 1153061709118619870) (lf 10334978068) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1319057) (lf 1144016570873266234) (lf 1319057) (lf 1319057)) (node (lf 179226167279687) (lf 7379481350381815316524) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925349) (lf 141300801060938) (lf 1925349) (lf 1925349)) (node (lf 3506477) (lf 90170288537626) (lf 3506477) (lf 3506477))) (node (node (lf 11068316686594672459788) (lf 7379472327789397770256) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758980293) (lf 9150666020136072118318) (lf 13758980293) (lf 13758980293)) (node (lf 1080992568731861164) (lf 882780298319118344) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 3260771) (lf 9076707901557701165092) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 40134926016521) (lf 3309941) (lf 1044926379994791974) (lf 40134926016521)) (node (lf 3288719405) (lf 7822239221555506102288) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 9372080995515052818484) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011328954544) (lf 639588116256112652) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 113811198697611) (lf 1080953530968047640) (lf 127550731649074) (lf 113811198697611)) (node (lf 3825639449) (lf 7600815248872875294748) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 9372081032898448162936) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854496202495295672) (lf 747675606824828942) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073885339) (lf 819750800632234030) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 7822203205952626606120) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 17248321572) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 891803990382395412) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1144027565989544014) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 7896125292435443646508) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 6124958618387998687240) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 882790193923768346) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900812294652502148) (lf 3244411) (lf 9224480013630762303526) (lf 900812294652502148)) (node (lf 16174686381) (lf 9372080975723843518480) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 8855364999165921312826) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 91268860657676) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 981874339434151964) (lf 9076707920249398837318) (lf 79724190736521)) (node (lf 67624059232307) (lf 9297978754052024352796) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384969) (lf 1157559253780561928) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663316666) (lf 882783596854001678) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 121506572230797) (lf 927840490224205876) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105535) (lf 9371783751342576058408) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 2105394) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 111055640870932) (lf 3490073) (lf 3490073))) (node (node (lf 89462576903014139050622984) (lf 6198790635077291409424) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8560262142083443769480) (lf 7379517380278345973806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 1098953083653881864) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375437) (lf 8560036937906308562980) (lf 3375437) (lf 3375437)))) (node (node (node (lf 112709673787531) (lf 734172510832263184) (lf 137452242026566) (lf 112709673787531)) (node (lf 64324987412501) (lf 7379472332187444281368) (lf 64324987412501) (lf 64324987412501)) (node (lf 14698602709) (lf 9371900862525073948744) (lf 14698602709) (lf 14698602709)) (node (lf 13798732086666477846582) (lf 9076842996352382992396) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 5704687637) (lf 981874339568369694) (lf 5704687637) (lf 5704687637)) (node (lf 8389107771) (lf 9371927859933582409756) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139035) (lf 17248141326) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345000124) (lf 909805197436993550) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122608365592731) (lf 1116992774085738550) (lf 122608365592731) (lf 122608365592731)) (node (lf 178126521466949) (lf 9298086847040151207976) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 1157552660737228868) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 1044946171204288532) (lf 3326245) (lf 3326245))) (node (node (lf 128104984289417) (lf 6420223621556246741008) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053962173263995018) (lf 9371864819434403758126) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16846250187) (lf 747672308289945608) (lf 16846250187) (lf 16846250187)) (node (lf 3490139) (lf 90167335862308) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7527046286980976582788) (lf 1134996725959720976) (lf 909834881834975282) (lf 7527046286980976582788)) (node (lf 65424633258023) (lf 7822320290746845429784) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854716100) (lf 9298140911126400680014) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440393833) (lf 6125012664882062114830) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330573028833030774792) (lf 1080956280485314600) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091037) (lf 7600977379558972555294) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 141300532297748) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 1044919782924828692) (lf 2105473) (lf 2105473))) (node (node (lf 29140078370853) (lf 963880282359513160) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 6715425585324827770924) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 1157559260223012968) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 9002749782979330211866) (lf 3359031) (lf 3359031))) (node (node (lf 11611185293) (lf 9371720687753653223440) (lf 11611185293) (lf 11611185293)) (node (lf 13758980237) (lf 9372080992216517935150) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574827) (lf 74774173073416) (lf 69826572574827) (lf 69826572574827)) (node (lf 3211625) (lf 9224416962136467374116) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 10872766596) (lf 3309935) (lf 107763280150566) (lf 10872766596)) (node (lf 61026184060967) (lf 7822203192758487072784) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832738445) (lf 9371765743541136310324) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324271) (lf 8560181037701221892104) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 43433863667727) (lf 774708756306296856) (lf 1126007667169984562) (lf 43433863667727)) (node (lf 16577405111) (lf 9371864807339775852568) (lf 16577405111) (lf 16577405111)) (node (lf 14564384967) (lf 9298276019115222040654) (lf 14564384967) (lf 14564384967)) (node (lf 136905775554777) (lf 693632415322816526) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 972878685320454280) (lf 810742501865848876) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 9372080983420424912926) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 141303619682324) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 90163309215764) (lf 2105599) (lf 2105599))) (node (node (lf 95119098552453) (lf 1144024267454660680) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200178887) (lf 9371756731943835041836) (lf 126458200178887) (lf 126458200178887)) (node (lf 15638241445) (lf 1157562559563251828) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 747682207921127450) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110510650499205) (lf 3277175) (lf 8560172046994641551398) (lf 110510650499205)) (node (lf 3288702993) (lf 8855337954478412857360) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 9371873831031705026614) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896947) (lf 738667307118788620) (lf 7986896947) (lf 7986896947))) (node (node (lf 927837191354318991) (lf 756694358065217564) (lf 135247849963570) (lf 927837191354318991)) (node (lf 12416639157) (lf 6420241642551826022428) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 141296371138568) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 9076545759876487626766) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 837756402579759242) (lf 954858789453594670) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325151) (lf 7379508369780556333096) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 1044925280483049505) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 409620) (lf 3244303) (lf 3244303))) (node (node (lf 127005875314855) (lf 1080981569252753494) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125705) (lf 7896161321232462676012) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 639585921259388936) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227975) (lf 1107970178647736346) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10403045515) (lf 3473789) (lf 901170) (lf 10403045515)) (node (lf 32439284441139) (lf 7600770210677578252312) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 9372062984415078187066) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982748884) (lf 111060070252556) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 114910844559501) (lf 756694358199435294) (lf 9076897073632771997770) (lf 114910844559501)) (node (lf 138001528610971) (lf 8855337961075482624028) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 1157516373094875148) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227619420) (lf 1098956382189010958) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990895282853224588) (lf 1116991674574110772) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 8855337967672552390696) (lf 1515697) (lf 1515697)) (node (lf 9371950412022486253726) (lf 2105454) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3473693) (lf 137447141163028) (lf 3473693) (lf 3473693))) (node (node (lf 92919941079177) (lf 7379382255796850196496) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979639883) (lf 9150404811357684154414) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063144) (lf 6125057697579801018376) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457359) (lf 107763145932836) (lf 3457359) (lf 3457359)))) (node (node (node (lf 112710479126669) (lf 810737552788455440) (lf 137452510462026) (lf 112710479126669)) (node (lf 93091568025198314593222676) (lf 7379481339386699038744) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 136905775440087) (lf 9529622542) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12282224793) (lf 774711505823563816) (lf 12282224793) (lf 12282224793)) (node (lf 8389107757) (lf 6420223629252828135454) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 78073983516686) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186634747966) (lf 1098956382189502478) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270367) (lf 927843788759089210) (lf 270367) (lf 270367)) (node (lf 1026937276964864197) (lf 9298113868637915480104) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777873) (lf 1157562556342026308) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 134148204118036) (lf 3326247) (lf 3326247))) (node (node (lf 8560118005452542083208) (lf 7822176171160722800656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249052440094493458500) (lf 9371873826633658515502) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980517069) (lf 747672312316477448) (lf 16980517069) (lf 16980517069)) (node (lf 3473761) (lf 9224254832549881741348) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 11074117765) (lf 3457393) (lf 11140972582) (lf 11074117765)) (node (lf 855780697969049742) (lf 7379508356586416799760) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 7896107282434980642868) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 1044909887723470856) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387275) (lf 837759151089598488) (lf 1098987168514752562) (lf 96216999387275)) (node (lf 1107989974287311014) (lf 9298239960631389061144) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577667287) (lf 9372026969911710318676) (lf 16577667287) (lf 16577667287)) (node (lf 136905641238745) (lf 7453223274187839537166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50029859676187) (lf 918828892922937388) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 7822194198753371848744) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 141297579343898) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 1044925280483049492) (lf 3252619) (lf 3252619))) (node (node (lf 99517413499013) (lf 1135019267223158860) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 9371765739143089799212) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 6124949611188743929864) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 108861986488346) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 9224263840848648126502) (lf 92919001391241)) (node (lf 7583703057) (lf 9298086833846011674640) (lf 7583703057) (lf 7583703057)) (node (lf 999912930287337614) (lf 9298239977124063477814) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 891789696731086860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854093) (lf 819744752848519196) (lf 1126035154961088562) (lf 26939175854093)) (node (lf 12416622761) (lf 7822203199355556839452) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 1157516372826439688) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140411) (lf 108861181181966) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 981886983952621706) (lf 1116988376039227438) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1056825) (lf 9371756729744811786280) (lf 1056825) (lf 1056825)) (node (lf 6375989279) (lf 17248337958) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 15570108436) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981531652258) (lf 1135026963804553306) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906181) (lf 9372026947921477763116) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598065704) (lf 9126969352) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457353) (lf 9076843004048964386842) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1155085) (lf 3383707) (lf 111063828348996) (lf 1155085)) (node (lf 63225878470707) (lf 7527028270378879615000) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027432137) (lf 8855365006862502707272) (lf 14027432137) (lf 14027432137)) (node (lf 1135041811574325428) (lf 137448349712396) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7674638256168252850312) (lf 819744752982736926) (lf 1126027458379628648) (lf 7674638256168252850312)) (node (lf 1126004373065261210) (lf 9371864809538799108124) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 1157552656979132428) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824769596) (lf 882783599672721422) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10551960982613844549658) (lf 900819991971561526) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105521) (lf 7822338313941447966760) (lf 2105521) (lf 2105521)) (node (lf 1056863) (lf 141302814277682) (lf 1056863) (lf 1056863)) (node (lf 3440927) (lf 107759522054164) (lf 3440927) (lf 3440927))) (node (node (lf 101716168335497) (lf 7895891089861657165840) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 7600959373956556062766) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052578913616040) (lf 7305649318299359805448) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473749) (lf 11006754852) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112711552835717) (lf 918823943845543952) (lf 16375513198) (lf 112711552835717)) (node (lf 1098981675520925860) (lf 9297942723055982067736) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230484) (lf 8855419052257054507084) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204310192311) (lf 909805195020632078) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12215107736) (lf 837761900606865448) (lf 12215107736) (lf 12215107736)) (node (lf 12685107357) (lf 8855193846986918133790) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 141298250317844) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578889951) (lf 9224480000436622770190) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1319071) (lf 1080966176089964602) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 9372026945722454507560) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1157559257941311558) (lf 942187) (lf 942187)) (node (lf 3522857) (lf 1126034055449444372) (lf 3522857) (lf 3522857))) (node (node (lf 33538124849165) (lf 6420241635954756255760) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432139) (lf 9150548926545760272430) (lf 14027432139) (lf 14027432139)) (node (lf 16980222125) (lf 127552476479496) (lf 16980222125) (lf 16980222125)) (node (lf 3162467) (lf 8560199067492894195748) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1122313) (lf 3178869) (lf 882796790993535014) (lf 1122313)) (node (lf 855780697969049742) (lf 9371756716550672252944) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929432590) (lf 9371864822732938641460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145169) (lf 1098953083654619144) (lf 16175145169) (lf 16175145169))) (node (node (lf 113811198713999) (lf 954852741401444376) (lf 1098989367538040882) (lf 113811198713999)) (node (lf 3825655833) (lf 8855148809891132719132) (lf 3825655833) (lf 3825655833)) (node (lf 16577650887) (lf 9372026973210245202010) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 9076536752677232869390) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738740763) (lf 1116987276527599660) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 7379481348182792060968) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 747687700647411745) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 11140382740) (lf 3449251) (lf 3449251))) (node (node (lf 8412526037914533249156) (lf 1080977171206242382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485861384) (lf 9371846803936382615596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 8559919828922833928200) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 134150754304026) (lf 3522881) (lf 3522881)))) (node (node (node (lf 756688309946753156) (lf 3539321) (lf 9076843010646034153510) (lf 756688309946753156)) (node (lf 16174686383) (lf 9298239956233342550032) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 9150485882748046737466) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681396) (lf 738667308058443788) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 82209907429036952849072140) (lf 927831143905607708) (lf 9224471022924181962820) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 7379508363183486566428) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 1157533965012746248) (lf 5973286937) (lf 5973286937)) (node (lf 138004481663163) (lf 134149948997646) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 85837127663781805736280084) (lf 837768497676632116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 8855256902879259574312) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 1157559255793827878) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 16778215444) (lf 3408153) (lf 3408153))) (node (node (lf 57727112241161) (lf 1144050655733727352) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 7600869301964008489006) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915945) (lf 909801896485748744) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195211) (lf 747687701452734500) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 135253084520516) (lf 42334217805837)) (node (lf 33538661834789) (lf 9297915701458217795608) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 8855392028460266979400) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 1107962482066341900) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 417819) (lf 927831144039825438) (lf 9224480056511715786868) (lf 417819)) (node (lf 4094124085) (lf 8855392004271011168284) (lf 4094124085) (lf 4094124085)) (node (lf 14832853195) (lf 141296773791758) (lf 14832853195) (lf 14832853195)) (node (lf 16980598973) (lf 8560181040999756775438) (lf 16980598973) (lf 16980598973))) (node (node (lf 12819095707) (lf 963870386754863158) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 7822347321140702724136) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 891820487016497220) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 1044943972181000212) (lf 3195173) (lf 3195173))) (node (node (lf 101716168319113) (lf 8855139796094808195088) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398221003) (lf 9298059828740921819182) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8255266891) (lf 9002749773083725561864) (lf 8255266891) (lf 8255266891)) (node (lf 3424599) (lf 891802890870865956) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7527046280383705464964) (lf 981874338628845584) (lf 137455329034356) (lf 7527046280383705464964)) (node (lf 1098981675520925860) (lf 8855256894083166552088) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804037) (lf 9372081008709192351820) (lf 14832804037) (lf 14832804037)) (node (lf 1117028512710705334) (lf 1107963581577723918) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14362787998) (lf 954855490918711336) (lf 14362787998) (lf 14362787998)) (node (lf 16980091061) (lf 9371783745845017919518) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1318932) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 882790193923571732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351843) (lf 918844286085726280) (lf 1351843) (lf 1351843)) (node (lf 179226167328839) (lf 7527055302971760164908) (lf 179226167328839) (lf 179226167328839)) (node (lf 1876131) (lf 1157559258209747018) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 738675004639838234) (lf 3391797) (lf 3391797))) (node (node (lf 11879686309) (lf 7527046280379342618640) (lf 11879686309) (lf 11879686309)) (node (lf 112713566560397) (lf 9298239972726016966702) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063197843628) (lf 891787497708077064) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 3309923) (lf 9224281854147646013476) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 40134926082057) (lf 3342709) (lf 91266847490086) (lf 40134926082057)) (node (lf 3288719401) (lf 9371765723749927010320) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 9371846809433940754486) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986913395) (lf 8559928838321111941132) (lf 7986913395) (lf 7986913395))) (node (node (lf 113811198828687) (lf 1116982327987077144) (lf 1099005860212703282) (lf 113811198828687)) (node (lf 8120639541) (lf 7822176177757792567324) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 141302814277665) (lf 14967038151) (lf 14967038151)) (node (lf 2056315) (lf 7305658328797149446158) (lf 2056315) (lf 2056315))) (node (node (lf 102815008776331) (lf 837765199141748782) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292319) (lf 8855220874082240544808) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 882795691481792545) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 909818389160312852) (lf 3383707) (lf 3383707))) (node (node (lf 161631296618535) (lf 1080980469741125716) (lf 161631296618535) (lf 161631296618535)) (node (lf 110514274869385) (lf 8043699245025388494892) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 78074452492296) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 891797393312727066) (lf 3293509) (lf 3293509)))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 13153894450) (lf 900812294652559497)) (node (lf 11879653521) (lf 6346382606463792283672) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 9298086856935755857978) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 747674507313201164) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059469) (lf 1080953531236483100) (lf 1044943972583931974) (lf 114908697059469)) (node (lf 67623924949019) (lf 9371765730346996776988) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885015) (lf 76974471151628) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034554964132026) (lf 891790796242960398) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121508719730843) (lf 954862087988478004) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548473) (lf 7527172394363048755240) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 17248583748) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 127550328553492) (lf 3522841) (lf 3522841))) (node (node (lf 89464347826477860678582280) (lf 6346364587667236257808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443753096) (lf 7527091332868290822190) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 1107960283042840584) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391821) (lf 747687705479266340) (lf 3391821) (lf 3391821)))) (node (node (node (lf 86321394720901) (lf 734173610343907344) (lf 127556905664586) (lf 86321394720901)) (node (lf 33538661720085) (lf 7527046284777389129752) (lf 33538661720085) (lf 33538661720085)) (node (lf 14631485652) (lf 9371909869724328706120) (lf 14631485652) (lf 14631485652)) (node (lf 13798705064518622036022) (lf 9076897039547911536652) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 29139004497941) (lf 1080953531370700830) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074925) (lf 9298239962830412316700) (lf 4094074925) (lf 4094074925)) (node (lf 14967070923) (lf 882783600947789838) (lf 14967070923) (lf 14967070923)) (node (lf 2089087) (lf 9076707889463073259534) (lf 2089087) (lf 2089087))) (node (node (lf 12819095695) (lf 1135007172595253302) (lf 12819095695) (lf 12819095695)) (node (lf 117111747322053) (lf 9371873823335123632168) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 107759522054177) (lf 2105567) (lf 2105567)) (node (lf 3162407) (lf 111058056986644) (lf 3162407) (lf 3162407))) (node (node (lf 128105521160329) (lf 6641584550441164013584) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173398212746) (lf 8043708253324154880046) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16980517099) (lf 7231871349203642138632) (lf 16980517099) (lf 16980517099)) (node (lf 3318163) (lf 1107975676205875236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171471) (lf 1144003925214478352) (lf 1044942872669356082) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 7896107267041817853976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 9371927887421373104206) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 84671925010446) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107194376) (lf 1116985077504344104) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564735) (lf 8855392005370522796062) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 141300800765972) (lf 8389369941) (lf 8389369941)) (node (lf 1056895) (lf 1098962979258581012) (lf 1056895) (lf 1056895))) (node (node (lf 1315079681447624741) (lf 981894680869027912) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127008023109831) (lf 6862999537914772619308) (lf 127008023109831) (lf 127008023109831)) (node (lf 128658297356450) (lf 1157560359734657128) (lf 128658297356450) (lf 128658297356450)) (node (lf 3506487) (lf 9076536759274302636058) (lf 3506487) (lf 3506487))) (node (node (lf 12684992653) (lf 6641611572038928285712) (lf 12684992653) (lf 12684992653)) (node (lf 14027432133) (lf 7379517383576880857140) (lf 14027432133) (lf 14027432133)) (node (lf 62129856929839) (lf 1098953083654127624) (lf 62129856929839) (lf 62129856929839)) (node (lf 3309929) (lf 1125990074984284196) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p34443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a42b284b1096a30b460f835f222211f253ccd370e0e1c346188207167608b43858c330546470437e856906a20d2c5e486830aaa12e430a8a79101a041c38b80170ed2070269bc7090e0e1c2c6198c3506960d14315863123752f26383870d186208b43858c3305461c243b985f10be6470437e856b06a20d3c41788330e2e1c64406876b0c2a07042228017143e01a406842078e1a1c243b985f30e160d2c1a28207221e19223efd13903411e7e3ad85b98fbe1e7a103c7070b721c3438487730be60d2c1a2820723a6301a103c7070e1630cc60f84b50e1a30c42208709238230d437e834f067a18c414f8d7d0d0617142cc882f1a6e360c38b880d0c2a081c1088bc88b731dcc383896122c216e42bf51618e0e25843b9870d0e1217cc2f891cd23821c2c6198c35069635f43189161180d473638587090ad615a4323857f06be16e48e751c18ee61c1c3858c330e1a30c44b087090ad615a42d185a70b4a2cec60f91c10b1217cc2f88647239a0d7c1da51d78b3e15fa8e0c7070e1630cc3848c350e1a30c42d38b3b06961dcc8e085f322c2472c60351c18e0e1c2c6198709186a0d2c1a2858d238147564188844a3a7061413b51d18e3a1cfa55fc147157d473e1da91cd8e161c241a7834b0afe19242cf91c9830a078a8e1c35f0c8d443e0c2826c8ee70d143b9834b0aea1c2c384910f238500b601680068ee70d2c1a291cd0ee618ac1384d099a1219f46814c278bb615e42ba870d0e161c242b585c70b8a06148ca85fa8ee7473c0bd85db0af215d4383870d18621c2461a86fd0ad615a402781fd171e17ec8e4822905ce07d420287710ee61c5438c880b108e1b3c2a986110c2a309c2d190ef077d473e8e685db0af215d4383870b18661c346188709186a1bf42b5856506a20d140a38abf0a0e0ba436788410e2a202c6a48647239246542fd8c23030a10f459d822d0b4e18528e6c5750e0e1c2c6198709186a301c32491cb8c6235228e4c7070e1630cc3868c31183e17148e3c5a51a89471608886a71a29470e383870b18661c2461a834b068a470613b8c070c6235466958d511a0d46fe1ac879b8ae21e6c8dec8390fdd309e383870d186215ac2af834f067a08542158bc90c0a309a8ddc271180d354612c8d50a373011c09751b782aa04a28dac043000d440e1f19102a36715ac2b4801100120efa8d8c7090e0e44c635c84ed1a1d1d9e3b3913106e946be24c8386a35b011c00351ab8e0e15042b6411f8632047c0b25191a31a46428d4c239030a07828d3c7030956147c2ab51a5a3061e428cdc44f2335468e8c0813aa2f70cf42af816488e3155c8bd8470a33f155c8cf86e8a343155c8a6919fa2e21f82426c84d109e20fa8cec17105de0c541a950db868e0cdc86d4a45810a020c522519b86be0eda8ccc4490a6a29ac8c5856d079e465e261836ca32b0d7c288840894d71424285836c948f291c0408a6aa3271e3c199518b8892462c2b6519183c207ac2cc81aea2e745cc199518f830a07aa8c6c17702f207828c5c39b084d46260218072a30f1c743f651858dfe1c0c5b851838e2e20ba8c0c5570e86210c3f14b1596760c4458a4cf399e604d28bfc8430ee145f60b8851900e205128bdc7e30f97210c3e547e98e361fa42ab51798ab6109a3bac50303ea0fac3ba87c38fd61f0a8bbc2930cb245d6199914d22e71e348b8c84f109945be4218776a2db099c199877710861e3a8b5c4c90d3545a62c2836aa2cf17642fc4cc58bb217d2661c23905e606146628cc306a5459611c82f3030a08028b1c13b04ce1d143bcc8310ef145860c2915f85e609ba8aec5990afd456e2c0857ea2b30bcc11c8352a2af0d7c1df51558bb215fa679c74906661c6c3ca4cf199e233cc1a951539a7a34ec1a94d2d9a5a34bc1a94cf9862a0b2267bccf719f20d4a392c72510761eda891c5712246067a8a8c08d0f4e1c9e41287268ddb1bfc29486ec8f07213c3c1514f8b2e3fe28a6c6ff0dd9452e4218742a2931c1430991478666203c4088792a28b209441e51438b2215fa3eac84f0fa91f16404884f0f89450638687090e0e322c3018c82a27f082466e513d8c4215c289dd12b06e51ea63ef87a8a273444c3af4c598e1615a42b2862b08fa11ac62c51378082446289ad0ff06e51c4e3898766a2671d9c1bb91318e261eaa897c49901ed44b6386870b0b8a171c1c481b106e6067c895c7a90fbe1d92894c00d000d44168828570a24f20943dc475d8e261d72890c70d0e124482892c57122471d8441d87f0a2430fd42f8511f836a060a88ec2090345446e1c58372a233004400350f38e161c1c8794d0f99da343c0698cfaa22f038c683511588f6191a889c8390ea94446385870906960d14887c26d0c9143c68788d12a21b1c441e5510ba1be1ee2884c0bd00820292883c65917f544163fb87bb0799440e1e587b506b11eee3ef87ba8e231eec2b887110fed440620683cd06ee43fe87287b6a1fb0f2c1ae87b58f6a43ee41c879aa1f31c2c38390f7892e19c287ac279034543ce24d8670a1e3034c68250ef801215f4876c041000d43ae30f8570a1d315c41bb90e78fe2439641d87a48e1f1c3c871c7f30ae12ede3858709176e2f8c3188be4a1c3126423250df904a1fca86ec83b0ec133b606a80d719d9436e0bc820ea1b3110411685a90c25) (ReplayFast.packedGroup 6 0x2c14912870b19321c7c54882a502d6013c37e81a517f20c3c10e922d86661e3c915c7150ee207c23c8c33301fa1e4439cc8310e71445e383870d0e3e2a441a7834b068a003c0048011222e48ac0f5858304da458a88bc7090e0e1c3464d870b193215a42b2834b068a445a915c01100121c7c386870b0ad615a48f691b3076e165c6b7c5830b8d3546900871f0e1a1c1c4d9870919361c2c64c834f06960d14003800f001209b460d86311aa2458c2c191b303d647b26b1cd631add31c6570850701be484463880faa4531e44199520186a2010490052258e1a1c1c4d99225244f488c00352258e0e1c3438f8a910e12326c3858c990ad615a42b2834f06960d140078009002207848f691b3076e165c2e38583222f11f413b8c8f222e306a911c0431a1d488662286a7192d487e2c285c4a34b4694199521d82d603fc05d91e98e7220c4396471b82d620d438d91e88fa31c6c3e847818b0e17123a5c71d0f011c7e90e804f0e1a1c1c4d98351068a0cf4003804100860114877917b15c22c1490f9223040e03ac649852b24421c24383870d19360ba428381690dfa0d1419e81390e821d2438f871b0e9621240a786cb060a1a7c1678c44a4471c24383870d19360ba428381690dfa15942af830b244604e43a087490e3e1c6c3a58849029e1b2c292869f09e2325a911c7070e1a0d1419e92208efb213c3be5221821a0b24622521f8e0e1c343848c9b0e1632641a583450c5618c41388c1aa43b15a41a8834b0012041a877c56506a20d148774cd98e1a1c1c2b5856506a20d3c1a2840907a6012402583d1192e03340a2917b190a28e45708b050106043c66c521b906a48663f5873ca42f088c30a52159a7e35041c58d449ac732f41c68d62a427012400351f38b5247ca908c2e9027547be3868707087a10cc6424b3b8c622cea6acc29f0d0532d68f78cb51ab20e3c6ae51f98e161c242c48646a3eb1c3438391f50b4a47e28fac70d0e0e47d4631518f869e0d2c8c7520f8e1a1c2c38485810b8a15e42f9520da40e1f82905c73910621f9238cc7190e5d48264049207909e1d2a8ead1d50f99481607f8c710275208e41d8822a407071c8fb5201808645ea87bc70b0e0e0d2c19e828f0b3643da8ffc70b0e1215dc32451fd8b8a078a02dc05b000d47be65a839123dd47ee0228006a3f316ac5b751f782ee16440cb51f58b4e2d2a8f9c01d197147c638487070e1632743868c9b0ad615a41df8c670b4a006c65c51ef871a35aa8f6c70d0e1617343838c9915222dbc63185ab003e32e28f5c70d0e1615ac2b4834f069607841db85990b8947a639e80faa22f18c488b51e786960d1413651e587620da23cfc79f0305478e386870b0b32074c2e351e18e3a1cca8efc34b03d6476e0048006a3b3439c2b851cba1da08528b1c70b0e121922885c16922c543be02181429a57099c8b7873698eb161c386870b0b3207242e34c73851e09f41034c2789561a0a38bc57122160f220c8c70b0e0e31d43868c730e1217dc38b8d2b032216242f8857922ca171c5aa85a71a89064638b87090e1a17dc1a7834521de0804383870b18ea1c2463b862f18da34ac38b870d0bee31cc0c2819116aa17c42d38c271a8943be69587170e121c342fb87070e1631d46398c69030a06445aa85f10b4e15e42e38d7c9a571c24383870b18ea31dc60b8a2d239531a6384870d23b217da61cc3590f3e060238bc7090e1a17dc0fe91db0e2e3524516c70b0e1216243244717809e1c2438685f703fa1c5c00b91db0e0e31cc37e856b0abe0d3c19e8d2b0b1217c42ec85db18722b3c0328a2d02da08bc22280bb21de1cc410a842b0e362f7463488130c0a1842695c7090e1a17dc0fe8d2aa3b71c2c3838c750e1231dc1a583450c5618c413b8c1698e31d0c42187368e2f1c2c3838c750e1231dc38b863123b6305a38bc7090e1a17dc0fe8707069e0d2c63881eb0e2e2d52638c7090e1a17dc027870718e61bf42b5855f069e0cf42d185810be217642ed8c39159e0194516816d045e111430a88130e361cc405b807f042a10ac5ee808518d130e6383870918ee1bf42b2855f068a0cf40b4850705d21b3c424871b0e9204e408482cf09e230e40888c708e2f1c2438685f70e161c1c63a8c7718e61bf4151822d0b4e1c5c0328acf0a0e0ba455f86cf0aaa211c30a91dd8e32203a38bc70b0e0e31d43868c730b4e08b415186fd0ad20d441a58a2d088a18544068717105e1a0c25c8107150d476e384834b0e1a17dc0fe83450bf718ac13b45f78bf615d42fb51d9869e0d141004d2b86960d1413b45cf8e1a1c2c6be8d2b03b617362e785730b9932d665b8cb5071632e23d7c83310221eba8e9c00f000d473e1a7834b239b078c0f4800b000d4706386870b032206142e751bb8e3a1dba8b0d137019d443e1af847c9b07012c0034d3781761cb438b873901f930d61ba8c3386b630c687d87a2840f1c1c3858c330e1230d42b485652382081c2c585810b1235f4317847d18592f2611784450c292cee17186ce957f0ba428386830d9e29e6416877390862102103c70d0e121dcc2f885f323821c1c3858c33186230d437e856506a20d141038b3b054608b469b8a790d0620b441787150e2e210440686150aa611143678a1f05d201a455f4a7994f205ec38687090ee617c4383870b1866)) (q (ReplayFast.packedGroup 6 0x1c2c64c86fd0ad615a42b2855f06a20d3c058800b0242163436786cd0c5618bc34f8c8f03e206442f885db08fa0d541cf8425190a47bc1f383eb0786014c64b8a39031a13c20f8c70d0e0e1c2464d870b19320ba405787151082141c37e86cf0c5e323c09080b100161c7c4d9835f19b2001a0a6c59306d50486057871510821c24383870d1936141c3858c990dfa04840f8814d1676306a0f8c0b100161c7c386870713661c2c64c856b06a20d3c8fa85cd199e04c401d8d11031b46b4066414d816205ec057871510821dc4383870d031a06140e381db175e07c43868707136605348e741f18e121c1c3868c9b05d21c7c2b58351069e033451c8051044e07c20a6c7090e0e1c3464d82e90a0e1bf42b2855f068a0cf402380490be61b342ec84f1059e4882090c17b015e1c543bb87090e0e1c3464d82e90e1632640908c1b065618ac91841218c620a7c13340b38016061401d40b1815e1c54383870d065618ac059814d0e3e1c1c386856b069e0d440688a390e12326c2838169015e1c543a1832b0c5602cc90880530322048464785690162455a059c70d0e0e0484647856b069e0d4438f80d114721efc3848c9b0a0e15a42b280b308fa0d541af819100a610fc1f5432b8e1a1c1c057871510821c2464d82e90a0e1bf436740b38e0e1c341a8834b0ad2041c54880df183615ac1a7871f01a228e463191ed016606140288bae829b318c383870d0ad60d3c1a8871f01a228e42b4834b020e329c00d8a9082431c1c38688410e12326c17485070e16326437e862f0d9d02ce383870d0ad60d3c1a8871f01a228e42b4834b1946006c0838a9081631c1c386856b069e0d4438f80d1147202bc38a87430e12326c174850702d202c41af819100a604e40848d0e816331d42b58569076e15a41a8834b020e126487b80f4815f1c24383870d19360ba40b4871f0e16326437e856b0ad215941a8834f0e6e20b40578c1b01622a4425c82a501fa03ec00b80e101a2323c51c801900362dbc631812102f606145d78051029a0efc059847c829b089c1aa835f032210fc3ba41218dfa0d3c1a5834504ee07ac059c62b0b461a0a058c82d0e3e1c1c385870d19321bf42b58351069e02cc64984ab024228e40688d6f005e00c45b785cd0546333c6818681026202c2090c7070e161c3464c80b3192602bc60d814d06560a8c0908b6e86571c1c38680af183602cc649878f02d21c24383870d19360ba437e882d0e163264255814d06661f8c2b4835106960d1408381210656002c63882770c561a0a195c351069615a408380ab0e0e1c344d9803b000e1c1c385870d193212ac3848c9b0a0e05a438f86fd0ad6157c1958b050a560c3c2ab8bf9087e10e40c88c8519b202741e8839f084d0cae38687070abe0d44073820706020c246228bf90132047a090c351069615a408380170e0e1c2c3868c9909561f8c39587091936141c0b489b30dfa00d40148c630886155c8d380b90a56325c03f8b0522f6048400340b38e0e1c343c7870919360ba40b4870b19321bf407480eb160a081c14c830b06661c1c38680af18361d340b4871f0e1632642b5856906a20d3c1a581070166053451c802f019a35bc2e6807f1a06333c098814a829b1c7c38687070456089c5b79165175d02ce3868707006200d451c822b16dd02be3c7874d0e6e1c24383870d19360ba40b4871f0e16326437e856b06a20d3c14f876b152205342a584ab192603a40758b05040e0c2c199815300fe033451c80b30e1a1c1c19580af02a603a458240b38e0e1c343858c99029a12d463184ab1926152c39b876b15220a7c3c7874d0e12326c17481690e3e1bf407480eb160a081c185833302a608ac0598b6f006a328a0a6c7070e1a1c2c64c87370ed62a4414f8709193618c4129882d0e5605a438f89b30dfa15a41a8834b0d0635440728107191e005c6388007029a35bc51c916119a6445c05d51618e3e1c34383843f08860644631835f19b1445e00b871f0e1a1c1c1a78345067a08ac113822116de2ebc5fc803518c608042219203016a01fc1074d6f805e00c48fa414d86a21c1c386870b19321cdc3b58a911aa20a7c3848c9b0c621bf4416867f0f1e1d3417481690e3e15ac1a781310162324c07480eb160a081c185814b066601fc0578d6e81631f8c3a687090e0e1c3464d850702d21c7c3858c990dfa15ac1a8834f0cae081c0738b050a56155c0a6807f016235be0668a389aa31c1c385870d19321c2464d863104a628b46834c71805600a48fa476b853e05a425c80df01f51c7e38487070e1a326c3858c99009e1c7c548816b09720a943b58c1b18e215941a8834502861c1c3869117136646d2684cd091a0d1dae912870d0e160d2c1a28d510ed631d42cc8d6f04dd1dae38687071aa248cc9178b6f23ce05ec912819b0e0e1c2c3868c990e3e2a4415284b902d626cc8b08a39003208ac07e81bd0e7620443b551618ad60d441a79160a46748bc6a891170e3e0d2c1a28037246209b42c78d51222e1c1c38689b3246548be6a8922f0e0e1c3488b871f136615ac2b4834b068a0efc01b923104da1644919c05b032948160b59204a4630d2c1a28270a45f445c38f803d23d93546383870d1aa21c7c1a5834504da05ec0c28baf245e03ba88ac70b0e124452917c7090e0e1c3464d82e71aa2) (ReplayFast.packedGroup 6 0x28ec00b816b0c56062c2d18774901b00942c4818b1476478c2d1862b0e121c1c3858c9d015e1c3437e856b0abe0d3c19e8c670b9a171422084b50b2e2a9455a8a9300720a9405e8683085a085c4178c8b17fa20c43028223101a184a55ac7090e0e26e4057856b0abe0d3c19e8007005e01149008041147a10941078b0719162ff4040860519d12a961a2818b14761c3438585cd03b60d3c100920e804b28ec0c585a30c561c24383870b193a02bc38686fd156a319c2e684b5005200945498a3d054a2a9255ac7090e0e062c2d1862b0e16327405786fd0056009c5498a3d054a12e4552c683105e20c44068bc8947716241a8856b0ad20d2c1a2810714761d0c8b183b701662a4454cc00f04d92a46383870913721264003920101e128ee384870b0696062c2c4870d0b9a17142cc86492352483a3b5c05d000d062e38487070e1632744dc80af06a215a42b2834b068a062c0a1814700861dac0838a931476319c2d28cb9003628f402f800694771c243838351068a15940c581470286010c4dc8777a366001a3b5c3450aca0d440c581470286010c38487071372476a0c5c7070e121dac60e870b193a26e405783510ad615a41a7834b0e861ddc08383bf1526319c8f885a5196a28f465c80b3019e007c0208b7303d6062c00347778e861c1c3848ae502d21c2c64e80af0ad615a400b8a3b054a12e43bb85a50b4e319c5b983b5006602cc51e804f045e111469b47778e121c1c3858c9d147612e415280170eee2b9251dc0170e861c243838ae502d218ac3858c9d015e1bf42b58569152628ec1da8031006a02cc51e8b73009e08bc22285a7054602ec39884990fd6325441a8c2694771c1c384876b15ca18ac3858c9d015e1bf463384410b4a12d451d8b73045a0a8c341882f1062203430a4a3b9a061c1c3848a93183a26e4014802f000e28f451d80d31a2128ee38487070086333c8b28051176121062c4870b0e12470a3c7c2a3054a2dcc01a8a928eef05a431587758dfa1dc634188350fd61cf407e476b8b121c2c38483e784a619221e9c7090e0e0d442b2855f068a0cf402483d300960b240b2814518920f9c57247538b061d262ca857e8c9747cc63341918a0e48442f186ce81670644059870d0e1217dc3a4870b0e120d2c1a28753000e0d94009826d0c951d4e1a5834502ee09b48ff47498ad6159420485db07a91d0e2c79114832302cc1a783450b1208040bb81908e2b05ac15284b901f6486c34145e390920f463f5874884cf165c1df41f18e1a1c2c0f841918322001a0f8c5970b8d06460c791628263333c68881311a05063601380d0831334346a682bf1a7902ce31587070aca0d441a2833d0166051413380490e2a16241648753031a1d0c1e881f1032202640c48add15862a6408b8d0c83130d1419e82c90ea6162438383e718862bdc08791151a2206242f141f1868a0cf4164856506a20514057870703e21dc4620860519a21dac68947718aca0d141a88145067a0b240f88707015e34340888c7f0c0a33443b5c1311a0907c638380af0e122b9456a8add158618140f84743868a0cf416480490ea6063403f87090e0e026c04e81910e862b9454c8add15861a9c08b8d14831b1c24383818c8ea71c2438385650abe13c42ec86ba8e870d1419e82c907ce05a438487070dfa31246218af70a0e0ba43678525061e043c38fc84b02a21c7638e875287cf1c1c1f38d0c8e2b099c02485650e1a1c242b583d50aea17dc88a840887ab1c3438486be84cf02cc386870904ce013405883d50d7f16242f945fba28e18522f1c0af0e161c1c62385a716790f9e088810d16010f46386870b0b2e171c1c1839d03110cae2c7857e831315ac2b2840918d206240c2916284cf02cc002870d0e1215ac2b4834f068a0cf402682010bb6162489085f107a208541338c750b3e0e0c0d581c7077d099e0598565068a0d440a2833d069e0b24026870d0e12176c2c485f107a61c1c35f8215032243dc1038267033a34ba133c58922c615ac1a78351019a1c1c8b2826713d9064638381911569099e1a7833d068a02cc02685db0e1a1c242c485f107a2085438383d305921afc002916504ce43dc2cf81aa84cf081c057822f088a05b42b2834506a205141a7834b067a08540d48267199206441958d0b026233c2195c7090e0e067489f8b6b16e62cf40f8c6a71b090646384870717fa2fcc8e28bcc81670014057870d0e161c24383856b0aca157c1a8834f068a0cf40258047019a051c0598191087a28b42c485f722ca17c42bc85d90856085416585c7035643dc103867303e205b4117826700a6331c665827d19a9099e057870b0e121c1c5718ae515862a9456a8ab505320b7418085a70c0a45220f8c0af0e161c1c51d89ed1416169c0ce8d3481670d44025856b069e011c06680050e1a1c2c384858923f246540f885f3016619220f8c56b0abe15e42158382816716241a783450bc608048b2857f238202cc2cd859f21ee081c0f891f51a6a35fc13e8d4e83e302bc385870718ca28ec8f98b70815f1c34383856506a20d1438f80af028e2b820c6c5d90d7d048610085f281631c3438485f6815f1c24383870d19360ba4283870b19321bf41a58345015e1c5442080b116761b3c2fd8c1a816302bc38a88410f7e1c24383870d19360ba4283871f1366))) (q (q (ReplayFast.packedGroup 6 0x7c603587090e0e1c2c64e80af18ce16940f885550b9f00946be8d290e121c1c1a583451585155605787090e0e319c220870b193a12d4013836f0b4a0e543d887eb106a01ac012870d0dfa0d2c1a285970b8a161413b8ab51ab230720f8c7090e0e319c1a8856b069e005c0678a3d015a07c21cbc35f231e02c2035c17b004e009438487070e1632744dc80af0e1a0d442b5834f00d628f406780cd0016155463385a50b9e192c1cb85970f01192e2c9876b06d1155601287090e0e1c2c64e80af073e0ea4019839716e6169c6be406b804e009438487070e16327405783510ad215941a2806b001615540a38ae50c960e7c1d4847d072e32446be8d0719a603942d38051183a2dcc0c28bb08c971c24383806b002e02bc222802706de1c2c64e86fd18ce169425a83950eea1ec22aac017015e1114117816d004e0dbc38487070e16327402780bb0e661e643d9855518ce169425a83948aab009c01287090e0e1c2c64e80af073e0ea41cb8d7d0b4e2dcc01a8a90872f1c24383870b193a00941cb873f1aba19f410b8d6480d71c2438389b900d6003c9134413804a1c24383870b193a0e5e68482178b3643e20f8c7070e120d441a58569020e2a4c012870b193a02bc00d8397197a1cfc653406b8e0e1c241a8834b0ad2041c549817b004e00940578565068a051c2098ae501c2037c6488c1d08fa164c035805100a62ec463b818506be2dcc0f8864a80d70d5438487070e163274057834b067a328c1cb801918ce2dcc1af8cc30161009e384870706a215ac2b4834f0696009c0678a3d00d6041c549841301fa155410b83bc8aab01ac38387090ad60d3c1a88027019e28f43858c9d015e319c2d2855519ca32e40568cce8aab1c1c384856b069e0d4401380cf147a085e63a82168827330465380ad19ad01ae384870700d62b94027856b069e0d4401380cf147a1c2c64e80af0ad20d2c0838a9308261dbc1aa839718ce1e3c00c8b730aaa335c67e8aa51a091e3e0138ca5196e2a9465d439789721114117816d0b4a006c05d83970e661e643d9476f8e0e1c241a8834b0ad2041c54980250ad615941db847d18ce324400d80e1194d104e01287090e0e15ac2b48011001e0edc55a8d6318cd01ae3848707137243bc003806d00d628ec5d840278e121c1c3858c9d015e005c01385a50b4e319c5b9873d006a00cc5498a3d02d60a9425c8445082634da2aac0250e121c1c1a5834515ca038406f8c91183a0d7c13b818500f9104e3838709015e1c2c64e80270b4a319c2d38b73006628f420981c7042d104e02780af0e0e1c243858c9d004e169463385a716e600d454980fd07ef0094384870706960d14683827719de307412d8cfa81fb0094384870706a215941a58345028e09dc57280df1839009e38487070e163274209878f08261cf407e83b107ee1c1c3848027147a005c56e88150f321dbc407881110661c2c64e86fd0aaa2dcc01a81db152612e455a868295bb02bc37e86148aab06fc0cd8216804f104c384870713720d442b5834f004e03342aa8a3b00b62ec251dc7090e1a07b42fb45558e121c1c4dc876a8aa70384280920487ef005c01287090e0e1c2c64e80af06a215ac2b48565069e15542a98445087a28f463b80cd006600c40348067009e2dcc5498bb115ca0a8c172920501c228ea07ec4130e7a02bc38487070dfa0d442b585690abe0d3c67283b51ad62a9407e8613088a10dc21e8a3d191631dc06683f7084d03f620980251afa1cf400b87090e0e1c2c64e834b068a203c40a88110f321dbc07e8a93006a2dcc15181c102f62b0e681827704c2307207ec73b193e1c24383870b193a0a9425c80fc8e7b02bc3848707045a08bc5b980331479104e00b80250e121c1c3858c9d015e1bf46338441096a104c549873d1afa33946b58d030e7e0e5c3d887eb10262a9430990d9045e2dcc0178a3c954b1c24383856b0abe1054552473f804a1c2438385690aca0d542358a3a8e7b1c1c384841315261c2c38685cd03a600bc51e82178ad6157c1a7833d042d104e38487070e16327463384b5015e110400b870d0dfa05ac15280fd0e7a1cfc3f58799106a1ecc341839706aa104c2e681db156b009438487070e1632742b4856506960d1413b847d08d330743198c9088271c24383870b193a1bf41528c67096a005c0b580fd015e110439f87990f660e543f6856b0abe3394234855708262a962168c8a88d302bc384870718ce110400b870b193a12d40b582a501fa1cfc3cc87b3072e0d5437e873d0fd620d434180250ad215942348a3b88fa324210bc42d042e1c243838c8b015e2ff430287090e0e322c5fe808519d120be409880d8fd61cc23b8c22f088a02da3b6c83507a71fac39e818b82d603f2012c18b0b4618ac38487070e16327437e83510aca0d1451d80170eda051c5728169004a2a4c15284b90ee100963848707068a15941a8876d028e2b940b4818b1476203401280170b46162438589b90ad600c451e8647000e20bc0298c7707a64652417c0af088a08bc37e80bb0e621dd63f5881317911db60c58a3b101a00942c491e3002e168c38487070e1632744dc80af0dfa0d3c19e804f0eea2a4c0188035147a2dcc0b6822f088a0a8c05d8731000e1fac020876d1026083c0df8613227e2ff23bac7090e0e1c2c64e84b9054a) (ReplayFast.packedGroup 6 0x8041c58b6b030a3194324880e979b351c6a68d4b178f1b845b74bc58f520dda5b5c70b0e0e02bc8fa8b6b0b5231925d8c5a70b522f5258fcbf5163e16ac5e94baf89d611925b8c15501ed2cf63dc8b3c831b28f43868707187a180c62040638f7215ec2bc83510ad60d3c20f83db014a1264003838100c606323f8c7f121d51fd63fa857080df1ee42bd85790ae61c34384856b0aca0d3c1a285f10be6001c0378409002608025b7cd4b069e0cf41a583451a5a31cc8a94b3d82aa2cf40504b5b96b22d6c2d28b4096d71c2c38391f516e12cf63dc857b0aca0d14003812700be051a103c70b0e0e081a3bac70d0e162f8c5f085a5179d081e3ba82070caa194c5e242078e0e1c2c3ba82070cae2fc2583c1550151200641d8800960b44cc0d14b01a24a068a3fcc7f90ae12bde3f8857095c71ee42bd856b0ad20ed489483bc95bb18943148d52804b1aa4353802495872ad463f86a518f92ad63848707187631043518c3e95230e2c1ac4a3d8c12181405748078e86361a3f9c19f0c4a44923dcc5790ae61c343848807244617c41fa83e11a86351c2ea8a3d19ba013420883c90f7220943f98a911a9a44f4552c7431a912a462bc87090e0e1aec09286b8947b0d3c1a2834b067a011c68680d319ed28ee2b890e706e528e620285f0900f488c4034835979e31543018c4e900f15e42b9870d0e1215ac2b28807106710242f8480f8cfa3522403c04b1a1d1ece00d822700a248723d8c705045a16a430a478f8baa182c1e487bb100d1e0629b86fa8eeb2f1c8838bee8777116412180ce87730ee42b383ba8edf113c285856c8c271c14309476b88ae03323b3c6450a261b720a3c171028d1c7e17486cc8a4b13e4380852502ce0b743538117060a1c7c366473f8b02151419386fb0df21cf62ca91548e6300342c291e48e5f162c1b4464b8b160db22e7c4bd0a7611242b645558b7a16fc01d446986ae10ec1f544138aae48340a94397822e1a9c1238fa8872712bc1ab839286c70d8c505822314710d8e117822117f109de0b482e500a204ea098c70109fe18d436740b184b6098479d406b8aae482c07d4027808a0f62012c02500d6009c020813080d701ac004800f0aa900960358025016209dc0058ab51a9109de2b2856b00d609dc2048027009204c213bc0af0e0e1c2463b843d01621c2c64e870d069e0d142fb82010b1a17c42bc85db04ee28f41b1803303b6471c633436380d61c24383870b193a02bc3868b730b8e169c1cb42778162005c013807f0e121c1c3858c9d015e1bf41a88565068a05b411780b90e621cbc3f5881110261cec5e485a50b4e319c5b9803522ca2a4c60e82a5097203fc06f814715c902c603587090e0e1c2c64e80af0e1a15ac2b4834f068a09dc63b80b104020d8c2c683bf0be2319c2ed85a5072f35cc6ae83e3199d0d8e2d187070e1209dc63b856b069e0d440688a3d02da01ac013807f015e1c3437e8581179217c440985db0fd61cc43b88d3f07c6350a13bc56b069e0d44068806b004e1c2438685690aca0d1419e84090092176c13b841f014a08442cf8383077e160463a812084ef02bc38387090ad60d3c1a880d1147a1114117816d00d6009c03f870b193a1bf42b483b718ce16945e488130fd61cc469f8d41071a02e2035c02700fe1c2438380af0e1a1c2c37e83510ad615a42b2834f06960d1403585a30e6609dc0988041008e05145728169072e034451e822f088a2f2440987eb0e6202e43b8805318ee0d8c0838a9300360384633919b19210e5e2c283b10b9a17140ed857902410d8e01382770262010466080251a0e1c243838565008e0d141a8814515ca01ac399870b193a15ac2b4834f069603440838ca7147a2a4c00c801b00a601445b98c6718ee2ec48cd916508d109de01287090e0e1c2c64e83510ad615a42b2834f06960d1400680110026051c0688277020e2b9451e8c1d1526037c6838ca70c66006c648836318cd04c638487071372001a07ec767034101ae38487070e1632744dc80af0ad615a403580fd026216942d38c6716e600b41de41318e0e1c2407e89b90b9e004c00340fd80d6009c03f87090e0e1c2c64e80af06a215ac2b48565068a0104023814515ca05a409885a50b4e319c5b983bd0066005c39e8035147a2a4c22282a5097202e439788110e7603fc07080df01fa324460e835f030a02c2098c7090e0e15940138041068a0d4409841f18b160daa035c0270e121c1c3858c9d137202bc1a88565068a07c463385a500d644dc0038131808e05140988ae480d70034009806a83e30e7c1a587070e121c2c64e80af03e2169c5b9802700d6004c4dc83510ad215941a29137000e011c0a28ae5020e104c54980e101be32441cb8c1c83e300946be87090e0e0d2c1a28d0304e2353c12e8c1c80d71c24383870b193a02bc1a7834b03d62dcc2d385ce804f1c24383870b193a02bc1a7834b004e01ac0f8864b0e6633942d285a718ce2dcc1cf81ea8e671c343858597073a487a325c06b03e2009455a8cea87ef080420485f683e301ac01381f107ee0ea41ce8555804a1c2438383510ad215941a5834504ee041c55a847d183a2a4c2aa8d0687ef07c40358027004a1c24383870b193a02bc2b48565069e0d2c1a282770b9e30742d38b7303d60e7c01a83f708fa2a4c2aac0e31921)) (q (ReplayFast.packedGroup 6 0xe741c24c71a3b20dd2634c4bf0d311ed63da83c898cf0a3c631c2ab01e131561c783748c7319f431c4c51858a314259dc593167531461638352989f146c624c2fd028d311e41687730d953116129864c98870e341ba4c419a3e1e5a61fc04702aa10bc051820b01a130f60d881aa9867010c88c4c278b260db25f1c59300260db2522c17714892cee0098198957f0f241c483e106d1291e0bb9142948b003c8da484f881e0dda421d1dd0fc920ee1869176907305a48d1483182d233ca3d9c4430f6506460b4819090370b8488548178e022afa166c69f0599154e25985528e7f1c1c39f4811948a291a402c06322591ff60258be28e2b1c0c38a439388760e4a234c4fd08d11c7e380871e8fd71c0c59d47dd8e0a485a3ccc2af22b11a0e38186828d031c0c340413982d204e209bc169026d04d60b48134827705a409d46e98dfe1ba2375c6ff0dd51b9637f86e48dcf1bfc37340b582da02d233fc7030cfd1b2638086c8817705b405d40b782da02da30ac7050c2903fe0b580fe81f705ac07d46cb8e021b2a367c7010d9d1b1e38086c68d9b1c0436646118e0a18423c4c7990f111e2e3f587dc8ea31fac3a847238f161c8a390c78b0e411f1e40887c68f8320443e047d790621f5a3e6c8310f991eb641887ac8fb7210c3ed47bf90861efa3c2c8430f091f6642787d88ff7201440d47f790761ff23f6c839102d1f9e41c87fa8ae31fdc2b845578fda155a3f2c7e70aad1f8e3f285568fc31f8c2ab47958fc2155a199c79506651e4e3c98332983b1b842e9860c829f059c0a7415182ce05420a5c167029502e60b680b882a7059c0a947b188821ec23c0c7070f011d9e384876698371c2c8b5476b82ea1daa0a6c013029904c617181308ee305b43b84bc98e0a2f2208fc16f023d2fc615791a897c3113c8ca4bc1947a4502068c17501a1032e0ba80ca819f05d4067414382e2050a066c175019905060b88140828b05c40a2461d8e1a18725d8c70521b1041e0b98106835305e40d441ab82f206aa5b5c5db22411a76385869c835b05e40d641af82f206ba37dc7070df51a6e385869a8d331c2c34c46978e161a5a34ac70b0d2906560bb8194832f05dc0cb419382ee064a0ccc177033105960b781648df31c1c37c46f78e0e1bda37ac7070de91b7638486dc877705d41dd4b5b85f245f23b4c8310ed11e5e1998557230e1e5a3c6c78d06652c8619987990f2d2c1e0aa80a29007010405e8076885f011c58344298ae2437c4014219885e1574214421384260ce410c42cd8aca157c1a2833d09e20b340124b1f98ea018c386870b0b8e478c8f547ef8baa0f223abd0e50ead1d563aa81808f731fbc2b847118e220f3426787b908c92b8e2ea9104958700341de4ab58e161c1c0578c890b4a3152419cb21081a338a3dcc47f21d11e9661883748ceb43fc1e6437d98660dca1a8cc3106b1009655a802506a1081e057870d0e12081a1a8c7090e0e2b0a103cc3d0d4a320a0f5c1552371061e00491b482ff018c879406f84b605fa031c34f069615ec3dc820700c6165c2cf91cc80c7081c3dc857b0af215cc3868709000e018c0c385f280c7157c2b5806300fe01bc21682070af21ee41a88be30af6001c2cc85730e1a1c242b2834f069607ac006800910650d46031807f00de081c0d387b90af60d442b4834b22f603bc5b5800680df01bc1be85a317e2081e031807f069e0cf41038599042a19d43d28b1f1a8919d610385991a8a081c2cf855f0ad6018c03f842d0f7215e433a8be30f4a2c843b04675868a0cf403782cb040e167c2af856b00c601fc2168189031a43c2103c06300fe0d3c1a5833d041e081c037837d0b2e166c24c8bf317610df60318bf30abe15ac03f842d069e0cf410787b90af21c34384870706960d14165837d17c62c845f38be517c22f2c33a86a50b2a2f046c4437d868a0cf4165806317e6157c2b5807f085a0d3c107818906fa2f2a33ac6751a690df60318d41082a351a103c20706fa166c6a5437d869e0cf4031807f041e2fcc58f85a315c5081e1a7833d00c601fc107834b0ca20a3c5ad8bf3163e0df41034b5b8ca2168c2d047a58b3e1664571465f8cfa197a3b0c70d16b61d842d585a7189d1d86386870b190216a4628467580c62c842bc91b10e161c1c2d08d6b1af636046b985fd0d460f343db883b0f4a1d841bb911d08fe09e433a4bfd836e06825e0c28f17812f8e27583de97832f04385870717ce19545f14bf98e122fbe3838bd589d21ae2413c805104d2c6e386870b16362f8c2d38be096bf02bc64485a716bd2ec66bf828f040d2c7e3858b1e96b71c343858b5a96432fbc5ea8d6c963f2c7c5d88b210b4a2c5a5f9cd2f0412351a5f8c7b90af6473a5f7c411082a35a25eac40f1ae900a601480f48eab15c48de8754906b1c343838834834744ec0d14825904a200a387c5d30c4a1b843874bcf8f360d725e6c83b0f4a0dda41ec5d709a20f32387c6ab0e1e20f258fc70d0e162c7a5b5c029020d2cf62e986e1104a200c306480f99122f8c3018c8080df1c1c2bc87092261018e2bc91b1069e0cf40378cdd101e167c1088062901f0d3c19e834b068a203c2ce82110596454c59e8cec901f35046a38d4d0af215cc386870b0e121c1c2b58569069e0d146a586e1179a16646a285f10be60fd41fe8d3f076a) (q (ReplayFast.packedGroup 6 0x9e44038805906a19444024a31842e362241acd4b1067085c01246fd804a1ccc6a240af8e16018c3838673004a06bc2c581210afe17642e8867d0c3e201437e8af700c606bc419832b015d20ce41187f700c60cac0ce865b19da16ba407ca3d0e1a1c2c383880e900b00943998d450b16018c090857f0bb217446a68d4b0eeb188433e86e10bfb197441387f4815f1ccc385870717f602bc1a7834b0b4e16945928d0317b10f261a7834b068a0cf489f8d2c865735343708d4a831b17f42b8403395ee1fdc2d740259a8e00cc2c0870d00c61c2c2e283890e120d3c1a2832b004a063463a82010bee0f846a08363881a175489a83c8859f35346a486211475063601985810e1a018c38585c5195a0cac2ea83890ad6157c2128709059e06346a083730f4e449c1e483e10be2176421782cd1a990b3e19582cf0822103467042cf806616041a7834b068a0cf46a08cdd1a5a2fcc40240258e161c3403180330b02171c2e28cad0ad6157c2128025059e076c8848775227e0d8c6a04775804a1bf61a7834b068a0cf469642cf8e1a1c242b58569069e0d2c1db81e1080a07f42fb402586561c340198581195a1c2458f8405002217c41b685d91a8215ac2af8425081a00940bc8c32804b157c1a2833d1af60b3c0128d4c8d4705e489b43638e161c3403185c7069e0d2c0cd880503c24424419403380660cae6568d428243162c38687090afa28e409040338066351a103d1dd10a900ce019818d881a3502090c70d0e120d3c1a281770afa0482019d0df0b16018c3868709069e0d1401985d90be217cc2028d04824b071c0d540338656437c2b585690abe32b42128775106a0ef400685d50e161c1c6a08d451a9a00cc0928b5e8067353441a8063006600d4092818d17e60dcc0d790e5051a2b7457b418d8e1a1c1c1b18bc1002e0d1419e8cdd2212029437e804706060b3c0c6412597821c341a2833d0c061a8c4cb8207024a31ea37ec70b0e0e1bf42b28345015e32245188a8b02da111405c82a5101a0ccc174814715a90cae86f856b0ad2157c65684250eea20d41de800d1a8a2c6c1958d4d0e122f943838be7124a0d1419e86a50d462f2c5ef8125859e0494003432b8ad6157c6568425124a162c031870d0e1217642f885f3065635242029165176d1dd6656856b0abe10941c48d41081a2fd43ba8d4497eb35142b5855f195a10945e08d41081a0e242ea90df156a180c5fa8d4d0d421a8c8824bf58e1a265c2c5806322a928f651e870d0e161c1c5fa860117f5291e2ec8a46a1bf351c2b4856b076a157c656842521bd439e2c685f09acf35c46b3838b1b010f9e385870907ce060a1fbc70d0e1215ac2b2834f068a0fda656cb6b197232b46a385690ad60ed486fd215106934d62ed804507fa0f6a694c5db00c61c34384834f068a17cc2f883fd1a0b341410048358e1a1c1c41a8a3d17a618045ec4d1b8ae216e469f921506b132e65b585db00c61c3438587090ad615a41a783450b0217142f985f10b8e0edc1fe81db040132b66568b6b8b162daa1a8c38b06a130c66188372995b32b420592151a7e35041a8c35106e532be0bb858d0afd32b62af856b085a01242ed870d0e1215a41a7834507c217dc2f885770b1a162c10083b521be439c6568063035634748748cae995b018c05e81ab195e32b468d81b71a5132be69a8cb9036a32ba69ac1b3037634d286fc70d0e120f842fb834f068a0f0402485db0be215dc2c6820121ce437c0308006a1bf013c2b4856b076a01fc86f8cb521d3002401d50e7869e477a86fc70d0e122d1c5a489e1087a140c3b883e921b31efc3954fad8bb60f6a3bbc0410eed3cee156869a9aff05b43f287e30e321ce405c832d01fd35f626384c108c135ee28484f09aeb004c1b44d73864605926b7c035056a041a2d6c67d0b5935b618e8d6b85560a3a6b4c40d0791359607b80ef0982041a6b1c7732325334e2338cd29abb03547a74d59810a02e26a9c0d31ce5354613e81a09a9f0c641644d3d88fe34de23384609a5f3eb406b909c88bf11fc233845e9a2b11fc689c4ed08c9344616486c29a1f4064686c0d51e39342e17582c89a1313b48704d0785e608c41a94d0582ee15fa3e2c4170f8a184a681c39f03d133f68718571224e1ea455f4cf38b3233ca67dc40f079133ce0e481aa99e345cc3754cef84d247da676c38908fe0e12675c4cf21c133a62b9838299cb133c232847f18fd32161d88c8480fb12648d78385089201f2671c46708c501f61c28465074a329a03cc07d000201e266cc6c10d760c843c04cd7801200f266ac2ad0d31334e2678462957f103c55f837299a312542324ccf81d21192664d0e30ae2449c2dc83cb099e3322665c47f06e93326231846706b9331e23d836a998713b42314cc189320e1265ec58f08f60db265dc5c90b8a0adc34c4cb7836a365a653c4d909c215b2652c4bd08c1328e0088368993f11dc2314c9d88f611820e8c59903a132662b8840f178907460e882850359324e6498285020e03c40aa81590855325e0e681aa82e304a40b8813d0ad932562c1857e992716640d680f503a2041a391c2d70f2d01661ac80590e461e82648c2350421323e1cc83829917476463f4c85801a45a2640c44706d10e762cb839c98ff10341bb4c7d8ea20cca63bc4cf079931ce8c18852873b) (ReplayFast.packedGroup 6 0x13a42324bf983a606aa5fac4bd0e852fce20883cc8e4b142c204408d879a1c940464bef84720bb41684be788d60d6a0b9c17502e6002c0e380368a2f145c36e4bdf8f521ffa5eac5790ae62f2e2fc85f308a218725e3c4bb178314ec1694bb789d20f725b7c2f902852dae3358cd496bf12fc34d4b1f8936118258dc3010526464a583c50700ae2ad609c85e30d992a9614f86310cfd28f629e83210cde1bda518c3f51f5928b626682b9020d21060048146904f041c398847d093614242324803899a1a723fbc57b0aee171a3cfc4e908c51e662028ca28f1f142c28884628eef01ec03a823b019d1dbe2ec915a804b0094683407d804a01f20b8c02502e11d860128ca68eab00946284743804a1dba2e7c0250b9d1cce01291988e2f00943cc456d804a46721a9c02523150b4e012856c85a300941a9427585a20cd4169427384ea0cfc139460d8cb21832386c3e108160f6a103c2070c251c2e3cf835a8e13107c1ef47078a620c4c8cf46fd86261baa350c53106261e5a32ec4ed025115ae2be86b902461aea2b4c1390ee2159638c87468abf06dc0cf4429802606521a7c047160d0d2e3128570868b0024401433d87c61c5a167cc1d0c4a10a2166d125223903f60d980fc8313012c27583dc82ff006c90e41218016071c01e40b380160622057c741240e053a012c0af004a350a031c1b5033d0096012806301660e246604025824202cc012834f067a05fc2ba85770b1632d41a580092395085e0f1803a82ff3504166817e8313071c0ca417f831205fc09080b307120094101870d0e161c241a78345242a35141678405071e0f846588761156a351c0e385d50f1e08042d285f3190e1c5c2ec86a11a9905fe057856b0abe1092090c0b30712018c386870b0b021712059c0250e1a1c241a78345067a05fc2c580b3024217cc2f88405040231d41084121842e02cc0bf858b0e1a018c38585c7036202bc0128707069e0cf42e8821118ea069433981211af235dc692861f0ff21d7467f83e784c2060a090c17f01661ccc0908d41059b10346a341218e16018c386817f0b1602cc012834f0e660cf41088a3d015e15ac2af8425042a04842e283b10ad644dc61f82cc842f05fc05981210b161c34031870b0b8a171c012834f067a085c5169165226e0852059c0b31a8905fe0598d45004a0d3c19e858102fe2c7c108417f82fe0f840c48c750b021c34031870b0b8e06c438483e70ba217cc0f685651a7d0f9e0bf83e11a7e1c2c38680630b02171c0c48c7503621c242b281ed0be6176468e83590f4216e43ae83e70ad2352431085708b5b187c2b845699b0e28c42b84565987234720bfc70b0e1a018c2c085c7004a06240d28c7503621c2438385f70be207b42e8867302fe35246a58d1d0c3e1d520bfc581031231d488840b382fe02ca195c1b5030244e40cf40b381660cac6a643f78b1215fa195c5d92361085e3868709108217da0c4c025069e0cf410840b383121a7c2d18025069e0cf46a582171a9208541088d4702f20cac1fb877701650fde2b585690e860ed210bc625015e350c2eb82170cfa00943fa8af7104e1fdc32e85af04f206c4031834f067a06b4108434b815e1c34384856b0aca102487383f6859f162c3868709069e0d142fb8d750e5e0044100418983121c2c3838aa51a9619f463282178dc2351a0c4c0af0312352c3128d431a7e35242eb85890e161c2437e86468313352c33e834f06960d1419e8d3f18b233da057c0af0312174c6a341898bb62fe46a640af859e2c6c2ed82170b5a32e45b58b5f16de15a42b583b51ace355431187b921f602bc33e8d890ae21ea46b880630e161c1c6658670815f0d1419e82cb0e1630dc0c4804b09d602bc1ee4b6f97f23602167c2170c422dac2d68cb90bb61c3438482cf0b1a17c41f08d1a859f085c3108b5f16d616b465c870d0e120b3c2fb83e1242a46fa167c2170d3e2dac2d68cb90c560d3c1a282011a6a102c6a09215059d28ee1c58a3a96bf2dac69f465b8cfa196a58dc5db17f1203e27590e08b5b0094031834f067a085420f91ae87ab1ea41b942179a92176c384870d0b1217c41fe83d500c60d3c1a28caf040102be1f08358804b2c6c01285891a91009601280af042e352a057c0af1a8d0f263ad8180815f02bc2ed87090e0e0f242e98bd51a990f2630f80af004a018c3dc87f50fce209c5af8b6f0cfa203c20f83c9035e06ac13c81b10cba180c2d64b6f963616046a24b5f963616046a286510e161c1c33e8bfb06561c2405785db17dd2c6e69480ae8cbf187c32f4add8412067a56ac8fd1206180c4744a8b9266180449640af8e0e1c2405785d9226102be0578d4c9463187c5184a3d8bb23532057c0af1a8d28e6020883582ee474a419c7730fc1201e5e4882f0ee12016023812700be028237ec467030b1e6c1ad40af8d3e02bc012806310660cac5b781af030a0fdc34f80630ad615a42b2855f06960cf41478179035646bc24c842b070a1194020802d09e2324c1df418598ea018c2b585690356071c1df8cc0815f018c1a5833d106a194405786fd04f20a3c0d58d470dc220146a4858b004a1c3438587090c9202cc8f38185080a17da37ec063035e351c41a80af0ca22f1a057c8350dfa162c03181210afe17646c28a39015e201a51cc58b00c604842bf85d91b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec8f085568ceb103c33a884e8c771b1431d476d8eda45ca925c5811df91d7e3af91132481491692286cca1f743ec3dc478b8f1621228e8d1d1109538ce12c8e32a49306fc8dd8814a48f096c12c8f32a48b20fc3ec84d4a2a345441b950fba1f62a42921c4ef07bd490612c8182a47f0a9c1364c31871a30c23d0c38b0f561e841b9870d152102263938088a47b02f40394c3985b6154a618cc31187148ee1c58dd2a007189c3149002a4733f6c0db8fb6a46f16046dc5235871a0dca919c38d17cd20961c6837c8c17182c4128062a46308d41684407880e0b4a917c5351af5489e02283fb05a610641ed5225847a090c03b51c18f364702911c4bb08f94886175826e8d43059c350521f876600ea90dc019141d485e18a82d087f70fc41fd5215874600e2908ce8502e148362b9920ca41f0bbc0a14c3d8eba080c61e8182a41b121c6a28460a417175475a510d89a244325e0c3df222e2f02902c0d71d05480e755920181aa399a8ffc5590ab611f2742c5630ace11f2741ce851d0e103474151f99cda035475f51f388c247cc2324e6f81aa39ba8fbcec504b63b9a8fac28d0359476e11a80cea373060c8dc91db1d8d47ce284847ca3e30bb403c51ef864a1be20ffc1ff03f20b42731c0d51cc547b6260803ca3d70e341ad43a5874a47a62468384a3cf142428883dca3cb131434a51e3891211828efc38d1869476e12d82611cd1475e2748bb7178f2f1c1ef51d3898a11828e7c50905a50ea61d48384a39b128c1c251cb81aa39c28e3c5d71d751d663fd875887f70fec16951b397ea0f7a8d3c4e922d11a8637f86a090771bfc41d48438e0a210a8c5c16b231517ee0b685faa1e705b4879408d8baa0232413c4c7104d1c1e0b3870680fb165c03e4171808605c23c9c3010f2504860e381209a9705b46a54b1b85ae2c6a613cc2707b518e630f86388f6712dc3d9419185d2064287cc22f2365184e11186129b0f0aa46c34b0787ea43e2173c2e7160d463e31f91a6a2e712e48c7515b888a45ca892c59522b543c628390f083cf176c89241e583ce0d1c0f251158bb644526a4c4b91a912ede2ee8bb68e3f141c38f519b8b1a466a896c2f9225905be024816ea38b167c1c34d898b2e3622873c58d21cd441e1939106a387167c1c24cff82e633fa401c2b910052dae25f8b6a8f33162c3cc4ccb8636332a6b7c4cb1add35d62c98d74a3830e441ad51bd82f2475a8dcc1831ceb096c12c8e74a36f10541048b04a367111405b882f22e520964128762a363167414681aea35312d42d28680a34f0bdc15991a38dba158434e519f8a1a1b728cec231041d466e00781fd03291e4e16b82930f25184e30286129daf3b5c771840d1db50696119831d034a083a8ccc347068209b28cac5370df1463e1528680a31712e41528790a30f0694108517d8a0e1b3a2fdc22f088a17ea421c44510862f22410c7ed10411e263c4884a859f174c167517b893611928bbc49708c945ce1178610a2d7178c09c45df8bbe15fa8b4c5db008a0ff41ee516388f6118a2b2c565017545860ed8194a1e70a84879515b8b061a142e35159853a154a8abc7730d991bf629886fc988f311c34151538cc61bea879c019045643cc07f5143809e02ea140c78d0efa0a023f1c7e30fae12028a0c7190f2531f663e8152a27f143c5b74ce1a2423382638c38b18e144f61589139898e041a624c513189144d608d91318a1e051266bc0cd19ae033a896c0710a3144a611d80d0a24b0fd41ee408d882208240465121870a11241c3511b85e609b288cc2fb0462080288bc3dd088e0f7a88ac3ef031144462ec86d10d81442e225861ca21300048db51078a8a1bda87fc6470566193a133c55b0aba0e1c1338380978f111c3c78465178e118a876c00921d943e651890f78a6a0f720bac5d3224505be0ba816f083e028a057c0af026d43ce39c9228a1e30ba436550ef8b061a142e550eb89360a3a874c2af054e06b2692c3910cfa0d6c69285aea1cf003c0fe8198a1bf011c0aa81eb1f5b049c28781469b130ea41c1405987c601626c3c2a70b1a065a6c2c03d006e12f422b82d29b03105488d4d698baa35a26bcc22f088a184a6bbc3230a8a1bea6b8c2a50972359e0c58d55a3d202e26a6c081061e054a6a5c43f09fa1f8a6a4c2a50cfd351e18c8165092a14e42324d45898612ec1c24d438ab2158c2154d4183f607dc1684d3f864214f4696c66f0df51d9e17b87669a53176c6574d258b721ffa68ec049083e0f6a68dccad0c3a116401d4d078b321722682c59d0afd340e14481ae99ff071c00585870b3233cc0cb80b319db06b418e82a7004931962c981968243002c09082b1055631940cb4121806e1dac0904ce1877e0e1266accd519c2104420a908899c34254207908c99bb0c9c2a2816499ab3b1475f840d1d81332e29b86b50ded309e0098593184e0f746ba84c30a6a142422482d297eb14cc5fa4cb987c60d6265ac53f1ae51ed61f187b506b9146628c8146996306641578194804302b40104cad88aa1872653c2f717a9328e00581c718f5324e39080209913422c1c6907e990f14441694c7b832a0bcc0cb4c758166071c632c57303593166223842a98a319cc33c84bf0d3930fe2a086f88e431c843d04c39871a0d6261bc2b501dd2f7e5ef85ae986714d429d846497f7) (ReplayFast.packedGroup 6 0xb4a0e7c5d30599072e0e581cf05a1146e28d82fd0285375e99b8dcb1bae09746d55337a66e37fc1308db0a66f096c12c8dbc9c2338446e9825b1bf54c3e29d8369088e321a917c461245e119296cc6d90c9d4b1623d833aa42b254c00351338af60e8c96c921486770cec230419fa266067a4bbc9770afd34960db8d2486770cec9625231867648c2643c33b190d4b9619d930ea5bb0cec97252db86764b72965c33b25952f0619d8bc094d70cec5354bc786762f1a92cc33b25b5485e19d9216880f0cec20341c986760722913c33b24b1475e19d91d687f70cec1fd51cf8676489a0ffc33b03fd350619d8d409b0b0cec6c24bf586762fd25f7c33b17dd309e19d8c26804b0cec012407d867601f23b0c33b0ec11d5619d87548e870cec3a145cf8676173a399c33b0e6546ae19d91aa8e2f0cec38b435386760d4a169c33b05a50b4619d82d08c830cec2b983870a6a4484230920d239d16ee2b9828d035a19dc2dd82b70c82131434e4ce987da33a400083da99d30e641f68ce906d14c1637f830d2451319603491288b9b004c9828c650b0e35d41b585eb0b9217342ca84c50c860acc34c47b58ade1ed299ac0f125830aac083439f863a029a1bdc33b001a0e7c24c8381070a15cc1bd836b21c21e3c223847325814cce24a84e308c94cc62ec8d0486f715cc1bd83688853164c214532f892e344a996c58b07ea28c40008368a2cf0fd42ed85f0a2c3002c8b04d3b8b12459a67bc0df14f92bf610482ce87cf444c1f34a3f8366060a1a6c081010a2bf219dc33b1a750d262c585f886872aa451f80e315590cee1a4833b06860d3406a8cf6a6570fd4397436586ca118a35bc6b719294ca623d8b1ea64f1674992c5d9195d4c8e0f085c8a643007c4e6531f82520b22953c587254d4c761c58c34a6370f8c87e5319809202a298bc5d919b14c561da83bd001a192a989cea11d4a103474f4a6b8892173c1bc83b5077a163c0068a6aa2c3161c8b0531182ca0cd40a1530f8976144c169530d863e03d28bac52d0dfe08bc300917484cb0a4c1238264909b14a435286e9109a1b2a3edc3c309ee1f843ed84d4882f0dc420b4837837e46ec41b530b911e001a984c2f9040148c618e9230a60f08ec100478b8f161b2a982c59303294c0e4688006a6030bbc1644a7994f21a0a97fc51b028d4b9e22c92e69a730bd41364cf59a72035467a47e78936344a3d5c2f5028d1dee23c8462896306d41c5835106e60df43d187ab09fa444c3f38713030616bc0d082df053212c4319824901ba09943bd87d108dd4bf61878150a42f0a9c90b52fb8b2e15fa97cc0c903ba0ecc01f4c658026319297bd03b1f0e134481852dda3ce4b7297ac50b079e13c2979c50b09e14bc62c685f2a5df03843d94c598a6a3162976c2b101dd4bae3188816a5d30b5c974485988b218723a5c74b10b14ba614d878ca5cf090c06652e5863a08dc16852e38c9e191c26482b30d354b862fa85f125bf0bec28986dc978f15e45e383dca5bb12ec5e052db8a1212ec29982d2a5b311341c152d78c8e0bdc13652c5a58a0daa96ac17925a712fc34392ce87970f8c1e552d188aa17c2967c693099a03d407892cd863e0a3a965d11723560f7a91fc6490cee0bd491f52c984ea0b2c18c8128a58f14f436152c586da2fd423152c38a6e1192960c53505a54afe49c893d06e2250295ec17919774ae48024c8786d60da425d8c868eb315dc2bd8cba8c6f1d6431b52bb82ee09ca95cc0d51e2d4ade8298209200d4ad60bc8006a567082482352618b363fea07ec38d01f920ee294883a908705b442145fb8e0a17ea383c6ff0e0d34160bc8d0499db33b493051d78bba475a090c3470241196e30f865a83231c040c852978b064a5a309c4370c252c1e2ed8b06a4a7012c92952438096490a1d2c59707490ea62cb83a8a39b166c8e652b180963e0a0b7c04902dd4abe158826ea55b0bb416452ab8da21ae20b7c16f0af6001a0e4c58703914aa62cc81d303594a9e0ed92a58016065a0b7c049083e05ba951c17924254a8620f8386a2cf1b448b3529f8da217ca94ec1ed0bf1494e2ee9252a4871774921529ba13234d472b52998bb61d4a0e4c59903914a5e3428646a52b076c8cd5293a0ba175c82d52918da217c2947c5d50bae42a2946c53d0de94a2e36891110d762f5419c8780a5131754823528785520a3a942c3270df54a0e01e8039047e078a93ac6d124ea4442940c6d10c9d49fe13e911ca02b40542e9900ea4fb174c6f9527ba0ce174c83052798362466a8d2c7d5090919fe8d2867ea49f14f437c416f870605bc1c34c45a49e19c20b9c67b188904960b98124a36745340a9871d8e3a2162874c6850c9905be0b7841f23663472679c6850ce104966518125038e02cc0d6819704620c7487482d099db189c31490d4839333cc0e4819719da065293bd04b0c4a413293ac6b924e70c6c37d426b84d60662938c64f0c8e49be1598b5ea4db0e241c04fd5857e3f52935c5dd0afd3dc631386291ee149a679386271e69499e76486251d9549967d392638c4a3ea2930d0a70c4a42a27f6c25d1fd9497e1928c3e8f5f0bac13843958f5e0e52203c403080d49762ea87f8a4b706ec92052598846107416952578baa104488252558baa15c2929c4ef07b9494615f905ca49f19dc1908c3ea49b)) (q (ReplayFast.packedGroup 6 0x149406f81908a4b22c445e852511492dfe2bb857d0da221642f8490b8d261a449ba92c9198e15ec1c186890afa0adc15982ad067e0cdc4858b7f0592344c2768cc30c7a1ae429e86fa96ff0cdc19f82ad05660adc348868926ea1a4c964857b0706331c485857d16fe13b4661863d0d81242e165890b126a23ac49c801f27124e2c95e81b5272309f4709538b82f24e2a485c90b11da23c44778247191237d46fb838b1bf53226644938f871e0e4483d538d82ee372c7eb838f1fb5242e0bc8177271a242c4a6896302fa007c6e58dd904fa371a9c6c17902ee4e349c1801f048e24340be9238a71b05e49c4817d1212091c9c5cddd036a37ea9c4c1771b912dfe349869126ea4b240888177056e0acc156833f02862dfc45988ad114e22bc45888a9003e091c0be8dca96ff05ac349869126ea4b2415b82b3055a0ae41488b7f2712037c070893511d624f449b8939120e24fc1128301096e10d431e89490e02141c3cb52c98222115c1de92c905a54e266638f15271223ac49c801f1b5d331e0018577198d4e269c4938721b6024c077538982f24e240be8909121624340ce8247003e37729c4c8ed11de091c793538791d205f44825385a6e203d29c1c8ed003e253a9b8c11126e20b4a9c0c91106e2244a4d7c8b311760dc445b495f81c6037c45c42db928623342928936815f257c4a488a1135e238c4b988c309f60c2c16d810d01be02ba9bfc11102ee013c1008147110e015c440537d82220b4c96483b4a6f722140ce88889873222c61c8936a6f3242403288aea6eb0ae415b8693055a4dd29bbc49f070d4dd60888003007a00dc22b937305a52dfe16d82e505c22dfa9b9c0f526e314fc077528782f24a1a38ec14f0e3a1ba29b7c705045a1e329b6c52b0a6226b29b5c17704d94da607b80f1062a35aa1d2c00504ea0c5c1d2536782f2084a9b2c0d51ced4b0e29e92c28ebf1d7c0d05363822215ec1c2848d244d4d861558321051d4d664ab8371129d4d4e35685f0994b130c652534ba0964b6606a8f349adb05e40788d6d01ed4b5e230853308c54b262bd8491070e14d423252bb82f205dc00b801b003224e447585c303c91b3621f8503016e1b343b9872aa48b05dc0bc81e50222000c002802f056a040c0f182d30472111c03b51e781ca038c44043f1800600142be83f107b6113403a5001936a268c31989489fe715dc0bb827305624b5a7bec5770af6113c22885c49e2b05e40bb8f031e1236ac7878391036e23c21dcc17707723c347be8dcd1b9e0e2c78a4f7d82f205dc78681b71f720e4478ac9830b4e2602786c8fd11fe16944784ab5800600e40bb889f112222142d58dd3003a216a4c7c239231921264cc83711305158e986816488f300140ad81290152049c273831707a30bc416541118afa3fcc28985770a2204441e885f882233fcc289850908f215f40bb86c10ac6044442484d11f8a3f544b648499fe614243bd857d000a479c78641119fe614243bd857d0a261b04088847902ee3f8478a825d20011d1e4ba8609123d158e7f985090ef6001428a812d022211e40bb8f771efa097477844f38936441a1e8c57d000a3fcc8f385150a26144428481110ac61564279800305da4b249a6869f0d72013c03a831b059204240948ab526960f4445b88c3116a0f0c29082e324890f4655a8ff30a26144408884f305c204e43a383d10f82212438f898f13360f0c21983e8956b3fcc28a85130a12044427989af117a0b8c55a4ff3a6b24aea786c11108f205dc7ec8ff304ba3c3295dd2bb0aee193c088847902ee3f147e8825d1e0911e696c811126a611e49235353a5b20444793826108f2412296cc11125b2491c82482611e4d4b6695d857725b1044695d81110aee4d8496c9352a6c34aec088893f0ac61584001857708c60cec3b084db04ea24dc162846b1dea3cdc15f8f26858b40fc82c82bf1f19044695d85770afa144428985150a1222b408882c50bf104464a188ad129200142be89370d8204b408886a71f354d4e3c7936108c614549a95361a0924aec2b185610ec2136c13a90771f2e0afc49b5353a57622b42bb80050afa144c28485f912860b1449b812d26a50b162be82ed25921ae418d82c4902f12cc152862f102d4d760bb823926b94d7e0bb935d85da08027b2c2b50006001403d8075047200bc8c64f3f9e7e0964130909e9e7f3d9412d8f3ea6b71ce40c54a7981c603fa3f5c29f0fd618c453c443d887a18529acc50d08c50b16164810905894b2600292c885cf05e41188210858b4aec49d894905d213cc34f82c505ce1c7c4838849269a0f440278138a5771e3c95d45e38bc643c29a8c00505d64b2295dd351257615dc2be85f89a7305dc69c535782aa049a9aac08111554d4e0888f96a6a305dc36c8272a69f22e41ab88b4a6930144029890ea5774aec36c82f3269215dc0bb8647056609b29a6c5770afa05dc2f8823d04014d262849348a697025421547db8a4210cc3ed534982ee1dec139534782ee4662685c3191a1544ce0019132a68b3794709827d1bf54d0e15185a70d014d0611780b8a67f14d4133533d8b3e4714890933b8a6a0b4a640c5350a1211cc91382d30e663202960c0f101ee131c960533982aa03c299bc46708fe4c721d2c12905de0b2a166c597235e438424c807d074a14d4917912109b6) (ReplayFast.packedGroup 6 0x3ba349c2b70572221426986a111ea15740dc82ad11da02bc2bb81790af60d1c19b869504221bec47489030c121a4c2e488f108b2242a349c8e911ea05e4002857d08ae113c1d08861014a0f6c0428cd51d4a09f477444d385720ab407a81b905720ab49b841b985720ab425f80f4815f044415b82ad05721a4c05781b9110a134c37b86a1889a1124348c8610d13006c47844d3856e0ae40dc8885015e1a4c08882ad0d420b4c218844d09a6112425b88f089a706e415b8861056623ac15c8885015e15dc2be817705220cfc1a3844b088e23f411783bf040217c4027863d243a038c47b43bf8aee15f42fa41b9815e4dd434486910d260acc15682b905220cfc1a383bf0e4610c42268449089606e407d84d301f61e2c0bb8869129e256c11584b70b52374c0be8259121248740278200877f044449a888b0dee1134224844b01f624e41df89448e47044437bc2d30d43150c07743bf8b5230e20dcc0af088e113421882b9077e224a057c6890aee0adc1598337015e14740dc88f50a5a149c290890311f21bdc47d41b9815e1474344857705660cdc0dc893d0a5a149c290894b12821bdc4a141b9866e0a4415c82ad05660adc31586910d124dd405781b90d26044428e82d30d4221f4296872290fb134c4a94723815e148429382ad056e1a44344869302221474169833705220ae4159862b26ea06e435084d30aee25644b089570def1bdc35686cf88ba193a350c17902ee007c00c84330aa214b429086a108ae4e0c4c3897f048e332c4b146a190d221fc43b8247199621aa2a8c97908ae21c22a7c1b704fa3fea219d239036606ec80e41b98aa2153c2a4851d000605e40028177111a222c44288950a5a1484451889b0dee332c356869f26162284123830105ae1e2c3659239109606e459042db803a2242057c2b705720b6c44282b3111602bc44a885b08720efc44982ad111a4dd434486910d2610cc269cdc70f1510ce00e8891089e4e121f5cf03036e3c3a1dfc2b910b60adc44282b311160ab444693750d2218ac0888003000a05dc148833f068e0cdc1f083bf0c7a225c9bf83eb110e01dc0be814723ce389a1f5c00302f200140bb85e90da22274165930b048e0c0416b878b0bf606ec91c43bf90b608ac0b6817705220cfc1a388a10e020b8c28183bf110e080402786cf108e212c38c8b21016e0c2403f90db11110efe1f085770afa4a7216dc0af26ea1a44349862b02ee0adc1598291067e0d1c16d843311d623d4430843909a6080447382df044e0efc47980550d4218f41f546a191d6044447b81470966038c27e88a7197e20e21dfc1110af6113c16983bf077a0d7c1c388f717ea14fc29e84b311f6231c48184f50d41134e15b843311ea02bc4308439055a0b6c9ba86910d2615ec15c84d31bbe23ca269c04f056e218415988eb055a23b40b593750d221a4c3158003000a0a4419f833707c201dc1f5863d0da217a447b82cb11fa12cc27e88ef0e0a08bc39143eb87c215dc2be85f107d62402219c4d305b602bc9ba86910d2618ac0018577000a15f415982ad05720a4419f8347066e0064434886710e22f840278df510de01dc2198df70c7a21f42f883eb85c6140c22a86cf077e211c1aa87c107d537de433816b0aee193c43986d10bd212cc27e82cb10f221ac382822d0e470c043914df58af6377e22783bd26e20e1a5f0c8670aee05e40bb820110c605f491c824710d60b2416592431bbe21bc5f092809bbf0f8469d44d385b602bc2694cc792b2250c123896c8e7706d46e844d3a6ea1a243488693056e0acc1568291067e377c31e84d311da23ac47b8dc701c636c2269c1770f16134c6e38cc712aa038c6dc81b51b55134e3c5811102f2219c49e84d3127e10e41158dad096603840c588ad0e76051c38c91429bbf15dc2be864f08f64df422792d09b8f05dc663827d1b7e3762663c17902ee371c12c8dac8f1705dc3c542db998e0b6a485c01b10c1134e0bb893511d630e413e81b51bb10b6e2bd8383015e4dd4344869102f205dc15b82b3055a134c16d890b11da218400d88b11872372c12c8dbf1b59372e6fa838b1bed36fe12c827d1b7d30e60bc934485b705e40bb893511d603ec16d88b116fe4e446f24b7f836a377c1c58de0921705e40bb80fb05b622c412c8db9117b06d46d648b19b9e48ec6e644d3a6ea1a440bb82b705660ab44a788f1127203ec2698963048e1e2e9c58dca89a70acc19f833705920b2c368869f021224e4315898505c613b44bf84f90f16134a39bc2bf1be5099647a88f106e223e207dc019003e21b2057d3750d221a4c0888003000a15f42bd82b705660ab415c833f066e4b241c18cc7015e2244446888b110a03ec31e826505a60b6c123930b05920b2c68984e30a4b14f435c42dba71a32249c542658aee15f409ac45908a617c207dd2c9112204440bc817725ae225c169845908a6227444985a906ae409c70281b31fc502be349869126ea4b24315811102ee0adc15982ad05720a4419f8347066e242c0f6820100ca34d4027806916fe0b2c057863d25ae118c27881090322257c16d80fb0e6e452c8b7813511624de416b8264826b0b8409a42db896612dc4bd419191d624e4456893f003e30e2057c62b022215dc2be864f0be211641dd82d300fe02bc92c80f4815f119429f80af05b6))) (q (q (ReplayFast.packedGroup 6 0x189c1e2c8210bae16047978f371a26330c23f8467078a1e92410c5770ae233241ad83e307160e3491b81870b0238c21e2c38b18e20f141be481f8c52188c86b481981aa190479547df8fbe060a3f6c25b1eb51c362338465099e43f21bac0d51e090d6e3d485b906ea11fc69b835a8cb7344c99b8cc28c730d041a3826e87ab10341ea925486b31ea42dc83730e1a0d622f6c5750ae632ba1e3c5e5078e03542c58f4a8bcb13ac96d8464878f162c06a87ed0bae3d5427685810b1a1fb42eb8f490b1215d4231846508ce11fc24d90590cb63f1c82a905120ae17b42f2825b0c72206440f90e50eba0dd41bb81830b520f141e38c6e8cb71ae436f8fc720aa414482b825b0c72208432d47ed81aa16047a680d50b1242d457b88230f721fb4889858d0ae63d44784825b030606c40da8f1b0b7606b47a9865f84f218e469e865e9e9303542c586411e9142d63138623216e1f9c85a45bb893616ec58f50b78c52188c85b46418932190285cc6290c4e42e29a2c0d501ae3bda3d2c38b0f4a2a4296dc57509d6012c96d46418c8211929a1c46525b74b6c23152498a36050c28786bc8acb090415482d084ef09dc0288564a4134c9410051b389b2327a5d0c295033a0a0a319c4432411105e21a841680d705ac28080e100d5177e221844113ee090c5d043bd8c66177a1bcc4bd06f20ef241bc5a7106e4d0a3d8c7b1003a16a49244c738a62021c30491b290fb0ad40f047c58c26021c187887c8d0310dc3e245238a460c3432a86e918e61a0209cc50705d204e29a0c30b0a5e054a968c01b052e12dc0c552c9866a0d0410a52bb846a033294ec535085544662f891190be948ee06b903981a63c623afc27d0ebd35fe1eb83d90aea00041b64ac386da2b0c1b34d79897a0b4a6aac31517dd0cc622184b700360a7406f921c865f35e4417903881ff35fc19783311aaa03fa8bec2e922f946a629684350fd120ce0b4850710661c7a2e0c2410b8232b260dc4af06ae11c2341c5bd18350e562d283952351177e14f8682884718f434e43b78bca177a133c267076d0546182815084cf108c13352398a72059252dd23914b603845c2523981ca037c53052098102088405c47ad820e0b4c155853b01ed104e29784128727352c3d68392a3ef44248d651f18a2245be22782d2a297114c632514385de47c220bc527082d436e1b88484a197198c6345039888a4d0253cc29d14f13c3e0718f0788860a740bf4f0382fa48b270bc6990927124c232497f8922438429c80f08f23082475d47339462162c0f387332655134e23982d2877b11241de42b781ae034c78342ad8dfe12b40b583130f2102be15682b926e602ba0dcc659125102be2698111056e0ab415c81b9111a1bdc9c180ae8def1324140c44905a502be15982ad037224d415c80af000605dc15b803d1bad06e62698281015e04442bb857b056e0acc15c81b905a61134224844b0e46172416d86f7128a25fc2d4893892ff05e46f2897f033a246a16dc0fb05b6216a6fbcdf5036a432c12d909c9beb40e412d901e9ba724944cb86031339359e66a82470e8d331e2be800507be26546638cd497c3254c0ce89248d174dec44644d38d16134a24ec49d070d250e16b82e312e521f690481528d170a0415982b910fa1a2c44592bb003e219c22b893890fb0ae415b87230502000c2bb80050afa15ec159887d127a374c1c1893917c2116422989450b920f6c1b4893b0b5238147038e0b06ae4afc1e1893f08ba250a5f0c2b905660adc391887d1116374c49c84b7055a24d421882810522219c5f0822b21b601fc6b34ddfa6b61cb26e9c2b905660adc391887d055a24d41408179068e0cdc22b821117c3219c49e8179000a246c052819d010a36724bfc179068e242e19b82108e47000c01b845700791a2e15c82ad056e0a04346817902ee1a2c12484328d2b222400c88648d2740d40dd8fbe8d170ae415b8281068e0cdc0bc8211055a1a3434580050afa1a541c48457089e0e8405283db0d2615441248cd48d2705e400c88950d26222234ac57702f200142be857b0b920e0c22c845101f602941ed88951112216c349c08526251a3644693830032115c434468ba6f6067400f80191242115c432439792b6201c4344281815e0444001817902ee0adc15982ad05720d1c19b88eb05020e5c34588f509a6157407a8d8504221bec47489030c1237543498dfc8d1706e41cb82b7015e15dc2bd82ad05721c8c2b384490896172434a43978d1a0acc15b88eb055a23b405781110006001415c833f066e1a2c485803d08ae0b4c4bf86ef0a6e151436e82cb11f6231c48088ef025e0e5a4bfc68d02221a2c15c8003056e242c01e845705a60ab42bd84a10cf1242e14082b3056e23ac43ec0af0def05dc6eb469384b6385a345c2b705020acc47580af000605dc15c80371bad0a0615b82b9110a05ac15988eb055a23b40578291067e0d1c19b84d30d4223d434986510d161bdc22b844f08aa218447988fd045e1c1443e866311f212b444988ef048e0c0416b828091270b2416586b502121a7c3ed88fa90fb23f443088f502f200140bb89030c02084447480a5010a47dc74946f7910a1a8447a816b11da000c2bb857b070623c425b801b10c2116422988fd11e60da43828c89048e23bc16482cb02121a7c3ed88fb0246) (ReplayFast.packedGroup 6 0xa4c16f84fd0dfe129c0b69374837b07cc099851d087606f45878b61166a2da458e89e7165612a437f816d05260b7c3cb883b16a6182429a8b56837b0d5c0f7825f037907ce0f98b1484bf1bfc6998d571ab635845898b2513da08241c7805519be32cc1a28ccc83e70c341848b2483df059c0b68d5f13b627744f686090a8627920dec357095e13f421d851d0fc21f2c23641338a3a2cfc5a789e316522c645aa8b3316a22c34257816d08860a4c16f83090dfe1e5c41d8b530c1214d45a640dd8a3a18ac2b981930682086c0de80dd052a07bc0f986ff061a04cc5c88b8313ee2e742ef8b77095e05b40ce8c4b04be13d45cf85390a6a029c1a68b9906e23a7a12fc7e90f2e1dfc12b827e82670c3437f851d09fa04cc4fa8b9516ea05b421f84a70fd21dfc5d0413389fa0a54257843b06ae097c60d87e90dc61e5c099877f009e051c5d08aa684bf05b4698819d13dd07ce14a8bad16f62e5c5d189fd170e129c184819d08760d5c27e816d189634cc238825f0f2d07be28e81ef03e631345ee8263182d07ce14a81f306ae0ccc0be8bbb142e0c240ce8d330f810cce1ab843b1896348468f819d0dc6015450541f389fa0a545158c1118be2f640b6843f05be05f42538309033a34643cb41ef852a147437f830d03e60ccc27e81ef1406283c512819d05be05f42538fb91a2e1e5c8c983e5245507be27e8295095e10ec1ab863313fe06746258d310dc607bc3cb463385be05f4620433394422844502826382fa067462541f3861a1bfc14a851d02da1f041318443003a07cc5da819d18960ccc0f780bb0e521df45d04333888612bc0b6851d06661e5c40684f50c66305429c8af283e705b418686ff052a0b7c0be81f284c70a5460482df02fa4c143bc824904c51f060b684fd087e015437187c1094e303c16f8f028f83015421f816d0fca1fa438c87c11dee02dc1f48bb300fe02141e0821918151b8e27e84af0dc5037606e8a0d180e2df46008c0517fe05b437f84fd0876015425386e38fca1f0423440dd8dc62e2c5c48b8f13e613f421d86ff02da037460d46e385360b7c0be8a070dfe21045df8bbd140213f421d8357095e05b43cb8fe50dc63f9a503ca1f183e308c221801d00aa11a486c80ba90831bfc18888411432286c25784fd08760d5c620484186221bfc0b681f3a32645fc0f941bd837a30b45c68c211786287460186ff05be05f402a831102da0a6c91641bd8ae6064c14a8a23037a2e146098c191772284c21d8055061a067400e80bb0e521df414141bd94460a540de8ba717562e6c5bc89f9095210ec0b6801d26f2281c1708aad108200ea503c30d0dfe14743cb883b09ee18245d48535174906f616f817d189606745f681bd140d312e7dc8fbd07163eea0dec30d0dfe0a540b6801d260a464c3b4917f037a07d40ce805517b5288e14a8b9318ba312c5118c0d05be1bfc186805502da3c0a9bcc8b116fe37940ce8b7902fa2ee29bac43f0f2d4dc602a8f0e93bf12cc0b589df13c627b44f080e309fa10ec1ab86ff08e14c869b8932114454dc600e801914f931ce1888c729c7719a43338e3aa5df06cc0da8deea34739543498de69cab06cc0da8e0e9c771b4440180f49543294c5a289e925de2a82376c30d0dd938ce71d8e331ca92d8e1a083472345206e028881a96a72d4c27b84fd16c52d4e5a984f5169d296e159863f04dd178e18986e88273178c09c434394b60d0a008cbf50a6600442008c86a6b714f492a533788a20b4a96dc5dd07ad4b663db90e518fd4aee20e839907013346169876119a14aae1f682d297cf0e2c5f35281871623c293ec589250149562ec92aa99d31064674524ba4fa37c291bc4e921c1485e02491d6a3b712649608460a3ab11942319199892245e623b82d284ef089c13b513f80ea44fc03b515d83fa100c69d46cf8d621b3a886d1991c610d0e3268a2d068543f66f590d781aa36ba85bc5730c9912762cd849ca16b112422b80a2a0a312841694fc788360f6a1b2c58f08f60d9c1b2836a9edf47dc0f582ef028d124e27184929eb703d47aaca2d0ced2076226881c9a0708346814f538a6613c27a6c3bb019e3d2622985f49dff159c8bc405d83a601725f9c5d517e52c6e29c8d728e13012438444978b36125c3c2c46508c20e1c89085350a12351416942c185ae091c58d878505813bde11282df066507c626584c70ace15840f88408994f0b442b98d41194e0662779c6cb23aa11ba778c31717dd38c617592169a6f1ab43384cf38a6a111c1694c6f8b0e05dc8ae408f8b2a33ca02ec59903560ec400687310076114c95a808f00ba4aea5fec40f06e520a629f8bae904304bc09482ef0a31207604b91da8fbf08cc0f08337041d00ce30f867d0065197e153828f066a09ba2f6c5d72219094613e8bfc8497094412587de878b06d40d0caf70f7243748898c6f03410a1e05782870ced06b62f68821078a16242b980d501ae3bfc778864104b63be4925838b06b61d6c40e8829030606c40da8ef30b7606b432f8f0098df09240c140fd84fa03f2411c3b30071208606b83c501aa162c77b45e5836a09f43ef43c58bca03541e28f2c9033119c661471186b615c21e3c40f0e210f1641192d90936344c40c83c70b1203544108f6f0c460f12410c819078e035431485d71041208e40c83c701aa)) (q (ReplayFast.packedGroup 6 0x1b440e684e70a6e1aec1758cf8839b0acc2c4855b24aa444419086ef1c623cec1478619039a17222abd17309721c6a2a9d1d509fb138c16944f58bba13a41eb447187ea162c8cb932a84bb38cc12e825b1c4d0116022883488db08cc18e91868357167c0d5443f83b60ec42e6443b8da21afa1e9ce2d01a638d21dbc001069b163c9624345836606ec790434383763cfa15cc8530fae1212141c7d50e6906be32c830d052e06bc3a58282835f19643764131835e078a06ec0dd23a204c2156c2ad057213fc2808acc85730ab4565850718d50ab627e85030a0a2b6213fc0931969098e377827f0d35039625f92ce807f00fc0bb80e504bf0bdc52d41f3929624f44668c73123504ce9c3817d11922464639891081cb00fc0bb8179015e06f42f480030aee15ec09980e504be12fc26284cd0992222c4438885070a0dac448803d03e5097e05781110d360b4c33186650a8a03da072c0af022203e4072869b05a619949b941f382fa01e2072c4bf015e05e407280f9097e199407a419381be038449f4133807e04cc08881f3099a200c16984a1032507ce01f813303e602bc088857b26e6314434382d283e704cc057866b0326474c34e41bd8482078a0c9c63d08c104ce057817916be1a6c072d2cf0d2d00fe1db803f0c39038e21a86ff0a5a1b8a03cc07911620e441c68fe881bb12cc53c40d9843e00646ac40799b9a3f8c0db8fb8807f04cc15c826301ba097c0f981ef0ae60ce410d8341068e08f411b824316be1a6c34b8193007e156c252862b037a1bec03c80d901ca0a6c0718a6714ba29f453f89c7150a0c4416f85290dfe2c842f38a7b087e13f42ab40e3855a038c99042ad868a0ab41a189f4868b0a6c62e8bd117261bfc18883d31ded0d0e53c8739055a2e545cb85290dfe352c2f38b90855b0a6c16f817d0699039637d81bd181a29c46078a0f182214a400c86ff25fe013c2f38c09087e13f492640d98c56036499080e5243629c2072c29b01c629744e38a4102fa0394280881a81c70a6c00c80e31456280c4fa86ff06220b7c0be916c81b30364507846d13e9036606c82ad181a29c455b82a105ca01442a942ad82fa36ac1568ac501c62902156c0e519ed036652e8b81172e2dd41a18aab0dfe0c4417090f280f3037419c83470d36156c37d86970c56129415c826303de090c01f857303e608f40c98b5f0266097c2bc82ad003a0d1406c85e70da20d9c03c847108760d0c6d98db903ea0e2c8de8db4887701540be80511bb237546ed86e1159d07d66dc88bd1b5503662f38345026603740f781f304be0ae41a38b5f04c615cc11e8193048600fc34d85610ab6129434b862b055a007422183390df606f41a0821b0876036431980bb0e5647848bf84f505be05f40fa44f594c6298453284fd0dfe14a42ab40d98c660364783443b8536007422183470d36129411b823d043607bc21d84f5009e02ec406863f1e1e2e6c5ed85df18d918fe14d8a8714be29a42efc3111ded13d61a3869b0ac20d040a3443b8dfe32ac0be8ba2868b04cc06e81ef03e6097c15c834716be098c2b9823d0326090c01f869b0ac2156c25286970c560ab400e84430682086c2bc843b0bbe13d42f38a7305420d14319c04f028d177e2b985e706cd14662b180f089eb0074121823d0af215cc27a84710bce01e227ac5e71706014455c443b803a08f41218193007e0f841b3843b00f211c402a8053155111c66c68d971b2606d41c58d8f237a365221dc341028e0074221821b009e02ec395872d0f7e1ce4027846914ea0a840c542ad86721bec11e8243037a0d04156801f09ea11b450b8a13142a1bfc294847101c2274c97f804f0bce284421d86e288e31bfc23885e7142113d64fc89f113f627f407186ff0a5211c42f389f688e310ec27e8c1a88db05f46e4434d81c634ac53c42ad848608dc11e821b0672273c4e189cd137e270414d82df0df6179c4e889c90dfe14a4188843b09fa1e5a0dec16d02d6270c4df89c702fa349c654838f036e348c8e18d1682670ae413180dd04be07cc0f781bd0c3a0d1c1218b5f0d361a5c2ad813302da05ac4de41338c56090c11e821b06720ccc1a6813307c210ec15686fb09ea11b45978b090dfe14a402a86e288db11b423844f5937a277c29489ec88db0154236447189fa10ec5898a4b0dfe14a40718c1a88db13f421d8f0f08d229643df86ff0a521f82156cb1114a62cb49b889e88267086c1a0823d04860d3419981331622294c5a88b2d13d20a747878aa1009e1462099c243046e08f41a0821b06720ccc2f38b291632293c58689e30df60a7407182df0886006c7878b550f6604cc156804f15362d4c89a8aea87cb1bfc678434d866629441a685e7169d0d364f3801b08862cac14e8b0f00aa0d166ef80ba866712bc25b8a5085730374341827f868e1872131c2410c3906f60de85e7167d06f606e825f168607cc27e81bd0c39097e31e91e483e70acc31f869683df133415c869a837b0ce410d8347047a08dc121824116be1a6c3418b1716162d142ad84a5099a2c9c4f08a4d053a0b7c0b6843f02661bec5a541338dfe0c44294879681bb15cc32886610cce16742cd86690c3a086c11e8237048609042f38e3b231e2d8c31586870c7a1b6498a8ac305a6147406e813303e606f45858b2716862d2c5988b4513c2) (q (ReplayFast.packedGroup 6 0xbfc2188cc316b60d142098169045a03840c7863f01b2070438f832d052a211c0d789c481b3206c5248a8f01b229ba116c501045a206c21b846f0f921f3c90391dd10822c0c6179341010628da21bc54b095e2bec63087c517ad08b6280816903820ba438f82951de620fc2a584af240e286457a8d4d1779063e17982b304da28b40c7803a83831c04174871f108e212c8ee8b211082087c1158a0881b314bc3e240a78da249f42ec85890c8e0acc0a692970d2e15fc2cc87e1014e204406c41af8e32477405c8841003a2a0206cc0a724fa162436886470566073406c85d90be20bcc0a6868f252e142c2ac802502c61a5c2bf85990fc216d42db806b0b4618ac92a84b3035e10c4169883501e506be89682b3004a0bcc34f81af045a210421b8815101601fc8dd8773037e18fc150826d02f60704990801f00321cd451441af835e08ac10f86bf138112ce516803b0002029407b81bf8a720c640918164835f18640d78561156106be14a819d037e2b6c5698ae1148618240d741bf896621143b481bf264203845468a8f1512149c3be461994ee30a40708aba814f49f42c486d10c8e0acc0e686d90bb217c4179814d0d1e4a5c2858559004a058c34b80ff24aa0ed41f78cc3014e18622b0cbe901c229b2259c56122fa2a3a21bc705117a21040b4881310161dcc8be881b086e1dfc25980e10a0246a454940a7804a0bcc18c826d014e063c0268006882710dc38f883f108e481c8ee884110650d1641d86c71592276456f8ab3068a2af207fc53d24e503660a686d1252e176423080d924aa14f493a40d988c21624368864724fa0acc0e682f30bb217c40a6868f252e142c2ac802502c61a5c2bf85990fc216d42db806b0b4618ac34f83b50d6a0fac2188cc301fe1f3440d84370a02104c07484b308de1f4c3e791e123ba210451b8bf701b22a3a259c4b3095e2a0a209c0a7082510de62d8c8d185628d41a28bea882705a43158501082608b421b88130fa211bc2578bd70fd228a2209cb0318c228dc5fb8c9b061e020c25786ff08251f36283871f107e211442392070f9a47743768841106611bc2a584af144e2f4c6a68af8906731e457f8c29106628ca07fc62b108603a418c8d4705a201fc10d88bd15a62b7c5708ac713ae2b5c521852d095e007427f80fe917b18544048813101645c4406877313761cd445e881a9377275499080b8917b2b9455e830d0a5a180437548438c56029c41d86c71036276456f87e915651b1e36387350a922b5c5688aaf0f8a2a5241dc83f108e481c8ee883b108308b430a483b95a62aec54b89d71067020c9a0477d82d21c04419877d0952315a41ac73f0a7249520b1c4530476319403480cd05a60b44642840902c64c6240dcc53184a2f94517834519051fa630280851ce51a5e36885890c8e49f40e682f3056615ec34b47dd8d8214dc35d4437886e18522dbc2f3056616dc34b4559888e33cc8d5925480d716243688647029a1a3c94b85a30bb217c493e81cd05e60acc315869f08c2206c2bf85990b6a1f8428587dd0d76495401283eb076a10c4229855901d20c64168821b0fd220d45b38b7316922ce45518a570dfe12bc14b8b5d0a5a01aa41ac73522fa2a7a3f4c845108e1ce48ee8615168e29544f592d1166d1f762d1869f0e7e19a429e82d3198610c42298b5b0ab315642a487dd10161dcc3638b5d0a5e2bc23eec7dd0a5e27945e48b588fbb2bbc3ee8ae68ab3156454e8b4113ca2d645ab8b5d0a0e12bc42145598fd215645b68b230f8a2bc23f4caed0fd22c722acc7e50e6a156441f84af240e2ba458b8d4d13c1206e36885d90b1217c42bd81110b92113c5fa935b05a5204639f80f68fd31f145b247e582ce05b44ed450b8bb2142a3f0ccd90f970c541474025862e00920a6c6d10bb216242f8927d0c8e0acc58f869b24de4b8c5fd814c8f830c9c054477f9506038462d46bf93ae038451945618e3e0384646414da4fa073417985890da2191c159814d0d7e15822efd2550da2176435d927d039a0bcc2c48647056613bc3aa814d03f215821f5c11d16b50d1611785de83eb07d41a283ea8efb129c2ac477981023b8a2e6c1cd24fa0bcc2c486d10b991d2e46288ab18e622da39ac4ff0d8d156638084ff0ab115862b0856708111c6e11e861c8ddb0c6495646d985e61afe0fe826c8ab31f843b986c68a17156428592748cd30c9401246199a82446a2efc295033a1ec21dac50b0a660b4a131c4c90769073669d85d90b121b442f984510c8e49f413192550a16177c34785bd0b620b4c0e685390a6603da2efcd3b04c64954285927d0da217642c485f308a2191c15986190bbe1a6c16986690cce14e407b463f9022272c4dd80871381177e2c486d10c8e1324131925524fa176435d82eb056618fc54c85df029b053413645df9a76142c2ec85890da217cc228840909de177a31fc4bf05d617642f982b304da06541208e3105a20c6407b461984c649f436885d90d760bac2c485cd8c8e0acc34b42639a7617642c486d10be61144323927d04c6142c29b82d30d1e12fc34385cd0afe05e496742639a7617642c486d10be61144159911105d60c6c168861904c649d4343863e8c6718cc16942638ab6098a34bca4704d918fe16986610c6704442bf45df8c3a0ce416445cd8bb2332c94541cd8bb2) (ReplayFast.packedGroup 6 0x156410845b1818202822b0d2b31d551566064800302f200141098233216a00ea2a6c9750ca625c228fc51f04b21fb228fcfed1e15139e4a58653128d04ce09980f709ce03c4155857d04c61b0c6be876101e235f423080030aee47cc96083ad0a170ffc1b444e7826603c407b82ab04c615f436886ba894f194c32b8960890b26dc32c895c88df35f407842b98af60e1426582b887631d8423242b9822215ec890933b070d098e0bc87ca845b05e49b44133826608b42bd8671022203c4266846519e6118407884cd015e18f4413842283e7133407841a586ae0362099c1770af619c4116825f015e19e43288111000a15f434f8387034a1b0c2a383df05e20c54164810901e21334169848501520ae40f9816726da11bc4ce893319aa0c3c043814f240e1d44131890305360ec42f489190266336c77b43b1853626744998087061e05dc21b83b104ae3a4a131c31505a2086c0bb8d550aca246421b82df19ce098c74942b9800a02a42be857b062a0b441ef838702ee237446d88e511ae233428f88cb057233541888609118e35542b2823f1192237c42f82df02da02148ba82551d2512160bc80052462028c10942b991ae2394218821b02f200140bb80a911960c4430486e910aa1c648ee82b910be021405c8e93065b06cc75242b984860cb45d888de834b15ec33c828b0349098e12a878c834b08b435881770af619c412f80af0cf219440bc869f04c60ae40b3936d034a121437f83130bc6215c8b8875102a601fc109874b03e60bf4168821b094e31cc4b392e911e9129e48f92e911d11216328800502ee25d44ce894b118a240c18282d705fa0a6c1d885e925ba24cc0548133010e3a2a1d8c99d02ce05e44d9936f240e054c03f8087042624ca0d2c2b9045a15ec33880af0cf2001434f81a5133a231417e82d10aca08cc21b893301520c1e0438eb4834b4db42bd86790ca211bc18985e30212215c3a8815300fe069428d874a857305dc2bd8671045a097c05786790ca2000c002869f2606236c47288a511ae2334183852905fa1ba416891710572231c2b28233047e02a421b88cb10be0d160428eb48573086c37f830719ea4ba2131c57b0ce203c411686b10ca2000c002869f04c60ae4273852907620d1432881790d3e0c4c2f1810d10ae259c3a88c7302a6247c03f821287631a7c32884e70a52098c078857b0ce2000c002846f068b4c0c18386e910aa1c6446b8179000a28b46b780170062231c42f80a3087208ac10980b9010a232a15cc651045a1ac42bd8671015e1a7c13180f1099a04444d688e50572129c4d2863d084628b41d8847c85731ac44ba810d060a26b4295814f0e9e1f5c328848084c7098c4d688e512ea26744c3852b060a04341b884a9029e12143eb874e84c70d14273826312c60ae446944e791b625ac15cc10d08dd098e00180050952098c98188d7060e0dc415c86e884c712a423785e3021a214c4b387d721b508b62bd86710cf21944088857d0d3e1aec35c831501e213341168cf3070e142c2a58263068a153427389851356238c4cd84a906e20ae42f1454d914a22ec1a289af1166178c25482b88a97047498043458a920d12273c50b0af604442be86b90ce219e435d831501e213341168cf3070e194434f850704c6139c1a2c54d0a5214b41a2897c89cf15ec338857d0d761ae433c831501e21334116811119e60e1c131850705d205a428586ff0ca21a7c27385e322ae2142273c8db11ae12cc4694263815e15dc227874309ce0b2495682eb0a961a74131835f0c9d152e2bb857d0b7a17ca285c57b022215f435c86710cf21aec18a80f1099a08b46798651135a23944dc899d0a56059c380850b05920bbc46285070966261c2278760896712a41b884350965142e380811119e62674273811d0e860b4c46289870862141c2548371096746943ca446fa6da0c4c38e44379ba6104e54586090c0a26ca1a2c99311ae26742548706845b15dc2be857b0ce202bc35d8679062a08b42fc432d8156113422b855111a6261c6398920856705dc910422d85da07fc9a641cd8a06141446141c190f2169443d418f8e0a1c0c4d840d982ee05e403c80d9037606cc81340d982f205dc0798e04814f00142be842d21ee0862035c6d124fa16242ec864705660734179806b047a0b440c7831b24aa029c29a844b01b215fc0bc8111035f4b4c16940d98b62442a053d27d039a01ac11e85890da2191c15982f305a2063c718831901b2029c22c85cd0b62187206cc1cd0b121b44323806b047a16f465640a78da2176493e81cd05e6162432382b300d608f4168814d01b206bc0c7831b24aa17ac0b18d0523921f940718667014d038e2bf80e3241106be93e81cd05e616243688647056601ac11e82d1031e0c6c92a85eb0b6216fc35b92090fca038e47988f511ee23c4481804f01c5063e2ec85890da21aec3ee86f102c61a3c2d886170c65058e30e85670d35053619283170d7503662c486d10c8e49f415981cd05e64dac06c40f396fe22c206cc1b1039a01ac2c4927d05e61b4432382b3047a0b442ec857f0b6218742b3869b0de2199c35d9255014f12cc079406ba4fa073417985890da2191c15985d90c561a7c2f8814d0b464a5c347850b0ab216dc03586970afe16642da87e1014e1b0435d87dd0e7e19a43c082d302c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1862103c2070dc9052e07d869f0e46052c2248665050e240c43088fd11f223d429486530c021b9431fc63f10a90a1e07d87230296112433287f70af619c40bc8177050e26cc4d38879113a194c00c872d1bb206d46f4428781f61c8c0a584490cca15ec1c487f70ce2169c38e872d11460a1c37788948e5b00646f7471d90fe21d42a886530ddf180486646658fee26dc4d8887b113e23fc4cc80190c0207020a5c72301f6052c33286bf8cce26c42d489828ccf169c2d589808ccb03ec391814b05b61fdc6f742879132228c329889e82d3344c0b2414b8fee15ec338890311fe218447c88851e1a23c4329801b1c2503ee099811102f2001419386ef0ca21c740b486650cce344c66e80e7050e052c07d840b0e5a1d322abc2a50aad1a860bc817705b60704350840d1bc2381c0da8dce8d4305e40bb8e0b0e76378a0e0c17902ee375472a8de6829715dc0bc81770af611b40a58457047e47f20a5c0030aee05e400281770af6029422485c50d7d03ee3ca807f086200143fb87230e5a052c05280fb11fe218447e86a1045e35c20a5c11102f21cd207dc07f0af6448421880030aee05e40028177014a111c224836901f6052c43681c100f11cb60bb80bf01864c243c341c180fe10c40bc8005014a112407d814b10da07049778de482970a8411580b91ae21cb44d487390296062a3cac0030aee05e40bb857b1132227c44e88950956112422685c50072216c0f2822f110a2ad416d82a325de20da3c4c447077d1e1e2bb857d1e911d8647f8861110a23cc47d84b90ec11df600287868ccf199c38e8133064e000c2bb80050afa1df43c482e707fe17c41b486ad0d5e112409680a519b91e263be871d07fe0efa3c3c6ad0d5e04b23c1c8a9120e037c44347818aee17d23bfc2390be9015e02a805711511df637781690cca1c742bb857d02ee119435682870efa192488d85f28efb159c8f946678aee199c356871d08a615f42f846e98afa114c2bb85f08ccf1c742bb84530afa17c43778133064e0014357812d19ba0a1c06186d705a1015602a80510ccd015642e8055116905a637481688ed321a4123886a8ec305b43ed46b790e205b435b47518432265c4ad896f128a091c66a41a5800615dc1b6886f10da069443946d9871a06cc815416982660c9c0b484b319ba1b640888751017e05023a8c111000600143a7807702811d3e0888179000a111c3a6c0a50e6b08441a081428db304cc259811116dd12ce2be811b0db105a62bd86ef0cee1c7425981688ccf21bc02bd34900ae218a259c1b1015e159c00185770afa17c4227845300761cd20b4c71d0aee15f40b4844f0be105a62db8168839b218c00d888682d315ec3778677015e1c74328866708a603d439f88fd11f223cc47a88f1114e1c1429381cd02d212ca39fc17902ee08fc01781e08ccf04cc00283270e3a1cfc333474b817608bc110892c8e7f15dc2be82e70be51cd608380f48e3b04cc1938005089611643838667814a199a143c57b050d1c1e0bc823704211bbe099855d25091ba635684648d8f000c0bc81770d8d1b6608c86c08d8f0ad435fc03903c91a5e4a8898b12ca1a5c49d46b792a6265c4b3893d0d2f1c14160c301058119a601d81068ccf344c66e463fa3ba456a319c27b2281186611982108bc7178c465808510bd178e043808310c916fe057817902ee16fa2aac459015e000c0bc8177095215540de45bf8b7e06f22e6c1b51d25156646788cb0a57067495e44a98006116422a803a842f0014050844d015104ce0998464829f0b9c2fa414b895612a44c1413382661ad435680f702f20c8407882ab051e19942e6855902961a7c6898bfb163e053c2f18619114a230c0b3852b11821c0c2b3855d0862000c0bc817709021f544158aa50f2a22b4281913d268e22d43a184531efa085a30cc111000615dc00281770af648fc96081411d0a0314200913e8bc704440018005095612a4460898308ae113c89f8140829f15ec89084310bc61864295810d060a053c3a6874f0ee61f5c24084ab095226d44c190f1258218ac1d68e848c3305a421888e111c61c0c25585070fc6149c46b844708961124226821911aa237c469885f00fe169402988068bc705a4468897112e614ac38184ab0a0e1f8a2e6c13302f2194407b936101e116de2bb857d088e112c2f84235846a083a2acc55901ed16d61c688f08b6305e40028211042608d40514565800605e40bb92828ac3119465287608ab3318c0998321022205e414780f10dde08120a5c133022205e407b80f106420aac14786ef029608166be82d2829704cc07b8179064203c4155828f0cca052c2ac830f040a46322acd2bd02f205dc0f288f925de37240db8fcc861f15dc2bd85cb08aa1fda161c17902ee0b0c0db81bb1d110b0e0bc81771d2206cc7514205868215dc0bc857d02ee159411c81e51efa17d20a5c13301ee0c842ac89290296081414fc5612579081600285b0829704cc07b832102f203c4155828f0ab224a433289a911b615dc0bb857b0d3e16dc4b5814b0212043445d851b135634e491f85b482974af418781770296250413682f504e60b5417b88bb0c560b0c4d5878921e1052e187870302ce0a7c16b82c30f0e1e0c3a8878d040a052a2dbc9a90aee05dc357910d135619242dac9410c62491c7e8455982f2) (ReplayFast.packedGroup 6 0x17c434c8003000a015c29f8111097a0b4c227807703f211542be85770be201d417c804f0ec2064c07484310b9e129c34f83270d5e1ab416882bb07d2059414380a487d30c9c07487d30afa00141ed853f02f204240aa919d0df6128c663875104461a5c35b83c307d1088e111822f10c90fa634b86b709ee14841f484d50fb21ef2365c0af0d96015a3b0c0af00ae044429f84bd05a6113c22a86cb8e761b2624d8c688327015c29f8111097a0b4c227845502ee1cec139414b8296064c45645618ec223d209cc8a1027222022a4c17906460842253c0ed00ad120e47a91850ec10a0e00185770a163a120c5c57b083a0e0a099c2d3098e03d202bc0570222129c16984a50ac204cc0bb857b0d3e1fa43288bfb08ca11846be8ca508ea13146a282730ce234dc21286b51022062c4d48947109202c628f80b1211d062e0bb8273031626ac4a0896b154a0b7431886c91059062e152817704e6152436589390fda4afc0c5828309051b2e0bb8631130a266c1b8851f016302c47eb45499a9220ac41687d50ee6120c24092bf0a92149c4a186cb133520460bb82731132227c44588911142225431883710a3e423a405c57702f205dc2bd918d03ca09042e247ed802e007c00d88eb10ce08fc8c646c98ee61b223f4c7871afa03d23f1c953123a18244b047db8aee05dc139826d0da6191a13bc8af1212253c4aa886908860384280801b04ed1f5e440888700a2216a3e9c16d02d6216a3e8c2fd09651f3e002823b046202923e6c57d0bd208f43aa86ba8f97082495e41938296064c445478782f24b32253c1330afa14e42a284a70d720c641788159059115863c3856100ae04cc08881050f93056416947878ac20cfc02b81330222353c253810505a51586057834700ae000c07a82a705521ce42b0803d0f0e1e6406887c58f2a1a2616d88610d1222123c3c0af0aee344c19f80f5055215ec2b085cb000600f41c282a70e7204440bb81430f2a1e1c1a1888511d623c4453851f01be0e3c79f8f14868705e40bb81f50686224449c80df11650d0e0bc8177003e01e41a1888a8f2b15dc2bd85cb02ee375c4a388eb127216ac6f7478782f205dc644843311e1158602b85608e9f251c4458949127e205c456474d8aee15ec2e58003007a05dc44288eb11e23c34430801b1c211ce62bb86d10c911ba64ae895912a21c0c3ed89528a0f02bc14888ff11d6229c4808f0d25d5129e2be85390a8a1b0a0b4c0af052222e44d189a10a0e18c4623414ba3ce257c44b40fb9b1e32dc6c6405780ae001422584590aba04cc0bc861b01f60cdc108816881f703ec02b86170266112c22c82070da2052c401857b0ce2129c242800308a200142f480770dae186c2be83db05a20c6419186c3014a41c40ab84cf2262015472f8e571cb6388c31192568d0305dc957414b826603ec02b844b08b2052c103c57d0d760c64340414b82f2015c22c861b08961574099800502960cdc10880a51a26158a0a5c0570dae186c099930d05a1015e2bd857702f215f40bb814b015e015c22b84530dd2081c2e4823f03c203142fa86d72411081e07d8133029602bc2b382068dd31ba402b4735a34607047df81b71ff1015e09980fb029602bc2b380570b46081e103869c8d33199c28d468182f200142be86bb0d72048c0df8d4f014a0d0410842078aee15f439d8739253d015e09980fb029602bc2bd91210ace10c42bb80050afa05dc34f8057088e113c20187350e7217cc12f86d10dae1a6434e86510cf2172418f80e7050e0b4497c8437014a086c340874d10fe21e410388708e9b1d3c4d7874d00a2394a3a7ce091cb202b476c474d82ee4afc4d7805104b91a0634088628e7315f42f786bb0d720c6409192ac8e6b111c07d855d0266044400286670e6a02949884735826603ec333811102f20c8c39a4681886e24644898915122224344828529045e4e04042868080af03ec0a580af0ace15ec39c86790e761a6202ac05500ae243a39cc14b015e159c09980030aee15ec07383bf0e72112401c898f0b921a7439dc5770afa4a4239cc133063e0efc173855d000a05a60528168840f14b410346ef916e21c402989888ccf15f408d81190d8516960bc8738829703ec099857b0ce2052c25384850aee15f483886ef086e0c8c17385a50ca7113c2fa45a79332169c4cb45a5826603ec2bd86710296129c242865320e21bbc21b82870fee0c8c0bc82e70426116c5b8874f0b4a41ac7868667136e18044d845a5800a000c03988b710e225e44cc8997122201442d28e5c8ddf15ec33884a7090a41c48908179088e11243778739813e084a377c5770af617140018369090a19c40bc86ef206e40a4816838b0e5b261c4c0871d8c062482377c4850af619c40bb871d0dde3f4a38ec5770af61714242867120d51bbe2bb857b0b8a15f40bb81b51e1a0ad43bf81308ccb1d5c0c044a782f20c7c6b54485894e12144d44653889a1b9421b8653056a1cfa329c4570aee15ec2e286530d7e41a2329c5770af617143388652829715ec07d8671224204cc00185770296115c229844d0b8a0da433287230dca10dc1dc8653920623fc47c8f0d0ca64332372c179064632421dcc17902ee468c0bb83b91ff1052e2bd80fb0ce204cc0a586658c3203d2253c4a7135a19544ab4619863e4a1a143c1790646)) (q (ReplayFast.packedGroup 6 0x11040bf4137800a000c00f807300ea17bc02b853f032204dc02884bb080d01462bb817700a1064602b853f022215dc2be81771a161b0420182d324b212fc028c64704e5007e0bb801f00a209ca00fc193094e015c0e0801f0322052c03580fb800600e42bb817902ee15ec05b85c501f6079415d40b78aee05e40bb857b015e12fc05b41918006064c02b853f022215dc25d82d300a2142c23e40b7a6461a72028c0570a7e02dc0f68226803f000c00f819300ae14fc0888577000a15f402884bb05a6112c228836908ba11f40c886490da6353c3618cdd093635dc052419180ae15f429f845d0c7a1b0435c831922a501460358051016e07b4253819304ee0a5c001814b1e4e070401c81790afa05dc14e833706320c9c0f086bb0bce015412e8190853b007c02b853f022200140b2829505a6112c38380a4852b122402b41c1803e015c29f8111000a0ce40b281c1046e0294225827b89120b4a0e0c0570a7e0d1c05b81ed0326015c2bb857d044e17cc0e0805702961b2407dc003007215dc0bc81770af6202c2e580df83ea1d3205bc01f0326015c29f80fb016e037c19c823d02ca1f3c24481cd82220b4c22385b7040e1cec15240fb8326129c02b853f1212000c01c8227039a239c07d829c839b089c0bb82730399089e02b81110aee15f4368806b1a7617cc25d9336839b24340e68003007205e40bb8783120e0a740fa8dad1b6236ac39c86851b7d037e0288193000600e402b853f02f215f40bb857b016e48249af8335067e1b5c0f086bb01be432c3ca82db0d21037e02b91530e71014600f8193000600e43e984a700ae14fc0bc81770af61a7c446889110b622040288887016e222c14982e101be48249af833f0dae223c0f088a106022214380871f0456358a06fc21b047208c411e88850d161ec444e40b782ee0bcc9a3820080a3224442d84431102000c01c87d300a202dc07d888505b60a5406f40fb82f205dc157934703c102de42d888100a2089c4488443000600e43e9888b05d20b6c44280fb231a0cdc19f80af02ca353c44f807f111e1c0c05b87190f2503ee1a08d4f111e091c722401f8326000c01c84a702f205dc07d80af026e007c446885b1102222c14982e104f6014417482db110a16fc0f081e5046622742d18889061217ea13dc19301f604dc02b84bf04f5007e0c980fb026e015c25f84a7003e09ee13d856b0da20a960578003007215dc2bd869d053a17a44c785c8853b000c01c8177121a241c0e68dd684f7015c29f8139864e454a09bc17704e6190c661401f8a7e044425f82d3086202bc00180390fa6007c49c8935115a219c3f6829700a2037e65082e4803f02bc08480030072007c06f88b300a221b206fc53f022212fc16981ed00aa111c22882df053a10c43e98503096e037c00d80511bd64af46e388b7117e09ec13e866322ea231206fc2df0212217443c887101be1c147938769024621dc27d8521230204da00fc2df053a000c01c817902ee0a9428182e9003e006c430885d03c2037c10d813885d305dc6f58d8d04b2362a152c2df053a05e44a788b310da037c1138139997e3c9c714827b106103ee0848193000600e4253817902ee15ec34f84a301f60a9440581e504820cfc15785a324120ba409c89831122253c459886d1272014406f8f270a9e38a209cc4a703261a7c08484a301f60a94001803910160abc0bc817703ca168c120857b067e48241748139113e21ec46084f7128e089c1984139894e064c00180390d3e042425180fb054a202c14882af02f205dc0f285a3048215ec19f920905d2140c3e98703096a13542ab885b0fae222c11382c1111e048c44d852311461df409c86311141155e00d885d10ce037c79392bd0a9f09f42ab4503911a21a4457893501be1eca26ad2bd1bd612d438187d309aa216c440844305c9135613e876c85d3000c01c8177122e24343c18907110e07346d58db104b61c52152c00300721f4c47f88ed11e2221443088a70e060a9400d844305ca0ba447342e582f20b9411380510176363c3198d9085d317a42f5890111e6140c174871f00a645aa07dc4a30326000c01c85770afa15ec0d882db0b9603ec26a84f70b5622cc436805300a225dc2f5890c89ef21ec460805300a226342f5891689ab064c00180390aee15ec0d885cb05b637ba251c193000600e425385770af617141f482db0d7e37ba1f4c179000600e40bb85770af617140f288ed11e222144308f0d11fa2f24409921925a103ee0bc817701f5081e0bc8003007205dc2bb857b0b8a079402b857d0be21cec2fa86d7241218e43a681f50296070614192e48327129c02b853f0222000c2bb8179000a15f40bb857b0d3e173c25e82d308aa113c0748761031e064c10383e90946042409685f10bea4464357935d0ce610dc6c2830f0ac207048d186930d1a153c21944a3840e064c02b853f022212f416984550afa00142e7844f0aee05dc26a8d4f0d86128c66e44d58a7e044425e82d3089e11542e78577000a15f40bb833502ca128e88c80a487d3064c08881410fa2051a103c0570afa044429f84bd05a6113c22a857726a6015c29f8111097a0b4c22784550aee15f42fa811100ae173c2bd853f040e064c17d920906721f3c27681648327015c2be8005022214fc25e82d3089e1154001857700ea) (ReplayFast.packedGroup 6 0x9fe1a381068107015c2be86bb020e0cdc041423d82ee014c2f785eb00ae15dc0bc857d0af60ad49ae82390fba1aec10081e3066a454c2e2420780a617bc088857d0476114c9af8206839b014c2f780df03820444001857d039a00e401e845326ba081e3ee82d2839b014c2f781c10bd6004402b85770af6452c0a280af131e172434d866b01dd051639c81448383015c088857d089e2fd429282d2828b15dc0bc81770af617140f2874d0d1207d406a878a81bf05dc02985eb00ae15dc0bc857b0ace12ec25f84c1097a01ac2e2814b028a44a40f280de828b000c0bb856500720cfc983405380a617a411e934d26be0cd42be86bb0fba015c041c49b0df5014e00880570aee00142be857b0be20bec904833900a614cc29e86c3059204a462492d680b3178c46b887101022492029c57d0aee17c417d81c100ae044402982d3097e130425e8147040d014e0bb873b0af615f42bb85f105f6482431c8239068e086c19c8011223200140e080a103da015c08884310ace016495681450106014c13f8297054a073442f886510f2219c0b383050f961c1416b41cd8022178c02b811102da073418280811156246c496892505c20a6c2e785fb0b5224820e6c01100ae044434f88df119a235c38285cf039a0b0407588ce854b0aec0b682a511be232c46687050f960c0c16bc29b05ae451c30842bb90be043442e42a5821a4d5214bc8d110d6020448f427f82ee15f42bb91191d1608e41a381110aee05e42bd8d9f058606cc18785c91d4a432c2e78436821f05e40bb8e7d1b3206cc73d4053918e218447488f311fa23ac47788a701020b5c086850500a615a2041c5670022001405080570222000c2be803b0746173c1d983db0d3a043c463886111ea23bc4538083021a3a0a087c57d000a0f6c00880a100ae09fc35686fb0cde15643a88cc7052e043c14ec5e30f962492087c57d000a0f6c08785a70dde387a087c6051d06043c4554297800a028414185e3022a3a0a13fc011000a028421b82830bc639cc0698e8280b3159c0bb873b0af615f42bb85f105f6482431c8239068e004488c8005038202840f680570222000c0bc869f24a6030c0c985cf086e09fc02c8d850766200c14182958bc63b8c2e68ea4850705e40bb893d0b4e37dc7fc40598222173c1c48005014205e40bb825d07560c3c02c8b6b0506178c49e8be11be90a0e1968da684ff10dc4638861120623f431f86fc84bb05e40bb87348327001405080030aee05dc2bd803b0b921a740638ad50d7e04d43e5891b1242219400e8e10826b0b0c6d240c78af615dc2e48003007605e40bb80c70d7e468c7fc40c78af615dc2e480050142231c43088e91e1a1de202ccdd51fe23f9471c8e93015a0162061c011000a1abc356812e8023015c08880030aee15f429f80110186031c973813508a6064c11ac1c10be1064e2be80110006044402b853f0186031c09a845325ce1e02063c1930022015c29f8111052a0b4c22980030aee115c1b480c508b2030c25380c704fe3374365818a818f13b406341938022015c29f8111089a09ea063c0030222015c29f80110186031c226813505a612348b48426826b0b4c2608282818f004402b853f022215dc2be80c7052a04d416940c784ba064c3be87d10222051c02b853f03260044061857d0aee0444942848f05a609743be80c7018a01947a641938afa09740618011094e015c29f8111000615dc3618319046a064c169845708a611641b48297018e03143aa80af03150a5e00884590aee114c2be81c10be9064e00880c30afa1b0c18c823500ae03a429f81110006159c0c98283819a032c11f8d84846b05e411a419384ba199c00180c300ae15f4361831901d212ec29f8567091e12fc25280050212129c08881790d3e0a0c3bb807b032636142f48717086e052c7a08f6904fa3c8a141c057097612f40bb85e70bbe10dc139827782963cc212ec0c300ae14fc2be816519ba0c6436140c380ae122406141c182ee0bec9834193911a05ac374418b8af619cc1c1857702f205dc2e284370381030e0088093012a129c02b853f0222000c2bb82d308ae114c22c80c30182062c1b48193086e097405780b704ee057c168427780ae15dc2be86d30d761ae417586ce84bb15dc0bc81770af6171433981c183ca0ee448188ed11fe3c3432a906a8327015c29f849b2509004602b80e9002102d605a88070e5626044cf898b0f7e11a200fc867100e2512008c01f0022064c17a811102ee050c13986450965064e008817700d609ca0c8c003000a17a42f3807681f7000c01c83e905b61afc61c8396802303ec0088cc282ff171436340118022064c02b853f25ca0a0c368801082731e2422d40fb803e146c008c01f0326015c29f85770afa12cc07d80110c9204dc09c86ba826f044490740118966015c25d8111000615dc2be8141241e11f4360801106d103ee001803900ae04442bb81790afa05dc3278143241e0d0419f86bb03c2432c3e2401f8326000c01c84a700ae14fc2bb8005003e013c03a8073026e06440e0864f0bd6052c07d821b047205fa0e0c057022215dc2be857b09760b4c20084511d0a192422e80af0d72263c33185c90d3506460028003003e01cc2f7807482ff15ec2bb85c9000600e40bc8177029607d444288ed11fa23c44308333052e))) (q (q (ReplayFast.packedGroup 6 0x222448d801b01b9007e2bb81790af6172c00f823105ce084c30e831d064a01fc33980fa80df1afc786401f8d1221944908927125e2224474822b08860a8c06d921c803b004400281770186007c00e82030f960284745401d803e015c08785e90aee00742bd811100e2173c2e285c9015e263c00b853b05a6111c21881b10816168c029804f08fe05e40e68213244e01bc0cf92bc80df05dc7e4401f8186015c08785e90aee00742bd811100e2173c2e281770b921b445b580af2196014c0ff82ff0006263c00b80050a760b4c22380750862097c33d81b10b461b1402781ed002205e40c9806f034a0734778821300fe007c1cb8255048e095c3b485fb12dd073649688651246088c21e882f0e95069600282030f96028475b4193822215f40c986c3058e483a0c9c11100ae102c008847f02f21ac419482030426489c95e819f2081030e02b810f0bd215dc00e857b022201c42e785c502ee17243688b6b015e432c3ac80530a760b4c0ff825f0362102c2d1804f002211fc0bc80c300fe085c913801f040605146fa8193033e42320c9c25b20dd05160bb8fce8187004402b811102f200142be821306521ac45e09177043101be311825b0c6e01ba038c01102f20014051821300b2043c2f48071086e3b140bb8e93003a168c029804f0da23b9c12d8273003d01c608785e900ae044429e82d300e217bc22d4071800a04442be8057021e1ab45e0853d05a61abc00881790146084c02c801d0bd2014c02783b3089e030c19b8d2d00e1030e02b898f0fee1cec865407187420ecc1c485a302f202bc1878bf10ea2201c152401d802205e40bb801d0472078c1548c36803b043c17d85e900a6013c02b8111000605e42be8177028a007419b86d10bde1a748af80710b9e00ec35f80c3062e0c7410983250d8601fc913801f072e384422e8433034a091c403896e8187000c01d825d066e1a7435f801102f200140bb80a1032608f46f786af06421f2c14b8433123a091c48d40718022015c0018179000a05dc051829d042600ec0618437052a073200ec145021e0bec2f480530022015c00180050afa0b9c00e829d0076030c141807117ea04a4688428385ce043c2f48145003a014c17d8011053a000c01d8037018610dc002804f00ae04442be83db05060b4c28e85330d864ab408480eb093e0a7400b82c105861ca490382d7124a235c04092fc85af0014050817902ee178c98985cd1dc50b0600280a102f22194160887085871d2c21c8445132d0a0e2be800507b6000c02982e7021e17a417d803b006e030c21b8389002e0044050804f00ae05e434f8431074603ac2ac82830e521d2c4328551058321a40ce85e326250a9643385510ed23352141d171240e1bf44b0899d0bc64d02061c0570222000c002853d01860b4c2278282803b004400280a100ae044400185cf0a7600ec169825d088e0a9416082c30f96219400e89208583000c2bb836902f205dc6f786bf015e108c16088df10f2262c4c089b3133e14c407986ff095e0dbc1c942c18b521c744c342a58222015c29d82d3086209742e78011000a02842be86ad0df6454c5e08651047a08643e5836f125a2194490892f003a0a8c25a83948507050c03a41638dfa1b9c4708655119d051608785e911fa218400888c700a6013c02b811102f200140fc86d1028a23a41738213066e01fc051869d100e173c786414591fa218408880030102201c87c860511ea173c01d80b71e19043e029804f002204440018179000a1a7c06f82d3028a1144912844b08aa01d405182f90c2e084c0b1810f066e1b1c1038d1b053a1f9448088f311fe23c447a82830e0212d4449429d82f20014051821302ee097414e82c3026a366c0da8d9c8507231c43088e9120223cc477822101020b74366410f828a000c02980050222037c169845100ea05e4008844b014605dc91282130c2e1154027857d0d3e07fc69c81e31a360a0c18d86c109da043c463886111d2240447988eb0442020417186cc821f05e400280a30426043a141c00300a60014912817902ee078c68d80110146084c2be80570d721f3422e8283021f097414e82c3021e035c6d042838006014c002807505f200442bb857d0af61f9407141638222037c1698053000a114400192250c2e15f402b80af02c61a74331806b08ba1ae20a2c0df028a014a103c57d0d72152c35d41cd8fee044406385cf050505162bb857d080e17c2041c00300ae130401c84bf0289014e02985ef0382015c0018083039a452c8f68206839b020c02985ef0382037c00880570222000c2bb80050afa0b0422381cd079e1ae4360831b0df60b9c05082a48107014c2f7857d26ba459404186c0858305e400280110146084c02985ef038217ac02b85770afa15ec2e482bb015e12fc34e869b00d6198c32180830d71070602b84bd03810aee14d80c6854b111c216848b05a50a6e001803b0fee0014050829d047a23a447e860511e9073664384088107015c0bb80530bde037c04181cd26120ce437d866f22a6004417c9307000a08c40508b5b021208e410d85eb0d3e0fac2778bf518b2031c001803b0fee0014050857b07061adc3a885e30c0a23a411ec6bf0269073602985ef0afa1ae41f586ba81bf015c2be85330a49020e06f81cd00a617bc0e08003040e08f401d808326be) (ReplayFast.packedGroup 6 0x44465852f02ce015c088869f07ca24cc29e80ff0d5e1ad43318135126224ac49789210e0213e421a84b50f2d014e0088051003e00743e5830900a601a4464821d018e14ac46340c7803a0044464805900ae1a7c11f8755052202bc15a82af11c2220c061870302d612e416f878d245245c48c1816311ca03fc3578651154a238a034c7cb0022014402c801f000a02a400e857702f205dc2bd8087122201a40638755015e04dc09d80cf03ca115c2e241378aee05e42bd88f50b8e06742d39034818f1f2c02c817902ee08fc31c88f5018606740be8fbe80d300442bb857b08b20eec121861d0eaa02bc0ef80690b95014e09b88d0803f001400880a900ae04442bb857b003e043c02980c700b2014422c83bb04864b9c09a82d30c3a34d41c184bb097e03742e581df0fb6030c12388d1123e04de0438966818f001400880a91d56001400880a9016d02f617a8142816f035c73f4053803e001400880a9003a014c05b80c7030205a405e813702a224944a98247257a24f40ce82af11e906060028011015200742bb857d1d8a0a7c74081371196045c49586ad0be505a600f8053016e001400880a9003a05dc05e813702a2235c4a982471cfe24f4086826f05ea22da0a8c18f02a2237c4d8891512b624b40b3852f06160a6416c821d18f905460bb8605123a091c139891a826f25bc48f860512cd031e21b8eb4816f001400880a900ae02bc8658437018d014e00f810f0022015c08885770af6016409a80b700a602bc25f90cb0d3a0ca42e4823f05a1014e0088057003a007c088810f00b204d405b80530aee15ec2e2817902ee04ec0f240538aee15ec2e2805100de014c061868101dd02de00e85770afa02dc17b85f2816f0cfc1a0857b0222015c00f810f0022016409a8051003a15dc0618137097e02dc34e85c9027700bc0774137867e0d042bb81770af61714098806f00a504d625e845705a5043e02b857d0a664b1a029c05301f71f2c834405382ee247c9c382471fb5007e008801d0aee15f400f85f5000a02a4001813700f64b9c02c80551c3a035c70d401f803e015c029853d01be179c21b4053803e004402b811101e605dc2bd8453089e114421b831b22a60b247be829b06820cfc098401f800a004405480570afa007c02983df01c60ed42298059018f354c7434053803e15ec0298383000a004405480570222037405e805100b2114c06380df01e70b4c071c4c101dd031e00280a90af60e0c06e80bd05e20b2419b82b30492030e48d893d010e233205ec0d71d0d007e00280110152007400185770afa17d409b807b25ce007a029c01d002202f41a082f105de070402940bd80ae004400e82c9067212f4088814300a6113c88780a7a5ae0b4a029c0050152000c03d876b003f016402a8e20803b004402b8111000a15f4029801d0476019400f85cf097a115c16985330a7a037c361812905f60b2467c83170152033c034c03101dd01464678953010e247200fc01100d2000c00f803d00a2030c2b2406980a600740328069003e031402880a7017a004402b8111000a13047b282d30a7614cc29e80df26ce04a42f4843700de34ba053c057022202bc25f905116bd0146029801d003e031400180690aee0da402b81110af601442e284bf05a6037c368847d25ad01462d18053003a007c05e80c500d215dc02b81110af617a406f82d3097e172c0ef936700a21234053405180ae014c00e801f018a044406f82d3098212ec25f806500a21d3c252801700d2013c00880c71aaa03ba06eccd5053e2492063c051029615dc32682ad1286000c2bb836902ee03740638f091e72096c7a840dd912222cc8ac897a818f4d3c09d87410e8a481c8c180c711b2249c4c88969010e14bc0868150818f0d5c063401f803e03744c780db066e1c1a06ec053003a007c9b380bf00ae04442bb857b01ba17242e585e9097e037c16940dd80a6007400f881d26ce02fc2bd8383000601a42bb836900ca08ec02b81110afa05dc42c82e7066a0cdc18b8325029a1b4436180b722be14cc92c806f05a61e54260814b06863404071401f8006014c00e80690aee0da411d801100ae11fc0bc81770af603741dd80cf003e036c2e4844d07060384490892d11d201e42d480d90db237ba070c7cb04ba23d404388c681bb014c00e806500d2013c0088057022215dc0bc800502ee15ec34f8217015214ec16984bb097e130406e85cb01c207d40a5805104e617a439d40e1800615dc1b488a711ee221447888f301c20d5c79440dd8006130425d84bf094a15dc1b4817902ee07944c78bf101b6168c0a585e9055a1d3c79480dd13061fac4c240dd855a4d3c170813b02d21d141ab9183018f0ef44c6401f800601a42bb836900ca08ec0f6817902ee15ec1dd80cf089a0fc41c1801f018e2484492931301b623a42e48135036e03ca06dc57702f205dc2bd81e5131e02bc2e240c78af60e0c6cf80711d5e0e347564071930218144bc401f9b4e3a4c7528ecf1db206cc0c08757188500760088057000615dc2bd801d0ace12fc26084bd0072007c03885cb131e030e15480ee80e3001410180a102f205dc0f2871b018e01bc3e58eb2803f015c00e84bd0006130401c85770ace12fc25d84a500a6013c0bc81770af6007c0f2898f17e2171419b85e90e0e24c44328921124e)) (q (ReplayFast.packedGroup 6 0x44ba1a4c5db06910e561cc841919d20e541da43d786361be21e7c44b08aa4cb21dec58f08f632742e783668737162c2ed816303ce0e6c2fa43b98b160eb21dac57506d10eb62ed92e0844b106c112439b85f6467a1cbceb10412402a1cac00107b615e41c14393a2164cb21afc49502c24b021a1c45901490cce26b8c9e85b711dc10882d305b61192198d2c10a724382196c473073648341b34305860a3472192d33501ed0c8628884d2862700348d6430f85a612fc8e94093812635ca185c47304210c2638483058af24a82180d04124a23e3a174cb3b19621eba173c2e7090e10648cc821108c50b9e248848705be0b9c2bc8c8f0922121c16f9199042235fa173cce904220f5a172c58f24e214348b142e382ee05e40f2428185be11dc27a828106d10b7e1f992aa85bb176c1fc83ef076a2f0216dc5330a760f5a16cc0491f8d0b5e6a082910bf20bdc0cc42c987fe0eb4006872e85670acc71442c388f601aa160c3ad06d10ace06a8e3e855b2c7c24d870c85474b646b441c18b3e11840e08464853f012c2758bc68423137c108429b87f20fbc1694295802249aa149c383070e127c8b7429183860714168428380160652137cff91ff60b3c7fe426d89be135c269846084cf06943ab8c5484ab06ec1c78bdf18a909262338c34847b175c723420788ca1654103423b8096475a119cc9d22c611fc26786748457175c2ea90ce801300248fd406191d2001a02dc8851496018402d402187220082114c67d0c3e17f2113d11707ba0fe4169422588420b4a10ec39b23d1086e95b8eac8423135c16942078d0a023c33b83212329077e324864f098a3cea0cec5430ac505360a6835f0339073614680f6838314246a2933c834b06ec0c1419d8aba099a0c9c2dd1099007e224801e81bb086406e418f8baa44020c0c17b234505f69c78dca82d3176493a40df81be2cea028c46700a103ce2c980f2819f0c4c06741678c4e207a0b1c58b22cd054e29a92f4824b002c09241518b0643a20a6c4c323e105162cc8bf8826f1514942410f8a8a0c9c37c80110b021cf494240f38f3210140fe919b21ce170466280df8852004c3258d750ece17042fb40cd897e0b4a03cc17902ee036436c8078810702bc5af407b84da193202bd13d0c9100763e581448023004402b801d0a664d6a034c6d102990076008801d044d014602890010c5e251a028c6352001007e2268447026d004602b8111000615dc0bc857d02ee15ec00f8b6b01e634fc03d8337068e0aa415580690022037c10386b91b0a0b4c92c84a5097a052c2e581f50c3a141a008c06900f60d1c0bc83370422007c15582a9067e015c5b5801d002204442bb80050afa15ec02880830bea18742e585cf026a02a47a6873123fe4b5a063c93d0c12246a041c1790422007400880570222000c2bb80050afa020c0548f4d019a335c6c2806717ea4c7c08740838222000c2e7853b007a335c06883fd26c61092028c07b022201a41a38179066e084400f82ab0552015c69f80f316d600740088003006e031c2f387f700a2173c29d808305a5014600280a102ee016421b829d00a23a4c773825b11d5031e008807b068e05e419b8211000a028400f82a90556000c01b8069067e015c69f8b6b003a04442bb857d0af61a7c2fa861d0b96173c25e805905a614cc08782c90212120c6cf805303664af2034c07b068e05e419b8211003e0aac15480f300ae2dac00e80110aee15f40bb8723061e085c06380c302a217d422a844b0d12016414e8d9b11d601a447441518bce113c22382ba8273100c03b40c7802201ec19b8057003e0cfc69f80050afa081c35d865d059101ee02b801f1a7e2dac00e8011022205e403d8339051e1284075848f05a60ce4001857702f215f40bb861b018617d42278f7d0072111c0f285b1057501ee09c857d003e0b4418a86bb0d86043c0798057003a01ec276924880f703ac5b580030aee05e40bb857b08ba052c03d8bf50bce0dac2e281e30aca031a03dc0eb0222052c03d827a819f14c40a9407b8aee15f4001800500f6030c0674139803e015c0bc833521d503ce02b81790afa05dc31c82a70cbe38c4137866f05ee1aea067c0551c55007e0888057003e033c29d801d002203cc2bb857d0271050e06b8e24827705e40bb82331216078209cc44b0be904de2258138819f004402b801f0a76044422380f2803f00740088057022215dc0bc80050afa007c10985b101460c5c08780c301e5031e0fa8f1500de3cfc47540c388b23d2200fc01f000a0044054920280d339d414f405382ee3a2a028c1771d1a0a7c9c3891a803f007c9218005002202a400e8057022215ec02c805100a60a7c06e88cb124a0e0c18581350a7a043c24e813b019e031c15987550186090c149841300d1031e002801101520a7c02b811100b204d429e8933021e232c1858925068e0a44057876b00d224bc02784110caa4a6a029c01100a205dc0298247018d014e008805100b2007c00280a9003a014c4658925123e0c2c09b813b019e01a414882930566030a09dc01d120a086c11282290eaa23a449683bb03be216209bc011124a247c02c924300ae04442bd8415082204dc06f81350706416a09bc01100b2001405481770d5e10dc1dd824310b23624139851f0185033e482817705be031e13980c280d3) (q (ReplayFast.packedGroup 6 0x259c293807f0222001448f80a50e8e0c448a688550f8e105c4b1845709920b4a05cc011000a1be48f787c0803702f40418011022215ec00d80b9188a19e492f8541187e0c9c10b843d05a502e600882750036253407c80b90106044411082250409088605e84cd01e904362a086f481f3004417f830d187e25d205cc01104ea006c4b880b9111e02f44b5894d0cae0a642558083080a044407b809f012a247c435816d021a081411080f9044a050449b4205817a00449174141898e3fca086c1771fa503e6381825b04ae19fa05cc0bd01f203d200dc01104ea02f44b58083080a000c0bc800502ee043404f8095063e247c4358c3f01ce08844ba930b0dfe0c4400d828f250e02bc15388ef006e25c42a689370032462c12b8dd88037004413a80bd12d6000c002810d01ce4c2c2568083013e247c18f8c3f12ea14a404a886b0442150c03f81110af6194462286f712c6110c00d80b90e521f54240410d802202f404181110af604340988c4501e2133409dc225245d04c60bc8c66821b02f4041831d042e03c40868464819f0014054831d0b6102f624a801104ea02f448f8083022215dc2bd91ef12ea122416980cf12ce04c422c8457018225bc09d860111de172412e4131802209d40678967017a247c8f78975010601fc0888003000a028c435815f050e03a43838d8511de4c2c4b780190c020cbc2d1825c819f044424482d3002209d405e891f23de25d4041807f00060014226844b088e1694435896f260604c43b88729240e033a098c5770afa05dc09840bd8106080c05e80ed0912045a05ec2030106004413a80bd111e130407481178222001405482170a760b4a05ec01104ea25340418405022203e4077937302be493c24482d3017a09f424d934a817b004413a89750406020c0888179017a13c44b692f70e8e180c4b3844b12dd02f6002857d05b2106c22980a48107045c05e8141022e02f429d800302220aec6c285cf0aee15ec102844d08961a242e4849b01060a5a15dc0bd0a76045c15d80ef02ca0ce419b81110b9e4d9c0018177232200e422682d3091a10b215dc0bd0222173c08b8003040a159c226844b0072126c15d82a9231a0ce494342bb800600e42bb857b0b921a2479d829780de37ba102c0bd0a76044424e419d891e0a3a0a0c19d01e1045e08b8cdd017a150c074857b01ce19e46b984a7080a4af473f8f9904fa128448e4117894e02f4202801104ea045c9b392bd1cfe3e6c3148141089a0a5c7ca824d039d05060088f9b257a102c13a8111000a15f4086814125963e541048432828315f400283dd07c2000c2bb857b0982131c265838506d63e3c7c681031862370a08bc01104ea02f40a09367094e39fc14b8c33089a045a0a0c0bd084a129c2058011245e11fc7c88f9b0bae438424d83011f322f141a54131809e446208bc1110af60b4c21384c109960e12086c535040902f62028011022205dc09882bb060e05047ea82bf022e12e446b810d116e02f449e82591e6d0506183814100223e6c0bb8f75080a09d496b8371127a1d9c961840686e3096477a4307826200441838301057610141b88e7f081e3e421b8c011057e419c2078eba860f05042bd93768283101406b8141057604c4008857b1cfe3e4420791af060105060888011057613c408b89950262101423184651f36004400180050d521a9c4ce899b147a1d9c90a82471279045e4ca81310282045c66788d6857715f400283df0282120c26f820485730dc4304844082630504002857d02620f6c15c83ef04090ae609880050afa137c1ef420582220812098d367026200440a083fd0572001413a8003095e4c0c4b38405123e021c9024131800a004413a8003095e4c0c4b38141022205dc2bd896d08ca1304183853d147a0b4c9b3891f010e1bd437c8663066e0ce41cb83c312ca3df42288453089e04c415d439782f20e5c76e4307802209d40028003095e4c0c0bc8213060d12be25c8ccf0283004413a8003000a050425984b526ce12bc4b393030e8e12e44b6907320c213447ca44b98022044429c84f0895f050425783fa896b004466e80f1147a03ba257c40500224af425a82bf20ce3aec3c884ae896705042028011029203c407783fd147a4d9c18383fb09660afc25acf911cfe1f2c25744b3a57a00447cd8791022e24aa257c41112490c1e008827512ce247c3a38306894f035c20244a18f963e521fec01102223d4a1fdc40500223e5415f907285bf10dc02c8da6828315f400283df07b6044400185770af6137c1fe82d305be1d0c1fd845108a60e0c01c81410a32117425085c90d12128c252c0d50809128e0bc817703ea36e46da92811b6512860018039002215dc0bc81770af60b8c3ef85c5015e463419c934724721be40a58059086e39ca1fec57d000a0f7c26f83fc893f4d644a9449d87fa0b4a245d1d305a50dc64d68371130d120e002857d07de0f6a222c923124e0d5c4904441924a24a41b88920887b13340774439800a15f49a14433926624ac354891e884b0044088853509e1108e7d0842181a63cf2203c967133a1a944cd44059f16100e0698f2687fb35f4244851887f33ea41f9c0d31e8d0e3e1c7913b0abd0fc692a854102d10fae0698f2c87d34a74232439989320e0487083990a7245e423043e589320c921dac1070556) (ReplayFast.packedGroup 6 0xc98780af02f205dc02781f9020e005c01d81e30b460204436887310de219c3b48357207d0206008816d0102497c05a822f0c2a02ee41780ba816b267c4d9898111be262c37f85310dc5020605a817f11be0204496411d8222024c26680d90a760b4c074801b002200142be811d17820e9410b84990431036604984cd02220634169807f80fe03641778152831b04ec230417f84461854409880d0f8602ec436887308d221ba0a9c01b000a056429a81288277111c2258093002215dc2be85b70c7a4b8206cc01b0022056403f80f7062a0b2a05cc1790436097408b8da7072223c2052c0030aee0dac002892100c2111406c405180a202e449f40938126122404980a5003615ec1c2813b26722ebc77f413b9afa024a08bc25d1c1e42c42da90be8127029400d80110222000c2bb857b0126055c0ac82d30896111c2268369022e03a407383850df219dc242813b056a15dc2bd80a50222006c049815905a6112c2e2844d022e000c223836901d20e14073867702ae004437c8485027605e40bb81e30aee15f43bf413b8aee15ec2e2800302f205dc037803b1ff640dc85990c11c2606cc2da41178aee15ec2e2800300720b8c03781528127029400d8011022215dc0028117067e00dc03f812f05a6112c226809302fe0aac15880f708ba193436e85b6822f029400d8111000615dc002857b022e01fc09382d3089611342e2813b0076041c0bfc003007601bc2bb857b0b8a054e3448dee82770294088817902ee202c0f18565068249140a34117814a0044088857702f205dc2bd81170a760b4c2258447089a171409d80ef02a6078c0b7c33906820b2a0a9c0030cd1053e9af8339059504ee2bb857b0b8a004400180eb062a00e416582e305de0bb48a1806f0d1201546cb4117802204442bd80f7062a098c165867105e216dc8d540a5803604442bd85cf089232948d582d30ce20564116807e812b025405280b980a2400431889a0814b15dc326809782ee3ccc82482591fa102564a08937127e246c273894b1292014418184ff0325024e05785770af6112c226817e81070444619848a80ff006c00285350a8604ba01bc011066e0cfc165401b806e020c03f809f0816080c95e801b0022044404983890b9e03dc07882790996068c91383008127020c01b807f012e102c0528203257a006c008800326c60c04049847f033e06c40d9803b0171024e0498083006e01fc04f801124be04442bb857d0af603dc0788d6d0ce20c74266870705a6111c0a7409380360044041807f26c60c0401b8097013e102c10192bd000615dc2bd853b01ee0c7423687070076172405c838f012901fe041811700fe024a08bc09301060584086c49501ed041606a8ef481f3035c7cd40b98036101400880f8812700dc04181110aee00142bd80b9046e1c1c2a48337063a028c22c885905a6024c08b85cb026a03da05cc0370106001408680cf0b62028c19b8117010602e400d810507f5045e39f80ee821b020c05c801b07f600dc1438105817a4af400d8405002204442bb857b014a06d40d980950b8e172426482d3076603e639b8dc2817b23f4481860111e9025600d840500223e4c15f906c806f006c0418005012a02f4054803707f602e421b40a5803610140088177014902f620580f90036020c2028011020a0c0405e8425245e118c23f84bb06ee045c87280ed09e60fec08686030bfe25841278af6821b006c95e83770f5203e42028b051266093c0c640bd803600440828301081603e404a80830222000c2bb81770af6089421c8ca502a60da416280bd088a248422e8475098a0e2c13985c5188a09bc79f891a817b006c04183fb0222089430191e3010610e40888225002205dc2bd845d08ea131413980bd188a04344a540f9812a006c04180110222000c2bb817701f204ec1128439194a054c4c0898b06d20b141ab899f08ea09cc05e89448277006c00880f9020a0c042058095125a020c2028425245e118c23f84bb06ee045c87280ed09e60fec4ad89b3049e181c57b41058106004408880030afa05bc9138487245d03e604a801b010600140548997006e0fec05c8412817b006c202801102ee491c052cfd51ee9025604a857b040a001404180a5048602a408880f902760b4c05e8577017221643388105194a172a082c61901ea041439f40c7818e252a04ac111010603e409d82d3012a12240f940958106025408880f902760b4c05e8011000605dc2bd8205188a11846be8ca508ea03d413980390c321f12102c083022203e409d827a83e7044423782d28277020c0028037186602a205ec083017a058404180f902220c3a07cc00508960d0a05ec0830022044400280a90126045c09d4093897e07ca01bc1610105006e04180bd003600dc06780f6806f004413a803701261bd44ba80bd12d603e42a68659015e1e1c4a640f9806e004404986f5003609d44b38083080a057c07c80d71f6103e64ba87470c021c1c4b740938106058405e801b012603da01bc01b017a020c002857b006e024c33c85450de616c40544093810601fe0b080ce806f194400882750036259c05e808300fe000c0bc800502ee15ec05c89750cf219c4067831f01ce4c2c07c809308da1c1c43588ef006e25bc00c86011bce37540da832e81f3004413a8083003602e44ba80bd12d6))))) (q (q (q (ReplayFast.packedGroup 6 0x15541d984370b9206c405380b51db23b1413e849e816b007c2bd838702ee02d47f58f590ebe423205ac01f093e110413e92b2814f05e480f80a581aa3c8a04ac01f007605e40bb8095086e025e2548617037901ee2bd86790076007c0bc861b042610dc03d81ef090a02567b480d5214d01ee01d80c90006077490f40518076157403d403b8036044401d8051012a025c07b81030f91025e00f809700760254028801b0222040c07382d309c6151a04bc03b0556025400d8111000a040c07382d30a6e04bc09480770ad90256028803b0036044404a84c705a60564192409588c20146088803b09821254169403d80ee007c18b85490b6100ee02880af012a01dc00d8111000a00ec25f80b105a614fc094856d26e500ee01d8095063203c201dc09500a202bc01e85bf0afa00ec2bb8bef0be501de008816e807b025403b80510076044405a809705a612fc26280f1000600f400d80110232048c9a880a4812f025402880af012e029a05ac0510222132416980970222014426482d3012a02bc053c26326e5025600d8005012a04bc08887c9012a014425f8464812b014408880a70a720b4c2628094814b15dc0bc81770c9e052c05a80a51e4a06cc78940b58aee193c0a58dbc816314cc06640978926006a03bc0510c5601dc04ac01b0222118c27180cd08c101de0578111098a01dc70b82d280ef006c08884c509f901462bd805100ee03b4008831f0036056404a86f90ce10256088801b00ee0564169805101da055401d801f0022000c2bb857b220e18643c39367068e00dc1538649012a130c2e5803d014a187421b825c80a301dc01d801f003604442bb80050afa05dc0ac815501ea0b4c25d848f091a191c139936700a202c408d83df01ba025c83a40b182ee15dc323827300a2052c799406582ee0be4032930680ef006c0088005014e04a409782ef00ed029e08880f10a6609ea04bd2bd02ee09cc13e8097126902960bb8273003e15ec1c388eb04ca02c2049c5331af101de165831501dd00fe1ba8fc4807700fc01d807700f7004437c40778a8a14dc03b403b8076044403d853f04f500ee230803b00f6006c08880a702b204ca01dc07b007e00ec00d80110222029419f80930dba056423a82d2814f14fc97240a582f215ec14780ed0ce1024e00881110aee0cfc153864d0db901ee01f807b0076006c00881110aee05e4002812705fa1b7405282d301264b9432680a7054e0672053c0e3012715ec04940a5807e01dc01d857b0a66024e338813101ed01ee00883d080ef006c0088005025204bc17e82ca807f006c0888005007e01dc03d82d301e214cc097831526e501fe499892f0caa247203dc077007e01ec25d80f080f7044400883350dba0cdc01d857702ee01ea03bc157003500fe00d81570222004419a86dd0076006c002803f05a601dc271812e80ef0c54086403f8aee131c0a0864c807700ec31e8111007e1324053403f822200ec31e803f099a029a03ac0d51ce5019e07e8ece80ab103419e403f803e044403b803b015e006c00185770afa015497f803f00ea1a3c169807f00ca019c2df8243007a0b447a6815d0107033c077407f8af6000c2bb8179007206442e4918d06720a3c9b94075807e00ec05781790d362d7c967403f800600ec31e807700aa4bfc2bb836b0af6007c1c18111015e006c0bc86870d0a0b4c2b282e3007e019c03f821300ea17bc0ff80a502ba1bcc070829d017a02e203fc01f003600140ad80a280eb007c171857b0706006c0bc8213048a0b440ae86f3053a016405e80b911d1019e2bb857d00ce01942fa405582ee097c001803b0c7a15dc1b5857b003e0e0c057801b022205e40a580550d0e1a14169856505c600fc0fa851d08f2128c47a8885114e23dc47588f111fa1a2421a84b70a020b8438280cb009e20e202ac03b0006044403b80af0036001403f82d30d36015401e81dd05a20574094853301e1015600d801f022205dc12f803b0c7a052c03f82d308f202bc34d80030aee0dac0088077000a15f402a918d047e16fc4c78339231217d4165840909ca04b202ac0030aee00142bd85c9077617a42f3807500aa02d203fc17901c901de01d801b022205e400282fd05e2049c0968539035d00ee00d80110222001436e82fd05e2049c0968539061d007e00d81110af6024c03f803b00ee054c00f82d3097e0e1499c842c803f020c00f40b58d12362a041c07f0076000c03b809302ee020c12f8153015e004408885770af617a417d85ef0dba0da431e814b016a0b4c226803901b61724344869b239a128a05ad2d50125020e2db807702a6024c08882d3097e020a03bc0770222036429d8093097e0b4c223844b0aee15f405a407780fe00ec001811101b214ec04984bf05a6113401c8447089615dc057801b000a15ec0a3807701b6172434d866b01de055c0ff40d980fe00ec00d80f10236119203fc0930222173c03f86f68077024c266801b002204440018577000a15f406c853b01d20b4c2258447089a00ec03a81270b6e17d4178814e8077044404984cd01b214ec1698447089615dc2be803b016b0be42fa403b812602bc9b581110076051a03cc391071a42fc03c8ad4810315ec2bb85c911e21cb412e403b8afa15dc0888093099a036429d82d30896111c2fa813b01d20474226843101d6) (ReplayFast.packedGroup 6 0xe47c9407780061dba038c18304a60542037c59d23e9019e20a8209033d0196001859d163e0a342dd84650cf215fc29b86b31af5018600185870e91016e3cd923280b3000c10387530d66023a028c0132589013e12a817304cd00960e38c75004a06a201ecc430eae28fa01dc013067500e612d85e4803b00747d040378c5a16ba017c4990f09007e2e982cf187a1fe200ec0d51df5006e0019298803313643bd400980060022008c20902e9001e26384c3007100160038003800a007c2be803b002211441ed801b08b20d3c00e800308aa00e42bd838302f2084c00c802f0d1200dc49288e90c2e1a8201bc7cb1b3d00be00c801f003600ec0088459069e00142be845107b615ec22a838302f2084c06e803d003a000c01c8241231a0aa415780370fc6031c1238d6712cd006601d801108b2115400e80030072006430b82e28033007c00d803b002211641a78179042600142be845107b600740018455007215ec1c186891b4e38247068019081e21c2008c01d0076159c218801f0036000c2bb8179000a15f40bb857b007a004422b845307060da41ed804f00a210bc21b805903da019401780c503ca097408b808100ee016c45388f311fa23d4481806f096e05ac28287050a5a0c44057869b0ca2468202cc0110afa00ec2bb80c280a3004400e801f02f2084c3728082809f15f401d857b08ae15dc0bc81770b92171411f80af03c20314061802f8076114c2bb857d0469004601e801d007610c400f801b002205e4002857d0fa60d3c1098437005e01842d18067089e0e841d983db01ba013c75a80590032055c438886110ca21fc42d88790c26087c2968311054220248a4917105aa1bac16582bd10d5006600f8019124a23a434a8e09081e383200cc01f010a225447a80191be1013e00f801b069e00ec00e8179042600f421b802f00c2019c1d080050afa113c1ed80dd07660e240bb857b131e014438b82390b860cfc01b82a904021d4433982a5009e41c487c80a700fe09f4042895280cf000c2bb857b0072036c2e4406182f2084c00f8003000a05dc033803903ca0974344886111ea01840428da680cf05e4109801f000600140bb806703ca097443088f5068a0182033c005003e15f401d844f07b60e24218817902ee005c391913300a21c5c11c81e3067e00dc15482010ea20a94027822f01761842017c01f02f2006c1a78213007a10dc00e802f0006019c01c8df080cf00ec2bb857d0ca5014601d800302f205dc19b8339231a208c0f1403d8076157400886f9064e019a017c01f02f2006c1a78213086e05dc017801703ca007401d8003000a0efc7be80af03c20d0409c8011022215dc2be81770be6097c36e863d028e09da017c01d007615dc2be802f0ca61a22017c01d00761c8c0bc801f00360d3c109802f02ae019c16f402f82f2084c01d855d003e004437c84371be1007601d802f07de00ec0178453003a007c00280a302f2084c02c85670af60444149845100e20372017c03d0076000c2bb82c1003a00f40808051000a007c2be83db007605e401790b500620e8c10980dd00b201c6038843700e901c600e80678076157400886f50df20a2c029c49b01ed00be002801f0afa0f6c01d845b018200bc2bb857b0b92007c0bc80770436014c4cb897911ea16a407d8eb280a701dc2bb857b0b92007c1c1806700a623c4463838b010e3aba029c1790af6007c1c1807911a601c40438ea5036a014a03cc38b0b523abc04388de80ef05e410985770af6172400f8383124a24b449088e90b52019e76b80672186103c85f4067882a104485d4051807605e40bb8096807b007403d803d093600ec228807708b211540758005003e15f41ed80a30aee000c1b4857b070611fc008817904260374946805900a6019c002801f0afa0f6c2bd838302f2084c06e857700060da43f18051124a1114989827d1da501462bd801f070605e41cb8eaf1b3e014410d407788ba00ec2b3801b000a02d201ec01d0076006c00280b9007a0fb42008095104100f60bc803d0426007400f803b0172114c02c85670af60444149844f00f6006c0028077025e0b7404a407782f2084c01d855d003e00442bb81770af601dc1eb887d086e17240408da700f23b3a05cc01d0076159c00f801b000a15f41ed8095016b04bc01b8106812b05e401e821300f603ac23f801d003e004400185770af646bc22e849b01ba0cec9468437012a016402980679d4a369c76c80671dd1025601d801f0aee15ec22b818b015e07bc39f85c8807b007401d801f003610bc1a785b1007a02fc19a90de80f7007401d856706490146206838d12f1007601d856700a209fc028857b01d2039c7aa801b02ae05540bc820f00a205dc43e801f0af603a41c380e700760044883801d00f63a9c7528ea91d3e1b8421b899d08aa0ae203dc01b02aa039c074805102f205dc43e8157041e0044883801d012a029a00ec07b012a41c405a92b3003a09f46f881b311d902d649981b91239025600f857b070e00ec002857d086e1f8c3e5845508a224cc492892908820f6c2088659217901ee00f857b070e00ec002857d00f610dc3f1845107b6037413e8eb880f705dc6d38ee91d263b140d9827d11d9014600f857b01d20e1c00d815701ce055401d857702f20404028867900f6083c04a848503de)) (q (ReplayFast.packedGroup 6 0xa82151c5d50bae3ffa150c0d521c2133c92b8f10807306d40c683c50bae435401c90d2853b165c2cd822b0252453c7fd81819ffa02062088209010249fa094c19b0ae206843dd849921c21184267846717e604a40c0837b2161059692e87f90bae3baa048d1af198212641bd821d012214641da8165020d0a662088afc852f4124310904c8527059c137428b893211848708d7b06f6091a094c12922090a1e72086251c85097e312908680f7085c03d413b8bae3cda03dc07b04be126468990391f0901ee24b80d704be0dbc24c802f21c2344c2678e7d027601ec92b4281990211cc1cc832484bf125c12f827f9d3a0354732425fa00a035412f90e1099e495c791427b8c4e188c77642778ab610aa0cfc19f0be909ce313862921a109be13786210c3e42ba137d0ab0c4a42b20cfc3e1033d064e24c837b1a26064a0dfc49921c244bc6898cdd037e1aea132d01706f63772131c0d51e35097e3138629207909762c982e884af11cc140425588e60b6a05cc58f0171093e1fa83b8848f1264198424588f60b92121c3f5073508fe6568392844f176c113414d8986053211cc533267d08d625e8a6a845f0fd41a4422d8bb210ea111c3ed072905c60bd817084430a9c3f0421f8bae175481d420f8932083a10dc55309b64752048c37b043a0f942a18090842f12640e042138932165c107d12107d246ba102c4990b2e1e12048c35309b6327a003c00701220e02100c5d5263507fe87084ed03f3035c04241f589da039c66141f381a63d02093d0e109b2126495d812680f301e40f2c421010a342484441e387460e020f0c5d520d105c608c8cc309da00f40b880c5818a039a0b8c03d0232344c66184bb09da055424d849501ce05c40a88e8481cf038c28a80e683bb3cb406a9042835f06cc0d0c24b034105be0b780848233056c04240fd8baa046407e41a3881648d207fc6b901fe1b020a7c14f0109039631190c6807b01e401e81dd01ca056c04281af1d62068c9058eb08347068c689862308fe322c75a41a383463ada0eec1af01ca056c04280d5037b06f43f38f34837b09f4689847f236e3cc20d7c0e502b6021406a81ae834711ec661418f81aa3caa01ec03d2402039201ec0e5007a062e06a8f28807b01e40ad808501ca00f40dc80d5031d00f60d180e500f2056c04280d5031600f492384ed0377344c24d8150807b344c066847f007a36ba0dcc0d51e59068e07280d51c5601e4796815b010a068c0c7c1af1e52063c79741af9a123caa0d1c15b010a068c79483e31a2611fc1518f30834701e40c5c2cd1e55039675581a301ca056c042818b036a06bc823932f032241020d7d2b3251206d4891904b09da344c30f81512091062e68984ed093642748508151213e062c24c908a81cb068c0ad808501ca3b142ea807d1d7e069476484ed1a2611fc0a88c7f03723b1a072c5810bb2039406d81af214e13b4689847f02a24a2442790a503731ea42d641afa09613b46898151031641220d2c59500ed03962c085d901ca4102097cfad025d01a62ec8068834701e4821419f88221fba07dc40d0baa03ea0cec00d0b160b248d981270675064e870849909c2118428c92c122720cdc91c418b8baa062c3f8419195ba019c3b2847f0f7611942678bf2831f06d4207838b096219945fe418d84121754891410b8226042c560418b8412103c87290dd1002213c306911c830f1654877417f8b160d9a03cd21702fe01e48eb804b1cf6475c0258079246e3de4274846508fe3ddc24d8f7f04fa46dc7bd417f80f20ada04bc00d01c101e690b823b02b6025c274846508c6475c7c684890936125423d800105023e642c28078812f025c1b7835509d211942318495093613a40bc842d07e23a1204bc23b246e056c04b815b246e3e7a0bccbfb09ea122424a829a80db032403680e282ef0fd49294175874e1d0a0b9d2611fd1059619b816482df035c0b6c0d31e7105ae8eb8bfb0f3e11cc0008495050105a65fd879f08fe119c8ef415d81ae034c734415b81ae100a0a9cbfb0922121c14d4151892a05a20a7c0d31e55052e2068ae2828f0da41f08d6882833de42cd8f7e82773e1c2cf8faa82730e2c07d4083a4ca020c3148fb28267438424c84cf08c204c688284670253102c9368184824f11cc668412388160e0208cc40d023104761048c1c8237175407e40a788f6029a03dc07b1f1104663da8467014d045e1c680fa8223446c2fb410d8416325a082d12718ed040e872923480cb126c032403783761d6c3ff80370349007e206801e81fb10342b891050f52339207dc37306fa1e9c233912718ee118a076c3b701d7003400240c1836a0302074cf9b0c523e2a001c0030625039e0018f6e81cb000c97d40e3800647da070c0031b050376001921281b7000c3a440d9800643b2067c00307ed033600181868197000c64a402d800600b2064c0032359031e00191b4818b000c89b40c3800615fa060c38b081a0d6c25883c8817f10341a840bd881a30c202cc49b00b2119205dc0d51df902e623d8365193a0d9c29992f2816b03546d440af88f632748b182e51ea5029e2318461099e11fc0c740a38006162c8aa409781aa3be204ac0d51cc1023e24c83a8810f0f8c5484085820a3e2a041c62724c5020659e876280ff0f8c664407b8c4e3e1203ccf971f16) (q (ReplayFast.packedGroup 6 0x187c8f99105194a048a0c9c5d5201d001e008849908c2049c005800523e60e9c003402f80221264230846509b200bc2bc864108ea3344913838108aa113c94841818022118495d8473043504fe2de85f6825b04fc0964175847a393a0b9c0130009057610f90310ba640ca0adcd1309da330c2ec8153a4461b5407f414184822f5207cc1d50505039688c85170be5031e06a8f36816f189c30f90488073187c6ff4011807200444078e7f00220572041c61f1d8d01461c084df02e9004624b815b042e004401c880f01063e2c01c880f1f063e6c7cc81df1f29004601c8011052a13a45fd815306fe4b6a008c58d002100e60288039012b39bc760408d9a2613b40a84051802207b4102849700a200e4046409181ca4262047c6250c4e426a028c03900a2023c821827d2086419c8308627039d023e01c836f03ca00e406b8d09003902360a0909880a3004424c864100a205ca03dd01b00f3035478f40518b3e04942cf8051238900f63138094802300f405b803d012200e4008808d00f63b8401e84971dbe189476d8ea11dba174c3fc871306f6368c1288ec0802300f405b80f90072031c01e8091011e03e401e80391fde01e47fb8ff10c4a00440db837b1ba103e601e80b701f1050606a8f608123165c04840f9811e05c401e84990c820dec0488c9d0af2118423b84732582091c16983990896111c97040c7892e3fd2046c08d0079023e01e808f016f0b9c111826d21c1025630f9096811f00f401c900b011b167c0484079832600f2031c4eb00964d0a01ec03900c600f403c808d1d8101e601e8063007201e484a808d805e0a7c046407980f2203c03c8063011b00040178579011d01e601e8497007242647ec820f0b2e167c8498079203606d484d82090ba61fca01ec063000200f4046802f0af20a7c047cbc709ae137c24c85191afa08448e780150832078a046c03901aa3d7a01ec063092e000401c803d011a3a3c74b91d71d3200bc14f8bc701f239ea046c03d00c6125c000808d23ae0604047800123ae125c04a8eef005e174c2cb87b91dca444c0da92411ced025600080b7005e0a7c5e384cf0e1e0afc04a40b78002475c06a8e78811f023c24b82171d4d023e0478001042e00bc14f8bc701f239f2047c00123ae085c754408d807239ba01ec063007a0234047836f016e00bc14f80d7028102de00091d70c4e09f40e7802f053e02da047c08f092e085c7e0408f811e000410b802f053e2f1c07c8f72811f00048eb82171f85023601c8fca807b125c046803d018e082424b808f0c52174c0e7912304fa06d406b802f0b2e0a7c7d740c7841200e406386290ba6073c891827d036a06fa063c03901aa3d8a046c063011a085c24b9013018e0004017829f178e133c38782bf1f0503e626782bf0e1d031e00091d7011f00bc14f80f8811b00e410b900a80f31264689846508c2138428c84c7018d018e0469047011a3aac0468fc5011a085c0318079209a401410485d30806023c312904b042613ac8bb408fa24606cc0da880f1b8a023c7d14213892e3e9a0efc27d039d02de06b8f80811b018c04680e101ae3e52046c063011a038405b408d842e018c04680e1092e00142e986290ff21c4c0ef80d724fe3e620efc0d725610236031807901c203e2031c0391f96085c03c8039011a00e47588039042e01e48339061092e174c31480390ff21c4c0b9820924fe018c0dfc213218905ce01c900a811b406c84d90951d82174c1048497213218941679123081606d48d78597212501e691b80790119031e24c846121c2136424b864102e611f2046c4991a2601340024079842e469c01c836f018e021406b8079203501ee750803d1d1d0146890827719c100e624b807b0072066c0df803903be1644028808d0302023410e8ebd01aa39aa10ec08d238e04ca0c0c18124cd077e01c81ed052602348e3807b078204cc7678ed51da63af476886e104fa08a41098ecc811b125c046803900f6066c0dfc58d0932438468984e10a3235f40b9819323e505ce2ec807d0da206fc11081de811b125c01c807b03da05cc947821d21c2133c0468ced0265087610e908082e705cc01c81ed00f6357410ecceb011b08245f9808d0f6e052486e90f5225d05ce87084cf01aa3dc492b8173026507b6320849900260dec2328281067502461bd8499224246bc048821d1a86150c3d680f0807301ec01c81710932344c0cfc2b70109060e2eb905882cb0ffc0bf41318baa175c83941298bae41e201cc497007204a40b28ec91d9618942eb849921c2327423084cf02623af20b2c12900f600bc2b985790b2e060c14c928f00f606d412d8ced0822082456e860b06561d9430781ed0f76067a094c129005e165c731818100f6472c0da81650eba1c4c9208d511ced060631386291ddd04a603d81290302400c1504181836a092c0da80d5078a06340b9c5d71ed504a603d836f005e165c094914f030205ca094c22b04e604a201cc07b005e166c2cb829300724a3c3fc875d053a3b0c74681b523710a760178039251e165c2cd829300f6060c12d82999fbe3f8414c8fdc84b701ec3fc87132566018a0c1d0a121460a6484e4039805e166c149859700f600e48e5816503063a5c7498e951d320a8c13e877483071c4c3ae807b036a060c12d8d511dd900e62cd829d0072) (ReplayFast.packedGroup 6 0x32c008836f00fe0054821407f8476344c84b8df908fe3cf4130826700ee424a00ac04b0265004690080150232032c03f801101aa028406a801101523dc408d8f6b1b763d3c2eb80d081433ca40e68dae802318ac23d80a701aa08cc2eb801080ff005408c80cb01aa06b403f818f00fe07447b186291ebe174c05041d1853e030c79b8f291b5e174431480d080ff01fc796418f8476413c0e68dec82cf02a41494015819600540c780d50c46046c7984015837204640b380148207102c081401589d645a400a41a3839e1e7487285db03461ff20e7c4eb19c647aa081c1030f39063e06a8f3282cf032c1b78119009605dc0994165823a4292098c61f1e890436071826e81d717642c48d050119032e03680b8817f16640654065a08601fc7c54029803e00a406e806500520322050cf4b01a236da02fc4650142118a00fc00700be410402f810d01b239140758131209602dc076903f07c6007c82380bf00ee41120a5c61f214d043602f904700be37ac075810d023a40fa09fcc8906e504c6075805f02620364722801f2512411c02a819d207d04c602f8deb01d64a24823810d01a240fa086c05f003e03ac0538f27018a129202fc01f021a07e200fc01f24ee007c02f80b9800e410202fc0eb003e02e402f808509a2052c0f9405f80be133c00f80eb0296411a05cc01f01d60f040c290a9081a4414267805f07f1007e00f80878c4e18a483c401f803e01b6003818e803f007c075803f03f204c43fc875d0ae216e40369069027e414c0438e4901b202e209fc003017337c492d8f3080db15c43d4806d01aa02e2036c6a30296133c036401f800e063c075803f026215c43d480d5003e3cc405cc40d1e52015491a8e2b01b236ba00fc599078202e406a8167248e3cc400f8f34821b023406240eb81d6410c07581b88173458c64e853308f60edc24480b9015e09140aa82d3216a059205cc47b076e0d342c58599021a074468182d10db6193c32382f305d60bd49ab80b906c204fa075c02701d610120c0c181208d03ae01381f881370124075809a818b344c66184ed02aa07d424a8489018a48420e6c38d0397344c0508cc2811f023c84c808f0c5243220e0d0b904bd04b626e8755025900de3d48036837f4c5c0d441ab845e1c6c0b14185a51e410a0c0c5d3209905fe098927a82cf3cdc06a904c82c30354798410d8b3204320adc5d31f350566144820d0651054e2ed83dc81cb08c40724151871617540c28cd302950536268814a827b00d40994031871a00c2099ca31160e090c1e7842c824f05644104123811a056a068c38d0e21009e06e802701a100a624d828d00de00a405440778b3201da05dc49b236201bc0e68323017504761c680fa82031764232846302a2054a02fc0c900be01b2073c35d06ee0f8420583d881c7126c8d8917b16360732050c47f0491017e0aa804103d6038c177805f05960c5c0504015802a0382013c4eb004e4422068c4eb00db039c231402780da04f45d780270912089204fd243013e0342078c5db019d0346025925309de208205dd2c9039502d68ec923481531674146849b1eb502761fa858b0bb62edc3cf82550002157412b409b806a0fd451881e704860f3c108830b02fe0ebc1bc846080ff13ac8b1407d882a047201ac3f5076e0ccc01a405188e60ec201ac3bd146100ae1c5802b18e100c61ac8570805f012c27585db268500b600685db07ea0b2412a864a805734f40c240238bb60124112829b07b500467b3806b1ed5001e24c80110046001c20f8305070205342304007805a001c015801c805b008c016402b800e0faa011c02f0022126424b802b004600c2017c4990022107c1848051060900b60178010800f0f040038355013601f2003c02d0336001c24b8499006a02a404e928f00fe327413791db010a438c89383f30bda20f41f0840b065a0e6203fc03500fd0276016819b006a0274054c011092e12640aa804701924ce45b882ab051e0ce418e831501520284402841d01a1027601a802d000e125c24c9345193a0e740b3813101ae3e6457b90dd016a094405d409b8022126424b802d0336008c1e08031800e4384230922f1af60e040b0897f225e0404018839f051d00d61bd903f0022126424b802d0336008c1bd93448047055402380c926722dc40808023051e0c74050402f82aa476a016c02f06aa01fc00880d9005e085c24c83c108c2119c23284cf092e001c0ae931b050e04ca015c499238647140088035000a00b401581ab013e03c201ac49923864714008809b013a03c401a81aa805f0f040038499005e01f40c0828a80ff0f0403ec007093200448708461047235ec0aa92c0805f0dec00b821704c60992003c0110932125c03e92371a2607042308467024e00bc03f812320c6417c80590651a4a05c46f680071f95048e00e80d720f901fe24c801100fe28e40178007024611842338465099e070403e8497036e06fc2ea81e120e241bc6928df0837f00bc03f8011093211840918a3908ce11942678497263604cc726861f1c9506de80782011c7901fe09181ff005e1264230846700fa004424b81b702e23f347e78fd31fa2175430f8d2500fe372406c8e36836f048c01784990382125c809900f2022187c2ea813282471264008849708c2049c0178465099e415c82990550baa)))) (q (q (ReplayFast.packedGroup 6 0x7c41b6402f8b260fd4017836d25be037a081c157025d022e2c6808a81f30ffc6a080de81bb0f8c2358621179d022e1688d4101f101fe045807f01aa07e4276917b24d101868b081db00c1022e02d807f835a001c0fc80310016038404580dd006203540ce807e8117037406a808b00fd037608180dd020600c400585710f521eec09f80d51e563cb455f8e66827f00c400181038062040c089c00b01c1040e018800b0ae21eec06480d51e5638ac7968e6719f60f8c794406180c2178489240dd80960512045c4ed22f6048a018c0311bd6435c018c08b0062037481f80131e4e0d340698109016e3e2c3f3904a81bb022c311803101aa04fc799408b8b1a001c06e8113013a040c06e814320863c9c722904101a63e2c0628d131d5611fc056840f109e1e9c39392b30115044e0aa810381ba040c06a81f91cce06f479541038062062c00980d501ae044a06ec03102b6040c06e80828207040c0b740dd802603720adc03102b6061481f8f272082004c0698f8b019201720adc0d503f23ca47958f2d00fe004c0648cfd1ccd056636181370255050e09d814302ab00c481f41458bb60fd46134143806204fe06a8f290277004c1a6411381923bd2018c58d006103a624d82068063032c01890fc811b37ac3148df2806300c404680e9039a0f4c0e6813a81d3393c3148e44811b0e34018856f011a07340b480e900be133c881842281d315bc31380d501ae3c04089801c811b00c42b780e300b63c9c0468113208502361c6808d01a603a2046c4eb00bd016e31480c6806343f4018813f1e4e016c050823b0261016e02d90490bb201ac23391c1208a036c0468130827f0e340e581f8806300c487e413b81aa050a018c13b006205d4068413d8596437a09dc38d006204ec82183e306c6411a09dc38d01aa3cb41f183631e61046670180d51b81040e02584eb004e176c88a87fd03122084414842c806343f40188103023104c60698f8a806300c479385db01a6016c7c58131209100c606a80d700623bd2099c5db02630a7c067412d8306413a081c5d1020504a606b8dc28243126c33c411582b63e52010c39100421c8465c403980723802089c3e3055904160828d80821b0554077410b848207a2084c2970c52188c83b4105a2562b7202ec05d1d5503ae19f812c80ab175402a40e580260972048c15f02b100f601e809081c7021c93b40bf8242002205dc0290011007e00f8008816305ec004404f9d5e367c0278eb2811f187c1e34083800e00d42ed813d0b160fd4000864b075a0f3c12a407f82763cb2032c12920c900be0b183cf0355002601f800924050056232846301fe119c31d401189d20402004c07f0196004400a8083001200bc032836f030a3354058859903a64aa40a28581063a085411b85c90712023a058c185011e0e2c822408f86fa119c230846308fe133c33a904280ff020c0658011002a0024017806520fa421c2eb80bb00fd019603b8d13198611fc23380eb207d0026041801101960dbc047800919aa086404280d3017e09d4032859903a64aa40a28581063a080c10a82370b8e17241c483b306fa454423381150226042c61d850f01621182032c0a106de33540329044817f0284065836f19aa01dc822838b06fa0dcc23387a708c6041479e406587160df4233846108c611fc267867501c60192004c08f0106004406585db0012042408692a9028a160405f831d2592085411b80e4821b04240c09047208a105451d92770b3a03c4086410980ee1e7c5fd846708fe03ae98e9044811f020c00a808e8107035400880830196042409980eb00ee05fc1e340eb81d6032c099840f0212035c04280d502623cba099c0cb0212035c0428011035a035400a8f4b0266074c954814500ee0c740bf8215046e341c1c487108267417c09884151ebd04c61c58a3b06fa20640bf41098196004407580d701aa06b409881091e6104c62ed86270186167414f8f00821310542ed8109082a3cbc0a280770176080c79b82cf1e6904261c5835114760df41f085d308ce06243cf8f9a81d700540c5408f82da3e72041c0bb24d100de0418ec8802b023c7558011001a0054164858b067611dc239933305a500560088015011e021406980ed1e86038c0984015811e004400680cb006e162c00a80a100bb33f48214037806e023c00880cb001a02142c5819d030a034c67e8f3c806f004402e80cb001a0dbc164803681434a24821408f81420044047862301da3ada047c08f0196028408d8eb48143032c0478011001a0b242c580a10c4e188c06b808501da0cec23b847301aa0b4c2498f6c8143162c00680d519fa1754798408f8196004402e836f001a0b240dc8037813a00d4995847107ea06ac98a85130dba093c1a0823e802b012c399401180223aac06580a1081e005400881191bd600dc0e6928f022d00de2079081006e42042ea808e806f0dbc07580772106046c83f8c89006e04fa050c119002a032c00880a10212068c8214103839e040c3fe4109805e41f2050c119005e37e2018c04b0bb600c2047c0a900ff42140e083c680cb023c38840158196004408c801500ca32748b180eb08fe133c947867480cb005400881190212019200ac07f02ce01fc00a8011251e0f1c065407f802a004408c80cb1a2611fc9448c99016e02a482540158232) (ReplayFast.packedGroup 6 0xcf2068c0010b59031e00083c48067000401940c3800219d205fc001179d02de00087f4816b00043dc40b38002438a050c0010799026e00086aa812b408406a8f248107000405a407d8136020a03cc00101a101d60008b0080e7004c2c680f701ea055c03c812f004101be000857080d300048df406180022bda012c5d9001231bc368858d016e01840e38043017e0ce40348025037d0196039806080c716ec2ce806e808b13ac02581e6806f004c00280f300260cec23b80450aba04ec0268d1309da00dc59d80e519621eac0958271026e0bdc35e40378026176407f8c4f03ee005c0ac8755023e01e4077400f800e47e401b800e80a30dcc1c48146806f00dc08d8063012900de0318051000e019403a803700fa33540008009022e04e46d08cff1d8501f6032862726c901d676f86271d8100de032803700ea189c76280a71d7901d676980a71dd10196032805080df04940544065a64e002201bc27b006d018e02885dd001202742c68d050021014603f827e805700040154043838e4a92010c58d032e06640fd8290803b038480440018002008409f804300390116668848900a1010e06b80a0804302cc0bc840b0f3e119c000809d000e01140b78825029d005e1428110801f01d47624001808a005c000802100de018c021803f001e057409680450366031c03e8467163e01943af8f2c80fb01140039293071a06cc063870b04b23cb2007c04500020084031801700de03ec007406f8152007a021c58b00c6008400085d100fa03ec0078d05003d008603180a0801f064c80540018002008403e800f00860012007c09f0042011400b800f0186070c03784290245030e168828902ae3592007c063000216342e8834101d61b5c97885f908a20014009800f081101f6031817e8087003c0fb81fb00fa3502000c031197616342e880f10002069c061400181e2070c00081c9004216342e8804301de055c6a0829103320bdc5e5404381e2010c02580010042163402280170ba2041c0f884c101ee055c16b40f180960004010858d18f6065c0ca81311a8206a40bf806904e10086010804b013e0714078409f806232ea03cc2b1056a065a010c031008a027c0d881c5055e0aa40ec82b521ce04340858e9b00f238f4806802102e6401a085c09f038a00c408a409f867e0d1c19b80312336042c08a82850352085404f813c822b08ec80a410b806203c40ae8d1309360014009812282070a9c97640f1a3360d1c19b8285035205fc0fa821480f300c480d803100f10116022807f02fe02ce00385d10166045402584eb0ffa44540c49169004e049c21640b381a63cc42e98f3680c71744031404581e202ec078810b008a492c2c6810b1bd60a5414f8128808b0114081829f038e01842c680b3001604c40d4806903f20602022c58d038e002c0cb8ca3008a4a8c0a0c0bf04e1042e085813f8baa058494441319b0e04461448d40821706e405040259c620092081c58d02490146028846081e3403c2ea900b202a08ec02dd23b1f05000e063805b01e20f1c06a81f90006399a078c0f1018e03540d78dae80b703ec02d40c7818e03ee0b880f180620dd2063c5d7018d03a60da81b31c29039e88f81b504a616bc33d90b681c300c47e4817120b90376232846308fe119c07340ab8d060442011c0490046135c11340818006129203fc171008300fc018c041008a01fc0188f2680e7495418d911080c3002c055859100c100c60208031001601ca02ec0f109d249543368bfa80830174796800701ba03ec0fe919b0082020499285b30459020602e80dd01c203ec79b8041147203a479a8f310102399a06ec05d020603840cd804101f60374079817f1e6e18a47958f291e5e0e2c51d83d5081e39ca081ca3901f701fc070cf2700bb001c06a805d208503762c885d90da2439c8cd81fd016e17cc134810a8117164404540b78b221764368919b03fa45742f981d50c39022e2ec86d1264a466c0fe81410be5017606a904100ba28e4755919b03620644823407d8eaa040a02ec0d500ba4102030cd4104d6022a02ec0d52086035401880e100ba39141f180b7014243ec822804100c201f4091813080fb00c400580e100ba39141f180a121f641140208061208e35a406987b7209a3e2c8258801019201f4755405d8062002c07080411c8a017403584670f6a034c2068cd501923e9202ece450062002c07080e30082018482283e307160d4407d80dd00b9038605b903e81bb032466a40b782760102055c1d719dd01760698fa4808301747938041008a01fa02ec0d500ba002c020807381c204c202ec041008a00c2020c1dd008201740398f330c46466c0d88a391cce0634798407381aa01068248f2701ba40fc235805d000e41040208eab081e0df4412838b1bd64a548224041800e41048248f2701ba40fc02e800f0082439c8cd81fd03620abc13882f5016e01cc6f580ab24660e3464940dd81e6017205bc0412479017603f8e451e4e412482180310b1a01742ec80dd208a10fc06d903f0142412c1f1846b016e2f3a06ec05d00fe001c82090431c8a3c9c06e903f07c6034c3d28d151f15037609f805d80fe410c7228f27209200c4005858d251e0424826805d208a10fc06e903e80bb001c820857101a616e47c58be70192017481f413f833a00c2097d13d020e)) (q (ReplayFast.packedGroup 6 0x232004c0070006411c002903f000206d41c580c1020a410c75585db00921e8401583590eba042402f87ff019e002423a80e6800f05ec05d8cba800b032c002800d005a162c01a80010212000c8218f27022e02047554005800e000401a8005000640148268f271bd641240d9801c800f00140bd802901610016002800b0152000400280bb01e6004c2c58035039205cc0108007050a005c07280df07fe0cec023832126660132003c001006a001405d8013039200840b980f30b16001c13a804d004e0714023803a800f001406580bb0006004c0e48001006a008414980f3000e03240398cd508fe0182005c005006a002c01f400580fa010403d8003009e3eda000c001000a067c007858b000a007c000808502e248ea002c00f0b160014018816b00f6000c02740058bb231bc00793270026162c0b58037000a0114013400f80b2006400780250017071c8cd800b256a16340218ca300660502007c0590062005427484cf00220064036800300f6407480f80b90716103408680a11c7e1edc06c90e51b02003a00ac05900221764657800722f61682008c01900da176402c803100ee069494a92a704a6004404a804b016e1fec00a806f0f7600c426784e900f603ac15940118032016494a81a500ee01b4018806b00ca004423384cf036e01ea019c00b00b5006600c84e900a6040200cc053003201b42ec8059000e01446378003006600e401e80791bf100ce848908b211e01a40be9279006500e602b805d007237f40a88dfa80bb04740a5807880af05946ff40538bb201642c68d05013d0146018807b0006377480f811d017100662ec8059195e163400086d10032069402e808b22f601440fd80570d7633e4956831900a5015e368858d0de219846a082690c91006603584750da200642ec8059195e16340038cd122ba0044080845d00a2015c2d092c10bb20004087807480af1634637801701ea07bc02b40758dda1aea036c00102dd016e0e3858d004d00960058005038e4c9c2c680270049016602c8001033d01660b880bb0002016a025c6230c3e408a013c19518f6065c00b81a9004e0264081404788ee11cc1af86f505a6024407c4045838e070c0e28013264a0cec89c81a7194e057c07740278416083416840238b3a34a2004c4df0045000e06a80071e5607e40228047004e000c01880d51e2e3cb4733800924d20452022c02703f2000c06a8f311e5a2914002817300163ca402280bd1b5d011679483e31c55009e06a81f9047613ac8bd8f71004e000c089804b000e01146da8e6d148a38bc05685db02a61ff4410840b02920224059404581aa07e4275800302260114794808f1b5d000e06b808500da02ec03f809301aa041c0d980591b5e3ca404b80031e59016604980fb00b2012c275917b010e01bc3d485b901b901660498107036603ec02c820301aa36bc79b8f2d019a18a471580b307c6038489380f1081610bc73340598126035404d8035007e05c479b8f290c5200ac03a8f2f04fa016479a409b8126035478280fb1e6e04240638f2f00ea02cc13c824d04fa451479a917b0b2a048426786df0135024e05d92b880ff01047da4061979a0182038c06121ca1ff40c484eb08160f841bb845f017d0076310801c80c706cc91a88250f46119c8898070805f18840a64021802600ba004c063001100761f380b4800300742c080010bb2036c091401d800e0074000823b00fe343c01090170cb6407200ec01d0b1a02ea034d08b211e3944848907b211205f430f8068804301ec27681bb00420254311811b0149008600380211a1901a61f18068804306b400ec0012662048a000c58b0042007c0bb8035003a031403f800100f5007e998801e803b001c34f801c804305dc0188007004201ec0498d0d009d008668984ed006a004c2c585d92662032407980ff0dae313c0ac80e5058e07dc01082d10522085415381a8812700c40bb807b01e607d400040518bf217cc22887248003014413f80a30b2a00d4000809480a300d413f809500a20454311901e8003000408a86232045014601a809500a2046c3118f1880a3001c05185a101aa034c3f38f84809f013c01a8095204a188400390191e32047c00980c901a63e12027d01f009e1eec3d480072032164c009840d00a1013e78c8035012a034c7c28d13093603448114035806a327424a84890f1e0ffc169403588f62f8c01a8b1f003d00d664e847b0b1e0d9c8b18be3265200d41d580930a1a43fc32380ab0c9d00d664e91630a6611ec2c78367000e4ca465e800d17c600d423f809d0d3e091411a80af026a0d3c01f80a701d2410c820810b009d03a6003847b17c600fc01a809d0c5203540638f5d1eae042c73840a788f6458c994809d0d3e00d40578c9d0b1e0d9c11a8533000e091409a834f00f609fc05380d502163c72053c03500f6001c0859018813b027423d8b1f0276007a04ec2c3013a001c817803500f6029c81d409d88f600c404e8cc302e2067a04ed329024e027408c80ed1b8203a470c875f1c05046604e847b190a0462093c09d006203b46ed409d808241340d9810680fb027403e411f822a09fa047c38d00bd0006000808e822f000467e411580020f1a088c0010e21043600091028217000411941078002068207bc001147503c60008cfa81d700041e540e18002) (q (ReplayFast.packedGroup 3 0x16740119047024a410c08e808c8013002c82185db0012102c3fe84048013001c7e28041200a0014004903e8017001481f8007008240147e28009081a411a004c08301ee37ac67f9044800f000c0039049000204248238005207e41340049043005e01542068f8b1c8a020c0668dea8013000c0008005207e001c08485db00e21012003c007000600248229047000241340058389001a3aac9598415059e412c103818708fe06c4033400d8006001481f800b071a37ac82380d91c8a03f482181330809002e0038003001241148238005207e000408880e300be081c00d84cf08fe410c08680c3081a3914755806301b2) (ReplayFast.packedGroup 0 0x32c0018009000e3f142c68005207e0104802800101c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34443 : (runProg 6 (evenMask 217) (s34443,get4 s34443 0) p34443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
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
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h67 h74 h75 h85 h89 h105 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s34443 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3820,Z7565,(R u65 Z20 65)⟩,⟨(R Z1142 u85 85),Z4814,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1963,Z5589,Z1963,Z1963⟩,⟨Z2795,(R Z6837 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z308,Z4050,(R (R Z7693 u89 89) u119 119),Z308⟩,⟨(R Z1383 u11 11),Z5017,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R Z2212 u11 11) u41 41),Z5832,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3077,(R Z7071 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u75 Z599 75),Z4306,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1573 32),Z5306,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),(R Z6209 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7200 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4574,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5433,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6672,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3579,Z7410,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3850,(R Z7585 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z4859,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,Z5673,Z2018,Z2018⟩,⟨(R u49 Z2898 49),(R Z6897 u119 119),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z347 u67 67),Z4114,(R Z7721 u89 89),(R Z347 u67 67)⟩,⟨(R u32 Z1430 32),Z5082,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2234 75),Z5955,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3106,Z7099,Z3106,Z3106⟩⟩,⟨⟨Z659,Z4382,Z659,Z659⟩,⟨(R u96 Z1605 96),Z5337,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),Z6363,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3359,(R Z7221 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4662,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1850,Z5477,Z1850,Z1850⟩,⟨(R Z2626 u119 119),(R Z6737 u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3641,(R Z7436 u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,(R (R (R Z7634 u21 21) u85 85) u89 89),(R u65 Z221 65)⟩,⟨(R u96 Z1245 96),Z4911,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z5731,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2986,Z6969,Z2986,Z2986⟩⟩,⟨⟨Z386,Z4178,Z7785,Z386⟩,⟨Z1489,Z5140,Z1489,Z1489⟩,⟨(R u112 Z2275 112),(R Z6036 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3156 u121 121),(R Z7120 u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4446,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1649 96),Z5374,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3451,Z3451⟩⟩,⟨⟨Z1015,Z4737,Z1015,Z1015⟩,⟨Z1871,Z5524,Z1871,Z1871⟩,⟨Z2673,(R Z6763 u74 74),Z2673,Z2673⟩,⟨Z3675,Z7499,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z285,Z3986,(R (R (R Z7663 u21 21) u85 85) u119 119),Z285⟩,⟨Z1327,Z4959,Z1327,Z1327⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5784,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3030,(R Z7038 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z472,Z4242,Z472,Z472⟩,⟨(R u32 Z1531 32),Z5189,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2333 105),Z6136,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3222,Z7151,Z3222,Z3222⟩⟩,⟨⟨(R u75 Z768 75),Z4510,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1751,Z5397,Z1751,Z1751⟩,⟨(R u112 Z2477 112),(R Z6555 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,(R Z7270 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z1036,Z4789,Z1036,Z1036⟩,⟨Z1924,Z5562,Z1924,Z1924⟩,⟨(R u118 Z2764 118),Z6809,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3758,(R Z7521 u89 89),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3826,(R (R Z7569 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z1167,Z4822,Z1167,Z1167⟩,⟨Z1972,Z5608,Z1972,Z1972⟩,⟨Z2807,(R Z6852 u119 119),Z2807,Z2807⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4066,(R Z7697 u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨(R u75 Z1403 75),Z5032,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z5836,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3082,Z7082,Z3082,Z3082⟩⟩,⟨⟨Z618,Z4322,Z618,Z618⟩,⟨(R u32 Z1577 32),Z5314,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),(R Z6228 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7205 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z922,Z4590,Z922,Z922⟩,⟨Z1818,Z5444,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6712,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3596,Z7421,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z181,Z3856,Z7595,Z181⟩,⟨(R u32 Z1216 32),Z4866,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2026 u119 119),Z5689,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u49 Z2911 49),(R Z6904 u74 74),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z352 u67 67),Z4130,(R (R Z7729 u89 89) u119 119),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z5089,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),Z5973,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,Z7106,Z3121,Z3121⟩⟩,⟨⟨(R Z666 u73 73),Z4398,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1624,Z5343,Z1624,Z1624⟩,⟨(R u48 Z2407 48),Z6380,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R Z983 u67 67),Z4682,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1854,Z5489,Z1854,Z1854⟩,⟨Z2647,(R Z6749 u74 74),Z2647,Z2647⟩,⟨Z3649,(R Z7443 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3878,(R (R (R Z7640 u21 21) u85 85) u89 89),(R u65 Z233 65)⟩,⟨(R u9 Z1257 9),Z4935,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2061 112),Z5752,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2994 u121 121),(R (R (R Z6978 u21 21) u85 85) u119 119),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z398,Z4194,Z7817,Z398⟩,⟨(R (R Z1513 u85 85) u89 89),Z5155,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3180 u54 54),(R Z7126 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z724,Z4462,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5380,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,(R Z7248 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1019,Z4742,Z1019,Z1019⟩,⟨(R (R Z1894 u5 5) u33 33),Z5531,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2677,(R (R Z6794 u21 21) u85 85),Z2677,Z2677⟩,⟨Z3707,(R (R Z7503 u21 21) u85 85),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z289,Z4002,(R (R (R Z7674 u21 21) u85 85) u119 119),Z289⟩,⟨Z1348,Z4970,Z1348,Z1348⟩,⟨Z2153,Z5795,Z2153,Z2153⟩,⟨Z3034,(R (R Z7042 u74 74) u89 89),Z3034,Z3034⟩⟩,⟨⟨(R u75 Z545 75),Z4258,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),Z5198,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2338 105),(R Z6156 u119 119),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3234,(R Z7168 u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4526,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1761 u97 97),Z5402,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2482 112),Z6572,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,(R (R Z7288 u74 74) u119 119),Z3510,Z3510⟩⟩,⟨⟨Z1040,Z4793,Z1040,Z1040⟩,⟨(R Z1948 u54 54),Z5568,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2775 118),Z6816,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3762,Z7533,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3830,(R (R Z7575 u21 21) u85 85),(R u65 Z68 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4829,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1993,Z5616,Z1993,Z1993⟩,⟨(R Z2864 u54 54),Z6871,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z330,Z4082,(R Z7703 u89 89),Z330⟩,⟨Z1413,Z5053,Z1413,Z1413⟩,⟨(R u105 Z2226 105),Z5852,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3093,Z7089,Z3093,Z3093⟩⟩,⟨⟨Z628,Z4338,Z628,Z628⟩,⟨(R u32 Z1581 32),Z5321,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),Z6328,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R (R Z7211 u74 74) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z927,Z4622,Z927,Z927⟩,⟨Z1834,Z5464,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R Z6720 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3616,(R (R Z7426 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z185,Z3861,(R Z7608 u119 119),Z185⟩,⟨(R u96 Z1229 96),Z4882,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,Z5704,Z2030,Z2030⟩,⟨Z2959,(R Z6911 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z357,Z4146,(R Z7755 u119 119),Z357⟩,⟨(R u96 Z1451 96),Z5111,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R (R Z5984 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,(R (R Z7110 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z676,Z4414,Z676,Z676⟩,⟨(R u32 Z1640 32),Z5353,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2411 48),Z6409,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z989,Z4710,Z989,Z989⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨Z2659,(R (R Z6753 u74 74) u89 89),Z2659,Z2659⟩,⟨Z3658,(R Z7484 u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z261,Z3882,(R (R Z7646 u21 21) u85 85),Z261⟩,⟨(R u9 Z1270 9),Z4945,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2070 112),Z5765,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,(R Z6983 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z405,Z4210,Z7842,Z405⟩,⟨(R (R Z1517 u85 85) u89 89),Z5165,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2315,(R Z6088 u119 119),Z2315,Z2315⟩,⟨(R u118 Z3189 118),Z7134,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z748,Z4478,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5384,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2460 48),(R Z6524 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3465,(R Z7254 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z1024,Z4750,Z1024,Z1024⟩,⟨Z1901,Z5544,Z1901,Z1901⟩,⟨Z2681,Z6798,Z2681,Z2681⟩,⟨Z3713,(R (R Z7509 u21 21) u85 85),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z293,Z4018,(R (R (R Z7683 u21 21) u85 85) u119 119),Z293⟩,⟨(R (R Z1356 u74 74) u89 89),Z4981,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2162,Z5810,Z2162,Z2162⟩,⟨(R Z3046 u121 121),(R Z7047 u74 74),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4274,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1549 96),Z5206,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2345,(R Z6182 u74 74),Z2345,Z2345⟩,⟨Z3250,(R Z7188 u74 74),Z3250,Z3250⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4542,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z5416,Z1770,Z1770⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6600,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3528,(R Z7292 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R Z1116 u21 21),Z4800,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1954,Z5576,Z1954,Z1954⟩,⟨(R u118 Z2781 118),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3767,(R Z7542 u119 119),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3843,(R Z7579 u89 89),Z158⟩,⟨(R (R Z1200 u85 85) u119 119),Z4839,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2004,Z5637,Z2004,Z2004⟩,⟨(R u118 Z2879 118),Z6883,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z340,Z4098,(R Z7710 u89 89),Z340⟩,⟨(R u32 Z1420 32),Z5072,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z5870,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3101,Z7094,Z3101,Z3101⟩⟩,⟨⟨Z647,Z4366,Z647,Z647⟩,⟨(R u96 Z1601 96),Z5331,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),Z6351,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,(R (R Z7216 u74 74) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z934,Z4638,Z934,Z934⟩,⟨Z1845,Z5473,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6733,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R (R Z7432 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3866,(R Z7627 u119 119),(R Z189 u67 67)⟩,⟨(R u96 Z1238 96),Z4900,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z5724,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2970 u50 50),(R Z6955 u119 119),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z378,Z4162,Z7768,Z378⟩,⟨(R u96 Z1458 96),Z5118,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z6008,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3152 u121 121),(R (R Z7116 u21 21) u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z695,Z4430,Z695,Z695⟩,⟨(R u96 Z1645 96),Z5361,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,(R (R Z7238 u74 74) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z1001,Z4730,Z1001,Z1001⟩,⟨Z1867,Z5514,Z1867,Z1867⟩,⟨Z2664,(R Z6758 u74 74),Z2664,Z2664⟩,⟨Z3665,Z7491,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3886,(R (R Z7651 u21 21) u85 85),(R (R Z270 u2 2) u5 5)⟩,⟨Z1315,Z4951,Z1315,Z1315⟩,⟨(R u112 Z2076 112),Z5771,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,(R Z7005 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u9 Z462 9),Z4226,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u32 Z1521 32),Z5176,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2327 105),Z6112,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R u118 Z3201 118),(R Z7141 u119 119),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u75 Z763 75),Z4494,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5393,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6536,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3493,(R (R Z7261 u74 74) u119 119),Z3493,Z3493⟩⟩,⟨⟨Z1030,Z4766,Z1030,Z1030⟩,⟨(R Z1919 u97 97),Z5550,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6804,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3733,(R Z7514 u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z297,Z4034,(R (R Z7687 u21 21) u85 85),Z297⟩,⟨Z1360,Z5001,Z1360,Z1360⟩,⟨(R u105 Z2168 105),Z5819,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨(R Z3051 u121 121),(R Z7052 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z565,Z4290,Z565,Z565⟩,⟨(R u96 Z1559 96),Z5273,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3261 u119 119),(R Z7193 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4558,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1796,Z5424,Z1796,Z1796⟩,⟨(R u113 Z2511 113),Z6624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7402,Z3566,Z3566⟩⟩,⟨⟨(R u118 Z1137 118),Z4806,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1958 118),Z5583,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2785 118),(R Z6831 u89 89),(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z3774,(R Z7553 u119 119),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z7566,(R u65 Z22 65)⟩,⟨Z1148,Z4816,Z1148,Z1148⟩,⟨(R u118 Z1966 118),Z5591,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2796,(R Z6838 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z309,Z4054,(R Z7694 u89 89),Z309⟩,⟨(R Z1385 u11 11),Z5019,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R Z2213 u11 11) u41 41),Z5833,(R (R Z2213 u11 11) u41 41),(R (R Z2213 u11 11) u41 41)⟩,⟨Z3078,Z7073,Z3078,Z3078⟩⟩,⟨⟨(R u75 Z600 75),Z4310,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1574 32),Z5308,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),(R Z6212 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7202 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4578,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5434,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2550 113),(R Z6692 u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,(R (R Z7411 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z178,Z3852,(R Z7586 u89 89),Z178⟩,⟨(R u32 Z1210 32),Z4861,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z5679,Z2021,Z2021⟩,⟨(R u49 Z2902 49),Z6899,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z348 u67 67),Z4118,(R Z7722 u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1431 32),Z5086,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2235 75),Z5956,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3108,Z7101,Z3108,Z3108⟩⟩,⟨⟨Z660,Z4386,Z660,Z660⟩,⟨(R u96 Z1606 96),Z5338,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),Z6365,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3380,(R (R Z7223 u74 74) u119 119),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4666,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1851,Z5480,Z1851,Z1851⟩,⟨Z2628,Z6740,Z2628,Z2628⟩,⟨Z3642,(R Z7438 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3875,(R (R (R Z7635 u21 21) u85 85) u89 89),(R u65 Z225 65)⟩,⟨(R u96 Z1247 96),Z4917,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z5746,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2988,Z6970,Z2988,Z2988⟩⟩,⟨⟨Z389,Z4182,(R Z7804 u119 119),Z389⟩,⟨(R Z1490 u21 21),Z5147,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2279 112),Z6046,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3157 u121 121),(R Z7122 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4450,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),Z5375,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,(R (R Z7245 u74 74) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z1016,Z4738,Z1016,Z1016⟩,⟨Z1873,Z5525,Z1873,Z1873⟩,⟨Z2674,(R (R Z6781 u21 21) u85 85),Z2674,Z2674⟩,⟨Z3677,Z7500,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z286,Z3990,(R (R Z7664 u21 21) u85 85),Z286⟩,⟨Z1329,Z4960,Z1329,Z1329⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5785,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3031,(R Z7039 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z475,Z4246,Z475,Z475⟩,⟨(R u32 Z1532 32),Z5191,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 Z2334 105),Z6140,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3226,(R Z7159 u119 119),Z3226,Z3226⟩⟩,⟨⟨Z770,Z4514,Z770,Z770⟩,⟨Z1753,Z5398,Z1753,Z1753⟩,⟨(R u112 Z2478 112),Z6560,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,(R Z7271 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z1037,Z4790,Z1037,Z1037⟩,⟨Z1931,Z5563,Z1931,Z1931⟩,⟨(R u118 Z2770 118),Z6810,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3759,Z7525,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3827,(R (R Z7570 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z1180,Z4825,Z1180,Z1180⟩,⟨Z1977,Z5609,Z1977,Z1977⟩,⟨(R Z2810 u51 51),Z6857,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4070,(R Z7699 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u75 Z1405 75),Z5035,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2223,Z5837,Z2223,Z2223⟩,⟨Z3087,(R (R Z7083 u21 21) u85 85),Z3087,Z3087⟩⟩,⟨⟨(R u9 Z619 9),Z4326,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1578 32),Z5317,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z6300,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7206 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z923,Z4606,Z923,Z923⟩,⟨Z1821,Z5445,Z1821,Z1821⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6714 u74 74),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3613,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z182,Z3858,Z7599,Z182⟩,⟨(R u32 Z1218 32),Z4867,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2027 u119 119),Z5691,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2946,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z353,Z4134,(R Z7730 u89 89),Z353⟩,⟨(R u96 Z1445 96),Z5092,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z5975,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3131,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3131,Z3131⟩⟩,⟨⟨(R Z667 u73 73),Z4402,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1629 32),Z5345,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z6392,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R Z985 u67 67),Z4686,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1856,Z5493,Z1856,Z1856⟩,⟨Z2648,(R Z6750 u74 74),Z2648,Z2648⟩,⟨Z3651,(R Z7457 u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3879,(R (R (R Z7641 u21 21) u85 85) u89 89),(R u65 Z238 65)⟩,⟨(R u9 Z1264 9),Z4937,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2064 112),Z5754,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2995 u121 121),(R (R Z6979 u21 21) u85 85),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z401,Z4198,(R Z7837 u119 119),Z401⟩,⟨(R (R Z1514 u85 85) u89 89),Z5158,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R Z6060 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,(R Z7127 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R Z745 u11 11),Z4466,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1654 96),Z5381,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,(R Z7249 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z1021,Z4743,Z1021,Z1021⟩,⟨(R (R Z1896 u5 5) u33 33),Z5534,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2678,(R Z6795 u89 89),Z2678,Z2678⟩,⟨Z3708,(R (R Z7504 u21 21) u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z290,Z4006,(R (R Z7676 u21 21) u85 85),Z290⟩,⟨Z1351,Z4971,Z1351,Z1351⟩,⟨Z2156,Z5800,Z2156,Z2156⟩,⟨Z3035,(R Z7043 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R u75 Z548 75),Z4262,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1546 96),Z5199,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2339 105),Z6160,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3235,(R Z7169 u119 119),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4530,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1762 u97 97),Z5411,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2484 112),Z6580,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3512,(R (R Z7289 u74 74) u119 119),Z3512,Z3512⟩⟩,⟨⟨Z1041,Z4795,Z1041,Z1041⟩,⟨(R Z1950 u54 54),Z5570,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2776 118),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3763,(R Z7535 u119 119),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3831,(R (R Z7576 u21 21) u85 85),(R u65 Z71 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4831,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1995,Z5618,Z1995,Z1995⟩,⟨Z2865,Z6872,Z2865,Z2865⟩⟩,⟨⟨Z334,Z4086,(R Z7706 u89 89),Z334⟩,⟨(R u32 Z1414 32),Z5056,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2227 105),Z5859,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3094,(R Z7091 u119 119),Z3094,Z3094⟩⟩,⟨⟨(R u9 Z630 9),Z4346,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1582 32),Z5326,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),(R Z6336 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,(R Z7212 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z931,Z4626,Z931,Z931⟩,⟨Z1840,Z5466,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6721,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3617,(R (R Z7428 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z186,Z3862,Z7611,Z186⟩,⟨(R u96 Z1232 96),Z4885,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z5706,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,(R Z6914 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z359,Z4150,Z7757,Z359⟩,⟨(R u96 Z1452 96),Z5113,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z5991,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3145,(R (R Z7112 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨Z688,Z4418,Z688,Z688⟩,⟨(R u32 Z1642 32),Z5354,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z6411,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z992,Z4718,Z992,Z992⟩,⟨Z1863,Z5511,Z1863,Z1863⟩,⟨Z2661,(R Z6754 u74 74),Z2661,Z2661⟩,⟨Z3660,Z7488,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z262,Z3883,(R (R (R Z7648 u21 21) u85 85) u119 119),Z262⟩,⟨Z1307,Z4946,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5766,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,(R (R Z6988 u89 89) u119 119),Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4214,(R Z7850 u119 119),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5168,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2318 u41 41),Z6092,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3191,Z7135,Z3191,Z3191⟩⟩,⟨⟨(R Z749 u11 11),Z4482,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1658 96),Z5385,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z6528 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,(R Z7255 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z1025,Z4755,Z1025,Z1025⟩,⟨Z1906,Z5547,Z1906,Z1906⟩,⟨(R u49 Z2692 49),Z6800,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3715,(R (R Z7510 u21 21) u85 85),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z294,Z4022,(R (R (R Z7684 u21 21) u85 85) u119 119),Z294⟩,⟨(R (R Z1357 u74 74) u89 89),Z4982,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u105 Z2164 105),Z5813,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z3047 u121 121),(R (R Z7049 u74 74) u119 119),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4278,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1556 96),Z5238,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,(R Z6184 u74 74),Z2348,Z2348⟩,⟨Z3256,(R Z7189 u74 74),Z3256,Z3256⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4546,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5417,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),Z6608,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,Z7398,Z3531,Z3531⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4801,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1955,Z5580,Z1955,Z1955⟩,⟨(R u118 Z2782 118),(R (R Z6828 u21 21) u85 85),(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3769,Z7543,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3847,(R Z7580 u89 89),Z159⟩,⟨Z1201,Z4840,Z1201,Z1201⟩,⟨Z2007,Z5649,Z2007,Z2007⟩,⟨(R u118 Z2882 118),Z6886,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z341,Z4102,(R Z7711 u89 89),Z341⟩,⟨(R u32 Z1424 32),Z5079,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z5871,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3103,(R (R Z7095 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z648,Z4370,Z648,Z648⟩,⟨(R u96 Z1602 96),Z5332,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),Z6352,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,(R Z7217 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z936,Z4642,Z936,Z936⟩,⟨Z1846,Z5474,Z1846,Z1846⟩,⟨(R u113 Z2615 113),Z6734,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3632,(R (R Z7433 u21 21) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3868,(R Z7629 u119 119),(R Z190 u67 67)⟩,⟨(R u96 Z1241 96),Z4902,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z5727,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2971 u50 50),Z6956,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z379,Z4166,Z7770,Z379⟩,⟨Z1463,Z5134,Z1463,Z1463⟩,⟨(R u112 Z2269 112),(R Z6016 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3153 u121 121),(R (R Z7117 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z697,Z4434,Z697,Z697⟩,⟨(R u96 Z1646 96),Z5362,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,(R (R Z7239 u74 74) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z1005,Z4734,Z1005,Z1005⟩,⟨Z1868,Z5520,Z1868,Z1868⟩,⟨Z2669,(R (R Z6760 u74 74) u119 119),Z2669,Z2669⟩,⟨Z3668,Z7492,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z276,Z3974,(R (R Z7652 u21 21) u85 85),Z276⟩,⟨Z1316,Z4953,Z1316,Z1316⟩,⟨Z2079,Z5772,Z2079,Z2079⟩,⟨(R Z3020 u51 51),Z7014,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u9 Z463 9),Z4230,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1522 32),Z5179,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2328 105),Z6115,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R u118 Z3202 118),Z7146,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z765,Z4498,Z765,Z765⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5394,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6547,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,(R Z7262 u74 74),Z3495,Z3495⟩⟩,⟨⟨Z1031,Z4768,Z1031,Z1031⟩,⟨(R Z1920 u97 97),Z5552,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6805,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3735,(R Z7516 u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z298,Z4038,(R Z7688 u89 89),Z298⟩,⟨Z1371,Z5012,Z1371,Z1371⟩,⟨(R u105 Z2170 105),Z5828,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3052,Z7068,Z3052,Z3052⟩⟩,⟨⟨(R Z588 u11 11),Z4294,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1560 96),Z5275,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3262 u119 119),(R Z7194 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z883,Z4562,Z883,Z883⟩,⟨Z1797,Z5430,Z1797,Z1797⟩,⟨(R u113 Z2514 113),(R Z6660 u119 119),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3569,(R Z7407 u119 119),Z3569,Z3569⟩⟩,⟨⟨(R u118 Z1139 118),Z4807,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1959,Z5585,Z1959,Z1959⟩,⟨(R u118 Z2786 118),(R Z6833 u89 89),(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨Z3793,Z7555,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R (R (R Z7567 u21 21) u85 85) u89 89),(R u65 Z29 65)⟩,⟨Z1154,Z4817,Z1154,Z1154⟩,⟨(R u118 Z1969 118),Z5592,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2797,Z6842,Z2797,Z2797⟩⟩,⟨⟨Z310,Z4058,(R Z7695 u89 89),Z310⟩,⟨(R u75 Z1394 75),Z5020,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2214 u11 11),Z5834,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3080,Z7074,Z3080,Z3080⟩⟩,⟨⟨(R u75 Z601 75),Z4314,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1575 32),Z5309,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z4582,Z920,Z920⟩,⟨(R (R Z1815 u67 67) u97 97),Z5436,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2551 113),(R Z6700 u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3591,(R Z7412 u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z179,Z3854,(R Z7587 u89 89),Z179⟩,⟨(R u32 Z1212 32),Z4862,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2024 u119 119),Z5685,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u49 Z2904 49),(R Z6902 u74 74),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z349 u67 67),Z4122,(R (R Z7727 u89 89) u119 119),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),Z5087,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨Z3109,(R Z7103 u119 119),Z3109,Z3109⟩⟩,⟨⟨Z664,Z4390,Z664,Z664⟩,⟨(R u96 Z1607 96),Z5339,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),Z6372,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,(R Z7224 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z967,Z4670,Z967,Z967⟩,⟨Z1852,Z5481,Z1852,Z1852⟩,⟨Z2645,Z6742,Z2645,Z2645⟩,⟨Z3644,(R (R Z7440 u89 89) u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3876,(R (R (R Z7637 u21 21) u85 85) u89 89),(R u65 Z227 65)⟩,⟨Z1250,Z4923,Z1250,Z1250⟩,⟨(R u48 Z2050 48),Z5749,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z392,Z4186,Z7806,Z392⟩,⟨Z1502,Z5150,Z1502,Z1502⟩,⟨(R u112 Z2280 112),Z6048,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R (R Z7124 u89 89) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z721,Z4454,Z721,Z721⟩,⟨(R u96 Z1651 96),Z5376,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R (R Z6472 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,(R (R Z7246 u74 74) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z1017,Z4739,Z1017,Z1017⟩,⟨Z1874,Z5526,Z1874,Z1874⟩,⟨Z2675,(R Z6782 u89 89),Z2675,Z2675⟩,⟨Z3680,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z287,Z3994,(R (R Z7665 u21 21) u85 85),Z287⟩,⟨Z1330,Z4965,Z1330,Z1330⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5787,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3032,(R Z7040 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z478,Z4250,Z478,Z478⟩,⟨(R u32 Z1533 32),Z5192,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,Z6148,Z2336,Z2336⟩,⟨Z3232,Z7161,Z3232,Z3232⟩⟩,⟨⟨Z774,Z4518,Z774,Z774⟩,⟨Z1756,Z5399,Z1756,Z1756⟩,⟨(R u112 Z2479 112),Z6564,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3505,(R Z7280 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z1038,Z4791,Z1038,Z1038⟩,⟨Z1937,Z5564,Z1937,Z1937⟩,⟨(R u118 Z2771 118),Z6812,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3760,(R Z7527 u119 119),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3828,(R (R Z7572 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z1191,Z4826,Z1191,Z1191⟩,⟨Z1989,Z5610,Z1989,Z1989⟩,⟨(R Z2813 u51 51),(R Z6859 u119 119),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4074,(R (R Z7701 u89 89) u119 119),(R (R Z326 u3 3) u5 5)⟩,⟨(R u75 Z1406 75),Z5043,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2224 75),Z5848,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3088,(R Z7084 u89 89),Z3088,Z3088⟩⟩,⟨⟨Z621,Z4330,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5318,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7207 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z924,Z4610,Z924,Z924⟩,⟨Z1822,Z5447,Z1822,Z1822⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6717,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3614,(R (R Z7424 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z183,Z3859,Z7603,Z183⟩,⟨(R u32 Z1219 32),Z4875,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2028 u119 119),Z5692,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2950,(R (R Z6906 u74 74) u89 89),Z2950,Z2950⟩⟩,⟨⟨Z354,Z4138,(R Z7731 u89 89),Z354⟩,⟨(R u96 Z1446 96),Z5095,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),Z5976,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3134,(R (R Z7108 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R Z669 u73 73),Z4406,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1636 32),Z5346,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R Z986 u67 67),Z4690,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1857,Z5498,Z1857,Z1857⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6751 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3654,(R Z7475 u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3880,(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z244 u85 85)⟩,⟨(R u9 Z1266 9),Z4942,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2065 112),Z5760,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2996 u121 121),(R (R Z6980 u21 21) u85 85),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z403,Z4202,(R Z7838 u119 119),Z403⟩,⟨(R Z1515 u89 89),Z5163,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2287 112),Z6063,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3182 u54 54),Z7131,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z746 u11 11),Z4470,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1655 96),Z5382,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3462,(R Z7251 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z1022,Z4744,Z1022,Z1022⟩,⟨(R (R Z1897 u5 5) u33 33),Z5541,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2679,Z6796,Z2679,Z2679⟩,⟨Z3710,(R (R Z7506 u21 21) u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z291,Z4010,(R (R Z7677 u21 21) u85 85),Z291⟩,⟨(R (R Z1354 u74 74) u89 89),Z4975,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2157 u41 41),Z5801,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3042,(R Z7044 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R u75 Z557 75),Z4266,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1547 96),Z5201,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2340 105),(R Z6176 u74 74),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3236,Z7170,Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4534,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1763 u97 97),Z5413,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2487 112),(R Z6588 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3514,(R Z7290 u74 74),Z3514,Z3514⟩⟩,⟨⟨Z1095,Z4798,Z1095,Z1095⟩,⟨Z1951,Z5571,Z1951,Z1951⟩,⟨(R u118 Z2777 118),(R (R Z6821 u21 21) u85 85),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3764,Z7536,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3832,(R (R Z7577 u21 21) u85 85),(R Z87 u74 74)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4832,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1996,Z5620,Z1996,Z1996⟩,⟨(R Z2866 u54 54),Z6873,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z335,Z4090,(R (R Z7708 u89 89) u119 119),Z335⟩,⟨(R u32 Z1418 32),Z5066,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z5862,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3099,Z7092,Z3099,Z3099⟩⟩,⟨⟨(R u9 Z631 9),Z4354,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1599 96),Z5328,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),Z6348,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,(R Z7214 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z932,Z4630,Z932,Z932⟩,⟨Z1843,Z5467,Z1843,Z1843⟩,⟨(R u113 Z2603 113),Z6722,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R (R (R Z7430 u21 21) u85 85) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z187,Z3863,(R Z7619 u119 119),Z187⟩,⟨(R u96 Z1235 96),Z4887,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z5707,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,(R Z6935 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z375,Z4154,Z7766,Z375⟩,⟨(R u96 Z1456 96),Z5114,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),Z5992,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z692,Z4422,Z692,Z692⟩,⟨(R u96 Z1643 96),Z5356,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z6428,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3432,Z3432⟩⟩,⟨⟨Z993,Z4722,Z993,Z993⟩,⟨Z1865,Z5512,Z1865,Z1865⟩,⟨Z2662,(R Z6755 u74 74),Z2662,Z2662⟩,⟨Z3661,(R (R Z7489 u21 21) u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z263,Z3884,(R (R Z7649 u21 21) u85 85),Z263⟩,⟨Z1309,Z4948,Z1309,Z1309⟩,⟨(R u112 Z2073 112),Z5767,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R Z6989 u89 89),Z3006,Z3006⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4218,(R Z7851 u119 119),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1519,Z5171,Z1519,Z1519⟩,⟨Z2319,Z6096,Z2319,Z2319⟩,⟨(R u118 Z3192 118),Z7136,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u75 Z761 75),Z4486,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1712,Z5389,Z1712,Z1712⟩,⟨(R u48 Z2465 48),(R Z6532 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3488,(R Z7256 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z1027,Z4761,Z1027,Z1027⟩,⟨Z1907,Z5548,Z1907,Z1907⟩,⟨(R u49 Z2693 49),(R Z6802 u119 119),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3716,(R (R Z7511 u21 21) u85 85),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z295,Z4026,(R (R Z7685 u21 21) u85 85),Z295⟩,⟨(R (R Z1358 u74 74) u89 89),Z4984,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u105 Z2165 105),Z5815,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨(R Z3048 u121 121),(R Z7050 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4282,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1557 96),Z5248,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3258 u119 119),(R (R (R Z7190 u21 21) u74 74) u85 85),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4550,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5421,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2507 113),(R Z6616 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3533,(R (R Z7399 u21 21) u85 85),Z3533,Z3533⟩⟩,⟨⟨(R Z1121 u54 54),Z4803,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1956 118),Z5581,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2783 118),(R Z6829 u89 89),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3771,Z7544,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3848,(R Z7582 u89 89),Z160⟩,⟨(R u32 Z1203 32),Z4842,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,Z5652,Z2010,Z2010⟩,⟨(R Z2891 u119 119),(R Z6890 u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z342,Z4106,(R (R Z7719 u89 89) u119 119),Z342⟩,⟨(R u32 Z1425 32),Z5080,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,Z5872,Z2232,Z2232⟩,⟨Z3104,(R Z7096 u89 89),Z3104,Z3104⟩⟩,⟨⟨Z654,Z4374,Z654,Z654⟩,⟨(R u96 Z1603 96),Z5333,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,(R (R Z6356 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3339,(R Z7218 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4646,Z941,Z941⟩,⟨Z1847,Z5475,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6735,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3633,(R Z7434 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3869,Z7632,(R Z191 u67 67)⟩,⟨(R u96 Z1242 96),Z4903,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z5728,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,(R (R Z6959 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z380,Z4170,Z7774,Z380⟩,⟨Z1473,Z5136,Z1473,Z1473⟩,⟨(R u112 Z2273 112),Z6020,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3154 u121 121),(R Z7118 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z706,Z4438,Z706,Z706⟩,⟨(R u96 Z1647 96),Z5372,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,(R (R Z7240 u74 74) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z1010,Z4735,Z1010,Z1010⟩,⟨Z1869,Z5522,Z1869,Z1869⟩,⟨Z2671,(R Z6761 u74 74),Z2671,Z2671⟩,⟨Z3671,Z7495,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z277,Z3978,(R (R Z7659 u21 21) u85 85),Z277⟩,⟨Z1317,Z4956,Z1317,Z1317⟩,⟨(R u105 Z2110 105),Z5773,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3021 u51 51),Z7025,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u9 Z469 9),Z4234,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1523 32),Z5186,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2331,(R (R Z6124 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3207,(R Z7148 u119 119),Z3207,Z3207⟩⟩,⟨⟨Z766,Z4502,Z766,Z766⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5395,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6548,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,(R Z7266 u74 74),Z3496,Z3496⟩⟩,⟨⟨Z1034,Z4785,Z1034,Z1034⟩,⟨(R Z1922 u97 97),Z5558,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2724 113),(R Z6807 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3739,(R (R Z7518 u89 89) u119 119),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z299,Z4042,(R Z7689 u89 89),Z299⟩,⟨Z1375,Z5014,Z1375,Z1375⟩,⟨(R Z2188 u74 74),Z5830,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3054,Z7069,Z3054,Z3054⟩⟩,⟨⟨(R Z590 u11 11),Z4298,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1561 96),Z5277,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R Z6200 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3264,(R Z7196 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z894,Z4566,Z894,Z894⟩,⟨Z1799,Z5431,Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z6664,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,Z7408,Z3572,Z3572⟩⟩,⟨⟨(R u118 Z1140 118),Z4812,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1960 118),Z5586,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2789,(R (R Z6835 u89 89) u119 119),Z2789,Z2789⟩,⟨Z3794,Z7556,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3824,(R (R Z7568 u21 21) u85 85),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨Z1155,Z4819,Z1155,Z1155⟩,⟨(R u118 Z1970 118),Z5597,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2802,Z6850,Z2802,Z2802⟩⟩,⟨⟨Z320,Z4062,(R Z7696 u89 89),Z320⟩,⟨(R u75 Z1396 75),Z5028,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u105 Z2217 105),Z5835,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3081,(R Z7078 u119 119),Z3081,Z3081⟩⟩,⟨⟨(R Z617 u74 74),Z4318,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1576 32),Z5312,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),(R Z6224 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7204 u74 74) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z921,Z4586,Z921,Z921⟩,⟨(R (R Z1817 u67 67) u97 97),Z5442,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2552 113),Z6708,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,(R Z7419 u119 119),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z180,Z3855,Z7591,Z180⟩,⟨(R u32 Z1215 32),Z4864,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z5686,Z2025,Z2025⟩,⟨(R u49 Z2908 49),(R Z6903 u74 74),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z351 u67 67),Z4126,(R (R Z7728 u89 89) u119 119),(R Z351 u67 67)⟩,⟨(R u96 Z1440 96),Z5088,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z5964 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,Z7105,Z3115,Z3115⟩⟩,⟨⟨(R Z665 u73 73),Z4394,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1608 96),Z5342,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),Z6377,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z971,Z4678,Z971,Z971⟩,⟨Z1853,Z5488,Z1853,Z1853⟩,⟨Z2646,(R Z6744 u119 119),Z2646,Z2646⟩,⟨Z3645,(R Z7442 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3877,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R u65 Z231 65)⟩,⟨Z1255,Z4929,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z5751,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2993 u121 121),(R (R Z6974 u21 21) u85 85),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z395,Z4190,Z7815,Z395⟩,⟨Z1508,Z5153,Z1508,Z1508⟩,⟨(R u112 Z2281 112),Z6052,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3179 u54 54),(R Z7125 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z4458,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z5378,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2453,(R (R (R Z6480 u21 21) u85 85) u119 119),Z2453,Z2453⟩,⟨Z3455,(R (R Z7247 u74 74) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z1018,Z4741,Z1018,Z1018⟩,⟨Z1885,Z5529,Z1885,Z1885⟩,⟨Z2676,Z6793,Z2676,Z2676⟩,⟨Z3684,(R (R Z7502 u21 21) u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z288,Z3998,(R (R Z7666 u21 21) u85 85),Z288⟩,⟨Z1333,Z4969,Z1333,Z1333⟩,⟨Z2136,Z5788,Z2136,Z2136⟩,⟨Z3033,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3033,Z3033⟩⟩,⟨⟨(R u75 Z544 75),Z4254,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1534 32),Z5194,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,(R Z6155 u119 119),Z2337,Z2337⟩,⟨Z3233,(R Z7167 u119 119),Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4522,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1759 u97 97),Z5401,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2481 112),Z6568,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3506,(R (R Z7287 u74 74) u119 119),Z3506,Z3506⟩⟩,⟨⟨Z1039,Z4792,Z1039,Z1039⟩,⟨(R Z1945 u54 54),Z5565,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2774 118),(R Z6814 u119 119),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3761,Z7530,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3829,(R (R (R Z7574 u21 21) u85 85) u119 119),(R u65 Z67 65)⟩,⟨(R Z1195 u85 85),Z4828,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1990,Z5611,Z1990,Z1990⟩,⟨Z2840,(R Z6870 u119 119),Z2840,Z2840⟩⟩,⟨⟨Z329,Z4078,(R Z7702 u89 89),Z329⟩,⟨(R Z1408 u89 89),Z5052,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2225 75),Z5849,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3092,Z7087,Z3092,Z3092⟩⟩,⟨⟨Z622,Z4334,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5320,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),(R Z6308 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,(R Z7209 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z926,Z4614,Z926,Z926⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z6718,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,(R (R Z7425 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z184,Z3860,Z7604,Z184⟩,⟨(R u32 Z1221 32),Z4881,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2029 u119 119),Z5703,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2958,(R Z6908 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z356,Z4142,(R Z7732 u89 89),Z356⟩,⟨(R u96 Z1450 96),Z5108,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),Z5980,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3135,(R (R Z7109 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨(R Z670 u73 73),Z4410,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1638 32),Z5351,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2410 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R Z988 u67 67),Z4702,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1858,Z5505,Z1858,Z1858⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6752 u21 21) u74 74) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3656,Z7477,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z247,Z3881,(R (R Z7644 u21 21) u85 85),Z247⟩,⟨Z1267,Z4943,Z1267,Z1267⟩,⟨(R u112 Z2067 112),Z5764,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2997 u121 121),(R (R Z6981 u21 21) u85 85),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z404,Z4206,(R Z7839 u119 119),Z404⟩,⟨(R Z1516 u85 85),Z5164,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2295,Z6080,Z2295,Z2295⟩,⟨(R Z3184 u54 54),(R Z7133 u119 119),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z747 u11 11),Z4474,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1656 96),Z5383,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2459 48),(R Z6512 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3463,(R (R Z7253 u74 74) u119 119),Z3463,Z3463⟩⟩,⟨⟨Z1023,Z4745,Z1023,Z1023⟩,⟨Z1899,Z5543,Z1899,Z1899⟩,⟨Z2680,Z6797,Z2680,Z2680⟩,⟨Z3712,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z292,Z4014,(R (R (R Z7682 u21 21) u85 85) u119 119),Z292⟩,⟨(R Z1355 u89 89),Z4977,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2159 u41 41),Z5807,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3044,(R Z7045 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4270,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1548 96),Z5204,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,(R Z6180 u74 74),Z2341,Z2341⟩,⟨Z3249,Z7172,Z3249,Z3249⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4538,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨(R u49 Z2499 49),Z6592,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3515,(R Z7291 u74 74),Z3515,Z3515⟩⟩,⟨⟨Z1112,Z4799,Z1112,Z1112⟩,⟨(R u118 Z1953 118),Z5574,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2780 118),(R (R Z6823 u21 21) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3765,Z7540,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3842,(R Z7578 u89 89),Z141⟩,⟨(R Z1199 u119 119),Z4837,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2002,Z5624,Z2002,Z2002⟩,⟨(R u118 Z2878 118),(R Z6878 u119 119),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z336,Z4094,(R Z7709 u89 89),Z336⟩,⟨(R u32 Z1419 32),Z5069,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2229 105),Z5865,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3100,Z7093,Z3100,Z3100⟩⟩,⟨⟨Z634,Z4358,Z634,Z634⟩,⟨(R u96 Z1600 96),Z5330,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),Z6349,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z933,Z4634,Z933,Z933⟩,⟨Z1844,Z5472,Z1844,Z1844⟩,⟨(R u113 Z2604 113),Z6725,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,(R (R Z7431 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3864,Z7621,(R Z188 u67 67)⟩,⟨(R u96 Z1236 96),Z4899,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z5714,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2968 u50 50),(R Z6948 u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z377,Z4158,Z7767,Z377⟩,⟨(R u96 Z1457 96),Z5117,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z5996,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3151,(R (R Z7115 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z694,Z4426,Z694,Z694⟩,⟨(R u96 Z1644 96),Z5359,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z6440,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z999,Z4726,Z999,Z999⟩,⟨Z1866,Z5513,Z1866,Z1866⟩,⟨Z2663,(R Z6756 u74 74),Z2663,Z2663⟩,⟨Z3663,(R Z7490 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z267,Z3885,(R (R Z7650 u21 21) u85 85),Z267⟩,⟨Z1312,Z4950,Z1312,Z1312⟩,⟨(R u112 Z2074 112),Z5770,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,(R Z6990 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4222,Z7852,(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1520 32),Z5174,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2326 105),(R Z6104 u74 74),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u118 Z3193 118),Z7139,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u75 Z762 75),Z4490,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1723,Z5390,Z1723,Z1723⟩,⟨(R u48 Z2471 48),Z6535,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R Z7259 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z1029,Z4764,Z1029,Z1029⟩,⟨(R Z1918 u97 97),Z5549,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2698 49),Z6803,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3719,(R Z7513 u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z296,Z4030,(R (R Z7686 u21 21) u85 85),Z296⟩,⟨(R Z1359 u74 74),Z4998,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u105 Z2167 105),Z5816,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3049 u121 121),(R Z7051 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4286,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1558 96),Z5267,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,(R Z7192 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4554,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5422,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2510 113),Z6620,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,(R Z7400 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R u118 Z1134 118),Z4804,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1957,Z5582,Z1957,Z1957⟩,⟨(R u118 Z2784 118),(R Z6830 u89 89),(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z3773,Z7545,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3849,(R (R Z7584 u89 89) u119 119),Z161⟩,⟨(R u32 Z1206 32),Z4848,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,Z5671,Z2016,Z2016⟩,⟨(R u49 Z2895 49),Z6895,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z346,Z4110,(R Z7720 u89 89),Z346⟩,⟨(R u32 Z1426 32),Z5081,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2233 75),Z5930,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3105,Z7098,Z3105,Z3105⟩⟩,⟨⟨Z658,Z4378,Z658,Z658⟩,⟨(R u96 Z1604 96),Z5336,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z6361,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,(R Z7219 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4658,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1848,Z5476,Z1848,Z1848⟩,⟨(R u113 Z2617 113),(R (R Z6736 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,(R Z7435 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3873,(R (R (R Z7633 u21 21) u85 85) u89 89),(R Z192 u67 67)⟩,⟨(R u96 Z1244 96),Z4906,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z5730,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,(R Z6960 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z383,Z4174,(R Z7783 u119 119),Z383⟩,⟨Z1485,Z5137,Z1485,Z1485⟩,⟨(R u112 Z2274 112),(R Z6035 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3155,(R Z7119 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z707,Z4442,Z707,Z707⟩,⟨(R u96 Z1648 96),Z5373,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,(R (R Z7242 u74 74) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z1014,Z4736,Z1014,Z1014⟩,⟨Z1870,Z5523,Z1870,Z1870⟩,⟨Z2672,(R Z6762 u74 74),Z2672,Z2672⟩,⟨Z3672,(R Z7497 u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z284,Z3982,(R (R Z7661 u21 21) u85 85),Z284⟩,⟨Z1324,Z4957,Z1324,Z1324⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5778,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3023 u51 51),Z7034,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z471,Z4238,Z471,Z471⟩,⟨(R u32 Z1530 32),Z5188,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2332 105),Z6131,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3211,Z7150,Z3211,Z3211⟩⟩,⟨⟨(R u75 Z767 75),Z4506,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1749,Z5396,Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R Z6553 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3498,(R (R Z7268 u74 74) u119 119),Z3498,Z3498⟩⟩,⟨⟨Z1035,Z4786,Z1035,Z1035⟩,⟨(R Z1923 u97 97),Z5561,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u118 Z2762 118),Z6808,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3756,(R Z7520 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z300,Z4046,(R Z7691 u89 89),Z300⟩,⟨Z1382,Z5015,Z1382,Z1382⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨Z3075,(R (R Z7070 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z591,Z4302,Z591,Z591⟩,⟨Z1572,Z5294,Z1572,Z1572⟩,⟨(R u48 Z2360 48),(R Z6204 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7199 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4570,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1808,Z5432,Z1808,Z1808⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u121 121),Z6668,(R (R u113 (R Z2521 u97 97) 113) u121 121),(R (R u113 (R Z2521 u97 97) 113) u121 121)⟩,⟨Z3578,Z7409,Z3578,Z3578⟩⟩,⟨⟨(R u118 Z1141 118),Z4813,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1962 118),Z5588,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2791,(R Z6836 u89 89),Z2791,Z2791⟩,⟨Z3799,(R Z7563 u119 119),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34443 ok34443)
