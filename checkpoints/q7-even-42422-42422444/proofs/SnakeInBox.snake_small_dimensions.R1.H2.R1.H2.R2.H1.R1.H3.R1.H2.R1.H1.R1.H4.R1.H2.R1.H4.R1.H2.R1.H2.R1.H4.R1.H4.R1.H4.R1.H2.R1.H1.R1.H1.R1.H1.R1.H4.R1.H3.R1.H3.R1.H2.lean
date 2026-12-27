import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s29538 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7895918118056491204636) (lf 1138823) (lf 1138823)) (node (lf 11879702697) (lf 9372081009808703979598) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 891797398010511386) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654621749430) (lf 111057922768918) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 113810124955787) (lf 9150666011339979096094) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639513) (lf 1318934) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 111060204470286) (lf 135804116164807) (lf 135804116164807)) (node (lf 3482023) (lf 801732000116785190) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539944263818) (lf 8043618180232095678508) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341807) (lf 1071941382367461402) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 11140382742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391835) (lf 945853785262669874) (lf 3391835) (lf 3391835))) (node (node (lf 3892674603) (lf 8855401025763917086774) (lf 3892674603) (lf 3892674603)) (node (lf 1477229061658452038) (lf 1126010965704917025) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 2105553) (lf 13556875338) (lf 2105553) (lf 2105553)) (lf 8043492064049366286352))) (node (node (node (lf 13490135185) (lf 6420223629252828135454) (lf 13490135185) (lf 13490135185)) (node (lf 100617462112403) (lf 9298276037806919712880) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448525) (lf 1107976777194455078) (lf 14027448525) (lf 14027448525)) (node (lf 68727731871803) (lf 747682207786909722) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1225023082331373585) (lf 9150404808059149271080) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 32439015923739) (lf 13556596769) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 1071934784021905422) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 8781596026274342125606) (lf 3440925) (lf 3440925))) (node (node (lf 34636696838159) (lf 9371873825534146887724) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 141298385125414) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 111061009776666) (lf 14832853149) (lf 14832853149)) (node (lf 3424633) (lf 8781560015069509140550) (lf 3424633) (lf 3424633))) (node (node (lf 846773498580123788) (lf 9298086856935755857978) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 113813212455051) (lf 141303216980076) (lf 113813212455051) (lf 113813212455051)) (node (lf 68177238007852) (lf 15972810860) (lf 68177238007852) (lf 68177238007852)) (lf 6346382606463792283672))) (node (node (node (lf 13624369291) (lf 7822203200455068467230) (lf 13624369291) (lf 13624369291)) (node (lf 12617973941) (lf 108861046964257) (lf 12617973941) (lf 12617973941)) (node (lf 118211795902611) (lf 1071954577245192242) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672658288700) (lf 801725403047018522) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29688827412503) (lf 9298086847040151207976) (lf 29688827412503) (lf 29688827412503)) (node (lf 138001528610987) (lf 16778535034) (lf 138001528610987) (lf 138001528610987)) (node (lf 51133398212635) (lf 747675610448707598) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424565) (lf 9224263843047671382058) (lf 3424565) (lf 3424565))) (node (node (lf 1319071) (lf 8855364992568851546158) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 1157533967831318578) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 11141021734) (lf 8523603999) (lf 8523603999)) (node (lf 5756068777307456864272) (lf 1071967769371410506) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 34637770711055) (lf 8855365006862502707272) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738507) (lf 765690011374141454) (lf 14832738507) (lf 14832738507)) (node (lf 131957436039342) (lf 84670180179990) (lf 131957436039342) (lf 131957436039342)) (lf 6862900447727854010392))) (node (node (node (lf 25840603766799) (lf 7896044219945569435678) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015642841255) (lf 1157518572252381198) (lf 105015642841255) (lf 105015642841255)) (node (lf 120960776315090) (lf 115458117009490) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204578824383) (lf 9224317877447106904090) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 49481915809819) (lf 8855220876281263800364) (lf 49481915809819) (lf 49481915809819)) (node (lf 4094074909) (lf 137447141023766) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 891790798793261070) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424585) (lf 1125993373519151146) (lf 3424585) (lf 3424585))) (node (node (lf 100067236446375) (lf 9372026952319524274228) (lf 100067236446375) (lf 100067236446375)) (node (lf 47284235075655) (lf 141300532609094) (lf 47284235075655) (lf 47284235075655)) (node (lf 761889) (lf 11946229810) (lf 761889) (lf 761889)) (node (lf 6420169578360718196752) (lf 9224480053213180903534) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 131404458746023) (lf 9372026965513663807564) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 1146996) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 945849385739436054) (lf 68727329169461) (lf 68727329169461)) (lf 7527055291976643887128)))) (node (node (node (node (lf 1171591) (lf 9371657643955939688476) (lf 1171591) (lf 1171591)) (node (lf 11879686289) (lf 9150566962934502342742) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 1071941383105658906) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440295513) (lf 1126010965704917014) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 113811198697607) (lf 6641602578033813061672) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622839) (lf 11141390374) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 130851414065166) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3375377) (lf 9224173768856100552742) (lf 3375377) (lf 3375377))) (node (node (lf 1279055281669775386) (lf 9371783753541599313964) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 8523341879) (lf 1157562553523453978) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 13556596758) (lf 6241869901) (lf 6241869901)) (node (lf 3440993) (lf 97863783481394) (lf 3440993) (lf 3440993))) (node (node (lf 102266259734699) (lf 9150666024534118629430) (lf 102266259734699) (lf 102266259734699)) (node (lf 14564270279) (lf 115455969345569) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 137452510462026) (lf 66528037642281) (lf 66528037642281)) (lf 6641602564839673528336))) (node (node (node (lf 109961364504710) (lf 7895963155152276619294) (lf 109961364504710) (lf 109961364504710)) (node (lf 100067639189650) (lf 17247862817) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027432137) (lf 909820592613048362) (lf 14027432137) (lf 14027432137)) (node (lf 68177976049722) (lf 6567806586843004485658) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 11879456909) (lf 8043618178033072422952) (lf 11879456909) (lf 11879456909)) (node (lf 94902964506261946789871642) (lf 14093918290) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564384969) (lf 6567734522651896659982) (lf 14564384969) (lf 14564384969)) (node (lf 3359007) (lf 1107976775718043686) (lf 3359007) (lf 3359007))) (node (node (lf 105014032031887) (lf 8855419034664868462636) (lf 105014032031887) (lf 105014032031887)) (node (lf 466993) (lf 1157562554328760358) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 130852219371546) (lf 16980353229) (lf 16980353229)) (node (lf 3375485) (lf 945864780378947654) (lf 3375485) (lf 3375485))) (node (node (lf 103365704237196) (lf 9298122885732774887482) (lf 103365704237196) (lf 103365704237196)) (node (lf 981897982156300426) (lf 137447141638177) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574799) (lf 135255903092846) (lf 69826572574799) (lf 69826572574799)) (lf 7526974227183351070744))) (node (node (node (lf 112709673787531) (lf 6715425577628246376478) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772698647) (lf 17248125036) (lf 31339772698647) (lf 31339772698647)) (node (lf 981902380739747986) (lf 108861047242822) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140754468946108) (lf 9224173762259030786074) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10330573028833030774806) (lf 9371909852132142661672) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001260109979) (lf 141299189956630) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626341195851) (lf 7305676343195658960910) (lf 67626341195851) (lf 67626341195851)) (node (lf 3440955) (lf 8781559999676346351658) (lf 3440955) (lf 3440955))) (node (node (lf 3557138473) (lf 9371909855430677545006) (lf 3557138473) (lf 3557138473)) (node (lf 2105529) (lf 141299190431794) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 108863060230186) (lf 14967070879) (lf 14967070879)) (node (lf 6420151563962208682000) (lf 9076870052035007725642) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 91277957943850287122137102) (lf 8855401035659521736776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738445) (lf 1071934786035892238) (lf 14832738445) (lf 14832738445)) (node (lf 62129856946281) (lf 801731996492808214) (lf 62129856946281) (lf 62129856946281)) (lf 8043492068447412797464))) (node (node (node (lf 25290780835855) (lf 9297996769550045495326) (lf 25290780835855) (lf 25290780835855)) (node (lf 855785096552530086) (lf 1157536164438687758) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65426915254343) (lf 9396125800) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881518900173848766) (lf 1071941381092376602) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 120407194837147) (lf 7379508371979579588652) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 801725399423000602) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 9224263827654508593166) (lf 138003676356819) (lf 138003676356819)) (node (lf 3391821) (lf 7453376416366379712562) (lf 3391821) (lf 3391821))) (node (node (lf 1384489) (lf 8855274924974350483510) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 1126008766681628705) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 135251876560946) (lf 1827037) (lf 1827037)) (lf 7895909104260166680592)) (node (node (lf 8781442908838841073806) (lf 8043744299713359953998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967755) (lf 91268860657686) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 891810587452260374) (lf 2023543) (lf 2023543)) (lf 6862999526919656341528)))) (node (node (node (node (lf 13355835527) (lf 8043591149838238384156) (lf 13355835527) (lf 13355835527)) (node (lf 16174686353) (lf 9372026971011221946454) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 765703205513674790) (lf 5436465229) (lf 5436465229)) (node (lf 113643749955257345633878072) (lf 137447141638166) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7600842263877932630150) (lf 9297933724652820332584) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416524441) (lf 17248370730) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 693632409685639182) (lf 1777753) (lf 1777753)) (node (lf 3522833) (lf 891803993469665318) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230797) (lf 9371846803936382615596) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 891803990382395425) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 15972810774) (lf 8389369941) (lf 8389369941)) (node (lf 3539297) (lf 1125997771565629490) (lf 3539297) (lf 3539297))) (node (node (lf 1417261) (lf 9372080996614564446262) (lf 1417261) (lf 1417261)) (node (lf 1777865) (lf 1157560358258262098) (lf 1777865) (lf 1777865)) (node (lf 65978214719528) (lf 14093811794) (lf 65978214719528) (lf 65978214719528)) (lf 7896044212248988041232))) (node (node (node (lf 9597722763) (lf 7379472335485979164702) (lf 9597722763) (lf 9597722763)) (node (lf 3825639475) (lf 1319052) (lf 3825639475) (lf 3825639475)) (node (lf 14027399313) (lf 93467884552234) (lf 14027399313) (lf 14027399313)) (node (lf 139654890217690) (lf 765696606296424474) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 12013756563) (lf 9371783751342576058408) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 2105452) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885013) (lf 693632414920163342) (lf 16711885013) (lf 16711885013)) (node (lf 3522847) (lf 7748434245155675324458) (lf 3522847) (lf 3522847))) (node (node (lf 999903581619609754) (lf 9298276000423524368428) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788214909369626001440) (lf 1157536166317735978) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 93469628776486) (lf 6376087639) (lf 6376087639)) (node (lf 3473789) (lf 108859436630086) (lf 3473789) (lf 3473789))) (node (node (lf 26941189349391) (lf 9371927876426256826426) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 1126030756914511905) (lf 1679437) (lf 1679437)) (node (lf 69276749652046) (lf 137455463252086) (lf 69276749652046) (lf 69276749652046)) (lf 8043483061248158040088))) (node (node (node (lf 112711552868493) (lf 7896017198347805163550) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 141304022532218) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1107994369380499526) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 8781541976481743814682) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 9150666016837537234984) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 115454224113686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694811) (lf 8781415869095107444750) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408193) (lf 945849387216158762) (lf 3408193) (lf 3408193))) (node (node (lf 3490021416) (lf 9372026949020989390894) (lf 3490021416) (lf 3490021416)) (node (lf 9445588753034933305504) (lf 1157562555134066738) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 11409391658) (lf 17114587343) (lf 17114587343)) (node (lf 7600743184681767469072) (lf 9224480033421971603530) (lf 7600743184681767469072) (lf 7600743184681767469072))) (node (node (lf 131403519221927) (lf 9298239987019668127816) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523106831) (lf 11409653802) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 91266444738582) (lf 132507191877809) (lf 132507191877809)) (lf 6862945483724127797272))) (node (node (node (lf 87420906365067) (lf 8855364983772758523934) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974287311014) (lf 78072573599758) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 47834326425623) (lf 1108016359613055086) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056889) (lf 9224480007033692536858) (lf 1056889) (lf 1056889))) (node (node (lf 120407060603019) (lf 7896017206044386557996) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685058221) (lf 891797397272313882) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 909805197839646734) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490127) (lf 9224263847445717893170) (lf 3490127) (lf 3490127))) (node (node (lf 10920940896786848227366) (lf 8855337975369133785142) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 963883583378350214) (lf 141300801011786) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1826977) (lf 13288407110) (lf 1826977) (lf 1826977)) (lf 6346391609265000529936)) (node (node (lf 3288719401) (lf 9371909873022863589454) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 111060070252566) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826975031351) (lf 1125997771565187094) (lf 69826975031351) (lf 69826975031351)) (lf 9372080980121890029592)))) (node (node (node (node (lf 13490069639) (lf 9371864809538799108124) (lf 13490069639) (lf 13490069639)) (node (lf 3624304691) (lf 9298239996915272777818) (lf 3624304691) (lf 3624304691)) (node (lf 5436448841) (lf 91268861198374) (lf 5436448841) (lf 5436448841)) (node (lf 140754200232120) (lf 6567788572444494970906) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1187857) (lf 8855247895680004816936) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 13288128545) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 891790796242731022) (lf 5973401625) (lf 5973401625)) (node (lf 3490073) (lf 9076707902657212792870) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615939724) (lf 9371864818334892130348) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 91266444738593) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 91269800181786) (lf 8389369885) (lf 8389369885)) (node (lf 3506545) (lf 9224443991430813040690) (lf 3506545) (lf 3506545))) (node (node (lf 59927477723179) (lf 7896134307331279798330) (lf 59927477723179) (lf 59927477723179)) (node (lf 5235114059) (lf 141303216980072) (lf 5235114059) (lf 5235114059)) (node (lf 68727060930605) (lf 15972810856) (lf 68727060930605) (lf 68727060930605)) (lf 8043708236831480463376))) (node (node (node (lf 10403045515) (lf 9297933719155262193694) (lf 10403045515) (lf 10403045515)) (node (lf 103366442524850) (lf 17248124950) (lf 103366442524850) (lf 103366442524850)) (node (lf 5772050515) (lf 909824990659559474) (lf 5772050515) (lf 5772050515)) (node (lf 139654822838458) (lf 9224137733462011756570) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 30238650343447) (lf 9371864816135868874792) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393243) (lf 1319028) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 6567788565847425204238) (lf 16711884953) (lf 16711884953)) (node (lf 3457327) (lf 891806191956049962) (lf 3457327) (lf 3457327))) (node (node (lf 270367) (lf 8855337970971087274030) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 1157555957527330858) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 115459861659686) (lf 6376054863) (lf 6376054863)) (node (lf 3408255) (lf 9224480031222948347974) (lf 3408255) (lf 3408255))) (node (node (lf 25841409253391) (lf 9298276008120105762874) (lf 25841409253391) (lf 25841409253391)) (node (lf 1495245659191222346) (lf 141304022384756) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 140203907735727) (lf 891797393312530454) (lf 140203907735727) (lf 140203907735727)) (lf 6198817661073102192664))) (node (node (node (lf 918828891648401546) (lf 9297969747952281223198) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93694038668630720082395158) (lf 17248141326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262711230546) (lf 1071967771384725578) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 115457138711704186097745982) (lf 945840591391571994) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50031738740763) (lf 9372062974519473537064) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 17247862806) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 801718805977251854) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522881) (lf 9076743933653255077930) (lf 3522881) (lf 3522881))) (node (node (lf 3624206375) (lf 9371864822732938641460) (lf 3624206375) (lf 3624206375)) (node (lf 1745101) (lf 1157540566243360838) (lf 1745101) (lf 1745101)) (node (lf 1056863) (lf 137450362978346) (lf 1056863) (lf 1056863)) (node (lf 9150269686876188377104) (lf 1126015363751772242) (lf 9150269686876188377104) (lf 9150269686876188377104))) (node (node (lf 105015105904783) (lf 8855365009061525962828) (lf 105015105904783) (lf 105015105904783)) (node (lf 61029271330891) (lf 14094008402) (lf 61029271330891) (lf 61029271330891)) (node (lf 140753663295664) (lf 1125991174495322134) (lf 140753663295664) (lf 140753663295664)) (lf 7600833261072361553944))) (node (node (node (lf 96217938927759) (lf 9298122870339612098590) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 141296774578190) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 91268994875406) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105593) (lf 9224137740059081523238) (lf 2105593) (lf 2105593))) (node (node (lf 120409073868947) (lf 9297969755648862617644) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091053) (lf 1157540563290570778) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 8781596013080202592270) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424597) (lf 8781560004074392862770) (lf 3424597) (lf 3424597))) (node (node (lf 1400875) (lf 7896134305132256542774) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1157555959674814538) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 135253218738246) (lf 1810593) (lf 1810593)) (lf 7379409277394614468624)) (node (node (lf 3288670225) (lf 9150666037728258162766) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 135249326424086) (lf 122609439694991) (lf 122609439694991)) (node (lf 69277219209270) (lf 1071965570347876374) (lf 69277219209270) (lf 69277219209270)) (lf 6641539521041959993372))))) (node (node (node (node (node (lf 1204359) (lf 8855148809891132719132) (lf 1204359) (lf 1204359)) (node (lf 11879702673) (lf 9298239993616737894484) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 945840593539055642) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136356019486902) (lf 1071967769371164694) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 113811198697611) (lf 9298239963929923944478) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639157) (lf 10805788698) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 115458251046926) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 801732000385220646) (lf 3514795) (lf 3514795))) (node (node (lf 8043618171440365453450) (lf 8855274919476792344620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341791) (lf 1157555956453589018) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 11408850966) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490139) (lf 945853785531105330) (lf 3490139) (lf 3490139))) (node (node (lf 3892690987) (lf 9150548930943806783542) (lf 3892690987) (lf 3892690987)) (node (lf 12101532535098593321030) (lf 1157562556744679498) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1712289) (lf 130855440597066) (lf 1712289) (lf 1712289)) (lf 8855148803294062952464))) (node (node (node (lf 13490266257) (lf 6862945487022662680606) (lf 13490266257) (lf 13490266257)) (node (lf 102816485367955) (lf 9372063014101892137072) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027448521) (lf 1125991175703969830) (lf 14027448521) (lf 14027448521)) (node (lf 69827243499579) (lf 8781397861293667696666) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 9731956877) (lf 9371765736944066543656) (lf 9731956877) (lf 9731956877)) (node (lf 67623924949035) (lf 13557309514) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 1107963581577740302) (lf 5973286937) (lf 5973286937)) (node (lf 3473693) (lf 945847188998209574) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614550798358) (lf 8855401020266358947884) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9371806279240076607646) (lf 1157555957258895398) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 115459056353306) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 909835984165224518) (lf 3449251) (lf 3449251))) (node (node (lf 103365905588394) (lf 9371873833230728282170) (lf 103365905588394) (lf 103365905588394)) (node (lf 120410282221707) (lf 7785512993) (lf 120410282221707) (lf 120410282221707)) (node (lf 61579966644268) (lf 950380) (lf 61579966644268) (lf 61579966644268)) (lf 6420169582758764707864))) (node (node (node (lf 13624500363) (lf 8043564129339985739806) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 108861047447622) (lf 1499191) (lf 1499191)) (node (lf 120410819158163) (lf 1107983374264221746) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792886373586534460) (lf 801725403315453978) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 47281013456919) (lf 8855392010868080934952) (lf 47281013456919) (lf 47281013456919)) (node (lf 138001528610971) (lf 17249026170) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909905995) (lf 747675611254013966) (lf 52232909905995) (lf 52232909905995)) (node (lf 3506487) (lf 7748542331546732412970) (lf 3506487) (lf 3506487))) (node (node (lf 1319069) (lf 9150512897748741242926) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 1157536166854606898) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 135251071254566) (lf 14967070935) (lf 14967070935)) (node (lf 5829855753602429288464) (lf 1126010965705162826) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 61026049777679) (lf 9150512912042392404040) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980237) (lf 891790800940744718) (lf 13758980237) (lf 13758980237)) (node (lf 1144046262788145326) (lf 1107970178647539734) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7526983234382605828120))) (node (node (node (lf 43432789811215) (lf 8043618172535514284062) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322675) (lf 1157522970298957838) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 115458117042258) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106334) (lf 84669643948058) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 87421711769747) (lf 9371729710346070769708) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107765) (lf 141304022384662) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 8781541969884674048014) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457353) (lf 9076870034442821681194) (lf 3457353) (lf 3457353))) (node (node (lf 95668787273862) (lf 9298276004821570879540) (lf 95668787273862) (lf 95668787273862)) (node (lf 5235081287) (lf 1071965570347876385) (lf 5235081287) (lf 5235081287)) (node (lf 729121) (lf 11946262578) (lf 729121) (lf 729121)) (lf 7379400270195359711248)) (node (node (lf 131403384938639) (lf 9372062994310682837068) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 16509927542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68177774944308) (lf 1071950177184858134) (lf 68177774944308) (lf 68177774944308)) (lf 7600842268271616311320)))) (node (node (node (node (lf 1368199) (lf 6641602571436743295004) (lf 1368199) (lf 1368199)) (node (lf 16174686381) (lf 9298140915524447191126) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 84671791530010) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440295481) (lf 115455700910102) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 113811198828687) (lf 7895981175048344272936) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622761) (lf 17248337958) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 9530408974) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3408145) (lf 7748524314949199642662) (lf 3408145) (lf 3408145))) (node (node (lf 10478164998020239958042) (lf 7896107278036934131756) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228243487) (lf 765703206922960934) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 14093533206) (lf 8389369947) (lf 8389369947)) (node (lf 3473761) (lf 1071954575231877170) (lf 3473761) (lf 3473761))) (node (node (lf 95669055742090) (lf 9372026953419035902006) (lf 95669055742090) (lf 95669055742090)) (node (lf 1646791) (lf 141301337915474) (lf 1646791) (lf 1646791)) (node (lf 62129453998121) (lf 14093713490) (lf 62129453998121) (lf 62129453998121)) (lf 8043555114444149587984))) (node (node (node (lf 109962438246534) (lf 9297915704756752678942) (lf 109962438246534) (lf 109962438246534)) (node (lf 102266662445202) (lf 78074721083406) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948557) (lf 945849389632077866) (lf 16174948557) (lf 16174948557)) (node (lf 69277487677498) (lf 7305676349792728727578) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 14026940557) (lf 8855274917277769089064) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665754) (lf 852001) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 7305604285601620901902) (lf 16711885015) (lf 16711885015)) (node (lf 3440927) (lf 1125991174495961126) (lf 3440927) (lf 3440927))) (node (node (lf 122606218076303) (lf 9298140892434703007788) (lf 122606218076303) (lf 122606218076303)) (node (lf 466977) (lf 1157522972178006058) (lf 466977) (lf 466977)) (node (lf 14832738461) (lf 10335715354) (lf 14832738461) (lf 14832738461)) (node (lf 3391869) (lf 945864781184254022) (lf 3391869) (lf 3391869))) (node (node (lf 103365905588364) (lf 9371909862027747311674) (lf 103365905588364) (lf 103365905588364)) (node (lf 113263389532298) (lf 141304022384748) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826572574767) (lf 137454926381166) (lf 69826572574767) (lf 69826572574767)) (lf 7600761203478323494936))) (node (node (node (lf 112710479093899) (lf 6862999530218191224862) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 130851279847457) (lf 65424767508519) (lf 65424767508519)) (node (lf 117661972979858) (lf 108861047275590) (lf 117661972979858) (lf 117661972979858)) (node (lf 1153060609606779068) (lf 7453376403172240179226) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10330573028833030774806) (lf 8855419032465845207080) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001260044443) (lf 141300532297750) (lf 138001260044443) (lf 138001260044443)) (node (lf 52232909840411) (lf 7453250295785603809294) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506491) (lf 909820591002435626) (lf 3506491) (lf 3506491))) (node (node (lf 368681) (lf 8855419035764380090414) (lf 368681) (lf 368681)) (node (lf 1450145) (lf 1157555958064201778) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 111062083518506) (lf 14967038159) (lf 14967038159)) (node (lf 6641512492847125954576) (lf 9224444004624952574026) (lf 6641512492847125954576) (lf 6641512492847125954576))) (node (node (lf 97318524510375) (lf 9150548940839411433544) (lf 97318524510375) (lf 97318524510375)) (node (lf 990906280989769868) (lf 1146902) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722695761) (lf 891803990382395414) (lf 62129722695761) (lf 62129722695761)) (lf 8855148807692109463576))) (node (node (node (lf 42882966880271) (lf 9371783745845017919518) (lf 42882966880271) (lf 42882966880271)) (node (lf 9076653869361651925158) (lf 1157540562485264398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 130851279847528) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105473) (lf 84670180851738) (lf 2105473) (lf 2105473))) (node (node (lf 102814874558611) (lf 7527082324569524437036) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 801725404724740122) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 7748542316153569624078) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457357) (lf 7748524321546269409330) (lf 3457357) (lf 3457357))) (node (node (lf 7046766631) (lf 9150422830154240180278) (lf 7046766631) (lf 7046766631)) (node (lf 113812943986823) (lf 1157562556476244038) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 137450899849266) (lf 1827033) (lf 1827033)) (lf 8043483056850111528976)) (node (node (lf 8781505959783715651726) (lf 8855401038958056620110) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967751) (lf 93467883946006) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827109511255) (lf 909824986230177814) (lf 69827109511255) (lf 69827109511255)) (lf 9371765728147973521432)))) (node (node (node (node (lf 13356032135) (lf 8855274910680699322396) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 9298276023513268551766) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 801732002532704294) (lf 5436465225) (lf 5436465225)) (node (lf 140754200477912) (lf 130849669234710) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 7600842271574581174410) (lf 7379481348182792060968) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622825) (lf 11945787425) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 747675606019391502) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 7748542329347709157414) (lf 3408153) (lf 3408153))) (node (node (lf 846764701413228684) (lf 7600977387255553949740) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325087) (lf 1157533967026012198) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 950294) (lf 6241820701) (lf 6241820701)) (node (lf 3441009) (lf 1071954575231909938) (lf 3441009) (lf 3441009))) (node (node (lf 3288703019) (lf 8855337977568157040698) (lf 3288703019) (lf 3288703019)) (node (lf 1663051) (lf 1126015363751493665) (lf 1663051) (lf 1663051)) (node (lf 61579698176040) (lf 135254024044626) (lf 61579698176040) (lf 61579698176040)) (lf 9297996761853464100880))) (node (node (node (lf 10403029131) (lf 8043555122140730982430) (lf 10403029131) (lf 10403029131)) (node (lf 7852171315) (lf 1147009) (lf 7852171315) (lf 7852171315)) (node (lf 16174948497) (lf 1107978976217710634) (lf 16174948497) (lf 16174948497)) (node (lf 139654890217658) (lf 8781415875692177211418) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 14161240211) (lf 7600959370658021179432) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 15972810785) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 693632415188598798) (lf 14564368537) (lf 14564368537)) (node (lf 3424553) (lf 801734199408476202) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627843104910) (lf 6863008546213539004462) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564861) (lf 1157540564364312618) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 97867675353126) (lf 6376087631) (lf 6376087631)) (node (lf 3506557) (lf 1107994367904022598) (lf 3506557) (lf 3506557))) (node (node (lf 61026184060971) (lf 9150666026733141884986) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162635) (lf 1157562559160598638) (lf 59928820162635) (lf 59928820162635)) (node (lf 69276749652014) (lf 747682203089190934) (lf 69276749652014) (lf 69276749652014)) (lf 8855139800492854706200))) (node (node (node (lf 112711552966797) (lf 8043591150937750011934) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 9529729038) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610195) (lf 1126008767890014278) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827243729007) (lf 891797396399898650) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 32437673631771) (lf 9298239969427482083368) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 141301337702422) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626072629275) (lf 9076563774274997141518) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440961) (lf 945849387484594218) (lf 3440961) (lf 3440961))) (node (node (lf 1368103) (lf 9372062977818008420398) (lf 1368103) (lf 1368103)) (node (lf 14295867593) (lf 909835981346619425) (lf 14295867593) (lf 14295867593)) (node (lf 14966972575) (lf 130853293113386) (lf 14966972575) (lf 14966972575)) (node (lf 7895891089861657165840) (lf 1071972167417921618) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 105015105904807) (lf 9372026963314640552008) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232104534087) (lf 11946524722) (lf 52232104534087) (lf 52232104534087)) (node (lf 140753663541456) (lf 91266713174038) (lf 140753663541456) (lf 140753663541456)) (lf 6641602569237720039448))) (node (node (node (lf 96216999387275) (lf 9298086841542593069086) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974220161190) (lf 141296774512654) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65426781003799) (lf 1126035156169080950) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056881) (lf 7453250308979743342630) (lf 1056881) (lf 1056881))) (node (node (lf 102815008776339) (lf 8043591158634331406380) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058205) (lf 1157533966220705818) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 9076707889463073259534) (lf 120410684874907) (lf 120410684874907)) (node (lf 3539279) (lf 7748542335944778924082) (lf 3539279) (lf 3539279))) (node (node (lf 11879653543) (lf 9150485880549023481910) (lf 11879653543) (lf 11879653543)) (node (lf 113263121064070) (lf 111057922768929) (lf 113263121064070) (lf 113263121064070)) (node (lf 1810649) (lf 13288439878) (lf 1810649) (lf 1810649)) (lf 6420178585559972954128)) (node (node (lf 3288719377) (lf 9150566958536455831630) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717255) (lf 9396092950) (lf 131405532717255) (lf 131405532717255)) (node (lf 69277286588502) (lf 909835981346619414) (lf 69277286588502) (lf 69277286588502)) (lf 6198817663272125448220)))) (node (node (node (node (lf 11342651527) (lf 9371927859933582409756) (lf 11342651527) (lf 11342651527)) (node (lf 3892740147) (lf 9372026973210245202010) (lf 3892740147) (lf 3892740147)) (node (lf 5436448785) (lf 91268861231142) (lf 5436448785) (lf 5436448785)) (node (lf 2056315) (lf 7305658335394219212826) (lf 2056315) (lf 2056315))) (node (node (lf 1225023081257508878) (lf 7379517376979811090472) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 33539064487979) (lf 13288874054) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 909805195020648462) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 9224281855247157641254) (lf 3522841) (lf 3522841))) (node (node (lf 990895282853224588) (lf 8043708252224643252268) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325175) (lf 91270270484518) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 93468823470106) (lf 14832853205) (lf 14832853205)) (node (lf 3539313) (lf 9224480020227832070194) (lf 3539313) (lf 3539313))) (node (node (lf 7315365933) (lf 8043708259921224646714) (lf 7315365933) (lf 7315365933)) (node (lf 6040420427) (lf 17247928424) (lf 6040420427) (lf 6040420427)) (node (lf 62129722466349) (lf 950376) (lf 62129722466349) (lf 62129722466349)) (lf 9372026932528314974224))) (node (node (node (lf 11476787339) (lf 9371720695450234617886) (lf 11476787339) (lf 11476787339)) (node (lf 103366442524850) (lf 84671790850074) (lf 103366442524850) (lf 103366442524850)) (node (lf 6040485971) (lf 945853787678588978) (lf 6040485971) (lf 6040485971)) (node (lf 2072701) (lf 7305712378589747757082) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 7896134297435675148328) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911276715) (lf 1056884) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 7305658328797149446158) (lf 1794139) (lf 1794139)) (node (lf 3506479) (lf 8781541985277836836906) (lf 3506479) (lf 3506479))) (node (node (lf 270365) (lf 9150485876150976970798) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 141298653626410) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 11140923430) (lf 8523604055) (lf 8523604055)) (node (lf 3473791) (lf 945866980207509578) (lf 3473791) (lf 3473791))) (node (node (lf 61026049810471) (lf 9372062984415078187066) (lf 61026049810471) (lf 61026049810471)) (node (lf 1495254456089575501) (lf 1157562559697469558) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 140203773255855) (lf 84669374873622) (lf 140203773255855) (lf 140203773255855)) (lf 6346391613663047041048))) (node (node (node (lf 918828892453707914) (lf 7600878300367170224158) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107957927) (lf 78067540344846) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531287651155116117) (lf 111060070596682) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 115457138711701987074490430) (lf 8781596019677272358938) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 31887850700827) (lf 9372080988917983051816) (lf 31887850700827) (lf 31887850700827)) (node (lf 4094124085) (lf 141303216979990) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 7453376396575170412558) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 9224317886243199926314) (lf 3547567) (lf 3547567))) (node (node (lf 3624255527) (lf 8855364995867386429492) (lf 3624255527) (lf 3624255527)) (node (lf 14228750536) (lf 108858631045153) (lf 14228750536) (lf 14228750536)) (node (lf 778273) (lf 108863597101106) (lf 778273) (lf 778273)) (node (lf 9297843639466133225488) (lf 9224480037820018114642) (lf 9297843639466133225488) (lf 9297843639466133225488))) (node (node (lf 131404458746027) (lf 9298086866831360507980) (lf 131404458746027) (lf 131404458746027)) (node (lf 52232104534031) (lf 1146984) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727597867093) (lf 801734195516096534) (lf 68727597867093) (lf 68727597867093)) (lf 7895981166252251250712))) (node (node (node (lf 113810124972175) (lf 8855419026968287068190) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639449) (lf 1157560353694859278) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 93468018163726) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105585) (lf 7305712385186817523750) (lf 2105585) (lf 2105585))) (node (node (lf 6862900449933387776138) (lf 9371756731943835041836) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980091037) (lf 141297579786266) (lf 16980091037) (lf 16980091037)) (node (lf 8191345281055680184474) (lf 9224317870850037137422) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3359063) (lf 909824989048946738) (lf 3359063) (lf 3359063))) (node (node (lf 32438747504683) (lf 8855364996966898057270) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874311) (lf 111058459639841) (lf 57729796874311) (lf 57729796874311)) (node (lf 1777873) (lf 137452242026566) (lf 1777873) (lf 1777873)) (lf 7526983229984559317008)) (node (node (lf 7583703081) (lf 9298239990318203011150) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 747682209934393370) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204444672215) (lf 108859436351510) (lf 140204444672215) (lf 140204444672215)) (lf 7379409283991684235292))))) (node (node (node (node (node (lf 1204363) (lf 9150296715071022415900) (lf 1204363) (lf 1204363)) (node (lf 16174686383) (lf 9372026969911710318676) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 84671791431706) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654554370230) (lf 111058459639830) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 96217938911367) (lf 9372026940224896368670) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639145) (lf 17248239642) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 9530310670) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 8781451911086266007590) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539877081226) (lf 9150422824656682041388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341883) (lf 141297579884570) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 11945787414) (lf 1810525) (lf 1810525)) (node (lf 3375457) (lf 8781596032871411892274) (lf 3375457) (lf 3375457))) (node (node (lf 102816082665643) (lf 9298122883533751631926) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477237858288402505) (lf 115455700910113) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 9445732885817342951584) (lf 13556940874) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9150296708473952649232))) (node (node (node (lf 13490266265) (lf 7379454321087469649950) (lf 13490266265) (lf 13490266265)) (node (lf 102816619585683) (lf 9372081028500401651824) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948559) (lf 801734201555959850) (lf 16174948559) (lf 16174948559)) (node (lf 69277555056730) (lf 747682208323780634) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 11879456911) (lf 7379535391378320605224) (lf 11879456911) (lf 11879456911)) (node (lf 67623924949019) (lf 13557047370) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 1125977980355657742) (lf 8120901657) (lf 8120901657)) (node (lf 3490077) (lf 1125991174495895590) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550798350) (lf 9150548925446248644652) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516129) (lf 141298385190950) (lf 516129) (lf 516129)) (node (lf 16980353237) (lf 10335617050) (lf 16980353237) (lf 16980353237)) (node (lf 3473785) (lf 9076707920249398837318) (lf 3473785) (lf 3473785))) (node (node (lf 96768634470540) (lf 8043744288718243676218) (lf 96768634470540) (lf 96768634470540)) (node (lf 120410416439435) (lf 17247928428) (lf 120410416439435) (lf 120410416439435)) (node (lf 68177036410924) (lf 16509747308) (lf 68177036410924) (lf 68177036410924)) (lf 6862891440528599253016))) (node (node (node (lf 7453250302387237781643) (lf 8855220868584682405918) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796951) (lf 141300801306698) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410953375891) (lf 1125997772773736498) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067049149) (lf 8781451904489196240922) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 387339256781275159) (lf 8855401018067335692328) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 102816351084699) (lf 141298384551958) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626341195859) (lf 9076545759876487626766) (lf 67626341195859) (lf 67626341195859)) (node (lf 3359035) (lf 909820590197129258) (lf 3359035) (lf 3359035))) (node (node (lf 1319065) (lf 9298086850338686091310) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 1157540564901183538) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 137450094542886) (lf 14967070927) (lf 14967070927)) (node (lf 6198790635077291409424) (lf 1107996566927278154) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 61027123585039) (lf 9298086864632337252424) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793849485) (lf 78074721665038) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654017433774) (lf 1125984577425457174) (lf 139654017433774) (lf 139654017433774)) (lf 7600770210677578252312))) (node (node (node (lf 43433863553039) (lf 8855274911780210950174) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968418983) (lf 891790796242821134) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 1071972169431236690) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445881521099733975230) (lf 1071941381092343834) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421711769739) (lf 6715425585324827770924) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107757) (lf 1157516374034399258) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139035) (lf 891790799330131982) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490121) (lf 9224443987032766529578) (lf 3490121) (lf 3490121))) (node (node (lf 100066833784966) (lf 7896044233139708969014) (lf 100066833784966) (lf 100066833784966)) (node (lf 5771952199) (lf 1157555959406379078) (lf 5771952199) (lf 5771952199)) (node (lf 663585) (lf 130853829984306) (lf 663585) (lf 663585)) (lf 7600761199080276983824)) (node (node (lf 7010555477762724118670) (lf 9372081008709192351820) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 16778363002) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 65978550091828) (lf 1107978974740693014) (lf 65978550091828) (lf 65978550091828)) (lf 7895990173451506008088)))) (node (node (node (node (lf 1630343) (lf 7600833263271384809500) (lf 1630343) (lf 1630343)) (node (lf 11879653521) (lf 9371927891819419615318) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092016033906830) (lf 1107970180124688410) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950812216) (lf 1126015363751493654) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6420178585566483398790) (lf 8855211866882985787432) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622745) (lf 11408850977) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101254) (lf 135249460641806) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3440913) (lf 891803992664358950) (lf 3440913) (lf 3440913))) (node (node (lf 1279072875734892573) (lf 8043681230626878980140) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8523341855) (lf 1157518573862993958) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 851990) (lf 6241869853) (lf 6241869853)) (node (lf 3490145) (lf 97864320352306) (lf 3490145) (lf 3490145))) (node (node (lf 102266125508746) (lf 9298276005921082507318) (lf 102266125508746) (lf 102266125508746)) (node (lf 14564270279) (lf 1157555960211685458) (lf 14564270279) (lf 14564270279)) (node (lf 66527500509225) (lf 14093746258) (lf 66527500509225) (lf 66527500509225)) (lf 8043564121643404345360))) (node (node (node (lf 109962438312070) (lf 6641602572536254922782) (lf 109962438312070) (lf 109962438312070)) (node (lf 102266796662930) (lf 78074721869838) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027432081) (lf 93467884453930) (lf 14027432081) (lf 14027432081)) (node (lf 140204713140443) (lf 7748398207562563272730) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14027202705) (lf 9150422822457658785832) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550600218) (lf 1319016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 7453178238191565750286) (lf 14564384921) (lf 14564384921)) (node (lf 3473695) (lf 7305712387385840779306) (lf 3473695) (lf 3473695))) (node (node (lf 855771900802187406) (lf 9150666019036560490540) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1056825) (lf 891806193365336106) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 135250265948186) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 108858899759174) (lf 3416479) (lf 3416479))) (node (node (lf 1433647) (lf 8855419042361449857082) (lf 1433647) (lf 1433647)) (node (lf 119860459298954) (lf 141303217029230) (lf 119860459298954) (lf 119860459298954)) (node (lf 62129856700463) (lf 16509747316) (lf 62129856700463) (lf 62129856700463)) (lf 7822122132363240767512))) (node (node (node (lf 95118293082253) (lf 7379508364282998194206) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307680279) (lf 141303217225838) (lf 34638307680279) (lf 34638307680279)) (node (lf 119860996235410) (lf 1071965572361470022) (lf 119860996235410) (lf 119860996235410)) (node (lf 1153060609606779068) (lf 891797395594592282) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1261056277933719577) (lf 9298140890235679752232) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 7010609527555859234970) (lf 111055640731670) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694859) (lf 7748398200965493506062) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522875) (lf 9076707904856236048426) (lf 3522875) (lf 3522875))) (node (node (lf 434217) (lf 9150666020136072118318) (lf 434217) (lf 434217)) (node (lf 2105521) (lf 141299190497330) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 115460130095146) (lf 17114587351) (lf 17114587351)) (node (lf 6862873421732043227152) (lf 1107996566927343690) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 97318524510351) (lf 9371909869724328706120) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 10335911962) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 909818389160312854) (lf 62129722695729) (lf 62129722695729)) (lf 9150296712871999160344))) (node (node (node (lf 42884040622095) (lf 7896134291938117009438) (lf 42884040622095) (lf 42884040622095)) (node (lf 1107989974287311026) (lf 78072305164302) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 65427317907539) (lf 135249326424172) (lf 65427317907539) (lf 65427317907539)) (node (lf 1056895) (lf 9224443978236673507354) (lf 1056895) (lf 1056895))) (node (node (lf 120407060603027) (lf 7600869300864496861228) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 1157522971104264218) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 909805197302775822) (lf 138003676356811) (lf 138003676356811)) (node (lf 3539277) (lf 891810589734125618) (lf 3539277) (lf 3539277))) (node (node (lf 7046832169) (lf 9297996782744185028662) (lf 7046832169) (lf 7046832169)) (node (lf 118211393151111) (lf 945866977925742625) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827025) (lf 111063962566726) (lf 1827025) (lf 1827025)) (lf 9371648630159615164432)) (node (node (lf 8781505959783715618958) (lf 9150548944137946316878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 97865930522646) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511223) (lf 97863514603542) (lf 69827109511223) (lf 69827109511223)) (lf 9371864807339775852568)))) (node (node (node (node (lf 10268844167) (lf 9297996768450533867548) (lf 10268844167) (lf 10268844167)) (node (lf 32439284441139) (lf 9372062999808240975958) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 891803995080278054) (lf 7583965263) (lf 7583965263)) (node (lf 140754200477880) (lf 1108016358136594454) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7600842271574581174406) (lf 8855220874082240544808) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622809) (lf 11946696754) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 765690004797308942) (lf 5973401673) (lf 5973401673)) (node (lf 3424537) (lf 8781559997477323096102) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489084556) (lf 7896125292435443646508) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325179) (lf 1157536166049300518) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 16509747222) (lf 8389369933) (lf 8389369933)) (node (lf 3457393) (lf 1071954575634579506) (lf 3457393) (lf 3457393))) (node (node (lf 59926672416811) (lf 8855355991966666555450) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033081294923) (lf 1157562557281550418) (lf 50033081294923) (lf 50033081294923)) (node (lf 65977744687144) (lf 137453047332946) (lf 65977744687144) (lf 65977744687144)) (lf 9371783738148436525072))) (node (node (node (lf 11476770955) (lf 8855211861385427648542) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950966136882) (lf 2105484) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 1125993374727225386) (lf 1728595) (lf 1728595)) (node (lf 1144052860663316666) (lf 765696606833295386) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14161436819) (lf 7896107275837910876200) (lf 14161436819) (lf 14161436819)) (node (lf 103916399583387) (lf 17248927854) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 8781343811501069385742) (lf 16711885001) (lf 16711885001)) (node (lf 3506473) (lf 7453376411968333201450) (lf 3506473) (lf 3506473))) (node (node (lf 999903581619609742) (lf 8855274920576303972398) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564857) (lf 141298653528106) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 108862791794726) (lf 8523604059) (lf 8523604059)) (node (lf 3359103) (lf 9076870049835984470086) (lf 3359103) (lf 3359103))) (node (node (lf 26941189316623) (lf 9298239979323086733370) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625469003) (lf 141303753916532) (lf 59929625469003) (lf 59929625469003)) (node (lf 61580100878382) (lf 765696601867108374) (lf 61580100878382) (lf 61580100878382)) (lf 9297861658262689251352))) (node (node (node (lf 774704907479523466) (lf 8855247890182446678046) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633258007) (lf 10805690382) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327672045651) (lf 945866981818122314) (lf 64327672045651) (lf 64327672045651)) (node (lf 69826975227967) (lf 9224263834251578359834) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50029859676187) (lf 9372026945722454507560) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224218816401005428890) (lf 6979592214) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104575551798932480008470554) (lf 7305712371992677990414) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3473729) (lf 8781596028473365381162) (lf 3473729) (lf 3473729))) (node (node (lf 30239724216359) (lf 9371765743541136310324) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679561) (lf 1157536168196784198) (lf 1679561) (lf 1679561)) (node (lf 17114587295) (lf 11409457194) (lf 17114587295) (lf 17114587295)) (node (lf 8043465042451602014224) (lf 115456506429522) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 96218744414351) (lf 9372062992111659581512) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556295) (lf 13288702022) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541424) (lf 1071947978161569814) (lf 140753663541424) (lf 140753663541424)) (lf 7379472332187444281368))) (node (node (node (lf 113809185431691) (lf 9371873817837565493278) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655861) (lf 1071934784021995534) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 9529638926) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105599) (lf 7748398214159633039398) (lf 2105599) (lf 2105599))) (node (node (lf 120407194820755) (lf 8855247897879028072492) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091061) (lf 1157536165243994138) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 9224281842053018107918) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375445) (lf 909824988243640370) (lf 3375445) (lf 3375445))) (node (node (lf 12416524455) (lf 9371846809433940754486) (lf 12416524455) (lf 12416524455)) (node (lf 117661167575174) (lf 141300801044554) (lf 117661167575174) (lf 117661167575174)) (node (lf 1810641) (lf 130855172161606) (lf 1810641) (lf 1810641)) (lf 6641539514444890226704)) (node (node (lf 7583703087) (lf 9298140911126400680014) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 9396125718) (lf 113813078204559) (lf 113813078204559)) (node (lf 69277286588470) (lf 945864778902454294) (lf 69277286588470) (lf 69277286588470)) (lf 6346391615862070296604)))) (node (node (node (node (lf 13490135175) (lf 9372026939125384740892) (lf 13490135175) (lf 13490135175)) (node (lf 3892756531) (lf 9298276025712291807322) (lf 3892756531) (lf 3892756531)) (node (lf 7583965257) (lf 1071947980175425574) (lf 7583965257) (lf 7583965257)) (node (lf 69827377979483) (lf 7748380193164053757978) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10035389090458612408334) (lf 7896026211044618059816) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 34638576115755) (lf 13288611910) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 945833992576483342) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 945847188192903206) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 8855364991469339918380) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 91268123000870) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 97866870046746) (lf 14832853197) (lf 14832853197)) (node (lf 3375481) (lf 909835983359918150) (lf 3375481) (lf 3375481))) (node (node (lf 97318390292621) (lf 8855364999165921312826) (lf 97318390292621) (lf 97318390292621)) (node (lf 6040436811) (lf 141303753916520) (lf 6040436811) (lf 6040436811)) (node (lf 68726792233005) (lf 16509747304) (lf 68726792233005) (lf 68726792233005)) (lf 9372080975723843518480))) (node (node (node (lf 13624270987) (lf 6641611579735509680158) (lf 13624270987) (lf 13624270987)) (node (lf 12349513906) (lf 141297580081178) (lf 12349513906) (lf 12349513906)) (node (lf 6040502355) (lf 97865930965042) (lf 6040502355) (lf 6040502355)) (node (lf 68727732084845) (lf 7453286331179692605466) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832447000599) (lf 8855364989270316662824) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610995) (lf 2105460) (lf 138001528610995) (lf 138001528610995)) (node (lf 51133398278219) (lf 7453232281387094294542) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522863) (lf 891806192492920874) (lf 3522863) (lf 3522863))) (node (node (lf 270361) (lf 7896134300734210031662) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 1157560355573907498) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 11140956198) (lf 8523604047) (lf 8523604047)) (node (lf 3506559) (lf 9224317903835385970762) (lf 3506559) (lf 3506559))) (node (node (lf 61027123585067) (lf 9371864833728054919240) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027432139) (lf 9530605582) (lf 14027432139) (lf 14027432139)) (node (lf 139654084813006) (lf 84669643309078) (lf 139654084813006) (lf 139654084813006)) (lf 6420178589958019465240))) (node (node (node (lf 918828892453732493) (lf 7896026205547059920926) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669491) (lf 141296773808142) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368595) (lf 1107996568403755082) (lf 14564368595) (lf 14564368595)) (node (lf 140204578889967) (lf 945840591928442906) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 49480036745243) (lf 6641611587432091074604) (lf 49480036745243) (lf 49480036745243)) (node (lf 4094124061) (lf 17247928342) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 7748524301755060109326) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375433) (lf 1125993373519118378) (lf 3375433) (lf 3375433))) (node (node (lf 100617059377319) (lf 9150666023434607001652) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 141300532576326) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 111062620389426) (lf 761945) (lf 761945)) (node (lf 9371630615761105649680) (lf 137447141703784) (lf 9371630615761105649680) (lf 9371630615761105649680))) (node (node (lf 131403384971407) (lf 9371927886321861476428) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 1146988) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867061) (lf 891806189405683734) (lf 68727597867061) (lf 68727597867061)) (lf 8043555118842196099096))) (node (node (node (lf 113811198713999) (lf 9298140884738121613342) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 1125977980355747854) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 97866064740366) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 7453286337776762372134) (lf 3416479) (lf 3416479))) (node (node (lf 8043492070650799079562) (lf 7896026213243641315372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298010295745849426076) (lf 141297579819034) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224371956933029675162) (lf 1071934784022577166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424599) (lf 9076707909254282559538) (lf 3424599) (lf 3424599))) (node (node (lf 31888924573739) (lf 9150512902146787754038) (lf 31888924573739) (lf 31888924573739)) (node (lf 57730333745223) (lf 141300801110090) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105561) (lf 115462277578826) (lf 2105561) (lf 2105561)) (lf 7822131135164449013776)) (node (node (lf 7583703057) (lf 9372026966613175435342) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 765696608443908122) (lf 131406606491847) (lf 131406606491847)) (node (lf 140204310192311) (lf 1107994367903711254) (lf 140204310192311) (lf 140204310192311)) (lf 7600770212876601507868))))) (node (node (node (node (node (lf 9799024774) (lf 9297870667660967264284) (lf 9799024774) (lf 9799024774)) (node (lf 11879686313) (lf 8855419057754612645974) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 84671791464474) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528440393833) (lf 1107996566926999574) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 113810124955783) (lf 9372080983420424912926) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639129) (lf 11140382753) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 9530343438) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3383707) (lf 9076599816266155704358) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 9297996777246626889772) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 1157560354500165658) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 13288128534) (lf 6241869909) (lf 6241869909)) (node (lf 3408225) (lf 9224317890641246437426) (lf 3408225) (lf 3408225))) (node (node (lf 837765199746654346) (lf 9298140897932261146678) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027399367) (lf 141301337882706) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 135253487173706) (lf 66528037642313) (lf 66528037642313)) (lf 9297870661063897497616))) (node (node (node (lf 92369178460294) (lf 7600815249972386922526) (lf 92369178460294) (lf 92369178460294)) (node (lf 102266796671155) (lf 9372081032898448162936) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448465) (lf 891806194103533610) (lf 14027448465) (lf 14027448465)) (node (lf 69277555056698) (lf 9076545766473557393434) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 14026940559) (lf 7600896320263237877800) (lf 14026940559) (lf 14026940559)) (node (lf 67623924883483) (lf 14093533217) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384981) (lf 6272586617472006963214) (lf 14564384981) (lf 14564384981)) (node (lf 3522845) (lf 9224443984833743274022) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614550765582) (lf 9298122878036193493036) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499745) (lf 1157560355305472038) (lf 499745) (lf 499745)) (node (lf 14832803997) (lf 10335649818) (lf 14832803997) (lf 14832803997)) (node (lf 3506553) (lf 9224281872839343685702) (lf 3506553) (lf 3506553))) (node (node (lf 846773498580123788) (lf 9150548933142830039098) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119860593524939) (lf 141303753916524) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 15972860014) (lf 1957999) (lf 1957999)) (lf 7379400274593406222360))) (node (node (node (lf 86321394720907) (lf 9371729702649489375262) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508531) (lf 17248125032) (lf 65424767508531) (lf 65424767508531)) (node (lf 119861130461395) (lf 909835985775837254) (lf 119861130461395) (lf 119861130461395)) (node (lf 140754468946140) (lf 9076599809669085937690) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 47282624118807) (lf 9150548923247225389096) (lf 47282624118807) (lf 47282624118807)) (node (lf 138001260109995) (lf 141298653020182) (lf 138001260109995) (lf 138001260109995)) (node (lf 52232909905947) (lf 6567806580245934718990) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391803) (lf 909820590465564714) (lf 3391803) (lf 3391803))) (node (node (lf 1319057) (lf 9371873826633658515502) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 141299190399026) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 97867943788586) (lf 17114587355) (lf 17114587355)) (node (lf 6346364587667236257808) (lf 1071967769774112842) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 91277957943850287122169870) (lf 9371873840927309676616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432077) (lf 78074721697806) (lf 14027432077) (lf 14027432077)) (node (lf 1974385) (lf 765703198936973334) (lf 1974385) (lf 1974385)) (lf 7822131139562495524888))) (node (node (node (lf 43433863667727) (lf 9150422816960100646942) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322663) (lf 1157533965415399438) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254355) (lf 1126015364959780946) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445881521099197104318) (lf 84670180818970) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 102815008792731) (lf 6862999537914772619308) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 1157518573057687578) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 9076689875064563744782) (lf 122610245066955) (lf 122610245066955)) (node (lf 3539273) (lf 9224480015829785559082) (lf 3539273) (lf 3539273))) (node (node (lf 100067236438150) (lf 8043618185729653817398) (lf 100067236438150) (lf 100067236438150)) (node (lf 5772001351) (lf 1157560357452955718) (lf 5772001351) (lf 5772001351)) (node (lf 106390194915959185433296928) (lf 11946328114) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7822122127965194256400)) (node (node (lf 8781505959783715651750) (lf 8855392031758801862734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 84671790792726) (lf 114912858300615) (lf 114912858300615)) (node (lf 68177573347380) (lf 1125993373518610454) (lf 68177573347380) (lf 68177573347380)) (lf 8043564126041450856472)))) (node (node (node (node (lf 11208351879) (lf 6862999529118679597084) (lf 11208351879) (lf 11208351879)) (node (lf 16174686377) (lf 9150666042126304673878) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 1125984578634203162) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445145505848) (lf 130849266565142) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7600770206283894702214) (lf 9150359772062875484200) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622837) (lf 11409825834) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 137448483930126) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3457297) (lf 891803992932794406) (lf 3457297) (lf 3457297))) (node (node (lf 103914386186381) (lf 9150485875051465343020) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 1157522971909570598) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 884758) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1107983372787712050) (lf 3514795) (lf 3514795))) (node (node (lf 102266259726474) (lf 9372062982216054931510) (lf 102266259726474) (lf 102266259726474)) (node (lf 1712329) (lf 141301337981010) (lf 1712329) (lf 1712329)) (node (lf 65978214719560) (lf 130855977467986) (lf 65978214719560) (lf 65978214719560)) (lf 9371765723749927010320))) (node (node (node (lf 109962438312080) (lf 6862963501421172195358) (lf 109962438312080) (lf 109962438312080)) (node (lf 1482805) (lf 141296774774798) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 1071950179198681130) (lf 16174948553) (lf 16174948553)) (node (lf 140204578660539) (lf 765696606027989018) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674638256168252850316) (lf 9297996775047603634216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178115550791936065562) (lf 2105448) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368585) (lf 7748326143371455447054) (lf 14564368585) (lf 14564368585)) (node (lf 3490079) (lf 7453286339975785627690) (lf 3490079) (lf 3490079))) (node (node (lf 999887088878043278) (lf 9298239971626505338924) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 401441) (lf 1157533967294447658) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 137449289236506) (lf 1826911) (lf 1826911)) (node (lf 3441021) (lf 1071965570348154950) (lf 3441021) (lf 3441021))) (node (node (lf 26941189349415) (lf 9150566947541339553850) (lf 26941189349415) (lf 26941189349415)) (node (lf 119860593516682) (lf 1157560360137310318) (lf 119860593516682) (lf 119860593516682)) (node (lf 69826438094895) (lf 16778215540) (lf 69826438094895) (lf 69826438094895)) (lf 7895909108658213191704))) (node (node (node (lf 112710479126669) (lf 7600869293167915466782) (lf 112710479126669) (lf 112710479126669)) (node (lf 65425170161715) (lf 141303754096758) (lf 65425170161715) (lf 65425170161715)) (node (lf 119861130453138) (lf 108861047341126) (lf 119861130453138) (lf 119861130453138)) (node (lf 140754468700348) (lf 891797395863027738) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 118759605141657) (lf 9371927866530652176424) (lf 118759605141657) (lf 118759605141657)) (node (lf 9224227824150620029098) (lf 141300800765974) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 765690008958222350) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375425) (lf 9224281857446180896810) (lf 3375425) (lf 3375425))) (node (node (lf 434221) (lf 9298239972726016966702) (lf 434221) (lf 434221)) (node (lf 2105505) (lf 1157560356110778418) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 11409358890) (lf 14967038111) (lf 14967038111)) (node (lf 7526956208386795044880) (lf 1126010965705261130) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 131403519221931) (lf 8855419050058031251528) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523139655) (lf 11141218342) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991730552880) (lf 945847186716147734) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9297870665461944008728))) (node (node (node (lf 42884040736783) (lf 8043708244528061857822) (lf 42884040736783) (lf 42884040736783)) (node (lf 1107986675685277862) (lf 141296774479886) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 65426781003847) (lf 130851279896686) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056893) (lf 1125984577426194458) (lf 1056893) (lf 1056893))) (node (node (lf 102814874558603) (lf 7822230229749414133804) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091067) (lf 891797393312587802) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 8781559984283183562766) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359055) (lf 9076689894855773044786) (lf 3359055) (lf 3359055))) (node (node (lf 7046897705) (lf 7896107283534492270646) (lf 7046897705) (lf 7046897705)) (node (lf 117661570236615) (lf 1157540566511796298) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105567) (lf 115462009143366) (lf 2105567) (lf 2105567)) (lf 6198817656675055681552)) (node (node (lf 8781505959233624260750) (lf 9298122896727891165262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 108861046964246) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528440148023) (lf 1071954575231434774) (lf 66528440148023) (lf 66528440148023)) (lf 9372026936926361485336)))) (node (node (node (node (lf 11342585991) (lf 9371783744745506291740) (lf 11342585991) (lf 11342585991)) (node (lf 31889461510195) (lf 9150666044325327929434) (lf 31889461510195) (lf 31889461510195)) (node (lf 5436465169) (lf 945847190608822310) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315055288) (lf 1126030756914511894) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7600842271574514024582) (lf 9150368779262130241576) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9150418326558640242840) (lf 11946434610) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901719) (lf 801718802353143822) (lf 8120901719) (lf 8120901719)) (node (lf 3473689) (lf 909818391979180070) (lf 3473689) (lf 3473689))) (node (node (lf 990895282853224602) (lf 9150503889449974857772) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292335) (lf 1157540564095877158) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 16778215446) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 9076870038840868192306) (lf 3482023) (lf 3482023))) (node (node (lf 7315234859) (lf 9371864826031473524794) (lf 7315234859) (lf 7315234859)) (node (lf 49483258363979) (lf 17247862888) (lf 49483258363979) (lf 49483258363979)) (node (lf 68727060930637) (lf 884840) (lf 68727060930637) (lf 68727060930637)) (lf 9371864802941729341456))) (node (node (node (lf 13624254603) (lf 9150359766565317345310) (lf 13624254603) (lf 13624254603)) (node (lf 103366442524850) (lf 9395511318) (lf 103366442524850) (lf 103366442524850)) (node (lf 50033618231379) (lf 891810592150044722) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555311210682) (lf 9076563780872066908186) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 115460667555987) (lf 9371846801737359360040) (lf 115460667555987) (lf 115460667555987)) (node (lf 138001394393259) (lf 950305) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 9224065669270903930894) (lf 14564270233) (lf 14564270233)) (node (lf 3522857) (lf 7748524317148222898218) (lf 3522857) (lf 3522857))) (node (node (lf 1318945) (lf 7600959373956556062766) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 141298653560874) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 111061815083046) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 1107994367904088134) (lf 3383707) (lf 3383707))) (node (node (lf 34637770743847) (lf 9372026955618059157562) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249124504285802504266) (lf 137447141703713) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69276682272814) (lf 801725399422943254) (lf 69276682272814) (lf 69276682272814)) (lf 9371648634557661675544))) (node (node (node (lf 918820095555379338) (lf 9150395795362336374814) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424633159703) (lf 9530515470) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531274456747122770) (lf 111060070498378) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 115457138711704186634616894) (lf 945840591123136538) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738724379) (lf 9298275998224501112872) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 17247830038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 7748434229762512535566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3506497) (lf 945849388021465130) (lf 3506497) (lf 3506497))) (node (node (lf 3087335463) (lf 8043618184630142189620) (lf 3087335463) (lf 3087335463)) (node (lf 1745097) (lf 945864778902454305) (lf 1745097) (lf 1745097)) (node (lf 778333) (lf 135251339690026) (lf 778333) (lf 778333)) (node (lf 8855121781696298680336) (lf 1108000964973854802) (lf 8855121781696298680336) (lf 8855121781696298680336))) (node (node (lf 131403384971431) (lf 9372081006510169096264) (lf 131403384971431) (lf 131403384971431)) (node (lf 43435743043599) (lf 13557137482) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731607728) (lf 91267250044950) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7527046284777389129752))) (node (node (node (lf 113809185431687) (lf 8043744273325080887326) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655833) (lf 1157555955648282638) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 84671925010446) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105597) (lf 765703203903062054) (lf 2105597) (lf 2105597))) (node (node (lf 120409073901723) (lf 9150395803058917769260) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 945844442769276954) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 945833994053369870) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391829) (lf 909824988512075826) (lf 3391829) (lf 3391829))) (node (node (lf 101166882300070) (lf 9371864823832450269238) (lf 101166882300070) (lf 101166882300070)) (node (lf 117661570228358) (lf 1071967769371164705) (lf 117661570228358) (lf 117661570228358)) (node (lf 2105565) (lf 13288505414) (lf 2105565) (lf 2105565)) (lf 6862900443329807499280)) (node (node (lf 7583703085) (lf 9371927887421373104206) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491851) (lf 130851279847446) (lf 131406606491851) (lf 131406606491851)) (node (lf 65978684325942) (lf 108858631045142) (lf 65978684325942) (lf 65978684325942)) (lf 6420178592157042720796)))) (node (node (node (node (lf 11342651537) (lf 6346436652957855711262) (lf 11342651537) (lf 11342651537)) (node (lf 102816619602099) (lf 9372063002007264231514) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 91268861296678) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979451) (lf 747682207518474266) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10035389090458612408334) (lf 8855256902879259574312) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 67624193450027) (lf 17248600134) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385241) (lf 78072305074190) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 945847188461338662) (lf 3391773) (lf 3391773))) (node (node (lf 17044242358287) (lf 9298086849239174463532) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 141298385092646) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 108861986488346) (lf 16980353243) (lf 16980353243)) (node (lf 3408249) (lf 909835983628353606) (lf 3408249) (lf 3408249))) (node (node (lf 103915460059277) (lf 9150512904345811009594) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410416455883) (lf 141304022384744) (lf 120410416455883) (lf 120410416455883)) (node (lf 68177238007884) (lf 16778215528) (lf 68177238007884) (lf 68177238007884)) (lf 5829873772398985314328))) (node (node (node (lf 11476885643) (lf 7600842271570151194654) (lf 11476885643) (lf 11476885643)) (node (lf 12617949362) (lf 141298653823018) (lf 12617949362) (lf 12617949362)) (node (lf 120410953392339) (lf 97865930997810) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658419772) (lf 7748434236359582302234) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 47832447049751) (lf 9150512894450206359592) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 17248993398) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398278171) (lf 7748380186566983991310) (lf 51133398278171) (lf 51133398278171)) (node (lf 3375413) (lf 9076689890457726533674) (lf 3375413) (lf 3375413))) (node (node (lf 270353) (lf 8043708253324154880046) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 1157562554597195818) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 130853024677926) (lf 6375989279) (lf 6375989279)) (node (lf 3539327) (lf 111057923014730) (lf 3539327) (lf 3539327))) (node (node (lf 61026049810447) (lf 8043708267617806041160) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082829) (lf 78074720993294) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654084812974) (lf 1071941381091704854) (lf 139654084812974) (lf 139654084812974)) (lf 6641539518842936737816))) (node (node (node (lf 1171471) (lf 7822257243650597011486) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 1157516373229092878) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804051) (lf 1126010966913269834) (lf 14832804051) (lf 14832804051)) (node (lf 140204578824415) (lf 9076743924857162055706) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 49481915793435) (lf 7600842279266732589100) (lf 49481915793435) (lf 49481915793435)) (node (lf 8389107771) (lf 141303753916438) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 891790798524825614) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408201) (lf 1107978974741233706) (lf 3408201) (lf 3408201))) (node (node (lf 100617059360903) (lf 9298239976024551850036) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 108858899480609) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056861) (lf 115460666966066) (lf 1056861) (lf 1056861)) (node (lf 5829873768000938803216) (lf 1126035154961088620) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 105015105872015) (lf 9298239989218691383372) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 15973056622) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528305913909) (lf 909820588183601174) (lf 66528305913909) (lf 66528305913909)) (lf 7379481339386699038744))) (node (node (node (lf 96217938911371) (lf 9371927861033094037534) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639529) (lf 1157562552718147598) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 108861181181966) (lf 122609976631495) (lf 122609976631495)) (node (lf 3449251) (lf 7748434242956652068902) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263826) (lf 7600896322462261133356) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4228341815) (lf 1071941381091762202) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 10334978070) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359067) (lf 9224281861844227407922) (lf 3359067) (lf 3359067))) (node (node (lf 3087368235) (lf 8043744286519220420662) (lf 3087368235) (lf 3087368235)) (node (lf 12101532535098593321030) (lf 1157560357721391178) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1777825) (lf 13556842570) (lf 1777825) (lf 1777825)) (lf 7895918111459421437968)) (node (node (lf 11879702701) (lf 9372062995410194464846) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 801725405462937626) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654621749462) (lf 1126008766681628694) (lf 139654621749462) (lf 139654621749462)) (lf 7822131141761518780444))))))
set_option maxRecDepth 524288 in
private def p29538 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a34343867f0d8a1c8430685e9022e0344058901701da08dc136899713ba256437482df042a188415741078cea19e44f1867713ca19ec4f089190b322e5c2c38589137a22e40118107103240d433d867513c21e5c20f867713ca24642cc8a2905ca07dc33580591316028401a803700661a2c4ba867d0e5618fa81fc6770cea094c5dd903d8c660b2c0444991964209ac4c7c2530dd1262e33c867513c619dc4f2834906861774120895892ef1a7c39686928e2b1a0438a49758c3619d433b89e50aee15bc1a1833b05a613fc4cb862113b925561a68343035600d40d14107820e06442cc805d14911b8e38b86e29147003c00347eb86920d0c12046e98cea19e44c7867713220d241a188a30dd11ade34286b68dd319d433c898f206e1fac140867b13161ba44ba85870942107433586118c221c9434086e30709228e2ee824112a91e3e2ed8ba48dd319d433d898b0cf2263c81f8589114619dc4c8903d004a008c3f5878f027a107c1aa89770a2a165c050868b0cfa1ba41dd50418082001a81fc6750cee264433d898b172e165c1aa8976a07b07ec0fe88a300461e3a81dc4d316dd40e638f872d0e551a6e342869aa06f15f41a78349019d40d62bb834f0686046a819c0b3000d40c61a1833b01120b42807c2c9201d40be0b588d4a05b2cdc5d081bb164140ae5b583d5176540a601c8104a04f19dc33a863109ea0222812c25102b5408e05990218072001a80fc6750aa2161280ec50d0a621a9280dc3310c1e3fb436946a58d4a04327fec56f0cea3ff280cc33b0ade04ca80bc0ef01d6001a80ac1850345404e0198058a023050c08b500f816208b2806c00503193f9e2b38fe708b5402e2b38fbf1fc61c12804c14301da045a30cc6790c3104060a182ed061e0d4207fc101000a03fa2ecc67b085e1762803c56f0ae20d42802c67b0bb11b463688330a00711c41b050018b9216d27ffc4230b0a0e242024ffd8b7e102a7fdc2511a853fe611582689fef3f8c34e4ff5854608727f9c4970d493fc634287109fdf05741344fed8cfe1c82352c5670d3e1cb438341098d4a04227f5c3c308093fa60a1852b00a604627f3c7070e5a1bda386c6830e1a159a7f2c56b08093f8e39b87349fc310d405b4fdf83a6063a7eec2bd04c208b23e6c7cf0bba1f327edc30f031d1b0639186c09fb30bc41038350825b050409646d787ae0d8a352c6a506621a0c36b4b0d8a52193a585cb0b161a0d427ebc30f05993f5600980069fa7090c7e8c1ad02cd3f3e1168f7785320382548c2431eed2a3e5478a9106a13f3618882d29f970504189812c9f9311c41b24fc78902113a7e2c2c7031d3f0e32e86049f830e541dc465b8cda14f432d4fbf8cda196a7dec331021a1b447ddc72d0d3d1b5633985cf06621c5438b86d49f7319bc33985a09f6f0ec41cc46fb8e6e1bea7dac1b902fd3eb601b83c300ad3dde14c822c940302d45ec48ad8cf619dc33a8a010b5627ea455c5770ade02d405884fc914b16041a7834d00a202ba446c67b0cf222b44528587115502260a9867b0cee19d42bb856f069a0cec4468f770c6218cc16385bd0b7e0794041808907f613ec7d3c0b5000d3e960dc81829f1b0f341ce48998cf619e444c4f7782a63e84446867b0cee19d41a1833b0b7e18c431984bb05320b340ee8f771f3a2bb45318ac91f17047c0704f77969e19dc33a863305323e927b5c3d70739262633d86790b1616344c448998b161634507488f88de0d9a446c6770cea18c44478fa7111a12ec0a9867b0cee19d41a68349068618cc0bb8f6b058e2d2c11c8b4d168e2d242e4816b11323eac4694f6b85323dac5cc8f6d16693dae14c8f7706860cec1668153069a079c14c834902ee19ec33c86751ef22ce459d8f6b0b923e343038fad167a3e2c44c488d82a619ec33b8675069a0d241a18b8d168a18cc163817703462e1c5c58b3302d6065c2e4888c92f716bc2d5897a9f67118c21e4fb188de10f27d7c1690b213eb62ef843a9f57178421d4fa9837605fa7d3c6790cee19d43198299043a090c12986011f4b3e6c5da4f698386056a447c1530cee19d427886330532223c1638fa11ed208741298f9e9f4705ac0ac4f6982a63e845a58b4309763e8c5a18b4b1ed20e741e683dd06ee00445314fa3897615f42b78445091a0e741ee8a6300760e741ee8f8f14c53e8633c867506920cec13486009f3f094456f4f9d84a608727cdc23304353e6605180091f2f00c40484f958bde27fa7c8c0311f1d223e1a1833b059a02d414c888f1f223db47b54f9382d62dc27c8cf6d06920d340a981770676079c33d86750b0215bc59b8b350b92235444a81c30b5e28fc53088bd0062100c7c7c011000d3e3633d86790cea236446885ab112d3e2e10f8600911f2ce419d8153069a079c33c86750b0215bc1a7888f0c023e1c12181310806056c0dc8a77149a00c40518092911f2e8459c81530cf20d341a48343175e068c0bb8bad1732065c303816b111d3e26121815a9f0f19e433a84810bfd3e16150821c9f0700c405180909f0302d41164f7f84ae05627bec0311ef700240034f79832e06027bbcb371eda2e827bac031000d3dce24385fe9ee30f541b34f6f8cf619d40eb85be9edb06ec0c14f6b82d62cd27b4cb4b16862d047b3c3d507393d9613286009ec710740fd858b0b9d) (q (ReplayFast.packedGroup 6 0x9401187f10f3a0a04252841f13791aa605986948d33144c34c41fb817219dc33a81fb03fa236c011879c813b07f420f809c8d3f19e433a85fe8a1314247e04611883a161c25086108d2713cc1d6468980661a1e05880068d0b0e2c01642af855e206c40b80d910110abe157886b01aa26c233fcb030b922bea33ec6770cea18ca28cc5190cfa0a941538b2a8cfb2cfc1508b508cd70364584460d8d0a1ac228ccae716120a8c5764459871600aa173c0b90cf219d44dd858911610abe06b80d310fd0aa61538180847719ec33a85bc817b2c7c5ce8253168d02e633d86750aee0d3c1a180bd0172046c40e40b98cea19ec11d8a05206e1fbc33b8a250a320b9c05c86791446129415440b98cf619d42be856f069e0d2419d80d10262221406980d5136e02e450d423b847619dc33a867b144a0b9c28c8679144619ac2bb856f069e0cec2ed849d055e0344098888501aa286c27f84fb0c3610d4320872f0cfe1be422c42af8cea19e433d8a230cee289417385190afa0d3c1a482af0a6f1274154c13b05020aa211dc23b01a219ec33a8536847719ec33a856f069e0cec09888850476286c06a8537a06e1fbc33a86790cf6288c14084a50cee289417385190a1704ec154c10b0d3e19f434980cc84772a1433a867b067615bc1a78131110a0d0c06989b70552142c50285370c360b4c021823a8a1719d433d833b0ade0d3c098888501a626dc2be8349017302e4157c0cf0fdd08ee2858006817319d433d833b0ade08ec1a78131110a19dc5128679144619ac2be8577094a0a0405d80b914221ba421f848909fa17a430d860d0bba258410f82ae8c1b0b9c28c864120721832154c6750cf60cec2b7823b069e04c444280d3136e0d0c15482d109e202da29bc6770cea19ec51282e70a3219e4511866b0bb61274320872f0cfe1be422d42a98cf619d42be834f0692089437480cf0551142e33a867b067615bc11d834f0262221408f8009017a28ba154c0b90fdd08ee05e8a38846f002408b41218086001a08bc03b000d02f633b86750cf6289433c8a23206e1fbc09e84a50502048415481210cea19ec11b8885017a40dc3f7813d0aee0d3c1a1811701a200cc80b823b000e26dc39480ed06061a1c50d86a90a6e048a11dc6770cea19ec512867914461a244b085dd05c602f43358033202e001c4db80ed1436142c3108640824308ec33d8675206e1fbc11b88850176284409080bd0afa15bc45b8489016a001c0188033150a047c52c4689855e19d433d8237110a02f481b87ef0d122354003822112a22b7246ac6750cf608dc4428031006629e4582811f15b91a2609082af116e19d433d8237110a02f481b87ef0cee289433c8a230afa15dc1a783430bb6281423080b5000e00cc08b881d11aa034c06a89b71436087c21f86e90d12284246acafb0c0e2c1a45bc6790cea3d9234cc13d12b11a56019800685cb1c8c34a4237846e02f411d80070ade0d3c19d80b1026108ee33b86750cf6289433c8a2306920d0c11d82e48553207428c869912ee032211bc34f006222da090c6750cf640dc3f781210552235405e80070cee289433c8a2305ca19ec33a856f069e0d241a1833b046e088405886e9026202e4442495181721ba2172c2e512c1235633b86750cf628942bb856f06860cec01a8031006600dc52f808905a613fc53f89b70c42286a154c121017a19d433d90370fde15bc1a783490676017c09a88850172047c374826911aa001c01a803315ce0aa457248d581622a12346c177004d0aa633d8675069a0cec02f81b903ca2542090c6750cf62b141a6834915ae05dc81740bd8cea19ec34690370fde002433a86790cf6288c14084a50cd615bc1a7834d06920cec006800b0032005c09a8691110a2b5c5378b1f017a02e4090811f0bd21ba457d860f04d21c7434386c50552079459a81b912a10aa610986770cea19ec5128179058a26dc16f82a88d1b002c1a6868d0f370d240bb47218cf619d42c08ffd0b851a3633a867b0f3623540fc90370fde000c000867914460a04252813d0cee2894335857d0aee15bc1a7834906860cec004800d001600bc09a8885132e0284346867f0d2a1c8406580bd017602e42f48a110dd2183424382690bb61774502896106a610fc10f8057020a045a4cbc6750cf616044cb49bd827a033405086950e461a3205ec67b0cea15f42b78349067612341388a11017a1ba24cbc56f082e106c4fe8feb020d264601e88a2931719ec33a81e30b7d1cae5ae8b7107aa2e6234cc2e702191a0e341813d0d320332348c67b0cea1a442c3872a8d2319ec33a869113a51a3e4ba87048d031a0434749758e6e1aa24acc0cd12ee0432443c67b0cee19d4443859711092556152821c92332b645a48349067609b45d388b984aa1ba245bc033203120664aa80068fdb2d845c5846f174d1e5e5a48ba706920cec4c8472b8b1a2352348c589116d1a2e5a78f9f164d1a2605c85ef15bd18fe1a4833b04d90b962ee8abc855f0d241a1823683ef1a1434841078cf219d44f1867b13c2041c45c8589155d041e33c867513c619ec4f08107069a0d240bb800b03ee26f42c38aae83ef0d0c1a681ab12aa19d4003898b034605e433c89e30cee279433d89e10cd615dc1a783490676008c012879700ae1fb409f81fd083e028425282810d12) (ReplayFast.packedGroup 6 0xd2419d848d04e2113c225822d09760a641a79019128e0d5c3cd8879160e3e2c56f48798ade15f42468a8510f11e6e1a6879a90f319dc5ae8b9f15f62b5c5cd8b97023e11d431e8878928f0d2419d827114be251c537485d8cf219d42be856f1ee63dbc33a867b0b7a0f342df81ad069e077480c88c710ba288a43bc243139921762be856f090a15dc27e893b10ba2e445dd8adf160e047c43b4a2394ce29ac4478a7a918f19dc33a8a2690bb24ec1a4833b04e215f42b7848710ba231c502485d95e62b2c511811f10b9231e512815a913b0d2419d82710aee15bc27e89a917762e7c463889c92cb0cec1a4826b0cf215f42b7868b091a1ba44b285eb12d53e56006800692fb19e433a897d1f2a1ba24bec5eb0be225f27b2cb650b922d825acc99308ea172456c49c38016001a4e0c6070bed22ce33d88b3138616342c489c0938719ec33c89f90b16270a542c6910afa15bc1a4833b091a09c45428898965713cc1d74aed8cee19d4564c4f10c612a162f8889a94bb13dc044487789a221da453c88d0d2216a44534a298cf619e433b8675133227ac4f889ed13de22ec2c4861f173d25e64bc89f0918b23145d74a1f8b562eba4cfc9d514f22eca449c679112522ce33d8679116522d645a8b3c913b19ec33c889c918313dc31848a7911a19e433b88c10c3e229c2c4899e94372dac50f8bba927329745934897a07e2d4244aca2914362d92449c8951272225c2c3889294f319dc33a85770ade27c44f789ab0c3e13f4162899894bb2c4c2378b16916b2ccc2378b2e913319e444c88b494b318f40fd4a2987ba0f845aa4a27858e18ca512c257111e2b4a511cb1304ae2b2a50fc46f1729231e594825715c523165b2846f1719226633c88c51132231a50dc3d716f1272e5ae888f170d22d646289cb0b1222d250cc6530dd21a4458f825715ad27164e2903b15f1271626884cd15e9233e33c86750172287c2c488ce92ff2e345d78b230afa15bc1a4833b04e212244bf8ada930f15dc2b784ff016613e24b3c96713ae19dc37489670c3e261a4dfc67b0cee02e450c861f135926c625d843c918323042c589c491971a445798b6b16ca19e42c085770ade13fc2018b5509a6232c2d489b1137d285e31e862893d327340c749e18b56056a4d5c6770cea27bc4f8861d13d126a633b867513c2275c4d5861d1351284626789e892ff095c239897e9417090411449fd93fa40ac5c14a05911e2c5a4fecbbb111e2e524fbc6530c5527d6269839c93c319dc33a89e11349273e268843c919719ec33c89cf142e163446548958cf619e444a498586760d24135867717662c8c5d78b4b171a094c23786e9130a187421e497b86760d24135868b175e25ec593494f86760d241358b6516d62d9c589894f168126ce0ad8b2693272ebc23a8ada927724ec4d98b669277264c49d497b8cf625ea4a1c9ff1286278e2d589f893ab19ec33a89e3127925ee0ad897b0dd127360d6815a939319e433a80b9142a161c4e6497992f217b44f649b396b211cc565499388de11d456948c58cf623124c7c1ad030525ce5b8872b0739227e1e681ad0b851a2e44f8ac50d160954587488d8d2219ec33c896d0c3e22344d9858d132525b633d86790cee25b249dcb9108e22b7a462c8c51132272246cc56f0afa123453f8a7714de29ec5338a5d0ca611d446446918cf219d405c869111b2162c4ea49398b12162c49d4895929a22542c6893892e311d41b3494f8ca6263a45cc8b91739232633c8675017228542c488c892932eec5b5867b0afa15bc2468ae308ea09544c048a18486087244dc67b0cf2226c4c489710b1225ca44fc68b04a6095c564489b8cf619e444f88a10b0e226a4a3ca6714f619ec33c857d0ade2974246825708ea260c4c0858902b122764c0889d0b12260a4a2cb7f16aa19d42be856f159e123423a8948917f24d430f894e917b19dc33a8947128a18741ce48b3917a22fc2c388b291b319e433a869111b1250632985b6926f19ec33c89431282161c49b49f388ea2b5a45ccb9915ae2d1c32988b893cb15bc2be848d0cf619d45d98bbb16d640ac571847513c727c42d589ea817b0d2419d826b017a1ba2463c587118d2786505861f14192776129815a93b7118c1b3496d9442234c2c689d092cf19dc37489670c3a25b24ebc6230c4207ea4e9c4bb073926f602b80e3011926ee4cd89f70c3e27d24d1cba107aa2d824d0c2a70305266e33b86751336268c30e89a091c30de41b148df91c216a446f49b78c3a241a495c9010c3e24aa421c5af0b5a02e23c6cb03054e2eca032c0650f02019c3c6406580c60194421483f8cf619d443a88710b5620fa4d8c58713e5244e083867b0cee27642d489130b32276a2bfc13b04fa033208dc57f0ae60bcc08d4997841202ba4bbc5470cd12586082844f0a9e04d24acc2fb0c992546214851d0b09173e33985ce91b7051409a48d5886202ba325c5250c9522c60a1811a910b02d4227481d850e1fc21e5c5690ada0f2a347c4a90a96108c2c241278272104403385670d1e049a16ec13b05ba035c08540c9893202ec0644643827e145c08645118cde14442f08642903708cc6ad4817806e0ea23f8c4ad019d1fbe1e5835a8e5f07540c74729806a001a358cf8708c107ee33b86750cf2289c05c8aaf0b0e16244eb88db03f6))) (q (q (ReplayFast.packedGroup 6 0x18c3c848ab808621742c0856f165618fc205489990ba18fc53b889513260d9a44bc0bd112e15f42b7848d016a112c021885d0d222c8c2c0856f1146102c1ac83aa912f02f405a885d0c3615f42bb856f0e5608b4246844f089613fc01f899310ba2e643488b23031e0d5c0ae88988e5702d42be85770ade0b1427f897a817b24ec3958897017a22ac021857d0ade121442e85811292063c0ea840b0756251433a89f107c229bc1aa89c89293010c2b7885d0b020a6431f840b075e12ec31589458ca629ec46cc3e106cd18fe31f88d6817b1a445938653017922ae44b857d0ade121430d869110ba16042bb840309f222ac49d858110ba15bc20189ab112a210c1ea8a6916fe07543298944915715dc2b7861b09f215f42428939162a0f544d548978e561a4442e8b23171a231444b8349067609b4021885d0b0215bc46b840b113b26c41d74897971a232c5bc472b92761cac44b889d008615f42b784850c3621742c089491352063c45581d5045a102c0ae8a7907c223624a4c0430c3621742c085770ade0b1427e83af08160754007818b02ce089440c48d783aa003c0b3489d8afa15bc242885d0b02100c49d889c91930b14116489d8aee15bc30d84f90cea26ac4d483d5058a2dfc4e286531419225e2be856f090a1a441a68349163e2c9c49c865302ee2322395c57d0ade121442e8b99175e2314395879b8c0e2eb2395c61b0cf219dc33a85770ade284c50a861f0c3a269c50482c509f91a4633b86750d221cac81e8b6a8e571cac34889670cf219d430082430bfe118c42e88b917651cae348815310ba0d2419d872b04d61e6c8138bb316a2225c37489e112911e6e39588d70f3521de01f82cb031d1e6e395869110ba19dc33a8bb3130a18ca395c57d0ade12340a9872b016a1a444638bbb0f362e7c225835715091cae34888c702a615f42b783490676121450d88770e5609c411680b10f362272395c0430d22231c5cf81530aee15bc1a68349058a13f41d683550e5521de42e89fc8d23054c43b894f0d223e824bfc21d13ae10f2348c6790cea21dc4a78601048617fc34880430afa15bc24380b510ba2d947b48f7b14cd21de0a988771f4221dc348804312fe28940c7497f90ee1a448188985016613cc4bf496f878606aa43bc6790cea21dc2ff860108c6090c42e896f173222e645c836692df25bc43b498190f20eb24b7c6790cea18041218fa290ef1a44021896f13020a647c08877031d26064b780b512fe12ec0a9885d0afa15bc1a4833b091a09c422583570f3626045cc8a19173926065428bb5142e2e9a4bfc57d0ade25ee246844e92df054c1a4833b16ce15f42b784850d22010c30d857709fa0ebc1d683cd06aa25ec49d896e92f7272c5ce496f82a60d341a4872b82ee2262348c1530e56253c3488fa09197133421e46918cf219d4395894f0c02090c2ff81530afa15bc24380b511961e6c348803f13d1232e2be86790cea1cac4a785ff0ade121c05a885d16ba186c0a98577069a0d2416284ff089a0d5c0bb88ca929f217430d8ad68e57054c3958fa10afa19e433a872b0bfe15bc3008487016a118c121885d06ce22544dd88b99086056a395c96f129e1cac42e896f02a602cc45c472b92de186c2be85770ade121427c8985127626a2348c58110ba15bc201861b0aee13fc3cb844d112a1cac1ab8691137525be0a98f6512fd22e619d834904d616042b784030cf619e42be868b091a25ec45c86e90896194c1ab899312de26042c38982937708dc53b497f90ba054c2bb861b0ade13fc2be848d110a15bc2be848d0aee186c27f8581080619ec33a89c5127625fc4d58a0d0b52281a4cdc16b1409259e04482cb0cf91e5e4cd89d70f2d223605c867b0cee259a348c6910b5222324cec63d17351e5e33b8675137502f605c80bd0b921e5a4b3c99d0c3e27ea4a7c15310ba02244a7833b069209ac2c0856f0806259c5c18bbb205625f41b349678aee02242b784ff02a640c419d834904d61a2c4b34f9f8076025a7b2c34906762d9e16280b1162709c41164ad796ca2d9c5ae8b6b1eca194c05c4a25835a054c56b498590ba40c41658153129e15f42b78485130a235e0a9833b069209ac2be856f090a19ec345893b15ae1ba42d5898090bb235c42e48c18cee19d4460485d9ede2c4c33a867b10ba16f41e68679128f276c2ff48d78cea19ec2df8a2510bb19d433d85bf03ba3dbc4a38b13164e21742c085bd0ade10141e68677168213cc46b863116512d06589893906cd251e33a867b0b7e251c0d68f6f15af1a2c0ad4acb848208aa4a3c6750cf616fc42e82c5035a02c47c4822c90bb21747b78fa1128d28960d6898c940b08cc0a8498d8cf219d47c48600928f160433a867b0b7a15bc2df81dd080a0f347b7898d164e2c4c33b8675128e18c42788a04931b19d433d85bd0b7e3dbc0d6885d079a26324d9c5bd079a0d9a4c6d03101121a2c512898d16ce2dac5a08af3054a25924c6c33b069209ac34586e92062022433c8677136625942f58475131a187c571485d8cea19ec2de85bf035a0f347b7867910ba18042ff824308c628960ad83671625288e0b58156928f2c4c59488d7963e19ec33c8677069a0d2459281771642181c31e8a2111ae162c1b1487986b2113242ec6750cf615bc2df81dd10ba02d44638f6f0afa) (ReplayFast.packedGroup 6 0x27609f809c85bb143416e481d8cee2c3239ac843115902be0a380ae822b050c08a41138286044a08cc143023104d60a081348263050409845d78cf6175a2eac67b0ba9174e33d85d28def19cc7b140cf828a033a327c6770c9d19a633a86688c2f19e430b46158cf21852309c6790c2504be0a0812e8267050409946678cea199a332c6750cc9198e33a86628c9b19dc32646498cee1922323c6770c8d1bbe0a2881c8dbf0bdc7f446dd80860eba369c0bd165d1b160d883988d6717041b785c706f2163a198cb19163a05c419886d304631c8c35941b1876a1b720a6c21d05320a6c14e8219046208cc0d886bf029a11cc6e841b1843a0a6435f84731ba9053614c81ad032e1afc231846d08de119c23986c5029a12ec25e86390ca217d43388cc303621b742d183990b8e0f342e046dd87662a1c36cc3310ace3fc436c414d835a0e6c1ce88a707660f3437b872d029a1b7c1c085930b8e1702362c9491b9506de0db894f1ab91afe2fc843d0ca212ec31c41b7929e358c6af81b70497065c0bf41b7836e06e40cb81810e6a092c0aa81511ac20b6c36e843d0986133c15586cd0d8a1b6c39b873f0d7e08d430385910be619cc32c46dd88da11bc23385ef0b2a164420e83810dba1cdc37786c507ca24f41554735837206b47d1815919b205a40048c3d0062028c048845900560f344708eec8d9f194425d84c30c72196414c873503021cdc0cc86cf0661259e3288638929f094c45d4949880200441bb49458062028c02c493b8c7618da49bc5c70b7d22ee0ac814d0431229e1cd843d08760ed4233845a9133028c046440d999e06ec66044079d1a172474741ef881a15b420341e983d20cdc0f7489582be001a42ec1ad031d1a7e7d9869e8e57089400340bd817a2a7a348c4cd073902f639580bd0cf219d42ff846310ba19dc1a785810ade0cec34888c70cfa18c47d082cb09e204c4201883f113229dc44a8366907f00ec0ea800f012d1a4605e872b0cf219d42ff84630d223e8441f88bb114e236453748a78ade160442e872b017a1a447d088bb081620fc33c86750bfe118c3008343067624ec0218b2b07560b441aa818f02ba229c49b88b29277217444cc89906cd22ee1a1833b0076003c397903305a120fe05e872b0d223e8433c86750c02090c42e85810ade2ecc5a5883f0e5e102c53b88bb00862cac4aa8b0291772de444a821d13ae0e72397c03b0e5d20fe5a5829904391a4639580bd0d2221741a785810ade0d3419d88b7016a2c8c5628237081607b452f813507c220fc08f8ae5115700fc162818e9147010c0c7489788e20d9a3c8c6790cea1804121897e8e5702f431fc6790cea15f42b78f72817b19dc33a872b0c7e2b2431f88970e56010c05e869110ba16042b78343067622ac594463f8e56010c42e88a3075618fc49c8791173a2e1c53783e1111d1e4642e872b0086228c1d583af097618fc49c879107c229ac7d88a7a8f232174395804311460eac45d89390ade15f42428abf00860eac1aa879092730f0c526493787c229fa31fc8970c7e22ee395804311460ebc25d8691127210f458b48a390ba225c2b7858108160f3431f86911681225e3958043017a1a4442e85810afa15bc4638bbb17662e7c5948897016a228c2058a7f07560f841aa848d0f21225e34880bd118e2ca442e8bb30e5616042b78897081629fc1f088ba912f010c446c1d511ae063c11288a28e5702f4348885d0cee19d42c0857d0ade100c44b893b0e5618fc44c894f0c6212ec4a2848d12911e463c8867b0cf222cc446815d13aa24dc2f589e2929f2eec4ed894986920cec1368790928b0e745bf493d899e0e7245dc57d0ade121433d867917762e7c50d879113da27544f5858902ba22ea395c691017a225c2c0885d0ade100c2be88c717762e0c4a2902b016a1cac116848d15c6279423a893d02ba28a24a2c0bd118e2eec49d8691112e160442e856f080615f424289451132286c4cf89490f2205741628a28929315bc2bb84fb0afa12145c18b951436284458449458afa15bc242858110ba100c01d81d51f8a2e0c50d902b133d24ee34880bd112e217433b867517662de44638631097618fc7b58a76912f217433b867516462c54594886187aa1e5e4e986308f2325f433c867512f102f642e85810ade0d0c19d861b017a1e443cb804310c2225c455c8ab05a2063c0c681d508160eac452c34d068625ba44bc7910f2e218402180bd10ba16042be856f016a228c20583ab091a02d41ac844a911b19e433a80b913fe161c4e348618d222c7c59386530172172459047978f221a4442e85810ade100c430888d0c7e22644ed861b0ade22942c0885d08061e4405e869110c2223431f88990f2e261c44b48a58ade15f4246885d0f221a4405e85810ade100c430888d0c360d0c19d82d10c7e2264059889786ce0d2419d826d12fa2dfc1ce84bb089d223634880bd0f22160442e856f0806218430d857d0aee02d4395848d089e13fc01f88a31132223444b88a513e62e72452c5c916b22e9a44cc89507aa29a244bc6770cea27bc4cc861f13e1218633c8675163e2c9c58a865307aa27fc3038b248f2315f42b7848d0d22217459180bd112e2264021861b06860cec45582d1031e07540c6856f0b02102c1d588a5069e04cc53b8b4b16060a944c988611332)) (q (ReplayFast.packedGroup 6 0x8541138d328c6b161422f835a85bf065c0bf81ad03020a6406e83930c361cdc32885f305be182e74e86071d450c1e1ab844685bf06e40db893b19ed06f606e83930c363a844c98f5283670de41ad419582fe06040d6829902ce090c2fc86510b5e16ac305839c829b05a42c940dd829a0b7c0cb817f03020a6431a81bf035a037421e8f71097618dc35f863b048616840b385c9001e337a06ec19702fe271c0058197030205fc0d6816302d2054416d847308ce11bc14c8635037a3ee40d983b507660c1c3528195099e0374093839c832b39345778194860f11bc1834635835a004c0b382430d86118c2fc843d0ca216ac305c4bb0c6a18ec2d045938b92164a22dc25513090b7e22d814c83e3095c063414d83e20b7c0a64515870e0dca203c6510c690b7e21a819702fe06ec1c9861b036e24ec6cc414d85be065c006817f080e05340df8f71001232ea203c46f08e6372a1ecc1bf02fd0b7e0f884068367130c1ec839c832b17240d982df032a06641da860a85bf06f432a85b2836717240c0817f0b42168c18081b30a2a0b7c305c3b30db21c2c30586e30702163a4ddccbb1c36305401c80a3137a3dd2203c9bb138a065c0bf814d138e053421a85e9076210e4228835b06f20e3c1c889c90ba6122c3098e8d080e3a443038a0e93930f541b049c59376065c0bf814d138a271e1cc85ad0b4527161d8843908a2258237ac1970de926ee237897d1a6926ae0dc89a984ae056a4d3c6af0d95267e0dc815a9333114421c49978956185a4c2c233043109666e482a11b6507c62d384350726186c0a681b704b2000c49d8985032e060414c81f104592616006898484b309642d38393086a186c4c9c93b036d25e60dc8fa51522056a49dc16b032e3e8c0a88181048608bc14c822684b324ec2d38393086a186c0db898504b124ee2d38393086a186c0db897d04b3093c12c46f58dea12ec1cd425984b23492359c1971f690c262fb85f30cda0c2435986588deb06042d2829912751b160b481648bcb181c2f24609856608aa094c16702c604a42e6c28504d90b0e15c82c28b9706b40bf42c385860d4225ec3190269116e362800b08b511b61eb897088b7366430d81971f7206040bf81ad060211b425e81670486116a25ec46f08e637e2236c16702c6090c0b4815105b611b422dc5f90bee10e421e86070c12130c25e845b0cb23f8c37a446d88c6119c236837506ee0de41e685950b260e7430585cd0b9612f455986d88d8b1b144bc4331866216f249bc425126d25ee32885c4926f083c80246c58d8a002c0cb897a8d8b065c0bf81ad08c611bc23986c50016059c0b1824302d2206c3038dfa903717d42c88651126d0c1e0b1816902a208bc183881b1aed260e009837692f706040bf8299035a260a4bcc197030205fc14c81ad12f625e44c2824f1c9a260c007836707ae32c24c1c1f102cd25f623186c292f7065c0bf81ad03020a644bd897d0016260a4c2c46f08e637da4c1c16702c6090c0b48151045e1afc183846f1dd925f614c897d048608540b0897f82d205424becd7108de1afa4bdc19702fe06b40c0829912f3004c39b81670ca2090c2fc84630d8925de127839d12df118c2f74967899e3e341b9496187160d6a4acc1e302c5238617c864e916b0ec4364c45106b51b1600986c387160dd2360c30b024d1ace386873c8bdf0f341bb4331879a0e62183c2c9036302c4115416f87160034014414d829a05bc74181b1049e388412cc2c9201e07c612186be836311cc6e9416f829a065c362824302fe06047dc81ad060e05bc1278259036207c211ac58b0b4506c614c81ad0c361cdc0d886510be507c6742900f1c4506c612786070c1608d4305815103e210f426181b0846b0b6c15586c90d8208d212cce81201e387a0b7c46f08ce11cc23685ef1a7634d46ea84630d660f34198839d0732054425e83b302de2a1c38686c304b11b160cb814d03020a6469d86c50d7d1cde31c85c50d9f12ec7c646c588de34d469f846d08e6119c231819702fe060418081ad1f72186c198815103e205bc0d886b30bea1b141e683270d9e0e720d8c1b10b120b7c2d04331853208bc6e4822b000602c41bb8db3079a24f2127c4cf087905360a68d3c848f0f5c1b3414d832e05fc0a68247049e065c0d681811f720a6410a829b02a207c41988737087a12ec26189670be606c67dc85890c1206c42d1473788de119c23685ef1a7e34d4362c4630d660f34362414d832e05340bf472d81662582352c13b0d49042609d81088e4704ec80e46118ce2184234cc49f0d3114de28985368e2f01045954711817a22d22bfc49f0afd032609e80c88e1f0a2c7ec46db850a3fba307c6710c1d042e09d810a821b04ec08646578cda195a32cc66d0cb1026e09f809a814304fc05040cd827a0332065c13d0195190633786408d9b1b6c36646bd8db61af2353c6db0d4d1c0e38787028de31c3c37846e58e1e1b92357c70f0d5d1bae38b86ea8d731c5c35c46fd8e461bf237cc7230df11b8639186e08e031cb438046c78e5a1b1a37fc7370dfd159e38885668e171c2c2b347098e12159a383c7070acd1c163828566824704e409141258272049204fc13f013d236e2a788da91ab19d44bb464b8cee192a456c67712b1229e0a389968fe3051c46a4511828a1fc2171c2e30a21) (ReplayFast.packedGroup 6 0x22a44eb861d136a26e42c488ae915319dc4df89af0b12233430f88a8935f19e433b8a1d0c3e26ba543c34d067607ac0f3800f02c9281e5038b38950b19ec33a834d0676079c0f283fb0b7919f61a1833b0cfa23041664a79823e01ba533c67b0cea0fcc2de4a29869a0cec008801303d928960e18156943700341ba4a1981f21a52509c18310860e7245fc67b0cee22fa508c0b12041250e471867b0cf219d44a14a0f8376056a506c9d7030128261cf84f8940f2cfc3298b3c92a72e7c3298b9c91bf19ec33a88de929b1c5439d48e3908619ec33c8675129a16a44a948df93fe237c47149ff908619ec33a891d0b5624824fec00b02c5224e4498843116527ce2ee8bac93e3002401549ef800202bc106802c93db0bb408c49eb8a3613fa4f4c03d000d2796009816683d307a40f58013040205924f1c5c90b4527863038590938f06b40bd89c693ab0de41ba49d38376055a4e5c3dd139306fc093c12702fd271e45081669377118c442497d89ea25de059844e92770bc40ff8350913318e4319851f1275203657c8af706a1165630385948e6f181c2f1460b885640122e3c4b3019d16d66f4846988e607c2206c46f06c90d86212837284b303cc0034195899e25da093c3990b3616d206ec12701ba065c0bf81bb037e06540018259001a101c0058d3484b309641b0800f19ba1c8c64e43618c1609660098011197d06562e38127032e05fc4e383b1037e06ec0d68181032a0d8400280b3016a09640cb817f037e06b42f4816302ce11a4142826d063231fc44c8bd484b30964206872387aa25c2206c9bb054239ea1b0c19702fe060414c8361037e11a463f8f7517a9101e1ea839d0976113c2318f7086c3065c0df81bb035a05e41b085c90b4218ec20683d5073a16c425d8406881b32ec60a8f83079a274c31b436198323dd420641958b8e049c0ca8273871609cc2208374832b065c0bf81bf037606b4391819508c60d841bb472384e6117c22e8bcf18f22a2c544873707da3e0a2e3c127032e05fc0dd80dd0b8e182c2348d6e8c173a2c1ea89711b9d171e093819702fe06fc0dd80dd12fa32fc60b8e9d0b920e2c051860b1f5e00aa234c3d5073a12ec0cb817f138e0ecc1d881ad03020a647dc85a7072617a40ca816308d205a40a8836305b60de4391835b0c6e18e4292864f05f6171c17c880c92fb25f40ca49bd889a112c23c89c490370fac28a4737938a161423f844e824f049c0058737032e206c093818102fe0a640d6816302d2054411789111aca28146d349938c6e18cc18d88d492f718e431882ef0c9d24ee17a864e8bdf17bc1ce46f58dea015a39bc1270016049c40d81970bd206040bf8299035a058c0b3873702d20a143308151045e09b4488c0b50455206e09380dd1035243e1e68fb69037363c0cb817f035a36446c586070016058c0b381690486206a139c38b06e60f341cc83b106b509be139833504dd23f61298f849117015c0ff86f585ee068a367c25504391afe14c863888db09547c243618d9e113a183c1ad12f50c0604c8458836f02c40984127824e06dc180819702fe06e40048c85032e05fc0dc8fa31276095c1298c968603003400180091a6a31e416fc3d71ed60d9c0dec4bb08c6113a0dbc127001a065c06e817f0726186c0de81b7037224ec0048cf6837b3a2c0048cbf08da373a093c1bd032e05e42f482df06c206040bf8fb905320c0418386bf097613741cd839d07620ed44c9845d087e110c6ba861307a61bd41ab81268deb17a437a86330c9e0ccc19f833d05ea0be40bb822b111609ac0aa88fc824f17a41af847508d2049c4de86330c9e0be448785eb122126f646a8333066e0c840d1883093270d6c1bc8d7506ca11d468846f58bd2194431688d50be617e41998335066e0c6c0aa8253034605dc11681511122177478a46bf832e05fc0dc85e9032e05fc0d6818105320e4c37a86390c6e0ec42e386bf08be193c19982fb05f219a42a68555089e001404b805b17911afe223854d06b612a424645c78aa219a420183330aea193a183c19702fe060414c86f50762409c0d6830709760e741e685c10b8e0d6c22e8993200a0d2c4e245c78bb210bc1a5839113890c1e31c86370c7616842e386510c6e06b42f485c1079a0c1c35f84630bf2090c0aa825306ce054411782271ab51afe223845f08ba1afa183c307095226f21b0c3611a7d271626e84e90b0926f631c83070a9a1232361c45f08990d860de82df032e1bd41d8817f035a06041b0835b08be1174361845d08be12ec274839d079a08ec2e089930b0a0d2c8024993886617440158029052205da361c2990c6e1afe327833f067a05dc067802c86c3065c0c0817f035a0a641b0823b0b8217142e385d9085e197c2d0834b0c7618dc26e83910b090d861bc83cd073a12ec183846306c234d216fc1bd032e03740bf81ad0726186c69c81b7037224ec67b8c611e52028c7cb83cd12e2382a0dec6c305be06f423f81970bd2060414c838b06e60f341cc839d076212ec1ad845f0c721a9631b864f066619a232ac2571f450b7e361897d05be18d61c5837285bf10041f5854b06d20f3416f8479032e060414c817f07320e741d884bb0c7218dc33a86510c7616842fc85f30c6a06e412b8253193e24ec64b46358caa162458d86348cab090c14c8151045e)))) (q (q (q (ReplayFast.packedGroup 6 0x251c583467f8e4208ec1a783a515da0cec083834305a6146405a8f810cd60f3433c867516d6251c0af856f0b0208ec2d3840b0d16001a335c33b06923e1c7ea82708b5719ec33b834d068626d44ca859d0346240a1a7caed0676041c1a1872105a602e433d86770aee16ac1a780b50a3240444da89ad1026187406a8b088b572bb419d810706861c8416980b902be169c11d867b069a3e1c1fa8a0703d60b440df88bf126a19ac4a5434f889a057c2d3823b0b0215bc205803d06b20eb2157c23b0ade0cec15785ab0cfe1b7c083815f04760f34576867b0cee15f42b783430676220c396804109e602cc082834f10f6113c16783f50c3a123445b8b6b15c62cfc59481bb0d251cb633d867711060d0c19d82d31612187c432467f855e057c2d3867f0e4313cc059887906d916ae083823b0ade0cec2d586df826a04c404390228b5702e40fd85990cea0d341a185aa855f041c33a856f069a0d0c19d80d102620abc05c81fb0b3216ae0d1883a855f2bb419d810706860344169856f0262057c2d3823b079a19ec33b834d055e16ac44188650a32187c45c8b6b15c61a4c0bd81a310691a4e33d884506ce2a1423a88b7177516ae2d585c9173e268459a42af95da0cec08380d10ade04c40af85a704760f3433d834d1f0e0fd450381eb05a206fc3498844820f057c11d83cd15da19ec33c856f067602f47c383f5026a0b441a7872115c62eec584811f020e1a4c44085ed0bd6031a083caed02be02f47c3823b07ea0b443908ae3069e2c2408f8bab0ade0cec09a8675017207ec4438599020e20ec1cf86df120a0aba390c23b017a0fd41a78aed02be3e1c1688043079a1c845d38ad915fa194c08f8919016a01bc0e1800700162c82390c23b017a0fd41a78aed02be3e1c168856f067604d433a87210ca602e40fd85970b3218f40838add160a0e7c08f887f1076275c482886a8e4308ec05e83f5069e2bb40af8f8705a215bc19d8135079a19ec33b8adf160e047c5da863d03f6220c349c5ab00dd0d3e1a7836c85a329cc53f8a7b0ca602e42e48a6e82bf08ec0af878d0e4208ec34983a505a20db41a683430e59057e390823b0d260e94168836d069a0d0c0af872d834615dc1a1901100b5057e0af869309760b441b680bd14ce2b6c7c58b0282bf017c168836d15da0a640af80bd13e6228c5338a2917662c0c1528b4b016a20620afc29904761a4c1d282d106da2bb433d858106920cec28c8a59016a3e04138800702be004c7fe472184761a4c1d284bb05a20db4576834306761cb402f886905a629341f98721150a229428c80b5112a3e02452ca391f1628f2434c72d0d2612ec168836d017a299c56d8b03023e3ddc1a68343035627ca396c23b0e5a1e3605e8a6707ea29da396c2d106da08ec576872d07f628ba396cb390f1a2422349c2d106da08ec57686790cea15f42b7834d06860cec1d68005007a00dc021844f034e0b4c34983f30e4212340d68a850c0229640ae8183115d1a4e2b7833b02622b6c5818a77023e287a1b6c0410d250b4611d839f05a202cc43c434f8b0208ec1cf80b3089e0e8433d86790cea0d3c2be856f067604d439680fd202e0db405e848d1ffa18040af8a8485a308ec1cf8aed0cf619dc33a85810ade0d0c19d813105a202f416988a514b227e402f8ffd035a060c59f8ae7158e047c4344a598cf619d428c88b7150a16fc3c68b3893f3229416889390cf219d43008243017a08ec1fd8721150a22dc10e8a62914b0b442b7823b073e15f42468359088d0b462b7833b026208ec1d0839f15da0d0c53383f515b62c0c53b811f114a287c16982d1031602d44fc4a1f976619dc33a89f316721e34434c86310d21874435490586860cec16880b5089e0db440c423b95da0d0c19d8717120a0b4c16880430756229405e80b50476062c4fcca29000d241638b823b15da0d341a48343126606ac48289f38086063245cc6790cea0d341a4834306762ce428c8f81048627cc7c385ff116e1b4c23188b9161527ce4b28b3692d300dc0034965967e281c52c8b3a92133de45d04905943a2414483c241122124161a1834d03460cec169867b0cf219dc33a83490a3208e447f89091206241448388e70b5227ca499c03707860eaa374c1a300a91a2e0018aed017a19ec33a857d0ade0d241a1833b001e2a14138848d0b7e113c27982d31f021a2c28c89650dd225a450f893293b327644f3c3d51086092c36949d98b4e0e4c2c0856f0806172405e867b0cf219dc1a6834313f627e42ed89e7200206b40d188df06b216744ec4a8b88de10e2471c8b716fe25c4567489b80260dd22fbc5810ade004c1ba837308c610244e0824311ad05562c0856f069a0d241a1833b0b92238c44d840900220dd4800859108c606b40b485f702c6055458a80dd1615292612a85f6947f2eac0cb8b3e943b29240cb8a3e941b16042b78f6f03aa10224dfcfe30cad26e60068372935f00441b9460d8c1a159a4a1c009204517ce32985f29137226c4a148e3879a226c471489f941a19ec33a817f113e0e72466c2a30305116600684588f2f19dc33a8796915f2cd41738b3e913728a41b9436b801e4082135c349067609ac1b5868b113522a63038b7e85cf22a417389d7119d224600185770686405c80845898cf619dc4488589125d22a633d86790cee) (ReplayFast.packedGroup 6 0x16042b7834d06762dd408380bd0806268c59b81990f2e2eac45e8a8703ce090c4a08ba7116e3fd45a44199966e06b40df902d14e6003c0b14107956a06645d3823b020e2eaa11dcab503322e9c06f8b750aee15bc30d865304760abc16884f9119e2e5a168c199174e037c5ba82af13ee0a6432983490686241c48c42af897613342698b8b12ee2bf211dcab503322e9c06f8b750ca6118c2fc8243047613342698b8b15fa02cc56c891904ae08b41628b21150e004c0b1423b974e194c23185f9048627dc14c843d17163e0448c419981be2dd433c86750bfe3e1c2318b8b0332232c5d54199971619dc33a82d0820f037c5ba86770cea18c431984bb0532284c59b88c716921b3c56c40df820e02f453380df1569041e083834d0686068a083c1070cf619d40cc823b14ce16f436983cd0c7e1c441b3423b8332037c59c8ba10cf619e433b834906862eb411d82af1766231c5a582390466258c4ae859911ed0abe06f8bad03322ce45d0863d12720d3a11dc0df175a2e640cc8b39017a010c0c58a29031a041c2bb856f0c0e2ebc11d8a4d078614641d6423b8cee19d411d86308333037c1868a6703322ebc157879b17310abe1868a6701be2e842e586790cf624b433b82af1261066618685cb01be299c5d0867b0cf219dc0cc8931125a0abe2cb8939122d06661868a6701be2e640cc830d14ce037c24285cb175a10e433b834d06920d0c2ed85df0b1223e415781768b97037c53381a6890b0c3453380df08c6066433a86790bfe2ebc2398ada861b0c3433d867501be2d942df81ad04962d82186c1070c7e037c33d86750b9616fc5d08107061a15f42b78485118a069c4918597122a19e4492867b12462e641aa85871215172e083863f0b9617c40cb87ec8be3037c33d8675021a26cc5d0430d81be041c33d8675061a18a42f885be8c5318fc33b857d0ade121446289268be30c342e5458f832e2e5a186c1790cf619d42bb8343061a16fc5428a1d006e0f0c1d6805b00164024003430d81be069e0cb8ba08333041c06f8b8d14ce19d433d8b8b017a2ccc08ec5bf021b06b412540df820e047406f8199034e066408e8107021a17245c3410d81be0664083810d032204742cf83b1069e065c5994199823a037c0868191061a06642e4859f07620d3c2c78a1d006e0eb425d869e869f010c1a7458f823a0c340cc85c901be167c1d880b90ca604340c8861b0b4e041c2bb856f032e259452780bd008606340c583ad1452146650c84fc869f06341d68299097618a2186c0df023a06642e480b90ca618f45da85c90172187434f42af916e08e20ccc0df023a041c33c8675173618f40cc8653173a17fc300846304861e445a388b70c7e2c7c7b4815b14de0fd439a410d81be04740cc8107023a037c0868b870b9216840d3c63d171d043608681a701be047434f861d0b49069e06f86750cf204342ff8463076226c430d8677069a0d0c19d83ad008200dc02182d3034e24ac4eb89b6821b037c08e810d055e194c5da863d173a17242d042af8172165c0fd410d821a194c0ccc0b903f617244ce410d93c62e7206fc11d0cee19d406f86310332043401b8a50821b0eb41d88a3f0219066606f8043075a19d433b863107862942086c9e3173d037e1a78519055e12ec08e81070cee19d42bb856f09fa18cc52e88c701be2ccc58b8299020e060c0d681bf14d600f4007872b02cd037e14c80df05323de433d86790cee2cec59a85c90c0e02e45108fab12ba27842c7843d043e17c44c440df960e2cf45da8b9d0b9202e407080df08760604186854108aa066432b8ff70219146615784bb023a041c33b86750aee15bc1a1833b069e13f43198a5d05320b3405e8519043a086c121866b17222c5c5c38b8f002605942e4816913c119ae33d86790cee10f421d866b0b9202e42f88bb51f56177c510466b97362e747d585f103f514665878b4f168a2d1c5a68013087a1724303846313aa163a1a7c2af0976041c4608b95177610f42398ae2855f12ec08386790cea17fc231823b087a2e5211dc6790cea18042ff84630976041c33b857d0ade0cec3198a5d11820a6424381310476231c45b8a8515ca2b147c58a5f07ea00f40088096847715bc19d8131069a0d241a1867d04d208ec157843d14d63e2c40642af87ea20fa11dc43d15a5047656c8107171619e433a857d0ade08ec1578afd023a12245d388c11756194c0fd8a150f1e10e208ec2af15fa01040838b8b047619e433a86011182090c5d5811d0f222d2208ec5a7116e2c84063843d02b6047425d902d01620b1408242af820e2e2c11d86770cea0abc5d582d1936218c2157c9cf171508ee33c867508c611cc2ff8ba682bf11cc21e41078cea15bc1a1833b15da08ec0af8107055e2cdc56c8bab0e4204c41698afd054e0d3c7c383f5174e0b44329811f10d50d3e1578ad90e422bf40838b3715da2eac153815f0b4e08ec1e68b61174a3e6c4b8818316922e9c45b902c855f1c840af834f0b920abc0838aed06860cec1698519173e2bec2e48b9b068619dc2bb863d142e035480888148b5706fc0c1451995da0cec083834305a6057c2d388b9069e17245cf82a715f50d3e157815f020e169c11d83cd15da19e433a8343067602e439082d3069e0e941cf85ab0a3222e405a8f810cd619fc32982a715e6)) (q (ReplayFast.packedGroup 6 0x1474291844c867701bc4b780c68113022449d4331811226f2186c08913890b0e04482c2860302244a842e781121a3a16bc0890e1d0406044810085ab02247ff42d181121612167c08906a109fe15182a71a3908fe16a833305ad08f611f833d047909ae0cb8a04847706b4800423989761b72112c451087507ee1128fd6834f1fd441980d7105d066621f84fa82fb028c01441558596063208ec10b01f3027434086a281bf0a04252860f0b9e1c5439240bd873a0f347d983768173094410c40898cf619e433b86750aee15bc1a4833b01be02e42de85bf079a06b405e80890c6603e45bf8601023a10047c38a6909f204d4567815516623dbc134817d14f22bd20bec03f016204120aac0bd01be19d433b80890c662e0c07c8b7f023a02e433d85bd080219e430082430b7e0d3419d817903ca22dc7fa8b42823b037c05e80f916fe19ec33a80b90b7e06b42de85810ade10144c5898d162903e606f80bd017219d433d80f91ede2cc408e8b7481f3037c05e80b90cea19ec2df81ad162a03e44ee8b4281f3037c05e8b15017219d433d8677011218cc5c185bf035a15dc2b780f909f2055c0b482e716e103e606f80bd162a02e433a867b0b7e02240d68f891f01022606f80bd01f202245988675053219ec05c898f0b7d03e606f80bd16ea02e433c8677069a0d0c19d8b8316e22df431e80f91ede2cc416781a3032e22dc454893081f3037c05e867b0cea02e42df81ad162a3e4c0ab40bd81f202f433a86770c662e7c05e867b0cea02e42df81551ede2ca40d68a2281f302f433d8675017216fc0aa8f6f035a02245948a23173d02260bc82cb011102f607c8155017202f433a867b0b7a19e42be857702fa17fc7c38369020d05f607c817d017205547b7834d069205dc33d86750b7e077405e81ad0b7a0f340cc8a6f00da003418041998c3602e40aa8f6f017a28d433a867b0b7a037c1a4833b05ce261c0cc8b1304d505f651a8155006a02f433d8675017216fc0c2805b11223e5207cc3b101f1055633d8675017216f41e68fb70cea19ec05c85bd079a1e5c56186750cf602e42de83cd02fa27d451a815515fa065c44f419981be15dc2b789870d2a13fa0bec34906860d3419d8a8e82ab0d0c1a681a30cf619d405c85bf0b7a037c2c0857d0aee15bc19d901300fa0794202800b07161aa4083c46106b5022633a86770c660a6431884bb01720d341a48343067602240838ae71616262c5308f8b158d041e33a86770c6202243198299097619ec05c85bf1ede07745728a5f1f162b1207cc6750cf60cc405cc10701720d542bb834d0686008c0aa81a301f2287402e901320210556083838b0179041e0838343069a068c05e800d02f9041e05c834d0692041c0aa8176820f037c0838b3116ea2de40cb8199034e0ec44f18b70834f037c0838945148906662c0856f069a0cec20481eb11bd05f60be81aa820f02e41a6834902ee03e40c88155020e069c59c4107817203e41a6834902ee06440aa8107143a002c0be8ab113b22aba0bec0df0b0215f42b783491372102405180cf0051055606f85810ade02f44dc8409141a00ec0c54107974a065c59d40f9956a2af405c816902a22ac455785c90b2217742d040b9820e02e455a85c9155d02e605c819902fa0d7433d86790cee19d451089fb11a609fc07c85e90bfe0da44e8896d0942183c39286e303f605544ef41fb88320dfa07cc58101be15bc33b867b017206644fd840902fa2ad41c5801103f619dc33a896d06ea291c4a98f7501f218c20aac67b0cee0d541ac896d05a2280a05cc17d020e037c55a867b0cf208ec05c8b7116fa18f45c1823916fe181c4688f9307162c542fb8154847319d433b86310976037c33c85ff1f0e118c21e8b6e817308ec05c819902fa2ad411c830d0f2e2ee2186c6530c3a2ed47c3869f171d08e655a810702fa066411d82390c7a1e5c800800d035a19ec33c857d0aee058c594816b11a227842ed8bbb0d62230a11cc0df0cf619dc33a834906862e6c31e8b9f0c660c3459a88c705962d1c11c808904662c7c4ad8013141a058a186c6750cee18cc14c86310976284a11dc199020e037c55a86770cea17242cb8b71173618f45cf863109760e5a0ccc3cd02fa0664008863483332ad411d83dd079a05f40cc8a6e81f3037c33b86750aee15bc222898709f603e431942d18cee19e433d8a211736177c3f5895e855f3fb4384423b81be0f340be8ab516e206661c583731452224a0bec10701be2ad433b8675033218cc14c823b10860abc0cb817c855f02f459883d50da508ee1a1834d017a068c06f85810ade100c0838ab50cf619dc11d891f13f61724157423b86860d3405e81a301be16042b78403020e2ad411d859d12260d5445982af8b1e2cd211dc6750cee066431884bb06860d3405e81a301be16042b78403020e2ad433d891d0b9225ca0ccc343069a02f40d180df0b0215bc2018107156a19dc33a833b03322d545988b83032e237c0f3823b123e2484471861f059e23fa11dc10701be02f40cc8b31032e2e0c1a1834d03462ad411d863d16f908ee33d8677047506660838ab513ce066211dc1fb0b5224ba0ccc343069a02f40d180df0b0215bc2018107156a06644ff8735147e167431e891306aa22cc5cd4199817a041c55a812720022cd2083c0df156a) (ReplayFast.packedGroup 6 0xaa482c19f1209291e2b48573090d015602a80590a564042522c19d031928fe2a289ea947b118c4c14a3986f2118c44d4223800a088a1dfc037077e0b441f383aa946b0aec1168317031d28be15882f1031928a61f883be9443050c0a38054943f096c0b04a1d84ca0582111c23d0006088c0cc818d05e2090250cc23d04820b1c1418f8092cb02d411e4957862e0222429c003000a27640eb895902ce063c408c30f059d0efe1df8964901f059c2e68162890b00dc1df83ab084e12123fcc30f143103663038a4881ab035406c87f901ae214a06cc0d910210356407895701aa212a50dc2cd1fae286618889e4942b0bb48084a1388f221fc2254a0d85423e6a2c0c3af118216024ffc2cf04be27fa503c65d0c61280e00589ff82ea05924fdc549025d27e66568cb507aa32aa4f3c00b0d5127861ea89f493af275c6454973806a25ca4efc51f0c8d27660eb8692938b02d44e249d7846631f24eac65d0c0127460eb8162938b099411449bd87e60ebc3cd83aa937306ec51149b7816a08a24dac2a71ed912162428058936706ec66649b18a36148c1d64661806e0fa41df83aa864719841608322935b0d9c44ec3cd1139269e1638910934713c42b78585075d267628d82d0906700d47e18973106615f24cac4bb1109263611980b883630b140d8498b85463e6a4c4c21d130f056c4bbc29910b908e61e6823892e7067c15b496f879a06b42e2496d88e2273a4b2c3c505a1258e152821a92bf19fc1d7495d8ad613f24acc19d039e062a4a9c51f11c1246609e8918855f04f415748d18826234213ac2db04e91e4602187908cfb0e1c33e46798cf22792083c421020d249e0fa8926916f001445b450988221422491c4a51245238e00788e292a30a1c06746b18d621c921bfc54306fd177601d85dc8b9700ec2e5494b83ae1712342c00d0d091b6e18b86da8c5f0c5431749478632234a467c2f7119d231625888c6912b00ec4624887807a2252190c321110d177e01f85de82ab00fc0aa493f816a112a1a4c295069122b629688ac927700a449cc291019d24de21380ae926b010c1d641078aea15ec2118106926300cc1e1892f9f5a03b41d64503866e0d1413445018a0615a4280492d8942161c307492b83ea173a493c5ad0b9d2496100831702ba0792317c62f0a8e199a491c2810c1d248631183050cad204606988108f3300dc1d64061828e0504437879900c224fa3cec3fb075d1e5632985f88f271e4c310861d0f291e4e3c986230f39247e266839a86970d2c02e49198502129480d42af8ce20a0425282af0c1d0d2e0a3814306820d2c0d181ab006a015a149c2650cba180448f8229000605941498918923f099448ec65d0c023f0c36fc28f0dbd2466132865d0c021b7c7e14917850609c248ac87f05a11ba61a583410286051c374491383fe06aa485c52120210e5e2908396921302c42a9813106660cd418c8313120f090411349058562403411547fb827604fc09c875f00421fea47fc543090d23e609e813908e2030a471c1d502c5237e07488db8a420462469c54f0261234624a85390acd233e029878e918f0a3c30c48c583ba063a461c37508460dda460c3ad08420eba45fc8db095a0cd406748bd8716286a0ecc1d9039a0b3a45cc0b104560a0c11648b781d6016a2c2c4210686113c2c2844c84c70af41318f80902b0b0440a863891670c0c15689a7024922be0a3814300ad22a632e85bc914b00341bb489f88e210f244ac147028200441fa808e8bbf02c42ef468d868e051c1a581450d192066213881883330a2c1418164812b146c2a181988127024c0008094912714844584891804e00b421888a683530ba47c041a5834a0cfc0d4448f805a009c254843105a1107e0fe841f0b9d122e247856b0915221e2aa8134910302d44408fcb0459220605a83190cea04cc2a4844e90ff12bc253837490f7004c28084ff0a8a11fc1bb48798c0a180423e861890d315a42ba84088c970bd43254865807a0fd41d543618bb20d848024845801e2562421c3fb075520fe23884388ba710942e9483b850e059241ac3210aaa04ca419c289059d20be25a85fe9033080c03e80ae902b0c7c18a88a290270c5c18788a2901b0bbc0c647f58aa20c6c33247ed8b7a1fae2e2820520091e6e1b983770cff150c33f45e78c7a179a3cbc03f03191e464f9818b06220804167478f8a5622c23c6c4a709191cd631e86268e5b004c1b94725801e078c0b3471180860eaa387c42108111b7e25586188da7154433346d18a8a152c22746b18076075433dc00f0cf61cba34fc4f1089d1a4e0c782eb03151a3e0e5820f0416058c000818a8d17075c0c5467f89520c0233cc0130cf10ade15b818c8cf3058c33c818e8cfb0f041c482d08cf7058c33cc18b061e0a142f84677831e17c40c54675863219ae2a781348c7f0f741ce4629862604d22fbc5530aaa17122f8c20705d60b3a2e5c00f0b95177e0a08143058a03ea2eec1470282172e0ea808c8b1f10bc2e945898a9e04ba2c2c4a70b03152c168457d8cba17fa2bbc5bf0b8a24dc0b1456f89e20eb207bc3130a9203dc09845198062028c4a2848580ae0e5e17b901086ff129c21f848886a30a4c30c427585fe09d4368434d8a9a0d321a7c0950122153c18c803902610d3618d85fd0cc90d2625c86188687))) (q (q (ReplayFast.packedGroup 6 0xa64121818d031e06440d68a05144605a40b6c1651a01030e68980b982da02e40e280c3032507166d18931141a3542061c16d018602e4498897f0a0e321a0b6c16d0172064e69e898d1b4505b60b680b91b46365c6a8823308e2030c0018f9b0872086417f829b08aa114c121824511f210f444b816702ca130c1e781ad02d205fc0c986d90ce619c42c8416d817205b44c48d3c82db11c40618f71048e25fc52a84fd1911030e2218d81017305b40e282330432090c05c80c301a22a7c11a86831a62000c0b2816902a2064463d8bd114f6243c4a24235838a05b414e80c301a23e6c14c82330432090c05c8003000a06340c78191035a281411a816902ca00140c781ad179e31e453d8895079a400469f40c382da0714119829d0432090c05c800301860934135816902ca0df669c80b31a3109361be81c502da0a740618233043202e412686838486000c11a81ad02ce34c21bec1c502da0a740618f9b053208cc10c80b9000a05e40c781ad046a093656f80b3113908d61eb8247033702fc03740c384660864122824d1f3611c47e4843d112e091c1be84cd09860e5411a819703360ab445986cb0d06030a11ac23514090a7614e8853153e353a429c1c5046602e456d8d3b10a611c414e816d0006353c7b8843d099a32146cc8d9f03c603742bb865d1b39214e0b6869387ae400c1cc883f06f222d214ec9891a760a7456d816d131224bc283c003000a0f5c08f839900d601bc1d88099035a062c0c7869302ce058c10381ab050a040402b429d931234ec238816d12fe3dc441f8451053a295427e8cfc853b0f5c8018a7f073105b60e282330886141c4298197141a3e6c10c8ad3053a0a6c1228471087223e4135843d1f723f2444b845508a605b4299837b0db1214e2218d4b0a0e07144c68233088634dc221822310a625fc221835d154613f40f78d830cde17241f0895a90a734dc4bf8c808a0f110c6bf41c5838a065c28380b3150a34aa283c8531b36141c6c848af93f63f2c19086388cdf1a3c2ea41c59b36214c2838a591aaa364455c8abb156e22bc6a080b307ae3dac123839909fa34ac4fa89710982132c23583b31b4e1c142e49001038a26fc2d8450788e2141c339866f0b3e10f41ca889690a7110c6c244fd90a613f2283c471087223e421e8fc9112e14cc283837d06f63f9a572c3d712792b6e69280b31b152b4e6be80b31a4124c66c680b31a4d227667f8a5915b5110e44e844315a624c42218ae515ce02cc5068bcc95cf22742218bd895cb110c5f049319262110c5e54931926222742218ad395a602d45e94ae38aa604c2569ca01187524c65728443000a2f844c68bd112622b4c5718bdc93b70f344ed4ae588862f6a571c3e11f3625dc8004adf9a9a320c4bf8d3895bb2afc05a8d1c95b731dc68d897f1a312b6632e863895af0554165887709ee244c17c863695a72f445e784fd17bd2b3e10689369593078c2bb4ac7804e1fc401644fd8006001427e47338e061cca562c20b20092276221889d179516ce2e485b2958719740eb8576956b08cc6aa4931977a25fc5e7492f9a7625fc64248af991625fc6a044fd83ae27640c58163040e06aa221c3c3115e13f4059844289fb24c427e8931125e2ad45068d90956b36441e187991a4613dc4c58d94925f24c455a84fd957e24cc1e184fd079a24bc04c8d0b023e01aa55fcd5f0162348a55ec213016d2ad6498893307861e642a284fd00be0d74083840b115e35344298d0b131234e227ec35d09f92ace23a8255018d2ac60dc9024931309440028988955f13dc1d74871823e21c24bfc003000a25fa54fc197150924c61e1893094b305ac52c48538006214c0eb8a9182ce0a140b1489d88e2001444e8896951f09440634a878cba16fa542c2a1030129be25d843a914322840b24a5984a20562527c2a30301097e12f816684ef030c0638277019925fe2ee867b83aa19ec46b4931800a0eac1e6879909760d8c1bc86c9087524be002892f00b2015c17b8a4e89fb13f44bf80a3126124be002892e92ff242427e80b313ae000c002893312620f0c08381470f32151407684e305a2016c1c8819106b612cc4bf802c89fb296463f84fd078622bc2218c82915f00144574485854a3e6a221c3c30f32139c26d8443090a0b44528c39106b513f6002843514b224cc1e183cd020e1e642a2840b14a20d6c4d88461096213f4253857d111e3232528c3cd14a129661e180a3000a1e64537851892132964058890914f529fe1d881b294f7023c2b4856b0a320d5449cc0a3000624e253bc2c70319298e199833703460152484c90914c602c405a8003000a028c0468a77111610841aa817d00560a441008177019e078c2b5840294ef000c00280a3011a07740838a73080614642b58355127305f449c802a9117028c002888b128929ce2b485750805298e49980b1078629cc531879894e71e641fc80a3016202d4002839f09fa29be2908056903b207431b4a6b84060b3a047c003000a023a534c1ad1f311fae32e87eb1151299e04c8058935b11c44d64a6389c21462047c0a31f32023c18e813094c307747cc4a59816a320c63f80b114b2320463b8c7514bf11c41274a5d83ae059a52cc93307861e6425d83cd016a320c21d845106b629461bc836318fd293e80880530a421e62526c0cf096e) (ReplayFast.packedGroup 6 0x13408088110f762c8e14287bf164305243dc45998b322ea258eca8d04be04fc09c813d0e8604ec3cf818d05ee2c2258cc3171fb5097e12f8a8c8e5f058c13445db8406062a12fc287026e176c18c89510ad604d40988b1900762c6c397825f058a09b258dc269058a22ac115808903192c6618c8135036e19ec13445db850e171c2ed421188660842403c0b308951ffe14381150c2315cc06745db827e04e458d8237163a0004021803f006a176c1bc80210ff61df4089811505e60bb417d85210eea1ddc31b87870f0217843108bb68bb704ec09f81390bb615d408a875f085a0d6a2edc32b027604e43ff835b0fde0d2458c852b0a5208443fd8805100e200c2ed86108fff04ec09f81390efa1ffc0578b1f867e044a58ec6ef1636112c09f8139000e003400e801b002a0d243bf87790f0a1dbc2c68ad596b62b542388b8496371bbc14380030172033c25b837515312c6609d813f02721d7c003852b007e0452517c2f7059e081c5174b1781ce0bb47eb4a2f8412009a3e6c13d02721f343df47b585e622c230ec13d02761ec43da861d0f6d0c2e185812490230a0c4084957850629dc4ab8fc4920b00d4517890487ff00ec1ff8006962b146c2a382d0962732bc67584d319f5073e0ed81ce961f010c15d8fde961b02d42264aaf93622aba585c2650c09245e7c089171221241e1998335062e241a4aec51b12ba1182584c209009a06aa571c08d15c60242583c0b102592c1629581189607154c03d812e8d0f00fc3434211842202ba57ec2bb058e1992102c317040a0b3a57dc57d08d63f0a557c4a70b01291628d84a70a860b424fdc1b9037e3a82043c08702091b0629f86c0877f00cc1df425f8076097a4f8c03313f5256601a8a44924f1054493490f806a25620bec00902f9214e020890e8d63010455745dd8d62003c2ee44ef814627c2271c01113d10efe1df84ef10a50efe42984e3077d045e007811695f3003c7ba4af7806a270a524c8d711c61cbc12f830f0b99073e0e782ce82b709440ad495b8cba245431c895b0c65219610783608e230d342bb425f801e07542ee825f10c9082e02181dd07f6062c2e087110416182a0adc21d1492056a33dc00f0bba00ec33d486591c607540ef867687eb00dc4e14267807a0fd4008886483bf099c0ef8166818304e409e80c0847308e421e4af588e23dc2579c3d512792bb623789ce95cf194c3124adf8a9a198a4c3c9871f392b6e129899e8677047c19d4abb80060652507c251141d1bee37d8476957315343334ab79c3a02c473f4aad89a22aa615389f694c7298c6994aa598fa02c463b4aa19a4a02c46b04a97854a1b3a549cd95016634ba53fcd4d0166346a53dcd93016634b2534c4811c1921961b9886506ed13f627e85fe94c702c468c4887910e3592530c1bb1351257e0eb8678910f02c46944865910e0fd44af8864949306b414c88a2945335ac0588d2e93ff351c0588d1a93f70ad40cf8186938f0c5433449bf854a3e7205bc481016d26261ee88d292ff0bb4089489d854216aa283c7ed0fd6153424443ff913a141a1f6c3ff07da0b424adc51f09f524ee49d802a925f06e4511491589060ff41bb490f89ee0eb247cc1cb03a627fa14ec003000a0a721d9c003000a2ae41d98c8a87a3000c0028aad07a1234e0e19000811f25242008483011d22ce68f80b11ab522864a4840103c61c94422834f00460dca44ec003112a077420080f31f3d222e1508f6c90a70ebc51483ac871b11f41c683748f370c5c0f246d98c0e11cc524429d90ca0fd4443829c8da7000c450468384a23da22ecc0030bab0a8454289c7030516461528ec084770f3411d45078006001420088951292077404b831311a5110e0018005088513f6301831b0da5130623e8374888726c448a43d1990a0ece43283f5053b1e6c1d7429b8536358a13bcd5d016a35f20b6cd0b016a341205cc0b902da343a05cc16d04ee02e414dc0b51b1909de13b816d06ba02e444b83d712122f7205cc0b91ac509de0b684431b0109162ea858f02ff0844107802a82db05b4122817f016a342a122c16d048a09dc221835d1a12133c7b58909179509de0588cfe848b05b40bfc0b91a0905b60b6817f048a09dc05a835d15522a9c500829b121109de122816d016a110c6be424582fe11c4127817f02da110c1ae8d8515422a945eb8909023e11c421c845508a609dc21e889705ca131c1e8870882ff05b405a80b9157e05b405c8443038a11c4058835d179a091c484416d817200140bf80d1048a358414e84fd17a631f453d80a3079a0ecc2608a6302d90ece63e83b3035a07748008d6489fb05fc265c0d1016d13067db888a88d70a2430c43b38146000c0028f99011a063c2a9831302610a7605c8a97048a05fc549829b823e0f5c7b583990982132c1d9824700d601bc23581f3014207dc2b342458172110c6ae417f817205fc122424d9c8202cc780417f888602e40e2824d032e11c45e98897048e05fc1e68a6918f9093605c84711a8e2f4c44b8f71048e0f346b28a6118f9091655f8235816634720e2cd5d016234820c9c463048d05b60598003000a29ec0518ae30119030e45487eb0ba2176205cc0b91a1e064c06182330172343410c824302da09ac681416d800605a40b5816c8327030c11980b9000600146868f9b0432)) (q (ReplayFast.packedGroup 6 0x6c010801f002a0304377812b02720464176802b109a2144425817b107a206442783710039046600d8021018222c4078c78f0b3100ae176813900560524411402b82f6052409c8825104220a440c8371104e00761af8a4080370304377828700aa04fc09c877f003600743b9802b05da0bec17987770b8e04e409f87750f0e03442b083270efa178407687810c420464399864081db03c40768006823315842ad8621022b10dc26b402b827204fc3bf813711621e3c44982050a4e14b43bd87810f061df422387870b2e0f2a00ec01b018204ac09f8139003a04543bc80250055045645885270f1e06ca00ec2f705da1dc40bd8776803704e409f86ef0efe0a1c02a800d003a006c1a480cf0ef204543b740c18dde0a1c02a813f02720304006801d003600541a480cf0ef21dbc3bf81158f0a12cc2c6880715a9030602a828701820454019812b027e04e408c8007202e02c452687770db605ec3b9411980aa0a1c0608115021e04dc01080a9009e04041678317027204ac14386c90b8e0ada08ac13f02721dc4010804f07c503061438053019e12dc259835a80ab04fc09c80550182045408c80a3055a1dc208cc7ff022b030409e813f02721d0c3dd804d04bd030602a819101820bcc80881130a562512060c19101820154004805f025605e409e813f0272045405189450e860234003852b050e0c5c8088a4d067e1b6c0ae827103ce023c4844115822a15cc4a880c100aa04ac09e813f02721d0c3df80a512fe1f040bd87bd062e206408c81150a4e14ac3e387c3027204f417d87cf0b3a0b8c39886eb022a04e409e87c50aca158429087c9072a0eda08cc139027a1f1409f8743026e077446d8119059e1f0c1d487c90a5a0a241ca87cd16f51666293835a856f217c0bd884084bf0bdc08940c180aa00c412180c1146d015612f8055056e013c010828707c7171c1ad42b78226045419f8575015d015612f87ff027e04e41f1877b009614ac15b877104be0a1c095817900aa2854199833f0eee05ec3b9892503ca002c52643e3827e04e415b877104be04ac0bc83e30eee0c3c17682cd043e1dd450a85270b3205243b74599876200941ad43e3856e0ec402c8001027e04e43b8825f025605e40bd8773124a00ae01584b712a10f2e21b8b88856f097c156c28705ee1844808425f827a04fc09c8743055a0bdc026825f0aea0462156c13f027204f43a1812b02f204dc3dd82ad0f8205ec3de8925062e080c3dc82b7059e0bcc0e342b7827204f43dd8283038d0ab609c813d0f7604fc3a1812b02f20c3c17681fb059a087c3df8113008e001c00b8b2084bf013445341d9825604f409c81d902f61ef20eec04f1609076609581dd027e04e409e8743040607620eec139027a05e417b82ed05e61eec3e087bf02f61ef44928b2083b304ac0bc813d026e04e4492831703ca1ee4167800b0332071e0a487be825704f409f8139151a097c0958043007e00d401d81c703b21d0c0ee8b1f126d077609c813d027e1d0c10887cb00021f140ee89ef0aea10b408c87c305ee1eec2cd8a7116e60f5c1b98b5e83bb04e409e813f0e8608443e580230fe2224419f87bb11b604643e4852b0f860e542cd8b7283b3071c546812b007600d401f8319026607362b48114838f2a34095803b006a00fc021825f027a04ec09f81390f3e1d0418c8835026608443db856d0aa61ecc05789ef0f5616a410185c314ea2ddc1eb838b16c504ae546812b046e04ac0e3825f039a22b418c8a8d0cea04d409e813b0ad215242aa855302061eac36e82cb056a193430e8a7d17020f5c4528b688257071c06881cd115a0c6412f8a8d0ac20c9c192855b027a04ec07980f50f4a1ec40958675026a0c843d785530f6e1eac31182ad0d961b1c381873909b2135c32c865708e60f7452d412b827a04ec07a87b101e61e9409f874100f201ec05280a70256225443b87ab0bae199c3d987b70b52188c5d841c7827604f409f825f039a1d044568319151a159419783250ab60774581812d02621eac02f80790a9215543d187b10dba1edc2d783cb038e1ea435d83950de20f8a0e6c8ad151a07340ec8319025a04c405180790ad227b40c741dd81462c220ecc1cd115a2a3407381d9009a06320ecc319031e080c03c80af0ada04d20e6c8ad151a2c6c0e680e3046d073612f813d027e2a3445683190eb22c94074875516361d1c09b8027050a04c42b685550aa602440ec81cd03ba0bb415b82fb0bae1d6c3c985990ead03a618c80e90a9204c258dca8d115a0c643ac8b1a964b002458dc12d01ce06323acc8ad0632097c546813d026e04fc17b8b1b033a2c9c1678009051204b43ac80e9164a1d5258dc2f7115a0c6412f8a8d026e237c59380030016002409e813f0eaa0c6409b812d164a1d641448b1a964f009c1428a2e964b0c6419383250ab604f409f8675025a0c843a980d101ce1d743a686230bd60ab458ec6570d9b1b3439f4b09863204b2456c13d04be04ec09c879f163a0bb45468b090a5a22b41659010961304f412f813b02721e7c58e82ed164a2c243c787c29613097c58e8139027a04ec3cf82ed027e1d0c5938b090f752c9e12f8b1d027204f43e7813b0f3e0bb409f8743151a04dc0c8859d0316080c080881105121f345d14b25827a04ec09c879f05da04fc3a181370152) (ReplayFast.packedGroup 6 0xcac02a8809063601a449386f70fee169c10181ea80d30c6c14387190e361b9435b838302e20d7c0a988010bfa09c202ac58b027215942b1832f065604f412185a90b9e1c6438d86e50d6e0e0c0b8835f018a267c52d404d8b52173c4a68658803b007402683190aa604d2026c01b002a04ec09f81390ebe1fec00f80ab01521fcc026858b200a200a026c13b002a04e400d813f0ebe007c05487fb025605e402681530f361fdc0dc8a6c809b04ec09c87f30aca158c197832b02e21ad4025c6e507090076025813b0272005400d801d0dde2002025c463114a006c00a813b0272011c3fd87fd06be2994095801b027e005409c813b0ebe007c03481ad037227f458840478036007618c802b0269006e00a813d027604fc09c879f0e820c6400d86750f5e04d4190812d0ada15242a987b10f56007402387a100a21ea440b8395159a012c4528b52809704f409d813f0e820d7c23887a716da00643544047827a005409d81390f3e006c18c812d025619d43d78321026a15b42a9801d006604fc3a080a90f5615243d880d10f6e05e42b083250ab6064402d80470f4607940f5800b1386169c07987a50c46196439c870109ae10dc3d6892506a600b2023c13d027604fc3a081390f3e05ec3d280f3000e270c00680190f4e0d7c53281b91621007609d813d0f561edc09f8741042202bc3d982030b52170c525401b802a04ec09e81390f3e04fc3a080790f4601c4004812b00361e840bd87a50e5604ec09e8015027e1d0409c879f00f21e8c095801b0f4205ec3d28319014a04dc00e82cf05de03dc038800902f2001c0798131047e1554318401d827604f400a813f0e8204e43cf80790f4604ac00d87a102f61e94038800902f20cf400e82591fad007609d813d002a006c3d0813f0e8204e43cf80790f4604ac0bd87a500e20024395401b827604f400a813f0e82028c09581790349005600a831900360074071804a803b006c00a8319026e013414182f3059e00740528046803b04ac0bc8015011e0c64179813705060b3c00e813d027e03940738a2f004e080402a40e7801609a2072c01d002a006c17988df027a04fc3aa812b02f2023c18c813705060b3c19383250ab6084c0728201004e002402340e58e9a01543a48a2f001204d4190812d0aa61d7406887510c4616bc32c86cd0555023e10f8b16809b007409e813f009a023c072874b0e8e05243a240e581de0392047c0e501d60bb4073808f009a007400a812b027a04fc0ae80c100a9039607582ed067e0134047801d0036005418c812b02f204f409f80e9124a0392074c01d00362b1a073c01b002a0c6407480ed01ce3fe2076c0ed011e013400e8015025604f409f82ed01de015403f800681df023c060801481db023c026801d0036005418c812b02f204f409f80eb067e0bb43cd80e580aa02bc2b680e5026503ae00a808f0036044c072c0e5000d03a6047801d003600541a2828501d22b1a073c0e7022503a601380c180e2001a047c04d003a006c00a8319025605e409e813f0016002409a812d0ada039c7fc83450f3602bc02ac7490e8e05ec3a6404d803a006c00a8319025605e409b82f7009a015451780091ff2039c0964055801628ba026c3450341007600d8015011e007402680e701ca0152047c11b12a1015618c828713863fe2026c01500360c64025c1cd0261011e09a85690f69006e00a801b003a0c640238f7d0269011e00d802b8ad6254200ec31901c625442b581308037006c00a8319025605e409e8137027e00740518031004e0a1407480070eaa038c4a381310ea615542a98f9904021b6c0ae82cf020202d413881e705f6023c503879315c22da42388b92803b005400e804700362c240718006803b006c00a8319025605e409e8137027e2c9c0138747050a24943a4817b0e9a039c17681fb020220d40998007041e15242a9804b006e1d5c2e187550ea21d3c2d6839516ed006e00a8319064e0c942ad813d027e002c0048135064204b42b5854901a2039c4a8801b068a02a428182710eaa1d343ae82130bd2188c58e82aa8037005418c8009025a04d42b58951021e039c06885530a9219d4190800b025605e42b083250ab604f409f879b200e0a0c142801b0eaa1d443a6875d0e92188c2d7817b0cb21d1c39c80530e021d3c1ca84d88037003409e804d009e006440b802b00361f843f187e50fce00743ef402b827a1f743ec87db0fae1f5400ec39506be2d4a00dc13d02f61f440a487e8802b04ac0bc813d026e04fc09c8055002a1d0c00d810f009a028c05487bb003a002c3cd87bd02f61f044088017027204f43df8b210f75007609e8015027204fc3a1801b009a1eec0518055202e07643e0401b827e04e409e80150e8601540958179003a00ac3dd801b05da0bcc3e087bf02f61ef45908017124a03b481480b10db5006e0958015027204f40bc801d00561eec09b801b02022044591401b8256005409c813d02f2007401587bb027e1d0c09b87c102f61ef400d8283164500ae17b81a0803b04fc09c813d002a1d0c0958337068a0824101820d0f761ef43dc817b0f82015407780eb027204f400a89c304d2087c0e3401b862e29aa00ac015050e171a00ac0150036008400f813906b6233c40f883106922aac2c68836802b006c01080c1002a0bcc07887b4802b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0c17d880b01a619c409d82d9003e23c405f83e50d3a3eec7f189750dfe04940318789082a23bc24e85370e0e1f4c209802111d1105617c82ef05ea239c18182fb1016034c16b801d11e6153447d83ed8c4619641ee84d8817f0bd417c801f11e20bec4058513017e129c47743e585ea0be417788e705f6202c1e5c0d305b2042a1c1c5110fa5007e17c82ef05ea239c18182fb1016034c338813b067a0cfc24b801f12ea0e0c382841508220f2a1c1c33d05ea0be417d880b05de239c0698303003e1aac37e84970666144c28688ef11e602fc2b584b3095e1f4c47480bb06be11dc2f485eb11f618b433240bf85f20bd417d880b0a1a23cc28280bf0351007e24b867102760494091806301761e243e9801f00422224474858d08260d7c1c186e30e16144c2e388ee817f0be417782f511ce0c0c17d880b01a6150c2a388f111f617ac1f2865b0e7a1abc09180bf017623944a887d287cb0be417a833f0b4e16a42eb88f487c7034c06b882d11e6152409943cb91d60efe30588f4876f10643838fbb02150a5625c82950c2d0ea62fd8996819702ec0654385997e27ec73a434f85d20c440d042d1807e0b421a5c45d03510c1e315830703050d1e19e834520290d0625a842303510ce612a8ffa866309441298d14865b0fac0d4427b89c20eb20d3cd9b0466358209ec2331b5d027e2d3865880f7124409e807b0a62027c2b38673065a240c06b850a813f1a9c34d82dd019a09ec473407b892215ac09e890111e62434494827b0ce6142c06680d101a61a5c34d81a70d022344099891b00be01ec3c581fd013d06764c188c30a8a06a20c3c5490a9e22120bac19d0396061a0b9c17302ea0682197c357003a0dd2195c44b147e113a193ce61054638fa192c3d70d210c86211842f11510c3633084e10351073e11682290ff20ba40d0406180c2073a00ec06100390c060308aae85db01842c042e780c2255a171c06116290b5e0308a4485ab01841df42d180c2257a167c06111f10b0e03083ec856f018422142ad80c2268a144c061106509a603089bc84bf0184247425980c219fa118c0610b0908460308676841301843c8420580c217c2100c0610cf907ee03086788113018404441e780c20cc20eec0610619076603082c2839b018418041c980c20b9a0e3c061203d06de03082d68367018416a41a980c20b420d0c061059d05c644c822a829301841bb85451186112c509899c828f12c430c4145870e0ef41d5800106e5050e01e879c828302bc45385da827f19744ea815d0b7d04de240898280c301845188147027e05140058355005101861a3834106721a34001813704d2018456541378d1a000c0a0822d00c305242ef8143028e28c47d6813700be15c42c1814502de101401a8a210af2061416384ff02e201820a0c68d0006050c5188137029200d454081410342047c54180fd097606a40a2814702de04dc7b58a9a834306a40a1814714623eb409b805f0ae2160c0a2816f080a2a040a08a891536068454a41a98286051c5188fad154506861eb825110b505c60a1814714623eb45518a8309a62b020a4ca310dd2000434641379462295401881370dd104fe0a38143069504e601e8842826f00240a381410b961a32095c2c70459046e1638f80823305ac0a8411387ba24f2087c24305323e0207bc4bb1ed503ce000802881e30a6450b40ef837e2502032c3b1073501860a3814100ca018205ec003017903b600489e881d70c5416940e98ca616c2073c2910a2103962a5848881c7015406740c584ca06a44e240c18a8e2212052c885161a129c2a5848c8123192432784dd0a4a2c32047c03d012d02060b2820102cd01fe33488d50a9a2212034c28d136d015625684b3089500ae30086df16150076253852505a1006e26784cd1ca9005609f813b002a006c143801d0012015418c806904d200ac0478091004a001c3b1807f010200e401e834f0eca2294098876906be15245a98aef110a1dac2678b568123015418c801b050e007403482690056023c0048a4c811f002406040698036015418c801d00120a1c034808f003e01e4397408f80360a1c00e8009149a005400d8055050e04fc09d8319003a002404780070b8e1d9c0ae80910aa604c481180f50dde1dac3b48437154d023e03481530036015418c801d0012017c14380150aca0cbc192855b027604fc03f8081007201c43b0872f0eca251c0988769004a15543b1876d06be16bc1f281c90d7a1bca034c0150036007402a8153001200ac003831900be159419783250ab604ec09f807f010200e40388761128e04c43b487650a921554442876d0b5e072435d86b90de21cec1f28fbf08de11d4568402b863200ac0db4055803a002400d8015027604fc09c875f0ff6007c01080a300aa206409d81390ffa1fcc1b986ef06922004402835f0b1a2d6a02ac13902760054095801b003a00243fd813f0ebe029c00f87f300aa200c052900480ab04ec09c87f7027e1d7c2b28563065e0cac2c5805502e206ec2e7804b80961c6202ac58b0d6a08c437287130706249c3fe8075008f02e4003401d80360054095813b027e04e400e80470ebe1fec00f82110fe6200c2c580550ffa20643fb806904621c4c37b81bf145501a6197832b02e206e451540558b1604fc09c813b0ebe05e42b28563065e) (ReplayFast.packedGroup 6 0x239c18281f8804b00742ba8646803f00742bd833d0c31007617a82f905f6202c19e801d0a2623bc00f814711ed007e17c82ef05ea009447d82fb1016007428688f30a2623bc16b851711d6157c2ab850505b20cfc199801f105a15240d484af09661f4c1df828111d223c42f588e7060a161c49689190e3a07f40fa8fe30f1223747df80790b4e07ac3cb8132804b007417c82f505f6202c286802191e618b44ef401d85f60be417a880b05de239c19e8333004223a4012805d00c623d403e88fb003a06a432285250a3e199c30c88f311ee161c02580cb11d9007617c82f500fa23ec01088e900c623d420e82fb10160bbc16c83330ae6007425584b911e21f4c04f807a803b0be417a801d11de124403e88fb004223a403188f5083a009402e82fb101604ec19988f70b0e02ec38685670e0a1c9c38c86a70dfe032447880cd0cce19942d385e90b9e0ca430740cd85f60be417a880b05de239c30d862d11e6035c08a40c985f60be417a880b05de239c16c8333095a1f4c16e80c90c5a23ca05dc2f905ea0084474806311ea23dc2c3801d00fa23ec01282fb10160bbc47382d9066602ec47884ad0fa603243168124819319941a68d9f0bd2248c113871f1ac23eec152810a81770be417a85730a6223cc04fc62d0c8d007617c82f500fa23ec01088e900c623d420e8025066600742588123096623c447b862d0fa6161c33386650b4e17a406f82af03ea14e446e85bb11d901f6012809f03520be417a802111d2018c47a841d00ba0bec40582ef11ce0b6419980bb11ee161c03e40bb892204ec25588f10a76159c35380bb0215027e02e82f905ea008447482fb10160bbc47382d90a52149428f88eb11de23cc24d809e80fb0be417a802111d21284012805d05f6202c17788e705b201f40d485290a3e23ac04f88f280fb0be417a812d11de0bbc4738305004223a4250806311ea107402e82fb101604ec16c83330ae607e447884ad0fa6033429e854111da20b406488e50bda246449181fd03ea1c7c3c488dd1f7601f4011810a819b0a0409d870905ca03320fcc53b0bd61c3439e86570c36191a096c2f905ea0084474806311ea10740128525003a06a447884b30a7617ac15787d28097169c17c82f5004223a403188f5083a009402e82fb10160bbc47382d9035214a429288eb11de126c04f88fb0b762374025892a824b23bc473880b11e6035c47488f5083a1f4c03d88f1095614dc47b412385f20bd401088e900c623d420e802505f6202c17782d90666007447884b300f61f4a065c8ef0936107409d85330ace1a9c16e40c9928e034429b409f8276035c29a83b680c70cfc802405d85ea0be419f86730259009617a82f905de239c17d880b024a15ac2978569004223a409d82d9067e01744168303004a1cfc03180c90ace104c20e88ed11ea071c2a288fb11e6175c311809e81930bd417c82ef11ce0bec40581250ad615a4474866d11f6071c2a3854d11da03fc478835f06de2bc2031c56b0a5e0be417782f511ce0cf4250849511ee23c430b85430a9a17a447988fb0c46195a012c2d900490176092813b0aaa154c2a788fb11da23c433688d1004b1a9c085402185b20bd417c82ef11ce0bec405802500421e2406481a9024a042c473880b03520494297869d1fc625d437f805d019620b41818063024623b40e481c70a8a23c447d88f30c46195c23984d6819714bc2a485550aa623cc47d88ed060a0fb202ec69d0dfe25d47f186a711ce202c092852f0276032c478805d105a15242aa855311e623ec476866d060a188c32b841709ae119c2b340c985ea0be4010878905f6202c17788e705b20cfc199856b092212d425484b711ee23c43e982810192017c06686970d020274096d00511e90326011810b0d420b9406481351059008e06883e280430bec17c82f510160bbc47382d9066600843e980230ad6124425a88f70502142c05dc0d101a604c4416402385ea0be401087d3004a0bec17782d9067e06a405d87f100be008c444827d11ce202c092850b0216126434e88f112ea032a092c0d301ae20b42a488f2817700940d482f505f200843e982fb10160b6401180a3111209f434c88ef017600cc1a9805a81770be417a82d905f6202c34c88ef05de239c19983e302161a747f189750dfe02ec096882c817714bc17c82ef05ea239c1818123024a02ec478854b082a23b2065c52f11ce153c2a1882d01aa01761818124804b0bec17c82f510160bbc47382d90a521914292851f11e6035c08586a10d463eec1728681004a008440588ef0fa6008c2bf8888804b202c47588e711e6035c477813b00ba1e2420d80250fa62f345f28a33093e1c1c26284c917b20db45eb4025804a02840fc8888803f0be417a80bf003e23b417788e706060bec40580d30a0a1574289850d11de23cc2a282d7035223c425987d301760a0409186ab05ca032a05fc2f905de0bd4473830305f6202c06983330ada15ec05f85170a1a23ac47981cd085a10ac21088e90f1223d4476858700c604943568715083e169c2d488fb0c5a199a05fc40f05f20bbc17a82fb101619c409d833d017e25d43828497094a0e0e1c188f0817f103c2ba88e70606034c338813b024a02fc7dd87070942125c47488f1039210c447680630f1102fe1e588e6803f0be417782f511ce)) (q (ReplayFast.packedGroup 6 0x11f40d44413835212b4057820d04bd103e1fd86b087030e045e942ff832e2f720a4c2ff02910fb6485833d0b8d0f961198d76862307742274133862204cc16643e38df61c1218fc31f062218ca1e5c54d138d0efe31b85470c650ee66fe8e0707ae328a077c3e101dd0ede240836e87530abc27581a885b3271413282d881d7197407543a18a8612342b984fe872f046c17389a6814300fc16288ab014206321cac1c313510e0e6008c4f186e2834613438184662f821a0c48107e20f9c0d4834109620dd4001812486db17242cf435f851a171a1a7c0b1058a0222181c56d0605067e004803101462b8a07cc33d033e03e21a4c2c71f8a0014115431d8c4616da042c03f059621dc0038105010a0c7433543319ac618f46b543299a0e0ca468a432d8ad615cc504432988de342a182c66d20150c0e1fb87ec803f1064287801e860308cc2f142fb9b2208cc6af42f985b208a2172c56d0af6121a16ec3bd03510b6e4db82d9857e3e020a2c3e702890b3e3018601062a2ae215fc08102ce06641a742b5807a0ab2157c44f089a0aae23f845f03510a0600788a084fb0f041de83f1040213040d4405780ae0e5c02c40e586ea03941b940cb806e032a13cc3fd065909d629181a8843f0f3403c420f84a23e120fecfd30305077e00781de83c307842bb831b02cd07e61eb89c883ef12ec50b41f58af63f920f9c00106b60e841b941e58902037a0a4c2db042a09d436382aa8137206410185bb063e026a0a3c545084206a209dc037055904e607184b312a201a2099c333067e0792096c2c7011308ac044822c824b113422584db08f606a2044c283114627cc40980888247087c4c9411d8cba22a43f685d10c15045672580371801042e02182ac821303f4314810281f300fc0c6818b057e0ad40e581a081bf052422740d783ae1c4452e40d389e21132066c00101970f0c1d640c98896136c0e440bf8afa12c457d40bb910a0c0458640a1816208ac45c8088813f00fc80782e70361027610782850341026e333866903d607b44b9807d80160b3a03dc333067e07aa03cc00d0c6901c610180ae80c71514204405d86620ce4680404d8c920be4406404b863e1992012c3370cc9008e22f844706b60da458685750ae615a42268005000602e41d6848d14e610140118d351a0e35dc4c68d5a80471c940f185fd0aed00861878204803f126c7f3401d85f20bd400e80210f12007c477842d086623d4339842706660b6419e82ef11ce0bec405804b0a2615b42078575027600942b387090d4e1be408582dd08ae0344069802311e610d44168071075613ea012c2f905ea00740108789084e23b421888e9086623d417d880b003e23bc289856d081e04ec17788e7067a0b64199853d0a7214cc29f88fb11e223cc416862d07520d34333866511ee23942d385e904f2161c17f892d0daa1c7c0fa8fbb11ba042c03c80228043007c00e82f505f20bec40582ef11ce0cf416c8333004a156401088e90852108c21788eb11da23d4321853d0a7214cc0fe86a311f623c447986810c5a0ea404e834d11ee017c472827900460bfc084402186660b6419e82fb05ea0be417788e7003a007c012880b009623bc289840f009a008c08586a10d463fb437c86eb004223d402e88ed084223ac22b83b909860e7202ec01d0ada0bd417c833d066614f429c85330a7e23ec47888f3105a18b41d486750cca23dc47285e904f224b2010c2d905f60be417a801f05de007419988e7067a009421288ed0a7a14cc01088fa809b0ccc16c833d05f60bd417c82ef11ce007400f80250ab215b42078575101604ec02f804d11da14f429c853311f623c4479862d07520d3433388f711ca169c13c82ff00ba23d421585b90272237427f81f301a2042202ec1fd0b0e1b52026c421084a23ac47a80f90c850096025880b11de144c207813b009a23d4339870b0ace1a04353809d004a042a026c42f08560d6a025c8ef093e124c1c1401f803a0be417a801f11ea10bc474804b0942128c47b83490fa5012e17d82f905ea202c00e801f11ea10ac475851708661e2421288ed085e23a42bd840f0aea0bbc47382d90666012c37686e7070214241af805d11e5012e35381f70216026c012c05f0045007e00e840f05f60be417a880b027619cc01288f30a1a007c214842111d223b4299804b11e212541af87090dc20e02025c2f905de0bd447382fb1016009447982dd05f20bd401288f3003a007c21088ed0a6610a447482fb10161434339857b081e04ec17788e7067a1a747dd8fe30e0e128447b8617075217a449088fa803f0be417782f511ce0bec405802511e6035c286801d081e0b6400f853311da109c3c481fd02161a8c34080a0803f0be417a88eb05de239c17d880b004a23cc06b850d0ce60074207813b05b2007c47b80bf105a012c3c4804d02163fcc478404b85ea0be417788e705f6202c00e840f0af619cc01288f301ae14342ba813b0862109c47488ed09420e5438286ff00961352026c6730276042c08e8fbb00be1c1c45f84a50fa5012e21a8460804b00742bd857505f60be417a880b05de239c00f88f7004a186c31688fb060a0134475851700960176478843f08c10136207842d085210843c488e911da07f42c3853d0099012e24b8673003a103c2ba82fb05f20bd4405813b05de) (ReplayFast.packedGroup 6 0xd540d683d104b20f942208d111b4236ac6d3811f0c7a134443e839f05a9110612c83cd01f2104e8008a791a190f9612c83cd072606b402d8c8720020bf21e8c0d10a022aec6408d891b0a342408f84d110fa18f46c04291852220ea1abc0030536065477b42b984be3c1c2698ef284bf133c2688efe80db018c265835480c719ec031814504b20fc41c588bd057211e403640638cf6000c31a800304be226c461835700c6111a1d9ca77058e089c12d82651326068432288e086ab0ecc1a3800503f606b433d801d154a0d546b143b3868e00140fd81ad0cf600740588aa51a4e0d564439001079a0f7412c81c4868f007455042eb871622f413ec37300a3118c1e6833a803b0bac00e816b04fa263402880051f36055c14c81ad04d6063c681433b887222d41cc430187920d6a175c2eb00390bf605c83d11ae10bae686898d04f90b5e23188bc84fb366c00e8a591a25026e31c89530c6501466d1801d131a343a00ec0b9093a014404d801d1ae5097e1b482b90a961c3a00ec09b0006354431a867b003a368c6cb800304be03440598d0f126212441c588bd0572152c204827d0db2369212fc67b000a07ec0d683cd190e349c07cca791a1d026e00e82130172026c1198ab507ca069c6d3867b13ae03e400281fb035a40046d340f9879a0f7412c8d848137000c12f80d101f20b5c6a78d551a0629fc36c8d570432090c5e8816702ca280c1c584571272110c43c809b06e50b5e001825f016603e4248801d0cf60e2c45e83730572152c20483c1078606a420984ad02dd03e612f80b30172000c6a48d711aee341c6b786d9043235e41218bd502ce03e403e425f8172000c12f8d491aee347c24282191af6090c5ea81670102280c4b9849684bf000c175825f1a9e08641218167047601e212fc01d04be0b5a175c01d04be354c16bc67b05ab0e2c15cc003000a0d6c1b9889b10fe110423089b110d1097e00e80b900060d5412f8d531aea19ec1b9889b0842152c20483c317bd097e00e8213047a02e455e825f057235246b88d1f1a0e19ec33785c918fe047c2428855115e35ea15cc35500060dcc44d84210a9611e40d483c107921c3c33d8bd084bf02e40028d9b1aaa35dc6958d130cf607ec19d8c8a8347163c2e9837280db0f040d44051893a01b400e80510346369a028c06d032e01440d181d9817235dc1ec83b280db014405c8d731b4617645ee8d0f1a4e116c16a84571b49014605c80511ae602e402881a31aed014600e8003000a01440ec825f1b4236040df83dd07320f641d88bdd0322299c036425f8006007402881d9032e068c1ec8da680a301445068da280a3065c5068d85032a01446c8847d1b5907660ec8d970346366a0ecc25f1b46321c6878bdd12621b640ec8da484bf068c0cb8c8b1b0a2f840288dad03b30e2c22b89388347000c09fc2330432090c362826a80b702e46c18d75053a322200ec42b0172000c00e8d711aee35cc6a48a0d1a0e347c0598d6f0db235e405b805b1af502de0cb8a4e80b71974027c10d0aed00762158213093e0f341fe84a1003a35446a78d55009e355c3038f9b073a0c0414c84bb0c7618f431b8d58809f10ac140800310360e2c45e8457090202dc0d4893b1a9a1a446ac865d09ca15dc318863903a201c429488b7068e076200ec01d0942368c0cb80511b5a127c1fe83cd042622f424080b7009e3642028c0dd149e36ba00ec4a1093e0ff41e6801d1b2e22f423180511b4a03646874051917a084c24080b71b1a013e068869100b500765068197093e0ff4527805b003a36c46cf8a930db2345a00ec49f07fa128450681970466293c02d800303c2084c11e80dd071622f453d8d2d17c610d4244857310fe12b41ad825f02de013c02881730572007417e405b8006206c14081e10856084c09a805b027e02dc45e405b800600146978be5071622f422b893b015206a408883c900b60d6c0d182d705d603fa250c005000609a42158d7f1b0236146a58197141a34245698d210db2361c527813f1b11127e0018634893b127405c8d35000a000c1348d37071622f41b98463079a0e641d8835b08a2110421c8d38893b350469d8d3d017234d400180051a7e3e6c14c838b06e60f3480081ad031e34c40df826b18f22f3c0b484ee88fb120445e413f8cba04fc23e882f11350cee0d6814d8006400419d83cd04860dcc0b2837902990fae001800502c6059c548881304210d460cb83d8864306ec800413f8006245409f84e503520fac1908372827f19740018ad90aee0a640e886d306c20d4409f449b84a6261a24cc2531309125e0e981a08627000c00280a3033e0c4c046425980060dcc001800506ee0ebc12c83aa892b136c0d442bf857e08b2249c3190261067628d887f033912460838514810b13d4042448f84ca00aa1ffc01107fd0cb601d8a488513243c144419d80260672186c4ed0619051e19681468137154404d4175806a05d223bc0b11191119e20089ae828f14740a34457801a0e32221c00d06ea039c0144207834a081c37a443f801a048221bc0ed000e00a401b89ee88670b9416b44319c82094470f442b80060014010ca5d03ae1a2c0b18a910042063a214c003000a078c04b44258542060a20fc54b0a9a171220ec4130051106e2a5854d0b7910660cb8fa8882f094c12a8dd4882b))) (q (q (ReplayFast.packedGroup 6 0x594501822702e60acc10282ef1af618f441c410d8132017c03680f90172016c69a800300c6036c0cb83d91aea07845838111021a059a088c0b9003a016c45980991a0e047c036825b04ca088430a8d790c0e215a07cc063032e3ed404c40db80b602e46b840998172007402d80991ab5018e02d80b900da018c04cc90917a9018e02d801d0172341c459806d016a35bc54e8a991ae635c46a48bd500c634d42158d75022635b41f5823b126501b602d80b9003a356a035c3f70351018e08f816b000a288c0ac81ad036a0704124818f03160a640c88f8b01b6046425f82e11f79016e00e806300b627fc02d80f9003a000c002806b038a09a414e888706a22a92035c06b00060baa035c05b00da02d400e8abe80b701b405a805b00c6353402d806d016a362c02d806d016a364403580f900b601b405a8003071622f423384631906092c0dc81ad1a72059c12182651382364a035c06d016a03e402d806b00da02d40fd8c8280d70d446c7405b80c6000c002805b00d6354c134806f832a352a035c06300b6340c6a780f9000606546a5829d04b231ec1e688d3023e29e40358d31035a02641c5844302c5016e07c801d000600141c58373079a016c0d1826905fa0d446cc405b917a000c1c583730a96118c07c819700da02d424880b100c6053409a8147022201bc02d8d8308ce320412581b9035a34dc0b1816702d209942ca8d8680b7000c0028269053a0adc02d812f06b6047c1e181a51061051e0018005028d05360018966828f361413481d91b4d04d645e8463071603e40cb8003000a044409a8d8504d2369a09ac0f9032e0e2c45e8463087211441ad83b10b4616942c585e102a104464f188b5087103e603680b100c600746938d5105360e2c0018373079a03e44b38d8081f3000c0028269053a368464381bf01f101b600e8d630222065c036801d000608d455f838b117a0dcc23183cd029a000c0028269053a35941ec8c7c822301b4031801d13fd02f62b984ad02fa1fba036c06d003a31f400e829d1aba000c00e8195022101b6036801d017a044600182731abd02f6036839301a20074001822280db018c00e8d47003a018c0368003000a02f413b826906a2359205ec0d11fc1026e23989c080df000c0028d1104d23422036c003000a343c77b8eb3023e09a412c8f13079a06fc0374063803a000c002806304d202f421a8277017a10d4059801d15ba018c1ff806d003a31f4036809b003a0b546b584d300da026c00e8d05023e0cc403183ff0136001402680bd0166000c097887d088a17ba05ec005003a018c215800304d201b404d8111026a02f471f82b9043e0e7205ec003017a065472440bd899a02f209acef31dea39f471e8ef71df63bfc0b5825f142e25dc0ab4111803a018c002800304d201b404d80d10222063414c8d671abe358c5148d5d099a285a088c0d1013601b4002800300c609a440d801d158a04442e083cd1abe28a43488d5c8223000c31a818500c6076c002800304d2206c1ff83fd026a051c07f88cf05ee244c08881b30352069e43f835a828f018c1fe809b000a000c13484f9028e146c4b0409b80c6000c12680b310ee055416581a70b76026a126c06d003a3584126806d00c610ac00e8d331a0a05ac45e84811efe35a2126c06d000a000c0318269003a357c111cd1d032a35720d3c81b06ee0dcc1c4850680db000c1c58373079a018c05a800504d210ac00e806d1a722afc0b68d8b04ee280432a816b121e364c0ab839d06c206b42698a871b2901b6001838b06e60f34002806304d210ac00e81a300da34dc49e8a62834735fc49e8aa080db000c1c58373079a22f423180630676000c1c5837307fa22f4231800504d2206c6848bd70caa361c1c681a9079226641ad4063800601b421a8063016212440d1829d04462f340ca8bd68347000c002838b117a0dcc2a58409056e0d6c1e181410345018e036824d034e018c00e800306260e2c1b983cd18fa35944698d628627034414e835707160a74001800506ea0dcc23183cd0676360c61c9001035a0c4c0c742d5803a359a126c01d05aa09346b142d5803a221a126c06d034e018c0b5801d0006164c1bc837506e628945528463079a0a740a6c33b0389018e031801d029a298a0d1c44308b10536031801d1a66018c69e800300c601b40a681951a6d05360318d41000a018c14e814d009a000c068812f034e068c6808d3f18f235142e4811f0c7a220a0d3c0631a76365c1a381a704b20f3417e8d990386104a0d3cd7f00da00740018195154101b603681a7016a07ea111c38b117a24e4256817c83f72f640e9c38b0146110c27741a7803a357c036801d17a60e2c45e8479127101b600e806d18fa02d4641406d80c6000c0d1800500da0b5402681a7016202d40978d911b1600740e981ff156d074e685811f05361724441863d1b29069e00e800303f602cc4b2812f04463c341268f09034e37b40e98f10825f1624097855306ed0b56031806d029a088c00e8d608447007469981ff8386288a0fdc01d1cfe3c0478181c320020f341ee82591de505360028fc514ee0b1c0ff890703d901b66c7801d016a3592031c00503f619ec0318355035a01b4641801d1b1e05b414d814d1b15074e08f863d10b101b6002822303f6072c0e9806d07660134031867b160e) (ReplayFast.packedGroup 6 0x194692816b036608dc1f7815702b206b41218385136e3e0411786df0532054430081910ca2062c01a8c0b0e6a303a1f7cd211c9e32cc1eb8159048610bc1b341b382d602d40d983ef04b2100e121815884b302d41c2825908f6097a1f7ce33125e30247be8cb4836705ac4dc8458812b151c1a5406587e6348420184190846019422383ee80cb348424b81b3092a12ec27484dd012a0a2c032835a892f186c57f8b0102910fbe6908e331c5606cc27484dd05161254231847b012a091c0ee835b194e0fbc08e4495817e24fa211c0b51cca39340d984bb1ed6108a20cc0b51c9e39a40d984bb1ed632cc7be8bdc880702d46908403083205ac4dc8459072e11ae01a8bcc88b32ff47be8a25194d106605a8419074608dc1218f691961100e73189b9080638c2223c39707fa00d432e8c088833106471742e387e6348c69080b509023f1c49f84bb08ba0d2c17183871f1a0eda222ce6915ea36f2221ce2b1b6a11c47158f711c6511066978d1d1a3602dc6934415882a32da167c2cf045910ce722898d1b7d10be2318384884732c47be8c04884300d44878905146a068220acf7d181d06be7188c0712f23df4659414982d6065c0ab8159035e04640a48180882712ec503440381220e5c16383fd007618dc32e8cb3097618fc73443fd8122289a1f9cd1907e634b21f3c38b001a0f9a1f9c3f31f4634921f9c25719fd0fae69380dd1a350fa614587ee87cf0dd423188ca87cb0f540dd8183063a0e721e8ce3b1b6e1c8c72243cb99223df45f343ad84b20eb21d9ce6b1b7a263472142e9936e3e0417483ad85a60cd412042e7897626ea115c2c705ce08aa1d5cca91efa2ffa1d1c00302550e7e1328146871f0f3451e438d8b9216cc30f85a087130a140bb4385910a24fc7c086050a8e18bc32e89ea86ef11bc4e0436f80063df2185c4ed09c20a2c1ad80030746001a145c391051509d6210827480cf019c185436997a62f3c4c68be086bf32546ee83d71bbd09fe13f8d46829b09940a64357879a1a421aac64713be117c586434b8bfe11ac302434780f20e2c00688bd00060f9c3778436824b0494273844c80d70e9c1f4806a85eb00dc390834705ea015c21383aa868f117422f82ed110903261ad842301910d0e0018f7485ab0b540e181bf1ce50b5665e81bb199509ce16a82728683169c1c281c313650cfe00180de867702d40ce40258802119c00880250b810cc625784a9127d0c6e22e8a5086270eac1d683e90499069e1c4800d034d0c4622f82ab06220ea4195836e85ab11741c4835a84e7051416a824d07e209ca180c0031f8d0bf60ee844685ef02d404442f588ba0932178cd731af618f46bb42dd85ba3ab42c88e2a85bb0bc416e82a71de10bc671d82a31ca90bae683811f1a3d0b861a084fc82c3075c0b042dd854a0a84760428388f211fc14182d508fe11e414183e706d20aac1ad42d5828a09341d341c9948e0f0c4998799039210cc1ad4209800625a2102c08902220ac415d8205041102f625484a70179029e004838f014e00a2166c42700f10afe1c582b700060d6c1a187ee81cf11e423f838b057206a405580e702dd0ae622f8300856f0e1c006835b0842145214ec97b07961a92146c48308290a2e1c781a8850f37a466a811f1c750a0e1e082dc80d3254403480ce84ef0a8c2d54273804606a20cec44b033a113a134cfc7090206742254025885e0d8401287ec84bf08b411480eb118e180212cc22d05d208a2126c4e7092909261f980788477165451c89c0829f053c10d4227816a0ad20e5c2bd1f02244418d88988193000c113840303960324226422780061b420e5c9b1095e06a206dc2b101b505762df85c10aa2199206dc2f10311026e0018f9480e3134c50b402797ba000c005814d04860984132802702c604340ae809b186630b461880db0c7a072c115829900da01c43288576839708bc39b40db84c2026c0018c350c120bd406d409b80060ac404d40db84c20acc1df863301b62f420aec00b004e2f740b1816902ba08bc0cb815082bb000c11582991ef22f72013c00b029a096c0ae8003004d01c60018c3317d630bc3ca807113ed009e01389c280e7072c15881a080e312ec2318473089e30aa013c02712a229342bd807300e10676009819c844703e42884221800608ac116891705060ccc120420389ce136c1a5893e83f7004450841db808602ea0ecc0910c61073e1478240838b134c31541c18006270a0dac00303c9009e000802d004e01cc10187f080b702d4199833f0566016a048c0b501220bd430441b395b2281c159809083470d340d141a583ae000c1328a1d14ba08a4116828b00020aec10841a38fea0dda0ccc3d7111d0616001800682fb047c0b9c471018d0286001803f146a02820b2c3c706b505360018147857e08a209ac4b306be171c4a88335067a08a416640978072025a088c285051626da086c17313f903e60018287051a08a206dc00304ca2bf404dc189036e08aa04cc7eb0af62bea040c26500c501b630385f480c7004c0408003039e0664114405f87c225c202dc22d0c6e08ac17a8283034100761c4847906e9000e05c805b1ae6016c05c8d7701b603e4031819700da02d404c805f00b6007405c80031a0e22cc69a8d6f023e0f646ba81e1160e043411781110486099404d8d788223)) (q (ReplayFast.packedGroup 6 0x13c40e581d90d3e034c03f84a700d509d62a6897a8297052c7d4413588de2364617405980b206f402c80d10269081e0a58fb4826b00340a2838b00060dcc003843707e20e940f9832f026a18da0d7c003046d01660d7805917aa0f0c3cc804309da09ec145835b08a229ba02cc05906de2f5202cc1af17aa00dc21a80d1078624cc0e4879904f613b4145835b00b202ac20580bf18fe0bac6bc84691a0d01661e1835b006e3eb402c83ed040e00ba136c07700ad09a6001812c84c7000c07642179dde0a1c2da42118cd20ccc18a881c838f09d424682fc837b000c21f41af835e06f41088f29000626e40e3421197b207f601b809a83d71acc5ee41bd80061a7c1418003021604ec15a8c27037a26e466f41af835e09246c78267049213c4001813b02163f1c5e48c2f18e226ac5fb41af835e35ba0e3ceb7025a3bac795898d1be906be001813b035e31320decbdd0d66309a0d7c00302bf034c34f84a709e201ae1ac845f00d50576201812a827f003439441378006113a039c00304ca0e7c114822d059e000414782bb00e6084450e40d78026035c45e412787ae091c1ce8003037903a61c280658dbe0b3a031c0130cf600741348481026e10ac461834b10d2071a028c8e311ae00ec1428b1904d900c61ea80e880471a3c0ae401b80ca006c005800308d6001a00dc0231a36006c0798d2e803701446908d1b0046006c0328063024e00c47248e3b15ea391434883cd07ae0b8a018cd21024e099469080310e4a347c23888cb0d2632da093cdb71b8a36e41328691085e0f5c6df87251921018e68e8d1b0036019416e806280a3348468d8023003601940288357002606d473080b71cb101460408d1c809f11c446540238036019469080231a360144018865d04d6013c7278dbd0d2632ca018cd21024e092c0d6813f0062394444b83cd07ae27e47cc8c08806306b44e58af5195600c4600413f9b7e272c648803117cd049e2228e4e80a334841c588bd00a21cb2011c15f0036019468d80231cb2002c09f8e5c804734840d78d271a3e008c32e804f8016013a011cd271a5234940cb83d907aa049c4f1839d035a0ec45e68c7709763e640118518835f3484109818b1cb2065c0d78e5b07b232bc0018f911805057e690801b00ca07ac0fe8d1d04ca002c0b381ad02bd07f66da8e29052602047198af51c5507ae00d806503fa07ac71f806384ca002c0b381ad00c507ae00d80651a3a0a4c16c89c504c603140078241068a04440f58a1c83fb006c0328e2d05ba38a20dbc2a303fa3fd20d7c0130cba256c40d87ed14360bbc1e68413073900c60ef80310146002c571418b8026062a0afc24b1a4d018e1258e5880370cec00d80631c6e391c73880f38546053a031c33b003608fc690806500c610d4280815f01e6122c17c81b708de06640d78003082906be15184cd134903ce0318065086a004c1c588bd000603944e185730af621fc0d384ad01e601243f7415f9c720e3c6da40638676006c690806502be085c17c81af05461b3c6e0800b00c50be671d8db708ea0f441b38247079a0b8e65481e31f322ffa10bc33b0036057c03280131a3a085c00e838b117a24ec396847f084e0aac0d482b9057d085e72e83271f35057e00d8e291b6a09544c28e3480c708cc15188cd1fa6085a00dc33b00c60b8c6968d21003611bc4658d2e8037006c0af8db885c734b403180651a4602d400582f9048633fc68f84750639018e690833b00ca018c738802d05c6397a031c0651a420cec0318357871634bc1ab872c80c7019445e806308c6090c0168e5d1382395a1c7c47311950cee69083eb1a5900b600980b505f20cec00e838b1f4e25443968029005a083403a80e7126d0c766968d25138234aa180c3dd0d210b8e348838f11950b7600582d8829f053c0c0426b801e2b22115c1bf0b5618fc1ee831c8347004c4e88a5d03ae21940d185be836f36e416e86ce836706dc0c441af9c9239bc22d8dc48247109c204411b8122269c091811a823b08ac09540659a320194690811d035e0b8c692816b036611046958f9b140a0a640c88157035a06220d9ce491c7613347b58003075506be08e83f31a4206bc13581b302d6347c15bc65d02b2055c12181ad1f86276c2e241b38846000c15b83b314b206cc1e583011b7d0ece1f78e3a856f05ac7348a25046e32ca135c11d086106be1f9861b00ca047421a8431056e06bc001800d000e256c01a829917fe3e6c60541af82d634ac0d783b304d6106215bc3f300ca04742188433000622f41c5800d046e118c24183730812266415b44339a5606bc4dc84328863399c7208233043210c46dd442f87aa1a42211cd1b137234a220ccaeb15d238a40a48e42835f38a452c8db4823b01941f98d2105c604746978cff119611c468f411d800604741d18243045600d47d18c04823b000c08e81af02d60564121891d045106be0d78442823b393420c8dbb08e2225c21c83cd08a20474061835a883339347318e2f083239920d7c16b02ae06ec24b81ae883306ec093c3d5024d0b8e0328d2104fb22f41c5800d04f9088e111868480cb01946928d1d02d60b8a1f7ce451c860eac180c3d511a50b8e0ac825119fd06ce71d8e53131a36e204ac00309023f1c225845d012a27aa0c5c481003a230c0ee830080cb0b8c69183f3016a) (ReplayFast.packedGroup 6 0x39e6ab847d1a910276129809d042e3e8c686409d95b6084c0a9809d01b6037c006872906d1037e4c68d7681b726346aa40c39f462f6a04ecd03179604fc683408b8266352a043c017010e022c1ae8d5d1a0a358c08f809d1ad235844c48d6503260262045c0590116269c09582431432273406d409d88ea07c2045c08700b2005c093808b1a95021e02c8087013a0034003803517a6054c163812b08fa245c1998337062e06ac0c4409d9ab60e5c01a8bd4810f088c04382e31a8d021e068801700b200340038045001a284c06f806901ce1a1202cc0591906021c02c8017013a0d740f68c81099e081c01a839b08760e741d88451079a0f5424d8a5f06b6328406183b8840f28ac516801f131a2efa0f6c2d918f5027602c809d02ff2ef409f8c7e813b016400b8c81099e07240bf408780b2005c04e808680a72ef40298c7c803f0e6c1ce843b08220f4c287801f06ca11947f3409d98fa32046428a57099e05ac645839b073a10ec0ab815908aa114c1218a5f0d823f3a043c059010e02740068007006a2ef204ecbc300a63352043c05901a20274043417f99be33240b58ce101ba26e46738ce302e319740b8409d802e31fc63e8c7b190a321c06e89b9191a0274644408780b2005c640405982fe01640438017040e07b210bc11f1565081e1ae8d0b023e09443418ab3018e363c6c98463013107b66b7813f17b105fe04380591abe014c5ec4059810e01646a6415d840e055a058cd1502ba2f2a043c08715ca02c20aacd8702ba2f5a058c01701fe02c2089c4991c0903fe6bf8a591a1102c607f80170162357207fc017022603fc099ca0d1b09026657d81f50131044e07f801712f2357207fc0171a95021e04381c90266021c267811301fe005c0bf85e90cba07b40aa815d8cba25cc487815d05820a2417290050fda106c20241559482312c5218c4f131a05520f6ceed02d605c20bfc4cf01a2085c0bf8f37131a37f20bfc43d08e612646fd4171873a25bc0ab415d8cba2b64319851f0c9d0556267839b08760e7420883b508a60f6c1f1843c8267021c07f81c902aa17a4099815d125e2834798415d899e2a345968ebd1d7226341cd843b073a10441da824f08a60f6c1f141558266352456d826882673bb44978eac810f03fc00b8087026604fc61c8c5b131a2fc2099cee91be626347914087822603fc068801702a607b4043800d0716256c0998a8702fe0d82043c01701fe352c0438adb141a3d32089c0ff02aa05740898d75001a001c01a8bf718822634637415d802e057478e81ff1e4105766c181c3027e288c62b4155802e087c0ae40ff82aa03fc32e8231058e05c2118c01702aa03fc068809d044735243598d72813b003422b88bd12b60af4159822304be249404e8a8683db3ad43598f1e81ff005c0f6811301fe005c0f6821f822608c40e4821e8463072475d421f925e3cba0f6c0b102bb05740f6808b8d66022a0f6cec51d923b1c0e1821f2001057678e8f2113723ad20aac15503da04740008195023a00d4624816b02b907b60aa81ed04620724134c6b31e6508c60aa81ed01ba24bc0e48f2c83db35240e4c00d0329055600b80b1002e25e46a540ff823a00d45ef40b1823a00d45eb408b925e3cfa043cef5125e3aba029c0350239005e00b808b00a6005c27b86b110a602c407f83cd081e021c6328c610642318a029c01710a60f0c07f80170d62014c27b88530162021c615405389ee214c358805315ad005e07f80170293000c15a401781fe005c043826d180503fe07f81490277000c09d40ff8292005c04380ff011632ba07fc087002e052404580ff1cb224cc1e68e571cba234c24c89851cb6072472f40ff81fe32bc14b8cd681ff03fc04586b31cb103fe0a980ff1c7e09a471640ff852e07b475840b1816608c2043c0870162022e1e1885280a70b2c43b81550116014c07f41ed89ee1ac41658877102a256431c85bb03d9072612182848163021c1368017010e02c41ae83c30f3213b449983cd006e09ec21a81c905160d6c083888f081602fc69640b183fa347a043c149055a1ac4429840f010e0ec405882ed079a2f4c1778197112e2fdc4f18bf285df31a452c8bf485db0ab405886b1079a2b5c0f5c89717d502c60a4826717a9021e05884f70d6200f416480871421052600b82ad15ae2f4430d81eb145a28ac5e3814917890a5e02084f7052e1ac2108c21112f50ab600b8bcc852f02c416482970aa218e214bd00f059212f40824285806e3f0c4ea84ab061a1e641e282ec80ef0a847d2406180060ab200bc28505de01840858077002e04b66c8898d1a1501de001828500c2005c09d812d1abd01860018285002e04ec6a68c8300b306e41258d8c802f0a14068826d050a01dc4b98435006e01641ae815301a20f0c49981070f3209ec13484ed00ae08f420581a901520e441ad8047094e12c425980bf002e09bc45782970342018419142ef81a209b601b83c312661e64136834285d7094445d42d98542053a03bc285006e03441e189330f32015c16c807706850b661428933079a016444b82d91a050b8e3598d6285b334344978c74850f30f44dc8c40850b0a1401e80590012011a142c059050a09a45e9828702162f62143cbbd050e2f2a085c00302150a1e238811f151d0a165de81eb17a1072e1f088d280d7)))) (q (q (q (ReplayFast.packedGroup 6 0x366009819d03ce118c7a38ef91e8203647014269803602541348eff1d363b3c136c0130ba909a62d3825f8bd2059604a8d3717ae05940ce40c195be0304331425989e6010405d424f853212ec4fb4163931e058a11bce951ce60b54466412380123732057c2910a2102561c98095016a048c057800d07160afc40d801d062102be1c580ae846309c45054215830a0c3c138833d05a506161d6822882cb11e423f81650d860a720b2c37f03ba0e1c0b24123871608d4057c00d07260cfc00e837308fe048c49d409588fa02bc04a8d05012a08c411a8c7d1ad235941ca8d32812b02540c28231001234020c2c185015f0e4c006838b057e117449d82cd015e0d1410685c70d09061604a823104de0e4c00686a9047a04bc00d8339030a07960048c78830b047c4248009027f08cc6a0409d806a061204ac393013a021e04a8481016607947e3844b0002137c275845d010e0d2c1c383b704f2199c27e83350c31027609f809d1946325c4a782311925027609f8231013a0852118c38b001a0e4c44d872d003a11fc001893b084e0c442048235057d08566628cb908b6330a09fc13f1a0a345c10a8d15072600345e586a900360a9426989f71a21085611a8bca827f04fc11882eb1ad2095c7d18214846308c46b58393046204fc5e9800d07161aa415c801b023e134c11b80ad10f604bc11f827f10c508de31f8e84846304fc1188db1071608dc127889b08c6367c06c8dae849f3a9c75289cb1cf108de1c980ad1a8908c61c98237001a08c211bc39317c60afc2288be1070217945ed413f827e0bac11b423b82a60da209fc13f046f08d45e9413f827e2f9411ac00d071600741b982b904f104fe1c9813f1a86004c5f182318d52006c08f82a509a6038209fc393086a09544aa801b016608c434a801301e604fa118cbcf0297004c00e814a827f09544aa837d130a04fa10fc8b9048108567878f111e160f740e1894083a3134c31f416783420744086414b9036052a0b1c01302ce058c12181690475083e11985e483cf206c001833f0346079a056c013003a22f41c5847f00061cb449d8729081202b449b413f9cee04fc60f410f821e118c4ca863e840b0f344fa41ed9d522a5c75541d984920b82029c56900a501ae05a806a8373000c21041a981220d520d1c45d055502f62bd80bc827302d409c40678a7e019a0c4c0b5040905fe05a8234829702cc0a5406380c6068a0b8c4bd01f5043e3ca810f0b5505762698aa880a702d426f80531619052e1d484df055d042605b8d3c810f06a405984df0892014e2938108802f000c0bf40098012014c00b89430295005e0298003046e000c00b801b010e084c02980b11efa06220a5c00302d9021e001805301b6052c029801702e201dc0dc81ed010e26e40ae8f7d0caa2f8c24a865d08f6096437781d9014e07720f6c087016106e6029817f9efa2f6a0b8c053001205b67be8bd882af3dd45e9415583723baa0a5c00902da014c7be8bca81cf3e446324085814e06a2004c00300a608dc004805301ce021405840e78012014c00b817f05b2087a042c16b01090026029823702e2014c004815501ce052c0b589d31efe3df462182b71881052e7be8c3c81cf3df461b838b08ce0a1a004c17100a6005c073800902d6052c0ab81590486297c807801a8297014c7be801700a600240f6816b0296004450881950035052e0a58159189a090c12b8229123a31420f6cf7d188e0e2c233814b03d900260298017042a11c410780091422093c00d4215842a3e446b8421598920e2c233814b18d5083e7be8c5682ff3df4616417180a608dc0bf817100a63df45f6417180a608540b580b1041e05ac02980170036133c4dc8f7d04462fdc0b88bf8844703745ee421f8396006a10ac0531efa2fca107c403201d081e267801a83db3c847c88c58839700e47bd41b99f2230ea0d5cc2b1f223ada0c9cf9117b106265f08a0d17a505fe00b815700a505ee237824e8297052c4e9415d9efa2f7a0abcf7d17ad039e073805282ab3df461240e78162021c06dcf7d17a502c67be8bd0813f3dd4619408780760472029c003013e014c0434085829e055c0ac821502f60462029c12b002e014c00d809f016204b404280da816304ac04f8435002e014c00d80e702aa06640ae8877035a40941ae80170162343468781cb1a21057606d809e82ab352c43b81ad06ba10d46bf8d8113ba072c0aa8d8281cf005c029801b02ba1a540738877035a00345118d7081cf057434a800d1a9100ce01980e682bb2f545e8803f1f2904ce25d8f66825706e40ae40e79f2a35b2042c08512f9027e04f8c7d002e014c00d809f05c6351c43b81ad1446358204fc01700a6006c8078243013e037e7d18c84813f005c029801b201e090c7d1801700a6006c8078243133e027c6a7407789ea0b24048863680a7000c029405987ba0e62029c05900ee31d404e821300a631ec642816b1372322432a82b71919027663a8c7d14b2321202cc07700b2005c63f847d02fe32046468c7b01ba321a043cc8b131a31d203bc08700ee0164043809d01be084c068815301b6039c08f8251018e118c225844f08ba07741b480ab078e00d402b40e79a1a34540b58d0f03960adc68840db81b6340a06fc12b01be083c07340df81be003423e872917c504ae683847d1a29) (ReplayFast.packedGroup 6 0x6764c8836b033a006c0bd81a3085e36a20d1c4cf1ece3d820cecd211b0e2bb46c4419b83361c9400d8243033a0b640bd81a2833b3e1477e8aed1dfd066e0ce801b05b2066a0d1cf7d1885066e49e83d5033506766908d8708de273c57c8c5e83373c6478b8aed1c8904f617f8bd0820b384412a8f5e8203086410e813d05462ad207ec105020203f2083c0b50022041a0b8c03b02e1063e0098a10828b0514131838b001a226c396854b038207cc1a3832f13ca0c7c0f4418b807e0702031c025001a0e2c0a28209117a1cb42a58062830b000c0e5417180063e3a0b2cf69033623620b1c4eb02e10576132847682b3000c203410d807e02cc279898080fb00d44b9807d031e0b0408641558142006a097c0431385048e01f89c282272c343c68884820f13cc226844f094e12342a5871681f70bcc07d40e7938a031413281cf059d035e007902281ab081c1ce40d1830a08b2064c45508a60dec2638308817b000c057c00b073d021e01b808680af015c4ae801906b502b614c81f6812b0c6c189408787860bd4064893280f300fc00d4063805a01e2012c02500c63484001800d0d2a2f5a031c27d00c5020e001869480b30e2c0068011117a01641b94079801a004400180070716226c248893b015e27ba031c003004a006c00680110d2a2f6202cc54b01ca15ec016404b80720702016c4ad0ae61072012c0251aba0094025802d117a118c4e780091b11012e03181af00c6009469b838b0022016402540758716004444d872d0a9602f42444063804a018c73982a104e1018e00685d51a9500b601280111de600340018f3b141a3b0c3948c54804b07240088d5f004a0e2c006837306ea0f340018011005a1ca402c8c170012018c008839d010e134c056406380120e7404384d304a63d6a02cc00d01ae29744e881e115861732016c00d0716009440d8003000e0dd423380d10022011401680090a0208fc02c82a11f3a018c146812f07920d6c293823d05f60352031cf9b1ead016676b84851db500b6008802d04da34e2016c0111a99009600880251e0a00b47588011001a000c3948c3a805b00441ae80031e060d440aa8cd6804b009402c81af000600b202cc38b11361cb40018f7b010601d44f286ef02dd00960088d8f004a018c04a838b01a2004402c83b1034e01e41ad886908c102b61288a6880b30164589839a812b003400880030e52002460b4087873a134c4c28f58804b00440318087054200940c1834119f1021e6668e751daa07fc768406380220e2c025c89b0e5a152c08384088067134c76d402d9f2200441ae81ab01ce222c60b4025854227ec0c1401d88561ca2008c02d002206d400e80b5005a00447ba80ad057e0e2c22f845d02720b0c05381a306e1007600e81af0059007600e8165005a252423f84010022206c3f6804b0049007601680112046021c00e806304de00cc04a823f0246044c6f78f0b1e2e391478c8f1504ae181c153815912d605a414a86848227044c5308db7136a37c2091ce851d0e386473e815d1d110256031801d001234ca043cd4700c700b4008902302460074031808702c6025470a8f6104a23fd204ac4170129021e7718e33001226fc77240638066048c03181bb010e283c2128dc2810f23f400d40638066048c0b180870316018a043c0871b69062e0c58edd152e38ba0c5c2531f45058e0048123805a0044811801d024636cc6e38a0d1bad048e00e8d310246389c5068ea8824711b468c41139c8e26d478d40959fea3e741508e6c80c738dc773825112a900760168011003a018a043cddf1bb637946f382a50ca60712031c38b00c6000c7bd406380221cb403a893a805b00cc04a8c81005a00ce141800d067d00b601680330012021c04a8d86806700cc0168009010e0254684825700c602844cf815902d63b12031c0b50012054c110821505760ac4118811100c624fc09c868480c711e40348684806700b404a8033022637aa019c063003602cc1ae80330475018e16b811f03e100b6031802d015b05141418203110900b604a8d37005a018e03180ad050609cc1e1812318420a0c13980d9078205140ec8003076e0d4c09240ad80c602540b180871d3202540438f511dfa02b47a4823518b902b604a85a704ee02b47664163812a058c23e8e9882c7062c6c3406380c61c841418273078603640918c1302c637646d984851bad058e2f4845b03da3892091c89b13060fc410040d980061a7a031c0d900c602540918e7d1b9a116c74b412385a202b2031c0030246006c06c8095033a079c031816283cf02540568e94833b097c0b2c00d03cd048e00185a70036036404a825f0246058e73e814b9d36121474b41238b4e02b206cc003033a048c04a816301b2052c73e8e9b1ce6262c74b40d981b234da0b1c19d0bd2025477c8e951d923d040b28f4b0546058c7a3419d8b4e048c2f4809502ca067413482371cf909a604a80130d2a09a413b8c3884d33abc765845b1bbd067674d80130d2a317a091c01b024602540ce82a704d239f4138cf9b1d2d09a615380f31dea058c77d419d8c3608fc2f480951d5e39cc7628ecb1bbe0a940098607023e0074097861310cd048e00d85e9012a09a40918eff047e3a6c76782a1002604bc7048f4f003a047c3098f430c0e219a091c09501b239f4091846d1ce5)) (q (ReplayFast.packedGroup 6 0xf4005803317ae279c00e808b003500ce010803d00962f5c4f3801b006601066a5889d1b0500ce03e8d09042e361a010c047008200f4005804b004202641eb80330132319c0db839d1856134c037409998aa3cf400e81b71d850086020803d0096008404c800b00f102661eb869117c900860238041007a002c0258021011f00740058d89036e352a010cc5f004203cc61440218042006c4b68bf080df008400d4047808200f4025800b008e2f646be803387ae0e7400187290d2a026400d8a0d0065011e005804700de01e61eb80030d2a0352037c04700160274064404797ae0f5c00580a3073a011c26780788083012c1ae803d0196023c020806f0172002c6a585d50107020c00d40cb811e010401e804b01920f5c005824506ba07bc001869500360b6449e8ed11bc23b5476988af0b9221c2064cd4b1b020d446c140b987ae002c1cc800307621b5c34a837900360d6c16c893d08a23b4476b820f1db1023e020803d00960d74047806f01472f5c5e88bdd03f22f7a047c041007a2f745eb8bd101ba2f8a020c00b013a062c01e804b00362f5c5728bd8807b00f4020800b014602345e68be1090a2f92020c4f10016028c08580cb179a2f4409e8a84807b0234025803d00822f440798be48083002c08a403d8096045c02080b907ea2f74005904106ba023c064819707b200f460440c9985630bc1f081ea8083012c064800b0082011a064c1170096000c30d800b07ea048c2d380c90252175460641298baa300c6028a3b18162a2c206888f08de181c22a845306f60f7c18440c9951a30ac6198bfd185a30c47d88a8b08de103430380c8824704a40918c7106a231b2091c123029e11bc1508c02825330ac09a8c328247053c46c82a11811045e005804b022b010c02340bf88562bda047c65d011e0c0c2b9857b072200b44bd80bf0615028e059904081333d5476b8a9f1cb9023e57d82e5090e152c2834021807e0082031ca070a4a25ea028c3d713e9012e0318d5b00c631fc031808f0096014404c89e717a9026604c801b05b2352204ccd6d1af6002c5ea80350d52008400d81d11ae9025e059812280a3025c07980631a92025c031808f00a235bc6b6800b006a00841808d74812f012c0318d7a811f0144046c037038101460318bd48097012c0288d5a80df197404c8a4705ca25ec3f581f511fd0146001805100de023416c801b00161a52037c00300dd02360258bd480df012c005896900a20e4c4e18041022a2834627404b80a205e402540518006014403780251a9101be0288d49002608245e8405180a2004c090802500a32bdc5ea404b804a09240a2400f8172003c57c8bd2801f000c007867b15f22f4201eca0d18dd003e00780390292023a01dc19717e9003e001803d13223df400781cb1ef6006c01d82a50baa3e6c618403d9efa2f92002c003022e012c7be8c251efa012c002803d0446310a025c04b007200f41c98f7d01ae006c16c8011184d012e01e80510e4a090c7be804b0726006c7c28219046630c2028c03d1efa2f7c2038038800b014401c80970022356c01e8393007201bc059801b000a025c007812903c61c944078319085202341e680a313ea2f92094c17b1ad501be04b8039002205b401e8393012e04a4025801b1efa309462282a700dd04a601e809700963df4620839300362784622409780a2025a082c9e11aa5027e0088d48812f025c0258ab50209025e01e8393011f012c04f801a80df134c0ab403d8006023c01e8d5d00de3d1422d8e0080df045c6a58039153e035c00d403d8072004401e8075012e00e421a832d132201bc14d8d47032e04a40bf406f816608cc037810482530aa46b541059ab2258c68d408f9b0a00e4008803d00ea023c04bc4f10ade0ebc46083f9038e15cc108408f80722644059832d1ace01bc6aa4075811e2642037c06f054602dc68786cf1b4901be69782a1153e041410e4039807201bc1338081004901be01c826700e900e6037803903aa00ec7e2832c8073000c01c8af9004d00e6001803915f22f6201cc039132201bc0948143012e2be46124097812e2be461f409781ba078c0078af9012e310a0a1caf9187104a601c89911aba072c00d816d15f22bcc62040fd9ada03f46a4403980722be45ea40fd9ae603746bc409f801e175201cc99100de003c0c981e30072025e32e857680731c9412181e3001e00e400d82d90aee19440a1809e80732114392800f03c62a4401c8129011a025c10683cd01fa12ec1ce8129001e078c04b83cd111e361a0c9c9910326072c00d8d4b099e3d9c57c8c2e832726441b582d9003504a60f1800f0251050e23785f881eb09947e889a080df000c037408f801e078c392814307f6023c07a85f70925055e102830680df01bc0ab818f807622320abc32d00df055c0c981570502003c0ce84e3031e006c037800f073e06546c38d83155a36220c7c19d031e055a0cec157004a138c0abc1571a92055c0ce800f073e35ec0db8d5a833b055c6b7899102ae35ec6bc8d6d03370e3c683416d95f230da0abc16d02ae35320b6c36b1322006c0ab8d0308e2273c6ac4157801e05b41cf836b1322006c16c815682f727846b2416d82da0dac4c8817b0036355c5768d5882f726441b5819b033a078c392801b04c2067c0d1817b17c5068e62f8aed18b9) (ReplayFast.packedGroup 6 0x9c025846308ea221407b8ecc8097007401d8059008e004c3908027048e012a02cc01d002600ec008805900be010400d806f1bce0d7c4fa8dde80df02d400881d700de0e8449f832b13d6151c4a5406f8022221420f811280bf016401d8027003a004c05a804100be118c23a893f110a0cac4f585471296355a02fc05f048e352a02fc24703ae01bc0dc8bd680b30074009803b004e02d4000805900be018e16f8dde80bf000402f84751aad017e12380590002012e7668ecb1d8a2704121800b05b500ee02f8013003a00ec03b804b004e02d405780b5020e018c05a84071c0e03bc704405f803a012c01d805f0142378a02fc04b004e004c00e803b04b2236423188850976017c7b38dde80bf007444284eb016a0b1423b81b1007e22e425e80fb048100ee00e8013016a02bc013803b003a004c025805f016a018a02fc0b5080e342201dc05f003a004c025806b0076385c6df82a71ef2383a01dc011010e00ec1ec406385be380a02fc01d0026009c025805f0036018c0398ddf020a379a039c01d0026012c05a8af71795018e0318d0280bf0074009804b00d601cc025801d0026017c2318885097601ac008807b010e2f4203dc2f70532345c00889f7010e2fe202fc01d002601ac025801300be01ce00e8de303b60bdc70b8e13015a383a02fc8d9004d012e00e801305ba017c025802700260074039846308ea221425d8da9037e18fc1258f4480430a9c0104073804e017c46c8013003a02d416f8d8280bf007400982590096009c00e801300f611d4696805f037e118c05a869f08ea2684039803718e501ee46c805f8022021c5ef404b803a004c16e8027003a004c05a804b00be01ec05082df1d9901ee009801100be07bc0258027003a220400d8d57023e02d408d80c100fa118c49f8885097636c403d83d701c221d414c861f1222192c439407d823e00446d8807b07ae134c43683a110dd01ee57b8c5c80e702d44e1405f803a004c025801100be021c619405f803a01cc009404b804e11d4123804b0026009c00e80b500be3b2457b8c588097009c00e80130022021c23a88d917bd00ae1328f81018a271439080eb0055009e0098027002235ca013c01d0026012c0138079832e3de414c824b122206b4117815102d227f2013c0111a92075c03781b9004d01be0888a1e80470624011816080b302d40af404b80960e4c009801100f601e402c807d00de02041158df8810300446ff407d803a004403e815d1bf901f600e80b5002202346fe405980f2004c0088df900f201ec025801d002601640088dff021e377202cc013003a014c02583930026006c03d8079002237fc269805880f301ec00e8013016a004403e807901ce3cd203cc04b0726004c00e807b00fa022c041801b00f20204115804a810702d40088083015e3cd2041c1d10105022e04b83930116006a046c9c504ca03a2045c0b50022020c01082991f02099457b8c50810702d400880af1e7101f603d804b0026004400e807d00a6020c4f38c4c8107020c00889e7184d020e08780818022279c6294053816a00fc16284770362014c45c82610102058c081408185e606840ba87b480fb004c03d801d0bd20304008804b072607bc440801b1aea047c00883dd10ea194c6bd407b803a004c02580b51fba01ec04080af00223cd403f807c810302d4057801100c63afa03dc0b51fba17a403f807b00fa00446ba407d837e18fc0c184bb0d7d01ee2f48063013d012e0098011009637cc009801d0022021c5f7406f80223772025c01d002602d4008806f009601ec0738f2480f7007400980b5015e00440438c5080f302d400880e71d7d012e00e801300de00440258f211e4e01e475a807b13ce311a03dc5e90182220400d811f054e01ea03cc0b500222bdc623404b84b201cc2f480c1016a0044440804b023e01f404082a700f201ee0df8653108e21ac03d8fcc810300440438c5280fb00440438c2680f3021c6264073816a04ba037c0b500de02bc008806b1e4901be00885e900d635b2031c0b51fba01fc1fe40598c7e37e2011c1d700862764587825b00460682025c3f51801011e0eb88aa8027004c02080471906002c00e814d00260104023835d1b2635f412384750651011e005801d0426012c02c80af008e31d46408aa518f611c47b880f519120a4c6474059803a002c001814719163214646824306ed012e005801d029a0074013800b003a000c34a81470036090c0be8d1503323422020c03d0039004e009801d017a0102023c265034a0e8c03940419ade35e4023804101fa35b40cd8d7a808f35bc00e8047017e009a023c041003a002c343801b1ada133c63f863f1ae901060468bd4807b000c1fa802680270074040801300b20e2c45e809b01ca069c256804902dd0006001811d0002000c7ee81d7058e27440d9834880671974031844c8043134c7c5401d803a008463e401d80660e4c00e803d13ce006c010800b05b2027463d401d80660084025803d0726002c641808305b2133c63d8f67003a322201ec021177900ce0108bbd011a3202010c0330042012c01e808d024e3572019c04b00160084019803d072601e46af403d80422f4a019c02117a602346ae402180660084093804a8067008401e800b006601040478bd68083002c5eb89e70036027402040338042))) (q (q (ReplayFast.packedGroup 6 0x31e46a08a171ba63e2c7104007800e01ec69c400380060072015c0030055002e001800a811b000c57c408b800602c2044c0030111021e001832a80bb000c071401980063f72003c4350066001c0018043023a35140508d191a7a134402e8d40800f001c00282491cf601ec0218007135a3722003c00300f6010c1098005000e2f3c49983c307ee1e6425d822506b60f0c3cc80191f5a1484145402d895200b2042cab1003d020e109801e805b15ac0164081806634d203ec0111a6901b606b800080d3049c69b4065803e39ea027c0b3039601260938c78808330440cb8c1a805f00bc0008c79190a323432a8c74805f000463c802f02d63212017c00118f2100c0248041136e02d401780648093000463c8213002210d402782130092016202ac29912223e0411782430e6e187c036402f80020792009c043002602ec0c480550af60c4c0e6842d00d200ba02ac043017605041268189016a0cc402a802e80f719ec00040798bba000203ac075000101de0048f5c80e703cc00f405d81e2022200ec4f10022113c06984a7091a15a413a4005800a01740198011001e2f54019801d03be07544f3819e80bb34cc02e8025037a017669f805d1a6e34d4039810b008634e44d68d0080e734d402e807300ee3a4c03c8dcd030a11c446c8cbc80f3052c6904077827e086c69e8d3b053227cc0c888a3035a40041c683cd1266308a039cd37021a34646a084851a89017669f805d1a6a05641ea839300e6006c1658877035a16dc32881330c7101ce5798d3880bb34fc69a8d45085e0f5402e8e9f1d3a3a8c1b182330c7a179c1bc88b506d901761c989e1003602cc203400580ba0014699405d800a04fc02e821880b3016c02c8003008610d4050800900e61ca41e18057126901ce5ea804300df26b45e5405b8012000c02c80430112008414c8bd9024236346c88d9503ee033202cc00300122f5c0dc825d045a08a414c828f0c0219446c08d890e6a3612027c049003e01bc6a5803700423532024c04900060e4c050801b00b2133c027843d08c62f540dc825d04520a3c301404f8726002402d804e80b3000c1c980a10036002402c81b904ba08b41148299051e1804328805b038a35ea02dc1b904ba000c114828f0c06118c3008651045a0a6401a83930142006c0048247038a3dec647405997aa000c0d7805a8093007c024800917a235246ac832500b1012600f806f1a9a02d47be8d49016a0122037c01f17a100a60d78bd0803f01bc00f802917a501be00f806f001205e4039406f803e01bc03b800312f22ef203bc26303f60e2c2338009001a006c0ca8c59136a317a037c01f001205e40378073801a1a240a988bd00060344377816f0d0a02a41c4406f80222f62035c249004900ae7be8c7e803f04ac00f802b18f9007e00f802b025631fc0358bbd190600dc4d68c7480d72ef401e804b878600dc04a401f800600ac00f897918fd007e015804b003e04ac031c009191d007e0958c831902294c52b801e809725e46438f7905323e0412180de8057000c025401f923e133421d88cb0a1e1194015801e809703b4025404f97ae2f940278bca8097018c7be81cb003600245ec8bd717ca133c5f082a70095018e00180db03963df4004817905d2090c06140218006008202fc13908be1174042405b97b20b7c5de401389ce004a02cc36f18f5014e001822c805713341f2891f0d2210441e988cb0e1611bc375802b0775012e5f28a1717b9012616f8c7a808f35241248d52808b0a6401a885c8083017c4db403d8022021a01dc011022500e600880a4801f003c0004005800a0002019c039000100ae31e8a1707360e74312829f076a0f4c182402983fa0092013c0350135008e11c836680430084092857b077a0c4a010c45d06b20c4a009c3f70db9002e27880328003007400982dd00020074009800b00f2321a000c00b002600740108029192a00040238023004d00a601080290056002c64a800b003a004c008811b193232946518ca107aa25040d689f500362efc16281b113e2087a015c00b193500a6010800b0026004400e8087177d0086005801d004200a40238c7a805300a41c9802100160074009802718f500a6010800b003a004c0148721008e332a014c01d0026002c01080411996009e000806e8043002c009801d0042009c014802b19a61c8c668402b812e004a014c01100a63322013c0210016009c63d800b0026007405a840715ee2f22013c3930026006c005801d0022339c6648ce119c6046c67484d319ca18f45734021801600740098021004e332c6798ced19de046c23a8cf50ca61e541218f810532189c31e8cf0804f00740098011010e002c00e8013016a04bc5e040218022336c6738cc919c601ac0ed82f7049e33a2005c01d00260b7400e801300161c8401380b505be279c5eb400b801600740098027007a02d416f8d08801700ac01d8027003a004c020801b0052002c23a8d87004236c2005c11f00160b6c12180c6805305e404880b51fba002c4e182db008a096c0b380e30566016c1df84dd051600a402480ab06360772015c01d0026012c1328f81053200ec0d2802b05262714013848f0ca20164123846300bf24fc462860280b33b3c76387351d95012e00e80130076009c05a80590e42011c031801d0076016402380130e42) (ReplayFast.packedGroup 6 0x20fc7e4845106f20d6c1d88d5d123e35aa00cc013003200d401f8bcc8033004c002801904663e6c4c68299031a064408c8d0c803300141758d12802b000409680048017004c00381bd0049001e00980170026001c1ff88bd001a0e2c04e881b06e600b4005868501f2033a005c09d159e24ea003c013001e001c00a8043001600040378bd8802b00040078005002e00246be8d890142348457680591b0d001e1c98013000a001c007800902aa000400a83d700a224f46ca40158002004c0028063190625b463a401397a200046a680010026003c01980110012356400a808b18f500561928d4b006e26b46814013800200cc008800906ba074c6ac8d4f18f605ac512804707ce352a008cd3d0032004c69b801104fa003a009c011001e0034104826318f2004400782490036065c1ec8c1c8023000400d835d0026065c7dc801d1a6e092c0c082991a8200440298243002a305c5f48173112e20fc52f80670a7e0f3c22984550c19004600e8d370002004469c401d9a820064680801b032e225c41f84711f920f3421e893309760e9c1d885a50b4617840a8858b1831006e0028d30802734cc0098d37179e0b641e18d1910a634f405b8d448027004c00cc0011a71004e5e7800f002300441b7806480230f5c44b8d00801f003c6a4801100e600440048d7a80230004040400f8022003c6ad4011800a35dc4c282511a0d003e0078bd500170f0c005400f800a00246bd8d711ada02846bb801b144635cc5ea804500e1002e0008935000a010c004809d0142015a003c36f0051000e0198001800200640038bd10006012c00080548007002c09380028017001c0078001005e004c66340038022001c6a480018062003c0008019000e009c005800318220124011400b800234f2001c0270002003c00c800300423514005801c804300040018027001e31e400c81271ef234dc1538721004200dc5fd4003804e00040078c790032000c6a28f79054e049c69b872100962fea001c0270002003c02480031a6d009e000807c8047012c69b400f800e0dbc5e8803106de2f3c000c04f0002003c0098001002230da000c06d0056098400c82dd004601d4000884503c600ec01c8093041a009c80285c3069a19942a381368077006400080750056096c16e805d009e09ac32f803b09ba029c02f83e8805700643928000804f15d42b684ff00750066013802b0106004400c8d35002200640278bd48057004400c8060804f006401380130099009e00c80130022013c61b40198032000400c808d04c62f5c0ac802a80330064015805b004e31e403b81bf000e0f6412580411d0600f4034407784ee053c46c8d450542118c4be80d90035016e00c80318026007a015c019005600c46a0807300b500c600c802b1b42065c69f8d991336007a015c04f17bd00660038077005601e46a9800f0352013c16e80010062006403f8861044e01560038d4a8063001c0188edf1dc2181c02a85f305ce27da018c0070b92098c61a8c29006230ca03cc007009e30c2015c0071aa601e4015800702d6289463d4079800e022a03bc0071a9d01960008c78807300e4043404f811a0002013c36f179d004e1098013001e004c000808d0426001c00889430705004e01382eb179e004c09d8d45021200ae0038d308027004c027807c80270194027802700260044042802a8027013c0094065809e0044030c0071a91013e030804f06de0072027c007009e3044030c027000e09440048100809f013c0138251130a3fd47d1807680b700246d7404f9a6e0b64027801a804f009c0038d02804f009c00480f31a2d009e1098027001e3402026c00700220194756403980220e8401c4023830e04c2003c04d0046001c0d7812718e9013601180278022341a011c005035e001c00882eb004600bc0938bd5000a005c01a8009009a243c003839302a60044050802f1102006c093811f1ae20bc40b5882b022205da011c007002231f40938d5a802700445ea4007800e008c00b801300962f4a009c013000d008e00380050046056c5e54007800e03fc00240079aba35fc6848005086a1954003805b1b0d004e00b820b0096004a011c04b002f009c00b80071afd005e00380171ac200140ad80071a19005e0448299069e008c00380050012367c69284d11a1a3e2c00b4027800e36640308027085e008e01180071b15018601180071b16009c00384cd0c7e35c40b88c84804f001400480071b3d008e01180071b31008e0038023002f005c6424023800a00446b881c307c2059468640078046001c0d78011000a01840138d751a2232244c681271aca00f46c1406182d6369c5128c8a804f06bc002816b1f4628940178c7d04a231d2011c00502d6008c0b8802700c1008e0028009035e01e46448c7f191e320c63a842f08e2008c6404079800a05ac0048079144a36aa03cc00502d601e45128d8e80f300140b58a251aea344423883250046360a030cbdf144a2ef2003c00517be06bc5de81ff17b500160038001031e01e40024007800e018469c400780f6001c69b808f030a34043498c78811f01ec0038d370036133c7b581af18f101ee69a800d013a2f3a030c0111a6a001c69b81af009100760248d36800f01ec021800700c23514047825903b60bdc25d829904c60072047c00500f6001c0258bce803b)) (q (ReplayFast.packedGroup 2 0xc008400180260014004800d00020bac68b40018026005c003806b001e0034000800b09a20a947cd889f1a250036009800500120004005800717a635ac04e800d1a0a25b400740018002001c6af80150025002e00080070032357c00c80071a3a004c01f80070032002c0078d05002600140048007135a) (ReplayFast.packedGroup 1 0x280010006053c1518006800700141758002800f345c0048002800b000c00f80008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29538 : (runProg 6 (evenMask 217) (s29538,get4 s29538 0) p29538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h18 h50 h51 h53 h57 h68 h74 h75 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u18 (R u2 (R u1 Z38 1) 2) 18)
  have u6 := (R u18 (R u2 (R u1 Z41 1) 2) 18)
  have u10 := (R u18 (R u2 (R u1 Z43 1) 2) 18)
  have u34 := (R u18 (R u2 (R u1 Z45 1) 2) 18)
  have u82 := (R u18 Z883 18)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29538 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5067,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1232 96),Z5837,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,(R Z6937 u6 6),Z2022,Z2022⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7372 u75 75) u118 118),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z341,Z5307,Z341,Z341⟩,⟨(R u32 Z1432 32),(R (R (R Z6170 u10 10) u74 74) u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,(R (R Z7045 u10 10) u74 74),Z2229,Z2229⟩,⟨Z3335,(R Z7582 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z668,Z5459,Z668,Z668⟩,⟨(R u32 Z1574 32),Z6335,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2346,(R (R (R Z7175 u10 10) u74 74) u75 75),Z2346,Z2346⟩,⟨Z3735,(R Z7712 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5694,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1840 u4 4) u34 34),Z6625,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R u112 Z2484 112),(R (R (R Z7267 u10 10) u74 74) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4779⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5194,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1283,Z5869,Z1283,Z1283⟩,⟨(R u112 Z2058 112),(R Z6969 u6 6),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3115,(R Z7418 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z5360,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨Z1483,(R (R Z6201 u10 10) u74 74),Z1483,Z1483⟩,⟨(R u48 Z2259 48),(R Z7064 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3454,Z7614,Z3454,Z3454⟩⟩,⟨⟨Z741,Z5487,Z741,Z741⟩,⟨(R u96 Z1608 96),(R Z6432 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R (R Z7194 u10 10) u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3860,Z7772,Z3860,Z3860⟩⟩,⟨⟨(R Z1142 u82 82),Z5730,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1901,(R Z6676 u118 118),Z1901,Z1901⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z7283 u10 10) u74 74) u118 118),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4906⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5228,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z6065 u6 6),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨Z2113,(R Z6988 u6 6),Z2113,Z2113⟩,⟨Z3181,(R Z7438 u116 116),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5395,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1507,(R (R Z6230 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2304,(R Z7101 u116 116),Z2304,Z2304⟩,⟨Z3566,Z7659,Z3566,Z3566⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5562,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z6500,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7224 u10 10) u74 74) u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z4733,(R Z7804 u116 116),Z4733,Z4733⟩⟩,⟨⟨Z1165,Z5764,Z1165,Z1165⟩,⟨(R u98 Z1955 98),(R Z6889 u6 6),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7304 u75 75) u122 122),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4926⟩⟩,⟨⟨⟨Z308,Z5262,Z308,Z308⟩,⟨Z1397,Z6124,Z1397,Z1397⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z7016 u6 6) u116 116),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3252,Z7473,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5427,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1531 32),(R Z6289 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,(R Z7140 u118 118),Z2329,Z2329⟩,⟨Z3654,(R Z7681 u118 118),Z3654,Z3654⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5649,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6584 u118 118),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2464 48),(R (R (R Z7242 u10 10) u74 74) u116 116),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z4754,Z7851,Z4754,Z4754⟩⟩,⟨⟨Z1192,Z5813,Z1192,Z1192⟩,⟨Z1996,(R (R (R (R Z6914 u6 6) u10 10) u74 74) u122 122),Z1996,Z1996⟩,⟨Z2965,(R Z7336 u75 75),Z2965,Z2965⟩,Z4970⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5072,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1241 96),Z5854,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,(R Z6942 u6 6),Z2027,Z2027⟩,⟨Z3060,(R Z7376 u75 75),Z3060,Z3060⟩⟩,⟨⟨Z345,Z5314,Z345,Z345⟩,⟨(R u96 Z1446 96),(R (R Z6182 u10 10) u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),(R (R Z7049 u10 10) u74 74),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3392,Z7587,Z3392,Z3392⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z5463,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1579 32),Z6348,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z7180 u10 10) u74 74) u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3760,(R (R Z7718 u116 116) u118 118),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5702,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u98 Z1846 98),(R Z6633 u118 118),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2646,(R (R Z7271 u10 10) u74 74),Z2646,Z2646⟩,Z4800⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z5202,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z5934 u118 118),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2067 112),(R Z6974 u6 6),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7423,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u68 Z391 68),Z5368,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1487,(R (R Z6207 u10 10) u74 74),Z1487,Z1487⟩,⟨(R u112 Z2273 112),Z7071,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3460,(R Z7630 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z764,Z5499,Z764,Z764⟩,⟨(R u32 Z1636 32),Z6448,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),(R (R Z7198 u10 10) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3873,(R Z7776 u116 116),Z3873,Z3873⟩⟩,⟨⟨(R (R Z1146 u82 82) u118 118),Z5741,(R (R Z1146 u82 82) u118 118),(R (R Z1146 u82 82) u118 118)⟩,⟨(R Z1919 u97 97),(R Z6685 u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2795,(R (R Z7288 u10 10) u74 74),Z2795,Z2795⟩,Z4912⟩⟩,⟨⟨⟨Z277,Z5235,Z277,Z277⟩,⟨Z1368,(R (R Z6084 u6 6) u118 118),Z1368,Z1368⟩,⟨(R Z2131 u97 97),(R (R Z7003 u6 6) u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3206 u118 118) u122 122),Z7443,(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨(R Z588 u10 10),Z5407,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1511,(R Z6252 u75 75),Z1511,Z1511⟩,⟨Z2309,Z7109,Z2309,Z2309⟩,⟨Z3593,Z7663,Z3593,Z3593⟩⟩,⟨⟨(R u18 Z894 18),Z5576,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u96 Z1654 96),(R Z6516 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),(R (R Z7229 u10 10) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4737,Z7813,Z4737,Z4737⟩⟩,⟨⟨Z1173,Z5775,Z1173,Z1173⟩,⟨(R u98 Z1968 98),(R Z6897 u6 6),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2841,(R Z7321 u75 75),Z2841,Z2841⟩,Z4932⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5266,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R Z1407 u75 75),Z6140,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2197,(R (R (R Z7022 u6 6) u116 116) u118 118),Z2197,Z2197⟩,⟨Z3262,(R Z7479 u118 118),Z3262,Z3262⟩⟩,⟨⟨Z648,Z5433,Z648,Z648⟩,⟨(R u96 Z1546 96),Z6305,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,Z7144,Z2333,Z2333⟩,⟨Z3672,Z7697,Z3672,Z3672⟩⟩,⟨⟨Z989,Z5659,Z989,Z989⟩,⟨Z1796,Z6597,Z1796,Z1796⟩,⟨(R u112 Z2472 112),(R (R Z7246 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4762⟩,⟨⟨Z1197,Z5823,Z1197,Z1197⟩,⟨Z2006,(R (R Z6919 u6 6) u75 75),Z2006,Z2006⟩,⟨Z2999,(R Z7344 u75 75),Z2999,Z2999⟩,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1247 96),Z5859,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),(R Z6959 u6 6),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3078,(R (R Z7391 u75 75) u118 118),Z3078,Z3078⟩⟩,⟨⟨Z349,Z5325,Z349,Z349⟩,⟨(R u96 Z1456 96),(R (R Z6188 u10 10) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,(R Z7053 u75 75),Z2242,Z2242⟩,⟨Z3399,(R Z7602 u122 122),Z3399,Z3399⟩⟩,⟨⟨Z706,Z5472,Z706,Z706⟩,⟨(R u96 Z1600 96),Z6413,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7184 u10 10) u74 74) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3764,(R Z7722 u116 116),Z3764,Z3764⟩⟩,⟨⟨Z1095,Z5707,Z1095,Z1095⟩,⟨(R u98 (R u68 Z1859 68) 98),Z6648,(R u98 (R u68 Z1859 68) 98),(R u98 (R u68 Z1859 68) 98)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z7275 u10 10) u74 74) u122 122),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4853⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5212,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1309 18),(R (R (R Z6034 u6 6) u10 10) u74 74),(R u18 Z1309 18),(R u18 Z1309 18)⟩,⟨(R u112 Z2074 112),(R (R Z6979 u6 6) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7429 u118 118),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u65 Z449 65),Z5372,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,(R (R (R Z6216 u10 10) u74 74) u118 118),Z1497,Z1497⟩,⟨(R u112 Z2280 112),(R Z7076 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3467,Z7636,Z3467,Z3467⟩⟩,⟨⟨(R Z773 u75 75),Z5506,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1642 32),Z6464,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R (R Z7215 u10 10) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3877,(R (R Z7784 u116 116) u122 122),Z3877,Z3877⟩⟩,⟨⟨Z1151,Z5746,Z1151,Z1151⟩,⟨Z1924,Z6697,Z1924,Z1924⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7292 u10 10) u74 74),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4916⟩⟩,⟨⟨⟨Z289,Z5241,Z289,Z289⟩,⟨Z1374,(R Z6100 u6 6),Z1374,Z1374⟩,⟨Z2136,(R Z7007 u6 6),Z2136,Z2136⟩,⟨Z3211,Z7457,Z3211,Z3211⟩⟩,⟨⟨Z618,Z5412,Z618,Z618⟩,⟨Z1515,(R Z6265 u75 75),Z1515,Z1515⟩,⟨Z2314,Z7114,Z2314,Z2314⟩,⟨Z3615,(R Z7667 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R (R u18 (R Z905 u17 17) 18) u50 50) u146 146),Z5583,(R (R (R u18 (R Z905 u17 17) 18) u50 50) u146 146),(R (R (R u18 (R Z905 u17 17) 18) u50 50) u146 146)⟩,⟨(R u96 Z1658 96),Z6532,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7233 u10 10) u74 74) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4743,Z7817,Z4743,Z4743⟩⟩,⟨⟨Z1181,Z5784,Z1181,Z1181⟩,⟨Z1984,(R (R (R Z6905 u6 6) u10 10) u74 74),Z1984,Z1984⟩,⟨Z2876,(R (R Z7326 u75 75) u116 116),Z2876,Z2876⟩,Z4941⟩⟩,⟨⟨⟨Z328,Z5288,Z328,Z328⟩,⟨(R Z1411 u75 75),(R Z6149 u118 118),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2204,(R Z7032 u6 6),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7488,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z653,Z5437,Z653,Z653⟩,⟨(R u96 Z1556 96),Z6315,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,(R Z7149 u122 122),Z2338,Z2338⟩,⟨Z3686,Z7704,Z3686,Z3686⟩⟩,⟨⟨(R Z1014 u4 4),Z5668,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1813 u97 97),(R Z6608 u116 116),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2476 112),(R (R (R Z7259 u10 10) u74 74) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4769⟩,⟨⟨(R u32 Z1206 32),Z5827,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2014,(R (R Z6924 u6 6) u75 75),Z2014,Z2014⟩,⟨Z3018,(R Z7352 u75 75),Z3018,Z3018⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u68 Z174 68),Z5164,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5864,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2041 48),(R (R Z6965 u6 6) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3104 u116 116) u122 122),Z7412,(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨Z353,Z5348,Z353,Z353⟩,⟨Z1466,(R (R Z6197 u10 10) u74 74),Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R Z7059 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3437,Z7610,Z3437,Z3437⟩⟩,⟨⟨Z721,Z5480,Z721,Z721⟩,⟨(R u96 Z1604 96),(R Z6425 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R (R Z7189 u10 10) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3831,Z7729,Z3831,Z3831⟩⟩,⟨⟨Z1104,Z5726,Z1104,Z1104⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6660 u116 116),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2749,(R (R (R Z7279 u10 10) u74 74) u116 116),Z2749,Z2749⟩,Z4878⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5220,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1355 u82 82) u122 122),(R (R Z6040 u6 6) u75 75),(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6984 u6 6),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7433,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z518,Z5389,Z518,Z518⟩,⟨Z1502,(R (R (R Z6222 u10 10) u74 74) u122 122),Z1502,Z1502⟩,⟨(R u112 Z2287 112),Z7096,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3540,(R Z7655 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5547,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z6480,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R (R Z7220 u10 10) u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3882,Z7796,Z3882,Z3882⟩⟩,⟨⟨Z1160,Z5750,Z1160,Z1160⟩,⟨(R (R Z1946 u6 6) u34 34),(R Z6708 u122 122),(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨Z2822,(R Z7298 u75 75),Z2822,Z2822⟩,Z4921⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5245,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1381,(R (R Z6104 u10 10) u74 74),Z1381,Z1381⟩,⟨(R Z2159 u10 10),(R Z7012 u6 6),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3235,(R Z7469 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z634,Z5416,Z634,Z634⟩,⟨Z1519,(R (R Z6276 u75 75) u118 118),Z1519,Z1519⟩,⟨Z2319,(R Z7122 u116 116),Z2319,Z2319⟩,⟨Z3619,Z7671,Z3619,Z3619⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5624,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z6576,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u48 Z2459 48),(R (R Z7237 u10 10) u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z4748,(R Z7831 u122 122),Z4748,Z4748⟩⟩,⟨⟨Z1188,Z5792,Z1188,Z1188⟩,⟨Z1991,(R (R (R Z6910 u6 6) u10 10) u74 74),Z1991,Z1991⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7331 u75 75),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z4958⟩⟩,⟨⟨⟨Z334,Z5301,Z334,Z334⟩,⟨(R u32 Z1420 32),(R Z6160 u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,(R (R Z7040 u10 10) u74 74),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7577,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z663,Z5441,Z663,Z663⟩,⟨(R u96 Z1560 96),Z6324,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,Z7154,Z2342,Z2342⟩,⟨Z3710,Z7708,Z3710,Z3710⟩⟩,⟨⟨Z1042,Z5681,Z1042,Z1042⟩,⟨Z1818,Z6616,Z1818,Z1818⟩,⟨(R u112 Z2480 112),(R (R Z7263 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4774⟩,⟨⟨(R u32 Z1218 32),Z5832,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,(R (R Z6930 u6 6) u75 75),Z2018,Z2018⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7366 u75 75),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5069,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1235 96),Z5848,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2024,(R Z6939 u6 6),Z2024,Z2024⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7373 u75 75),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z342,Z5308,Z342,Z342⟩,⟨(R u96 Z1440 96),(R (R Z6174 u10 10) u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R (R Z7046 u10 10) u74 74),Z2232,Z2232⟩,⟨Z3337,(R Z7583 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z669,Z5460,Z669,Z669⟩,⟨(R u32 Z1575 32),Z6336,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,(R (R (R Z7176 u10 10) u74 74) u75 75),Z2347,Z2347⟩,⟨Z3739,(R Z7713 u118 118),Z3739,Z3739⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5695,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1843 u4 4),Z6628,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2485 112),(R (R Z7268 u10 10) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4780⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5197,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1286,Z5870,Z1286,Z1286⟩,⟨(R u112 Z2061 112),(R Z6970 u6 6),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3121,Z7419,Z3121,Z3121⟩⟩,⟨⟨(R u68 Z380 68),Z5362,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1484,(R (R Z6202 u10 10) u74 74),Z1484,Z1484⟩,⟨(R u48 Z2260 48),(R Z7066 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3455,(R Z7615 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z747,Z5495,Z747,Z747⟩,⟨Z1624,Z6436,Z1624,Z1624⟩,⟨(R u112 Z2385 112),(R (R Z7195 u10 10) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3861,(R Z7773 u122 122),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1143 u82 82) u118 118),Z5731,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨Z1906,(R (R Z6677 u118 118) u122 122),Z1906,Z1906⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R (R Z7284 u10 10) u74 74) u118 118) u122 122),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4907⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5230,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R Z6067 u6 6),Z1360,Z1360⟩,⟨Z2116,(R Z6990 u6 6),Z2116,Z2116⟩,⟨Z3184,(R Z7439 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5399,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1508,(R (R Z6232 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2306,(R Z7104 u122 122),Z2306,Z2306⟩,⟨Z3578,Z7660,Z3578,Z3578⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5563,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z6504,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),(R (R Z7225 u10 10) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4734,(R Z7807 u116 116),Z4734,Z4734⟩⟩,⟨⟨Z1167,Z5765,Z1167,Z1167⟩,⟨(R u98 Z1957 98),(R Z6892 u6 6),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2838 u115 115),(R Z7305 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4928⟩⟩,⟨⟨⟨Z309,Z5263,Z309,Z309⟩,⟨Z1399,Z6128,Z1399,Z1399⟩,⟨Z2189,(R (R Z7017 u6 6) u118 118),Z2189,Z2189⟩,⟨Z3258,(R (R Z7474 u116 116) u118 118),Z3258,Z3258⟩⟩,⟨⟨Z645,Z5430,Z645,Z645⟩,⟨(R u32 Z1532 32),(R Z6292 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z7141,Z2330,Z2330⟩,⟨Z3656,Z7683,Z3656,Z3656⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5650,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6585,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2467 48),(R (R (R Z7243 u10 10) u74 74) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z4758⟩,⟨⟨Z1193,Z5815,Z1193,Z1193⟩,⟨Z2001,(R (R (R Z6915 u6 6) u10 10) u74 74),Z2001,Z2001⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7339 u75 75),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5089,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1242 96),Z5855,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,(R (R Z6943 u6 6) u122 122),Z2028,Z2028⟩,⟨Z3061,(R (R Z7377 u75 75) u116 116),Z3061,Z3061⟩⟩,⟨⟨Z346,Z5321,Z346,Z346⟩,⟨(R u96 Z1450 96),(R (R Z6184 u10 10) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u75 75),(R (R (R Z7050 u10 10) u74 74) u122 122),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3393,Z7598,Z3393,Z3393⟩⟩,⟨⟨(R Z694 u10 10),Z5467,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1580 32),Z6402,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7181 u10 10) u74 74) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3761,(R Z7719 u116 116),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5704,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u98 (R u68 Z1848 68) 98),(R Z6636 u118 118),(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨Z2647,(R (R (R Z7272 u10 10) u74 74) u116 116),Z2647,Z2647⟩,Z4808⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z5206,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6029 u6 6),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2070 112),(R Z6975 u6 6),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7425,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u68 Z392 68),Z5369,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1489,(R (R (R Z6209 u10 10) u74 74) u116 116),Z1489,Z1489⟩,⟨(R u112 Z2274 112),Z7073,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3463,(R Z7631 u122 122),Z3463,Z3463⟩⟩,⟨⟨Z765,Z5501,Z765,Z765⟩,⟨(R u32 Z1637 32),Z6452,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z7199 u10 10) u74 74) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3874,(R Z7779 u122 122),Z3874,Z3874⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5742,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6688 u118 118),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2796,(R (R Z7289 u10 10) u74 74),Z2796,Z2796⟩,Z4913⟩⟩,⟨⟨⟨Z282,Z5236,Z282,Z282⟩,⟨Z1369,(R Z6085 u6 6),Z1369,Z1369⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7004 u6 6) u118 118),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R Z3207 u122 122),Z7453,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z590 u4 4),Z5408,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1512,(R Z6260 u75 75),Z1512,Z1512⟩,⟨Z2310,Z7110,Z2310,Z2310⟩,⟨Z3595,(R Z7664 u122 122),Z3595,Z3595⟩⟩,⟨⟨(R u18 (R u2 Z895 2) 18),Z5577,(R u18 (R u2 Z895 2) 18),(R u18 (R u2 Z895 2) 18)⟩,⟨(R u96 Z1655 96),Z6520,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R (R Z7230 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4738,Z7814,Z4738,Z4738⟩⟩,⟨⟨Z1175,Z5776,Z1175,Z1175⟩,⟨(R Z1974 u118 118),(R (R (R (R Z6901 u6 6) u10 10) u74 74) u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2852,(R Z7323 u75 75),Z2852,Z2852⟩,Z4933⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5267,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1408,Z6144,Z1408,Z1408⟩,⟨Z2198,(R (R Z7023 u6 6) u116 116),Z2198,Z2198⟩,⟨Z3264,(R (R Z7480 u118 118) u122 122),Z3264,Z3264⟩⟩,⟨⟨Z650,Z5434,Z650,Z650⟩,⟨(R u96 Z1547 96),Z6307,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2334,Z7145,Z2334,Z2334⟩,⟨Z3675,Z7698,Z3675,Z3675⟩⟩,⟨⟨(R u18 Z993 18),Z5660,(R u18 Z993 18),(R u18 Z993 18)⟩,⟨Z1798,Z6600,Z1798,Z1798⟩,⟨(R u112 Z2473 112),(R (R Z7247 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4763⟩,⟨⟨Z1198,Z5824,Z1198,Z1198⟩,⟨Z2009,(R (R Z6920 u6 6) u75 75),Z2009,Z2009⟩,⟨Z3005,(R Z7345 u75 75),Z3005,Z3005⟩,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z5860,Z1254,Z1254⟩,⟨(R u48 Z2035 48),(R Z6960 u6 6),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7392 u75 75) u122 122),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z350,Z5330,Z350,Z350⟩,⟨(R u96 Z1457 96),(R (R Z6189 u10 10) u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R Z7055 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3433,Z7605,Z3433,Z3433⟩⟩,⟨⟨(R Z718 u74 74),Z5473,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1601 96),Z6416,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R (R (R (R Z7185 u10 10) u74 74) u75 75) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3828,(R Z7723 u118 118),Z3828,Z3828⟩⟩,⟨⟨(R u18 Z1096 18),Z5713,(R u18 Z1096 18),(R u18 Z1096 18)⟩,⟨Z1871,Z6649,Z1871,Z1871⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7276 u10 10) u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4857⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5217,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1316 18),(R (R (R Z6035 u6 6) u10 10) u74 74),(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨(R u112 Z2076 112),(R Z6980 u6 6),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7430,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u65 Z450 65),Z5374,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,(R (R Z6217 u10 10) u74 74),Z1499,Z1499⟩,⟨(R u112 Z2281 112),(R Z7077 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3510,(R Z7638 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z774,Z5521,Z774,Z774⟩,⟨(R u96 Z1643 96),Z6468,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R (R Z7216 u10 10) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3878,(R Z7789 u118 118),Z3878,Z3878⟩⟩,⟨⟨Z1152,Z5747,Z1152,Z1152⟩,⟨Z1927,Z6700,Z1927,Z1927⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7294 u75 75),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4917⟩⟩,⟨⟨⟨Z293,Z5242,Z293,Z293⟩,⟨Z1375,(R (R Z6101 u10 10) u74 74),Z1375,Z1375⟩,⟨Z2139,(R Z7008 u6 6),Z2139,Z2139⟩,⟨Z3222,(R Z7458 u122 122),Z3222,Z3222⟩⟩,⟨⟨Z621,Z5413,Z621,Z621⟩,⟨Z1516,(R Z6268 u75 75),Z1516,Z1516⟩,⟨Z2315,Z7116,Z2315,Z2315⟩,⟨Z3616,(R Z7668 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z936,Z5585,Z936,Z936⟩,⟨(R u98 Z1749 98),Z6569,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2436 112),(R (R Z7234 u10 10) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4745,(R Z7819 u116 116),Z4745,Z4745⟩⟩,⟨⟨Z1185,Z5785,Z1185,Z1185⟩,⟨Z1988,(R (R (R Z6906 u6 6) u10 10) u74 74),Z1988,Z1988⟩,⟨(R (R Z2887 u116 116) u118 118),(R (R Z7327 u75 75) u118 118),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩,Z4953⟩⟩,⟨⟨⟨Z329,Z5290,Z329,Z329⟩,⟨(R Z1412 u75 75),(R Z6152 u118 118),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2205,(R Z7036 u6 6),Z2205,Z2205⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7570,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z656,Z5438,Z656,Z656⟩,⟨(R u96 Z1557 96),Z6316,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,Z7150,Z2339,Z2339⟩,⟨Z3688,Z7705,Z3688,Z3688⟩⟩,⟨⟨(R u68 Z1021 68),Z5669,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6609 u118 118),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2477 112),(R (R (R Z7260 u10 10) u74 74) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4770⟩,⟨⟨(R u32 Z1209 32),Z5829,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2015,(R (R (R Z6926 u6 6) u75 75) u116 116),Z2015,Z2015⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7362 u75 75),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u68 Z175 68),Z5186,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5865,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2045 48),(R (R Z6966 u6 6) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3105,Z7414,Z3105,Z3105⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z5353,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨Z1471,(R (R Z6198 u10 10) u74 74),Z1471,Z1471⟩,⟨(R u48 Z2253 48),(R Z7060 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3439,Z7611,Z3439,Z3439⟩⟩,⟨⟨(R Z723 u74 74),Z5483,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1605 96),(R Z6426 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R (R Z7190 u10 10) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3832,Z7732,Z3832,Z3832⟩⟩,⟨⟨(R u18 Z1113 18),Z5727,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6664 u116 116) u122 122),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2750,(R (R (R (R Z7280 u10 10) u74 74) u116 116) u122 122),Z2750,Z2750⟩,Z4900⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5221,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1356 u74 74) u122 122),(R Z6041 u6 6),(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6985 u6 6),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3158,Z7435,Z3158,Z3158⟩⟩,⟨⟨Z519,Z5391,Z519,Z519⟩,⟨Z1503,(R (R (R Z6223 u10 10) u74 74) u122 122),Z1503,Z1503⟩,⟨Z2295,Z7098,Z2295,Z2295⟩,⟨Z3542,Z7656,Z3542,Z3542⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5548,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),(R Z6484 u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7221 u10 10) u74 74) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3884,(R Z7800 u122 122),Z3884,Z3884⟩⟩,⟨⟨Z1161,Z5751,Z1161,Z1161⟩,⟨(R (R Z1950 u6 6) u34 34),Z6712,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z2833,(R (R Z7301 u75 75) u116 116),Z2833,Z2833⟩,Z4922⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5250,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1388,(R Z6105 u75 75),Z1388,Z1388⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R Z7013 u6 6) u122 122),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3236,Z7470,Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5417,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1520 32),(R Z6280 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z7137,Z2326,Z2326⟩,⟨Z3620,Z7672,Z3620,Z3620⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5628,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6577 u116 116),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2460 48),(R (R Z7239 u10 10) u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z4749,Z7832,Z4749,Z4749⟩⟩,⟨⟨Z1189,Z5794,Z1189,Z1189⟩,⟨Z1992,(R (R (R (R Z6911 u6 6) u10 10) u74 74) u116 116),Z1992,Z1992⟩,⟨Z2958,(R Z7332 u75 75),Z2958,Z2958⟩,Z4960⟩⟩,⟨⟨⟨Z335,Z5303,Z335,Z335⟩,⟨(R u32 Z1425 32),Z6164,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,(R (R Z7041 u10 10) u74 74),Z2218,Z2218⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7579,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z665,Z5442,Z665,Z665⟩,⟨(R u96 Z1561 96),(R Z6328 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2343,Z7157,Z2343,Z2343⟩,⟨Z3716,(R Z7709 u122 122),Z3716,Z3716⟩⟩,⟨⟨Z1044,Z5683,Z1044,Z1044⟩,⟨Z1824,(R Z6617 u122 122),Z1824,Z1824⟩,⟨(R u112 Z2481 112),(R (R Z7264 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4775⟩,⟨⟨(R u32 Z1219 32),Z5833,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,(R Z6933 u6 6),Z2019,Z2019⟩,⟨Z3031,(R (R Z7367 u75 75) u122 122),Z3031,Z3031⟩,Z5063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5070,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1236 96),Z5849,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,(R (R Z6940 u6 6) u116 116),Z2025,Z2025⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7374 u75 75) u122 122),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z343,Z5309,Z343,Z343⟩,⟨(R u96 Z1444 96),(R (R Z6176 u10 10) u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R (R (R Z7047 u10 10) u74 74) u116 116),Z2236,Z2236⟩,⟨Z3339,Z7584,Z3339,Z3339⟩⟩,⟨⟨Z670,Z5461,Z670,Z670⟩,⟨(R u32 Z1576 32),(R Z6340 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,(R (R (R Z7177 u10 10) u74 74) u75 75),Z2348,Z2348⟩,⟨Z3758,Z7714,Z3758,Z3758⟩⟩,⟨⟨Z1070,Z5696,Z1070,Z1070⟩,⟨(R (R Z1844 u4 4) u34 34),(R Z6629 u116 116),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u112 Z2487 112),(R (R (R Z7269 u10 10) u74 74) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4781⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5198,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1292,Z5871,Z1292,Z1292⟩,⟨(R u112 Z2064 112),(R Z6971 u6 6),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7420 u122 122),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u68 Z385 68),Z5363,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1485,(R (R Z6203 u10 10) u74 74),Z1485,Z1485⟩,⟨(R u48 Z2261 48),(R Z7067 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3456,(R Z7626 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z748,Z5496,Z748,Z748⟩,⟨(R u32 Z1630 32),(R Z6440 u122 122),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7196 u10 10) u74 74) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3862,Z7774,Z3862,Z3862⟩⟩,⟨⟨(R (R Z1144 u82 82) u118 118),Z5738,(R (R Z1144 u82 82) u118 118),(R (R Z1144 u82 82) u118 118)⟩,⟨Z1912,(R (R Z6680 u118 118) u122 122),Z1912,Z1912⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z7285 u10 10) u74 74) u118 118),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4910⟩⟩,⟨⟨⟨Z244,Z5231,Z244,Z244⟩,⟨Z1363,(R Z6072 u6 6),Z1363,Z1363⟩,⟨Z2122,(R Z6991 u6 6),Z2122,Z2122⟩,⟨Z3194,Z7440,Z3194,Z3194⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z5404,(R (R Z537 u3 3) u139 139),(R (R Z537 u3 3) u139 139)⟩,⟨Z1509,(R Z6244 u75 75),Z1509,Z1509⟩,⟨Z2307,Z7105,Z2307,Z2307⟩,⟨Z3589,(R Z7661 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5564,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z6508,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),(R (R Z7226 u10 10) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4735,(R Z7810 u118 118),Z4735,Z4735⟩⟩,⟨⟨Z1168,Z5766,Z1168,Z1168⟩,⟨Z1959,(R (R Z6895 u6 6) u116 116),Z1959,Z1959⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7306 u75 75),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4929⟩⟩,⟨⟨⟨Z310,Z5264,Z310,Z310⟩,⟨Z1401,Z6133,Z1401,Z1401⟩,⟨Z2191,(R Z7018 u6 6),Z2191,Z2191⟩,⟨Z3260,(R Z7475 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z646,Z5431,Z646,Z646⟩,⟨(R u32 Z1534 32),Z6300,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2331,(R Z7142 u122 122),Z2331,Z2331⟩,⟨Z3658,Z7684,Z3658,Z3658⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5657,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6588,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2469 48),(R (R Z7244 u10 10) u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z4760⟩,⟨⟨Z1195,Z5816,Z1195,Z1195⟩,⟨Z2002,(R (R (R Z6916 u6 6) u10 10) u74 74),Z2002,Z2002⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7341 u75 75),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z4973⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5094,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1244 96),Z5856,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2029,(R Z6944 u6 6),Z2029,Z2029⟩,⟨Z3075,(R Z7382 u75 75),Z3075,Z3075⟩⟩,⟨⟨Z347,Z5323,Z347,Z347⟩,⟨(R u96 Z1451 96),(R (R Z6185 u10 10) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2240 u75 75),(R (R Z7051 u10 10) u74 74),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3394,(R Z7599 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5468,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1582 32),Z6404,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R (R (R (R Z7182 u10 10) u74 74) u75 75) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3762,(R (R Z7720 u116 116) u122 122),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5705,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u68 Z1853 68),Z6640,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2648,(R (R (R Z7273 u10 10) u74 74) u118 118),Z2648,Z2648⟩,Z4821⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z5209,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6031 u6 6),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2071 112),(R (R Z6976 u6 6) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3134,Z7427,Z3134,Z3134⟩⟩,⟨⟨(R u68 Z398 68),Z5370,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1490,(R (R (R Z6210 u10 10) u74 74) u116 116),Z1490,Z1490⟩,⟨(R u112 Z2275 112),Z7074,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3464,Z7634,Z3464,Z3464⟩⟩,⟨⟨(R Z771 u75 75),Z5503,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1638 32),Z6459,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),(R (R Z7200 u10 10) u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3875,(R (R Z7782 u116 116) u118 118),Z3875,Z3875⟩⟩,⟨⟨Z1148,Z5743,Z1148,Z1148⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6692 u122 122),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2797,(R (R (R Z7290 u10 10) u74 74) u122 122),Z2797,Z2797⟩,Z4914⟩⟩,⟨⟨⟨Z287,Z5237,Z287,Z287⟩,⟨Z1372,(R Z6088 u6 6),Z1372,Z1372⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7005 u6 6),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R Z3208 u118 118),(R Z7455 u116 116),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5410,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨Z1513,(R Z6261 u75 75),Z1513,Z1513⟩,⟨Z2312,Z7111,Z2312,Z2312⟩,⟨Z3596,Z7665,Z3596,Z3596⟩⟩,⟨⟨(R u18 (R u2 Z897 2) 18),Z5581,(R u18 (R u2 Z897 2) 18),(R u18 (R u2 Z897 2) 18)⟩,⟨(R u96 Z1656 96),(R Z6524 u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R (R Z7231 u10 10) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4740,(R Z7815 u122 122),Z4740,Z4740⟩⟩,⟨⟨Z1177,Z5778,Z1177,Z1177⟩,⟨Z1977,(R (R (R Z6902 u6 6) u10 10) u74 74),Z1977,Z1977⟩,⟨Z2853,(R Z7324 u75 75),Z2853,Z2853⟩,Z4934⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5286,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R Z1409 u75 75),(R Z6145 u116 116),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2201,(R (R Z7029 u6 6) u118 118),Z2201,Z2201⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7485,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z651,Z5435,Z651,Z651⟩,⟨(R u96 Z1548 96),Z6308,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,(R Z7147 u118 118),Z2335,Z2335⟩,⟨Z3679,(R Z7699 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u18 Z1002 18),Z5661,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1809,Z6601,Z1809,Z1809⟩,⟨(R u112 Z2474 112),(R (R Z7257 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4767⟩,⟨⟨Z1199,Z5825,Z1199,Z1199⟩,⟨Z2010,(R (R Z6921 u6 6) u75 75),Z2010,Z2010⟩,⟨Z3006,(R (R Z7347 u75 75) u116 116),Z3006,Z3006⟩,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z5146,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1255,Z5861,Z1255,Z1255⟩,⟨(R u48 Z2038 48),(R Z6962 u6 6),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3100 u116 116) u122 122),(R Z7393 u75 75),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨Z351,Z5336,Z351,Z351⟩,⟨(R u96 Z1458 96),(R (R Z6190 u10 10) u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R Z7056 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3434,Z7608,Z3434,Z3434⟩⟩,⟨⟨(R Z719 u74 74),Z5475,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1602 96),Z6420,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7186 u10 10) u74 74) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3829,(R Z7727 u122 122),Z3829,Z3829⟩⟩,⟨⟨Z1099,Z5721,Z1099,Z1099⟩,⟨Z1873,Z6652,Z1873,Z1873⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7277 u10 10) u74 74),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4858⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5218,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1330 u10 10),(R (R (R Z6036 u6 6) u10 10) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2083,(R Z6981 u6 6),Z2083,Z2083⟩,⟨(R Z3155 u117 117),(R Z7431 u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u65 Z452 65),Z5376,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R (R Z6220 u10 10) u74 74),Z1500,Z1500⟩,⟨(R u112 Z2285 112),Z7078,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3514,Z7652,Z3514,Z3514⟩⟩,⟨⟨(R Z775 u75 75),Z5538,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1644 96),(R Z6472 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),(R (R Z7218 u10 10) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3880,Z7792,Z3880,Z3880⟩⟩,⟨⟨Z1154,Z5748,Z1154,Z1154⟩,⟨Z1932,(R Z6704 u122 122),Z1932,Z1932⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7295 u75 75),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4919⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5243,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1376,(R (R Z6102 u10 10) u74 74),Z1376,Z1376⟩,⟨Z2142,(R Z7009 u6 6),Z2142,Z2142⟩,⟨Z3229,Z7460,Z3229,Z3229⟩⟩,⟨⟨Z622,Z5414,Z622,Z622⟩,⟨Z1517,(R (R Z6269 u75 75) u116 116),Z1517,Z1517⟩,⟨Z2317,Z7119,Z2317,Z2317⟩,⟨Z3617,Z7669,Z3617,Z3617⟩⟩,⟨⟨Z941,Z5597,Z941,Z941⟩,⟨(R u114 (R u98 Z1750 98) 114),Z6572,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u112 Z2437 112),(R (R (R Z7235 u10 10) u74 74) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4746,(R (R Z7824 u118 118) u122 122),Z4746,Z4746⟩⟩,⟨⟨Z1186,Z5787,Z1186,Z1186⟩,⟨Z1989,(R (R (R Z6908 u6 6) u10 10) u74 74),Z1989,Z1989⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z7328 u75 75),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩,Z4956⟩⟩,⟨⟨⟨Z330,Z5291,Z330,Z330⟩,⟨(R u32 Z1414 32),Z6153,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,(R (R (R Z7037 u10 10) u74 74) u75 75),Z2209,Z2209⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7571,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z657,Z5439,Z657,Z657⟩,⟨(R u96 Z1558 96),Z6320,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,Z7151,Z2340,Z2340⟩,⟨Z3707,(R Z7706 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u68 Z1023 68),Z5671,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6612 u118 118),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z7261 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4771⟩,⟨⟨(R u32 Z1210 32),Z5830,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,(R (R (R Z6927 u6 6) u75 75) u118 118),Z2016,Z2016⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7363 u75 75),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u68 Z176 68),Z5189,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5866,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2047 48),(R Z6967 u6 6),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3108,Z7416,Z3108,Z3108⟩⟩,⟨⟨(R Z377 u6 6),Z5357,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1477,(R (R Z6199 u10 10) u74 74),Z1477,Z1477⟩,⟨(R u48 Z2254 48),(R Z7061 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3451,(R Z7612 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z724,Z5484,Z724,Z724⟩,⟨(R u96 Z1606 96),(R Z6427 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R (R Z7191 u10 10) u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3858,(R Z7770 u116 116),Z3858,Z3858⟩⟩,⟨⟨Z1124,Z5728,Z1124,Z1124⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6668 u116 116),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2754,(R (R (R Z7281 u10 10) u74 74) u116 116),Z2754,Z2754⟩,Z4903⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5222,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),(R Z6044 u6 6),(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6986 u6 6) u116 116),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3163,Z7436,Z3163,Z3163⟩⟩,⟨⟨Z522,Z5393,Z522,Z522⟩,⟨Z1505,(R (R (R Z6224 u10 10) u74 74) u122 122),Z1505,Z1505⟩,⟨Z2300,Z7099,Z2300,Z2300⟩,⟨Z3543,(R Z7657 u122 122),Z3543,Z3543⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5560,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z6488,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7222 u10 10) u74 74) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3885,Z7802,Z3885,Z3885⟩⟩,⟨⟨Z1163,Z5760,Z1163,Z1163⟩,⟨(R u98 Z1951 98),(R (R (R Z6884 u6 6) u10 10) u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7302 u75 75) u118 118),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4923⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5252,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1390,(R Z6108 u75 75),Z1390,Z1390⟩,⟨(R u98 Z2164 98),(R Z7014 u6 6),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3248,(R Z7471 u122 122),Z3248,Z3248⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5418,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1522 32),(R (R Z6284 u75 75) u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z7138,Z2327,Z2327⟩,⟨Z3652,(R Z7677 u116 116),Z3652,Z3652⟩⟩,⟨⟨Z967,Z5647,Z967,Z967⟩,⟨Z1765,(R Z6580 u116 116),Z1765,Z1765⟩,⟨(R u48 Z2461 48),(R (R Z7240 u10 10) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z4750,(R (R Z7841 u116 116) u122 122),Z4750,Z4750⟩⟩,⟨⟨Z1190,Z5810,Z1190,Z1190⟩,⟨Z1993,(R (R (R (R Z6912 u6 6) u10 10) u74 74) u118 118),Z1993,Z1993⟩,⟨Z2959,(R Z7334 u75 75),Z2959,Z2959⟩,Z4961⟩⟩,⟨⟨⟨Z336,Z5305,Z336,Z336⟩,⟨(R u32 Z1430 32),Z6165,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,(R (R Z7042 u10 10) u74 74),Z2223,Z2223⟩,⟨Z3331,Z7580,Z3331,Z3331⟩⟩,⟨⟨Z666,Z5448,Z666,Z666⟩,⟨Z1570,(R Z6332 u118 118),Z1570,Z1570⟩,⟨Z2344,(R Z7159 u116 116),Z2344,Z2344⟩,⟨Z3719,Z7710,Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5684,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1826,(R Z6620 u122 122),Z1826,Z1826⟩,⟨(R u112 Z2482 112),(R (R Z7265 u10 10) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4777⟩,⟨⟨(R u32 Z1221 32),Z5834,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,(R Z6934 u6 6),Z2020,Z2020⟩,⟨Z3044,(R Z7368 u75 75),Z3044,Z3044⟩,Z5065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5071,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u96 Z1238 96),Z5853,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2026,(R (R Z6941 u6 6) u118 118),Z2026,Z2026⟩,⟨Z3054,(R Z7375 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z344,Z5312,Z344,Z344⟩,⟨(R u96 Z1445 96),(R (R Z6181 u10 10) u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u75 75),(R (R (R Z7048 u10 10) u74 74) u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3341,Z7586,Z3341,Z3341⟩⟩,⟨⟨Z671,Z5462,Z671,Z671⟩,⟨(R u32 Z1577 32),Z6344,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7179 u10 10) u74 74) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3759,Z7717,Z3759,Z3759⟩⟩,⟨⟨(R Z1089 u81 81),Z5700,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u98 Z1845 98),(R Z6632 u116 116),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2645,(R (R Z7270 u10 10) u74 74),Z2645,Z2645⟩,Z4782⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z5200,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5872,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2065 112),(R Z6973 u6 6),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7421,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u68 Z386 68),Z5365,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1486,(R (R Z6205 u10 10) u74 74),Z1486,Z1486⟩,⟨(R u112 Z2269 112),Z7070,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3458,Z7629,Z3458,Z3458⟩⟩,⟨⟨Z749,Z5497,Z749,Z749⟩,⟨(R u32 Z1634 32),Z6444,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7197 u10 10) u74 74) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3863,Z7775,Z3863,Z3863⟩⟩,⟨⟨(R Z1145 u118 118),Z5740,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6684 u118 118),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2787,(R (R (R Z7287 u10 10) u74 74) u122 122),Z2787,Z2787⟩,Z4911⟩⟩,⟨⟨⟨Z275,Z5234,Z275,Z275⟩,⟨Z1364,(R (R Z6080 u6 6) u116 116),Z1364,Z1364⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7001 u6 6),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3205 u118 118) u122 122),Z7442,(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5405,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1510,(R Z6248 u75 75),Z1510,Z1510⟩,⟨Z2308,Z7107,Z2308,Z2308⟩,⟨Z3591,(R Z7662 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5565,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),(R Z6512 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),(R (R Z7227 u10 10) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4736,(R Z7812 u122 122),Z4736,Z4736⟩⟩,⟨⟨Z1172,Z5767,Z1172,Z1172⟩,⟨(R u98 Z1963 98),(R (R Z6896 u6 6) u118 118),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2840,(R Z7320 u75 75),Z2840,Z2840⟩,Z4930⟩⟩,⟨⟨⟨Z320,Z5265,Z320,Z320⟩,⟨Z1404,Z6136,Z1404,Z1404⟩,⟨Z2192,(R Z7021 u6 6),Z2192,Z2192⟩,⟨Z3261,(R (R Z7476 u116 116) u122 122),Z3261,Z3261⟩⟩,⟨⟨Z647,Z5432,Z647,Z647⟩,⟨(R u32 Z1535 32),Z6304,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,Z7143,Z2332,Z2332⟩,⟨Z3660,Z7687,Z3660,Z3660⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5658,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6596,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2471 48),(R (R (R Z7245 u10 10) u74 74) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4761⟩,⟨⟨Z1196,Z5819,Z1196,Z1196⟩,⟨Z2004,(R (R Z6917 u6 6) u75 75),Z2004,Z2004⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7342 u75 75),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z4974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1245 96),Z5857,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,(R Z6945 u6 6),Z2030,Z2030⟩,⟨Z3077,(R (R Z7388 u75 75) u118 118),Z3077,Z3077⟩⟩,⟨⟨Z348,Z5324,Z348,Z348⟩,⟨(R u96 Z1452 96),(R (R Z6186 u10 10) u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u75 75),(R (R Z7052 u10 10) u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3395,(R Z7600 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z705,Z5470,Z705,Z705⟩,⟨(R u96 Z1599 96),Z6408,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R (R (R (R Z7183 u10 10) u74 74) u75 75) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3763,(R Z7721 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5706,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u98 (R u68 Z1857 68) 98),(R Z6644 u122 122),(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7274 u10 10) u74 74),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4848⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5211,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1307,(R Z6032 u6 6),Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R Z6978 u6 6),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3147,(R Z7428 u116 116),Z3147,Z3147⟩⟩,⟨⟨Z403,Z5371,Z403,Z403⟩,⟨Z1491,(R (R (R Z6212 u10 10) u74 74) u116 116),Z1491,Z1491⟩,⟨(R u112 Z2279 112),Z7075,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3465,Z7635,Z3465,Z3465⟩⟩,⟨⟨(R Z772 u75 75),Z5504,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1639 32),Z6460,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,(R (R Z7201 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3876,(R Z7783 u116 116),Z3876,Z3876⟩⟩,⟨⟨Z1149,Z5744,Z1149,Z1149⟩,⟨(R (R Z1923 u97 97) u117 117),Z6696,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2807,(R (R (R Z7291 u10 10) u74 74) u122 122),Z2807,Z2807⟩,Z4915⟩⟩,⟨⟨⟨Z288,Z5239,Z288,Z288⟩,⟨Z1373,(R Z6096 u6 6),Z1373,Z1373⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7006 u6 6) u122 122),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z7456 u118 118),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5411,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1514,(R Z6264 u75 75),Z1514,Z1514⟩,⟨Z2313,(R Z7112 u116 116),Z2313,Z2313⟩,⟨Z3614,Z7666,Z3614,Z3614⟩⟩,⟨⟨(R u18 (R u2 Z900 2) 18),Z5582,(R u18 (R u2 Z900 2) 18),(R u18 (R u2 Z900 2) 18)⟩,⟨(R u96 Z1657 96),Z6528,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7232 u10 10) u74 74) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4742,(R Z7816 u122 122),Z4742,Z4742⟩⟩,⟨⟨Z1178,Z5779,Z1178,Z1178⟩,⟨Z1978,(R (R (R Z6904 u6 6) u10 10) u74 74),Z1978,Z1978⟩,⟨Z2865,(R Z7325 u75 75),Z2865,Z2865⟩,Z4935⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5287,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R Z1410 u75 75),(R Z6148 u116 116),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2203,(R (R Z7031 u6 6) u122 122),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7487 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z652,Z5436,Z652,Z652⟩,⟨(R u96 Z1549 96),Z6313,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,Z7148,Z2336,Z2336⟩,⟨Z3680,Z7703,Z3680,Z3680⟩⟩,⟨⟨(R u18 Z1004 18),Z5666,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6604,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z7258 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4768⟩,⟨⟨Z1200,Z5826,Z1200,Z1200⟩,⟨Z2013,(R (R Z6923 u6 6) u75 75),Z2013,Z2013⟩,⟨Z3009,(R Z7349 u75 75),Z3009,Z3009⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u68 Z173 68),Z5147,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5863,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2039 48),(R Z6964 u6 6),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3101 u122 122),(R Z7394 u75 75),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z352,Z5337,Z352,Z352⟩,⟨Z1463,(R (R Z6191 u10 10) u74 74),Z1463,Z1463⟩,⟨(R u48 Z2248 48),(R Z7057 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3436,(R Z7609 u122 122),Z3436,Z3436⟩⟩,⟨⟨(R Z720 u74 74),Z5478,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1603 96),Z6424,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7187 u10 10) u74 74) u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3830,Z7728,Z3830,Z3830⟩⟩,⟨⟨(R u18 Z1102 18),Z5724,(R u18 Z1102 18),(R u18 Z1102 18)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6656 u116 116) u118 118),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2748,(R (R (R (R Z7278 u10 10) u74 74) u116 116) u118 118),Z2748,Z2748⟩,Z4875⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5219,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R Z6037 u6 6) u75 75),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2084,(R Z6983 u6 6),Z2084,Z2084⟩,⟨(R (R Z3156 u117 117) u121 121),Z7432,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5381,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1501,(R (R (R Z6221 u10 10) u74 74) u122 122),Z1501,Z1501⟩,⟨(R u112 Z2286 112),Z7081,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3515,Z7653,Z3515,Z3515⟩⟩,⟨⟨Z777,Z5543,Z777,Z777⟩,⟨(R u96 Z1645 96),(R Z6476 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R (R Z7219 u10 10) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3881,(R Z7794 u122 122),Z3881,Z3881⟩⟩,⟨⟨Z1159,Z5749,Z1159,Z1159⟩,⟨(R Z1945 u34 34),(R Z6705 u122 122),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7296 u75 75),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4920⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5244,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1380,(R (R Z6103 u10 10) u74 74),Z1380,Z1380⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z7010 u6 6) u116 116),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3234,(R Z7468 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z628,Z5415,Z628,Z628⟩,⟨Z1518,(R (R Z6272 u75 75) u116 116),Z1518,Z1518⟩,⟨Z2318,Z7121,Z2318,Z2318⟩,⟨Z3618,(R Z7670 u122 122),Z3618,Z3618⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5603,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z6573,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u48 Z2456 48),(R (R Z7236 u10 10) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z4747,(R Z7830 u122 122),Z4747,Z4747⟩⟩,⟨⟨Z1187,Z5788,Z1187,Z1187⟩,⟨Z1990,(R (R (R Z6909 u6 6) u10 10) u74 74),Z1990,Z1990⟩,⟨(R Z2890 u118 118),(R (R Z7329 u75 75) u122 122),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4957⟩⟩,⟨⟨⟨Z333,Z5298,Z333,Z333⟩,⟨(R u32 Z1419 32),Z6156,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,(R (R Z7038 u10 10) u74 74),Z2214,Z2214⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7575 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z660,Z5440,Z660,Z660⟩,⟨(R u96 Z1559 96),Z6322,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,(R Z7152 u116 116),Z2341,Z2341⟩,⟨Z3708,(R Z7707 u118 118),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5679,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z1817 u97 97) u115 115),Z6613,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2479 112),(R (R (R Z7262 u10 10) u74 74) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4773⟩,⟨⟨(R u32 Z1216 32),Z5831,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,(R (R Z6928 u6 6) u75 75),Z2017,Z2017⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7364 u75 75) u116 116),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5193,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1281,Z5867,Z1281,Z1281⟩,⟨(R u48 Z2050 48),(R (R Z6968 u6 6) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3109,(R Z7417 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z378 u4 4),Z5359,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1481,(R (R Z6200 u10 10) u74 74),Z1481,Z1481⟩,⟨(R u48 Z2255 48),(R (R Z7062 u75 75) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3452,(R Z7613 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z735,Z5486,Z735,Z735⟩,⟨(R u96 Z1607 96),(R Z6428 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R (R Z7193 u10 10) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3859,(R Z7771 u118 118),Z3859,Z3859⟩⟩,⟨⟨Z1129,Z5729,Z1129,Z1129⟩,⟨Z1899,(R Z6672 u116 116),Z1899,Z1899⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z7282 u10 10) u74 74) u116 116),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4904⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5227,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),(R Z6056 u6 6),(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,⟨Z2110,(R (R Z6987 u6 6) u118 118),Z2110,Z2110⟩,⟨Z3180,Z7437,Z3180,Z3180⟩⟩,⟨⟨Z531,Z5394,Z531,Z531⟩,⟨Z1506,(R (R Z6228 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2302,Z7100,Z2302,Z2302⟩,⟨Z3563,Z7658,Z3563,Z3563⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5561,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z6492,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R (R Z7223 u10 10) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3886,(R (R Z7803 u116 116) u118 118),Z3886,Z3886⟩⟩,⟨⟨Z1164,Z5763,Z1164,Z1164⟩,⟨Z1954,(R (R Z6885 u6 6) u75 75),Z1954,Z1954⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7303 u75 75),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4924⟩⟩,⟨⟨⟨Z300,Z5261,Z300,Z300⟩,⟨Z1395,Z6120,Z1395,Z1395⟩,⟨(R u98 Z2167 98),(R Z7015 u6 6),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3251,Z7472,Z3251,Z3251⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5423,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1523 32),(R Z6288 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R Z7139 u116 116),Z2328,Z2328⟩,⟨Z3653,(R Z7680 u118 118),Z3653,Z3653⟩⟩,⟨⟨Z979,Z5648,Z979,Z979⟩,⟨Z1770,(R Z6581 u118 118),Z1770,Z1770⟩,⟨(R u48 Z2463 48),(R (R Z7241 u10 10) u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z4751,(R Z7848 u118 118),Z4751,Z4751⟩⟩,⟨⟨Z1191,Z5812,Z1191,Z1191⟩,⟨Z1995,(R (R (R Z6913 u6 6) u10 10) u74 74),Z1995,Z1995⟩,⟨Z2962,(R Z7335 u75 75),Z2962,Z2962⟩,Z4969⟩⟩,⟨⟨⟨Z340,Z5306,Z340,Z340⟩,⟨(R u32 Z1431 32),Z6168,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R (R Z7044 u10 10) u74 74),Z2226,Z2226⟩,⟨Z3333,Z7581,Z3333,Z3333⟩⟩,⟨⟨Z667,Z5456,Z667,Z667⟩,⟨(R u32 Z1573 32),Z6333,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,(R (R (R Z7173 u10 10) u74 74) u75 75),Z2345,Z2345⟩,⟨Z3733,Z7711,Z3733,Z3733⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5693,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1839 u34 34),Z6624,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2483 112),(R (R (R Z7266 u10 10) u74 74) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4778⟩,⟨⟨(R u96 Z1229 96),Z5836,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,(R Z6935 u6 6),Z2021,Z2021⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7369 u75 75),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29538 ok29538)
