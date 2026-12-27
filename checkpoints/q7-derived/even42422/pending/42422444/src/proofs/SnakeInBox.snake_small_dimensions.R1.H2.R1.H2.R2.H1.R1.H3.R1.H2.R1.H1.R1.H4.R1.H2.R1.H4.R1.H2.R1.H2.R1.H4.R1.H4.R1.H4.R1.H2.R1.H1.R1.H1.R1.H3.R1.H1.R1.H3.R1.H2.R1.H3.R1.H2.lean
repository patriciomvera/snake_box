import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s36841 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3440961) (lf 1071941381091704854) (lf 1138821)) (node (lf 89464347826477860678565896) (lf 9371765731446508404766) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129206509478091) (lf 9298239994716249522262) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925315) (lf 747675606019325960) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 1144021519950659638) (lf 8560181047596826542106) (lf 7527046286980775231620)) (node (lf 11879702673) (lf 9372026945722454507560) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 1157555955514064908) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 1126010965704917000) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7822122132367603810436) (lf 9372026932528314974224) (lf 9224471024023693590598) (lf 7822122132367603810436)) (node (lf 8120639541) (lf 8855355985369596788782) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 141301337702422) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 9224281840953506480140) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 121508719730837) (lf 6862972507520915324956) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819226783) (lf 9150566947541339553850) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 1157562554328760358) (lf 6241869909) (lf 6241869909)) (node (lf 69826975227967) (lf 9224281842053018107918) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 319503) (lf 3391835) (lf 1044926379994693654) (lf 319503)) (node (lf 475182) (lf 9371864810638310735902) (lf 475182) (lf 475182)) (node (lf 630859) (lf 88521021857818) (lf 630859) (lf 630859)) (node (lf 132506789388489) (lf 1044916484389896200) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927837190414786698) (lf 5829873768000938803216) (lf 8560181053094384680996) (lf 927837190414786698)) (node (lf 102266796671122) (lf 9297969755648862617644) (lf 102266796671122) (lf 102266796671122)) (node (lf 1728595) (lf 891801246435426318) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8781289767206029213708) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210760) (lf 7527028270378879615000) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341787) (lf 9298276001523035996206) (lf 4228341787) (lf 4228341787)) (node (lf 14564384981) (lf 1157516374034399258) (lf 14564384981) (lf 14564384981)) (node (lf 136905641238713) (lf 7748299121773691174926) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614550798350) (lf 8043618171436002656284) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 8855392028460266979400) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 1157540566511796298) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 1098959680723664916) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10403045515) (lf 3408249) (lf 1107996566926999574) (lf 10403045515)) (node (lf 846773498580074636) (lf 7527046293573482151976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 108862456250376) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 738675003700232200) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674638256168252850316) (lf 9297870661063897497616) (lf 8560181054193896308774) (lf 7674638256168252850316)) (node (lf 12685058197) (lf 9150503889449974857772) (lf 12685058197) (lf 12685058197)) (node (lf 6241820755) (lf 141297176461332) (lf 6241820755) (lf 6241820755)) (node (lf 68177573347380) (lf 1044912086343401484) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 120407194837147) (lf 9298077831044803428376) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 9298239976024551850036) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 1157560354500165658) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578857147) (lf 1125977980355657742) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 29140078370853) (lf 9150566931048665137180) (lf 29140078370853) (lf 29140078370853)) (node (lf 688204) (lf 9298086866831360507980) (lf 688204) (lf 688204)) (node (lf 14967038159) (lf 1157560359734657128) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 7748371182666264117268) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112710479093899) (lf 3441023) (lf 6125057707475405668378) (lf 112710479093899)) (node (lf 1071961176731410598) (lf 7896107275837910876200) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439695047) (lf 88520081457164) (lf 122609439695047) (lf 122609439695047)) (node (lf 69276749652014) (lf 1071947978161569800) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 46182978224149) (lf 9297996761853464100880) (lf 7748542346939895201862) (lf 46182978224149)) (node (lf 11437260579666835849238) (lf 9298239971626505338924) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1098999269653364884) (lf 1157555956050935828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 7748380185467472363532) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286173) (lf 7822131141761518780444) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 9372080996614564446262) (lf 4228341807) (lf 4228341807)) (node (lf 121510733373595) (lf 1157560355171254308) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389566557) (lf 7305658328797149446158) (lf 8389566557) (lf 8389566557))) (node (node (lf 1026919682631049348) (lf 9297933719155262193694) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047094345) (lf 8855419053356566134862) (lf 7047094345) (lf 7047094345)) (node (lf 2105567) (lf 76967290437640) (lf 2105567) (lf 2105567)) (node (lf 3408159) (lf 9002902902068126203924) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 747687700647411734) (lf 1597579)) (node (lf 128104984289447) (lf 7822257243650597011486) (lf 128104984289447) (lf 128104984289447)) (node (lf 129206375243915) (lf 9150666044325327929434) (lf 129206375243915) (lf 129206375243915)) (node (lf 15638241445) (lf 1044913185854963720) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154255887) (lf 981902379597906006) (lf 7748542322750639390746) (lf 3154255887)) (node (lf 16174686381) (lf 6862972516317008347180) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 666610812391161870) (lf 5436416017) (lf 5436416017)) (node (lf 7584211025) (lf 1108000964973576200) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230220957885309060) (lf 6862891440528599253016) (lf 9002956974950468698186) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 8855364992568851546158) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270019068102) (lf 141303216979990) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1117028513516011702) (lf 9076743917160580661260) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8117414157133615890572) (lf 6862999529118679597084) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516153) (lf 9298239979323086733370) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 945864784204152902) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186097745982) (lf 9076743918260092289038) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 581671) (lf 3408225) (lf 1125991174495322134) (lf 581671)) (node (lf 368677) (lf 9371873817837565493278) (lf 368677) (lf 368677)) (node (lf 663629) (lf 141303619682337) (lf 663629) (lf 663629)) (node (lf 128108474212521) (lf 1125981278890524680) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9346855575561) (lf 7379400270195359711248) (lf 9224263839749136498724) (lf 9346855575561)) (node (lf 133053390700690) (lf 7896044227642150830124) (lf 133053390700690) (lf 133053390700690)) (node (lf 6040485971) (lf 945844441963970574) (lf 6040485971) (lf 6040485971)) (node (lf 2023667) (lf 6124985642184786214924) (lf 2023667) (lf 2023667))) (node (node (lf 972878685320454292) (lf 7379481339386699038744) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 11585104751533025091610) (lf 8043618184630142189620) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368585) (lf 1157533966220705818) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 9076464695083194810382) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191210140627843104910) (lf 9371783744745506291740) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 9150548940839411433544) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 1157555959674814538) (lf 8523604059) (lf 8523604059)) (node (lf 2105597) (lf 6125012668180596998164) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1155085) (lf 3506553) (lf 1098993765584617494) (lf 1155085)) (node (lf 7449468967) (lf 9150368779262130241576) (lf 7449468967) (lf 7449468967)) (node (lf 61028197556295) (lf 115459526115336) (lf 61028197556295) (lf 61028197556295)) (node (lf 7583932461) (lf 1125984577425457160) (lf 7583932461) (lf 7583932461))) (node (node (lf 1220755) (lf 6862963493724590800912) (lf 9224263840848648126502) (lf 1220755)) (node (lf 16443154581) (lf 9298086849239174463532) (lf 16443154581) (lf 16443154581)) (node (lf 7852499029) (lf 738678859507204116) (lf 7852499029) (lf 7852499029)) (node (lf 139104933028053) (lf 1125976880844029964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407060603019) (lf 9371927857734559154200) (lf 120407060603019) (lf 120407060603019)) (node (lf 8389107757) (lf 8855337975369133785142) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 747687706754334756) (lf 67626072694859) (lf 67626072694859)) (node (lf 138004481663163) (lf 7748326143371455447054) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 99517413531813) (lf 9372026939125384740892) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839118407) (lf 9298113888429124780108) (lf 5839118407) (lf 5839118407)) (node (lf 14966972575) (lf 1099009159620100206) (lf 14966972575) (lf 14966972575)) (node (lf 3408153) (lf 9224110708565712601108) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112709673787525) (lf 878288798419763216) (lf 8560027925209495666714) (lf 112709673787525)) (node (lf 1450033) (lf 7822338313941447966760) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 738667307118895116) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 909835981346619400) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516339626131) (lf 7822338300747308433424) (lf 9076707920249398837318) (lf 99516339626131)) (node (lf 135802102669479) (lf 7822230230848925761582) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907539) (lf 1157562553120800788) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511223) (lf 7453376395475658784780) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537051025421) (lf 9150296715071022415900) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309023) (lf 8043699252721969889338) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 1157533967026012198) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067245757) (lf 9002758783581515202574) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 29689901285415) (lf 7600842271570151194654) (lf 29689901285415) (lf 29689901285415)) (node (lf 128107668906183) (lf 9372026966613175435342) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105565) (lf 891789696731021320) (lf 2105565) (lf 2105565)) (node (lf 3506473) (lf 8560199058696801173524) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 11074117765) (lf 3490127) (lf 1044925280483049494) (lf 11074117765)) (node (lf 828759099802173604) (lf 9150422816960100646942) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8634058124478226456770) (lf 9372063002007264231514) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642313) (lf 1125977980355592200) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3154370575) (lf 1144046259834699888) (lf 8781695098869074690074) (lf 3154370575)) (node (lf 12550856885) (lf 8855220876281263800364) (lf 12550856885) (lf 12550856885)) (node (lf 16174948559) (lf 88520215674894) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 1099009158747635720) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3691192343) (lf 9371648634557661675544) (lf 9003056058540317540434) (lf 3691192343)) (node (lf 12416622761) (lf 9150539919346505515054) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 137449758998550) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393817) (lf 9076870017950147264524) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52228882915351) (lf 7379517370382741323804) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 9372080998813587701818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 1071965573770756166) (lf 14832853205) (lf 14832853205)) (node (lf 140204578824383) (lf 693635708220522516) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4899151881) (lf 3514795) (lf 1071965570347876374) (lf 4899151881)) (node (lf 3020201997) (lf 9150566932148176764958) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 88520215609352) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 108856348950536) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44533509398537) (lf 8043483056850111528976) (lf 9224281854147646013476) (lf 44533509398537)) (node (lf 64324987297813) (lf 9371783753541599313964) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605361361107) (lf 1157555955648282638) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 8781316788803793485836) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 9371765728147973521432) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 8855355988668131672116) (lf 12819325083) (lf 12819325083)) (node (lf 14564270233) (lf 1157540563290570778) (lf 14564270233) (lf 14564270233)) (node (lf 68727731871803) (lf 747675606019391502) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 8043699236229295472668) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 9371927884122838220872) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 1044950573076250706) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 8559982885914686996500) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 1099005860212703254) (lf 42334217805837)) (node (lf 97318524477583) (lf 7379535391378320605224) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556239) (lf 141303216979976) (lf 61028197556239) (lf 61028197556239)) (node (lf 7516815404) (lf 945846087204503560) (lf 7516815404) (lf 7516815404))) (node (node (lf 1728659) (lf 9297933711458680799248) (lf 8781596026274342125606) (lf 1728659)) (node (lf 103915996881045) (lf 8043744281021662281772) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 909808493555621908) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 8559982881516640485388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120409073901723) (lf 6346391615862070296604) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 9298077847537477845046) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961290) (lf 909817293339967524) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372081034554964132026) (lf 6125057700878335901710) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229469349) (lf 8043537107742221467678) (lf 125906229469349) (lf 125906229469349)) (node (lf 113263121064130) (lf 8855419052257054507084) (lf 113263121064130) (lf 113263121064130)) (node (lf 778273) (lf 1157562559160598638) (lf 778273) (lf 778273)) (node (lf 3522841) (lf 8560036929110215540756) (lf 3522841) (lf 3522841)))) (node (node (node (lf 95118293049477) (lf 981891931620196380) (lf 7305658335394219212826) (lf 95118293049477)) (node (lf 7583703087) (lf 9371864816135868874792) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491791) (lf 1157516373094875148) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507191861423) (lf 1098987168514752520) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117108525703317) (lf 8043708236831480463376) (lf 9002956972751445442630) (lf 117108525703317)) (node (lf 135802505322663) (lf 8855274920576303972398) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 141298250317846) (lf 65426780905495) (lf 65426780905495)) (node (lf 69277286588470) (lf 9002902897670079692812) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 85837127663781805736280076) (lf 7379454319987958022172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 8043708259921224646714) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 1157540564095877158) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 8560181040999756775438) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12215238823) (lf 9371729702649489375262) (lf 12215238823) (lf 12215238823)) (node (lf 127557846040777) (lf 9298140914424935563348) (lf 127557846040777) (lf 127557846040777)) (node (lf 1777825) (lf 1071933684510195720) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 8781596016378737475604) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 188425) (lf 3359063) (lf 1125990074983677974) (lf 188425)) (node (lf 3959808045) (lf 8043681222930297585694) (lf 3959808045) (lf 3959808045)) (node (lf 8634058124478159274122) (lf 9372081028500401651824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 65978214719560) (lf 747678904554258440) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 113811198697611) (lf 7600743184681767469072) (lf 8560036937906308562980) (lf 113811198697611)) (node (lf 16308986037) (lf 7527082324569524437036) (lf 16308986037) (lf 16308986037)) (node (lf 14027432081) (lf 738678859104550926) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 5460875833932270125068) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47832447049751) (lf 8043492068447412797464) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 9371927869829187059758) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 738675009941438490) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 6051198666989325418510) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696838159) (lf 7527109337371195686940) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564833) (lf 9298077857433082495048) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 1157560357452955718) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 909808493555531796) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 945866977925742614) (lf 40134926082057)) (node (lf 103365905588388) (lf 9372026940224896368670) (lf 103365905588388) (lf 103365905588388)) (node (lf 114362968260748) (lf 17247158280) (lf 114362968260748) (lf 114362968260748)) (node (lf 1117020815994978472) (lf 130849265860616) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 82209907429036952849055752) (lf 6862900443329807499280) (lf 9224317882944665042980) (lf 82209907429036952849055752)) (node (lf 12416622757) (lf 7600977387255553949740) (lf 12416622757) (lf 12416622757)) (node (lf 8929206032956583854226) (lf 1157560353694859278) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329169461) (lf 747674506507763724) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 49481915793435) (lf 7896107267041817853976) (lf 49481915793435) (lf 49481915793435)) (node (lf 1126004373065261210) (lf 8855364995867386429492) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978123) (lf 1157555956453589018) (lf 67626206978123) (lf 67626206978123)) (node (lf 69277487677498) (lf 1044913185855029262) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1319069) (lf 8043708243428550230044) (lf 1319069) (lf 1319069)) (node (lf 5704884297) (lf 9298276015816687157320) (lf 5704884297) (lf 5704884297)) (node (lf 14967070935) (lf 1157560358258262098) (lf 14967070935) (lf 14967070935)) (node (lf 3383707) (lf 9224065672569438814228) (lf 3383707) (lf 3383707)))) (node (node (node (lf 86321394720907) (lf 3539325) (lf 1126030756914511894) (lf 86321394720907)) (node (lf 131404458746023) (lf 9297996775047603634216) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300559) (lf 141304022384648) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 891803990382395400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 9371765723749927010320) (lf 8781695105466144456742) (lf 46732801155093)) (node (lf 1499191) (lf 8855419034664868462636) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 1157540562887917588) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040563618513108) (lf 8560027917512914272268) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8043618172539944263826) (lf 6862900449926877265948) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16980091061) (lf 8855419040162426601526) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 1071946882073083940) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615733) (lf 8781388847497343172622) (lf 8389615733) (lf 8389615733))) (node (node (lf 810742502202318980) (lf 7527046288075924013086) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973286983) (lf 9372026965513663807564) (lf 5973286983) (lf 5973286983)) (node (lf 106390194915959185433296928) (lf 1126035157578367094) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 7453376399873705295892) (lf 3473693) (lf 3473693)))) (node (node (node (lf 6346382602072256233604) (lf 981891931754414110) (lf 9002758790178584969242) (lf 6346382602072256233604)) (node (lf 7583703081) (lf 8855419032465845207080) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 945844441829752844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 1044946171204288520) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108525670533) (lf 8855419019271705673744) (lf 9003056051943247773766) (lf 117108525670533)) (node (lf 3825655833) (lf 8855337970971087274030) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 108862456250390) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672215) (lf 8560199054298754662412) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121506572230797) (lf 8043555121041219354652) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 8855392020763685584954) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 1157555957258895398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243728991) (lf 7748542316153569624078) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 57727112241161) (lf 6863008537417445982238) (lf 57727112241161) (lf 57727112241161)) (node (lf 5235114059) (lf 9298276022413756923988) (lf 5235114059) (lf 5235114059)) (node (lf 1925349) (lf 666610811518697480) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 891797393312530454) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1204357) (lf 3473729) (lf 1098962979258581014) (lf 1204357)) (node (lf 97318121824421) (lf 7379535385880762466334) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813212455051) (lf 9372026971011221946454) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990851) (lf 891790796242665480) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980976582788) (lf 981891933633462330) (lf 8781541976481743814682) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 9298275998224501112872) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 1157559254048997388) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696787118) (lf 1044950569250865160) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7822230220957885309074) (lf 9298275985030361579536) (lf 9224480031222948347974) (lf 7822230220957885309074)) (node (lf 3825541145) (lf 9298077843139431333934) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 127554154201110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310192311) (lf 8560235083095773691916) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117288054694580748428) (lf 7379481341585722294300) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325167) (lf 9298140900131284402234) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 909835981346619425) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634747998) (lf 8560235084195285319694) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 581647) (lf 3490139) (lf 1071947978161569814) (lf 581647)) (node (lf 1417261) (lf 8043708244528061857822) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 141300800765985) (lf 5167996941) (lf 5167996941)) (node (lf 132506789388457) (lf 1071938082556772360) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927837191354318991) (lf 6346382602065745772560) (lf 8781541981979301953572) (lf 927837191354318991)) (node (lf 133053390700724) (lf 7527091331768779194412) (lf 133053390700724) (lf 133053390700724)) (node (lf 50033618231379) (lf 1157533965415399438) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007283) (lf 9002650696090946486284) (lf 2007283) (lf 2007283))) (node (node (lf 84628054252200188107194376) (lf 7822176175558769311768) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8254906427) (lf 9372062977818008420398) (lf 8254906427) (lf 8254906427)) (node (lf 14564384969) (lf 891797393312587802) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360888) (lf 8559955861018387841038) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614550765582) (lf 8855274910680699322396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 9150539933640156676168) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 1044946175029739594) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 1107966880112623636) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 1126010965704917014) (lf 13624270987)) (node (lf 1433647) (lf 8855211866882985787432) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 141300532297736) (lf 44535523139655) (lf 44535523139655)) (node (lf 137454927306954) (lf 747682203089190920) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 936845490254913678) (lf 9371657637358869921808) (lf 8781541983078813581350) (lf 936845490254913678)) (node (lf 16443220149) (lf 9298077842039919706156) (lf 16443220149) (lf 16443220149)) (node (lf 7852433491) (lf 725164212334313492) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576213) (lf 1071933684510277644) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 102814874558611) (lf 9371864807339775852568) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 9372026952319524274228) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195851) (lf 1125988427864424474) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204578791643) (lf 6051225688587089690638) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 2953117733) (lf 9298140883638609985564) (lf 2953117733) (lf 2953117733)) (node (lf 1630279) (lf 8043735291414593568844) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1126027460996972648) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 8560027921910960783380) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112711552835723) (lf 3473791) (lf 7305649328194964455450) (lf 112711552835723)) (node (lf 1071953480082833550) (lf 8855337967672552390696) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532717255) (lf 141296639590412) (lf 131405532717255) (lf 131405532717255)) (node (lf 61580100878382) (lf 1098969576328445960) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 46182978256917) (lf 9371783738148436525072) (lf 8560199086184591867974) (lf 46182978256917)) (node (lf 11437512784544570728470) (lf 9372026947921477763116) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1098999269854716052) (lf 1098966829697499156) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9298276040562678857908) (lf 8560036924712169029644) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15944730714125) (lf 7895918118056491204636) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 8043681238323460374586) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 1125990077601628196) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389566525) (lf 7453232281387094294542) (lf 8389566525) (lf 8389566525))) (node (node (lf 1368103) (lf 9371720695450234617886) (lf 1368103) (lf 1368103)) (node (lf 7047028745) (lf 9371927887421373104206) (lf 7047028745) (lf 7047028745)) (node (lf 1826977) (lf 693631310173929480) (lf 1826977) (lf 1826977)) (node (lf 3490079) (lf 9076689878363098628116) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 891802890870751254) (lf 1597587)) (node (lf 128105521160359) (lf 7896044219945569435678) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314800843) (lf 9298239996915272777818) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547813) (lf 1071934784021839880) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 1117010368419266646) (lf 8560199061995336056858) (lf 25840603766799)) (node (lf 11879653521) (lf 7527055302971760164908) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 725160913396727822) (lf 7583965201) (lf 7583965201)) (node (lf 7584210993) (lf 1071984262045827080) (lf 7584210993) (lf 7584210993))) (node (node (lf 2080579607) (lf 7379400274593406222360) (lf 9076743951245441122378) (lf 2080579607)) (node (lf 12416639145) (lf 9150512897748741242926) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101254) (lf 134151224066070) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144050111280234678) (lf 9224317869750525509644) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1302559) (lf 7527082315773431414812) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 9372026955618059157562) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 1157540566243360838) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711701987074490430) (lf 9003056021156922195982) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1677860873) (lf 3440993) (lf 909835981346619414) (lf 1677860873)) (node (lf 499757) (lf 8043735266125826129950) (lf 499757) (lf 499757)) (node (lf 5436448781) (lf 137449759055994) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803273) (lf 84664140349448) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854093) (lf 7526974222785304559632) (lf 7748542328248197529636) (lf 26939175854093)) (node (lf 1482805) (lf 8043618180232095678508) (lf 1482805) (lf 1482805)) (node (lf 6040502355) (lf 1157540562485264398) (lf 6040502355) (lf 6040502355)) (node (lf 16846315731) (lf 7305577262904345001996) (lf 16846315731) (lf 16846315731))) (node (node (lf 118759605141657) (lf 7379508360984463310872) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685107355) (lf 8855274923874838855732) (lf 12685107355) (lf 12685107355)) (node (lf 16711885013) (lf 909815645750247450) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 9224038647673139658766) (lf 2056315) (lf 2056315))) (node (node (lf 999903581619609742) (lf 8043681221830785957916) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1450145) (lf 8855419050058031251528) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 1157559258209747018) (lf 6376087583) (lf 6376087583)) (node (lf 2105593) (lf 7305604288900155785236) (lf 2105593) (lf 2105593)))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 1108000964973576214) (lf 24740957921293)) (node (lf 7449600047) (lf 7379517376979811090472) (lf 7449600047) (lf 7449600047)) (node (lf 43435743043599) (lf 141301337702408) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389238829) (lf 747687700647411720) (lf 8389238829) (lf 8389238829))) (node (node (lf 14161191059) (lf 7527046280379342618640) (lf 7748542329347709157414) (lf 14161191059)) (node (lf 101716973625493) (lf 9371873825534146887724) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852433429) (lf 747686058761961492) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028021) (lf 6125012663782550487052) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073885339) (lf 9372026936926361485336) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 9150485880549023481910) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 1157516374705487908) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501134042) (lf 8559982882616152113166) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 95119098552453) (lf 9372080982320913285148) (lf 95119098552453) (lf 95119098552453)) (node (lf 47284235075655) (lf 9371900864724097204300) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587295) (lf 1157559260625666158) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 7305658332095684329492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95118293082253) (lf 981891930814890000) (lf 8781388854094412939290) (lf 95118293082253)) (node (lf 3288719405) (lf 8855355982071061905448) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 738678858970333196) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192090799) (lf 945864778902454280) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670547) (lf 8043699229632225706000) (lf 9224281872839343685702) (lf 117108525670547)) (node (lf 12819292327) (lf 9297969756748374245422) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003847) (lf 88521021014038) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 7748524300655548481548) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069837) (lf 9297870667660967264284) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 8855355991966666555450) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 909818394999078950) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 9224119712466432475150) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 100617059377319) (lf 8043564129339985739806) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874766045382) (lf 9298276019115222040654) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1810593) (lf 909804095508938760) (lf 1810593) (lf 1810593)) (node (lf 3522857) (lf 8781559987581718446100) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 11074183301) (lf 3539279) (lf 1071946878649925654) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 9297996769550045495326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8043708269824413548682) (lf 9372081016405773746266) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642281) (lf 81365337014280) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 1144052856904466556) (lf 9003056027753991962650) (lf 43433863667727)) (node (lf 12282405011) (lf 9150368781461153497132) (lf 12282405011) (lf 12282405011)) (node (lf 14027448465) (lf 141296773808142) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074417) (lf 1108016358136594440) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47832447000599) (lf 6862900447727854010392) (lf 9224416987425234813010) (lf 47832447000599)) (node (lf 12416622745) (lf 9298113871936450363438) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 141304022384662) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393785) (lf 9224470992137856385036) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 34636696870927) (lf 8043600157037493141532) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564861) (lf 7896125307828606435400) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 1157555959406379078) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106334) (lf 738671705165316116) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 1098987168514752534) (lf 22541666230281)) (node (lf 97318390243469) (lf 9298140884738121613342) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 88520618311688) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621449416) (lf 111055640641544) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 82209907356971112272592904) (lf 9297861653864642740240) (lf 8560235096289913225252) (lf 82209907356971112272592904)) (node (lf 11363716799950966136868) (lf 7527172396562072010796) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8929206034056162730178) (lf 1098966829294845966) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 9002677717688710758412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 7379535382582227583000) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845889723) (lf 9150503893848021368884) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 1044923634571608090) (lf 1794139) (lf 1794139)) (node (lf 69827243499579) (lf 891790796242731022) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270361) (lf 8855355975473992138780) (lf 270361) (lf 270361)) (node (lf 1630403) (lf 9150666034429723279432) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 1157552661676752978) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 8781343814799604269076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 41783321034765) (lf 3441021) (lf 1108013059601661974) (lf 41783321034765)) (node (lf 131403519221927) (lf 8043618178033072422952) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 141303619682312) (lf 61028197523471) (lf 61028197523471)) (node (lf 8322121772) (lf 1071946878649925640) (lf 8322121772) (lf 8322121772))) (node (node (lf 1220629) (lf 9371720687753653223440) (lf 9002956955159259398182) (lf 1220629)) (node (lf 134702859460773) (lf 8855401020266358947884) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206611) (lf 909815645347594260) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461493) (lf 7305649320498383061004) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 120409073868939) (lf 6420178592157042720796) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091067) (lf 9371864823832450269238) (lf 16980091067) (lf 16980091067)) (node (lf 104575551798932480008470554) (lf 1157536165915082788) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298289549712696230074) (lf 7305649321597894688782) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99517413499013) (lf 6420241643651337650206) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661167575234) (lf 9298140910026889052236) (lf 117661167575234) (lf 117661167575234)) (node (lf 761945) (lf 1157560360539963508) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 8781397857995132813332) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112710479093893) (lf 878297595452440606) (lf 7748380193164053757978) (lf 112710479093893)) (node (lf 3288703017) (lf 9298113868637915480104) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 891801246301208588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 1107994367903711240) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235077) (lf 8855364976076177129488) (lf 9076743949046417866822) (lf 117108257235077)) (node (lf 1107989974287311014) (lf 9297996778346138517550) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151126) (lf 91270269943830) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 65978684325942) (lf 9076689873965052117004) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 85837127663781805736230924) (lf 8043537106642709839900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325111) (lf 8855364999165921312826) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 1157552658723962918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 9002902898769591320590) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1384489) (lf 6862999530218191224862) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 9150666041026793046100) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 1098955282677071880) (lf 2105553) (lf 2105553)) (node (lf 3359031) (lf 9003056024455457079316) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 319497) (lf 3424599) (lf 891803990382395414) (lf 319497)) (node (lf 3892690988) (lf 8043699237328807100446) (lf 3892690988) (lf 3892690988)) (node (lf 1679437) (lf 9372081032898448162936) (lf 1679437) (lf 1679437)) (node (lf 65978214719528) (lf 891794094777597960) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 113811198828687) (lf 7822104113566684741648) (lf 8781397866791225835556) (lf 113811198828687)) (node (lf 16308936851) (lf 7822230229749414133804) (lf 16308936851) (lf 16308936851)) (node (lf 16174948553) (lf 1157515273717448718) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011328954544) (lf 7305550241306580729868) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 13745439023113) (lf 8855148807692109463576) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1157515274522755098) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 6124985643284297842702) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52231030431767) (lf 7600896313666168111132) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105535) (lf 8855365006862502707272) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 1126008769299300422) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 945837291111366676) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9597722763) (lf 3506545) (lf 1044946171204288534) (lf 9597722763)) (node (lf 96768634421388) (lf 9298275992726942973982) (lf 96768634421388) (lf 96768634421388)) (node (lf 990906280989769868) (lf 88521021014024) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117024664621220008) (lf 134148203397128) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 97316511015053) (lf 7379409277394614468624) (lf 8781695104366632828964) (lf 97316511015053)) (node (lf 12416622741) (lf 7822338316140471222316) (lf 12416622741) (lf 12416622741)) (node (lf 8929206034056095482002) (lf 1125988427059118094) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68177774944340) (lf 891789696731103244) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 49481915809819) (lf 8043681219631762702360) (lf 49481915809819) (lf 49481915809819)) (node (lf 4094124085) (lf 8855392017465150701620) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 1098966830100152346) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 1071934784021905422) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1319065) (lf 8043735265026314502172) (lf 1319065) (lf 1319065)) (node (lf 5637767240) (lf 9372062992111659581512) (lf 5637767240) (lf 5637767240)) (node (lf 14967070927) (lf 1157562557281550418) (lf 14967070927) (lf 14967070927)) (node (lf 3375377) (lf 6125057704176870785044) (lf 3375377) (lf 3375377)))) (node (node (node (lf 95117487743115) (lf 3359103) (lf 1108019656671526934) (lf 95117487743115)) (node (lf 131403384938639) (lf 9371783751342576058408) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 725157614727577612) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 909818389160312840) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46732801187861) (lf 7527109330774125920272) (lf 9003056034351061729318) (lf 46732801187861)) (node (lf 65424767508519) (lf 9298140892434703007788) (lf 65424767508519) (lf 65424767508519)) (node (lf 990910679573217428) (lf 1044923634168954900) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9298276040563618513076) (lf 8781388846397831544844) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8043618172539944263818) (lf 7379409283991684235292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 9150666024534118629430) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 1157555957124677668) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 9002749776382260445198) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1026919682631073957) (lf 7600833264370896437278) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7047028807) (lf 9298276018015710412876) (lf 7047028807) (lf 7047028807)) (node (lf 1827037) (lf 1157562559697469558) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 7748524305053594992660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7526974222789667537028) (lf 1080971123556745246) (lf 9076545766473557393434) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 9298140890235679752232) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 1157540562351046668) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374734) (lf 1071967769371164680) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117110136348821) (lf 9298140877041540218896) (lf 9076843028238220197958) (lf 117110136348821)) (node (lf 8120639543) (lf 9150485876150976970798) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 141300532297750) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672183) (lf 8781559983183671934988) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121508719730843) (lf 9297933718055750565916) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819292335) (lf 8043744288718243676218) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 1157559255793827878) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69827243663455) (lf 8560199055398266290190) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 57727649128485) (lf 7379517371482252951582) (lf 57727649128485) (lf 57727649128485)) (node (lf 6040420427) (lf 9372081013107238862932) (lf 6040420427) (lf 6040420427)) (node (lf 1990885) (lf 78066802081800) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 909811792090447894) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 1597573) (lf 3506497) (lf 1107970178647539734) (lf 1597573)) (node (lf 101716168335525) (lf 7527109338470707314718) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314784459) (lf 9298276023513268551766) (lf 129207314784459) (lf 129207314784459)) (node (lf 133056612303042) (lf 909805195020582920) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 1171471) (lf 1144026468625399884) (lf 9002902905366661087258) (lf 1171471)) (node (lf 11879686313) (lf 9372062974519473537064) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 1157560353560641548) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 1071972167417741320) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 9372080975723843518480) (lf 8560235117180634153034) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 9371864819434403758126) (lf 8120639529) (lf 8120639529)) (node (lf 999917878962176198) (lf 141302814277654) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1144050661371822294) (lf 8781596011980690964492) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 8117414157133615939732) (lf 8043564128240474112028) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325151) (lf 9371927876426256826426) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 909835985037639750) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634747966) (lf 8781596013080202592270) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 319511) (lf 3539291) (lf 1098969576328445974) (lf 319511)) (node (lf 401453) (lf 8855364983772758523934) (lf 401453) (lf 401453)) (node (lf 6241755211) (lf 141302814277665) (lf 6241755211) (lf 6241755211)) (node (lf 136904835899593) (lf 1098959680723648520) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927837191354310794) (lf 6641530507245635469328) (lf 9002902910864219226148) (lf 927837191354310794)) (node (lf 133053122248850) (lf 9371765739143089799212) (lf 133053122248850) (lf 133053122248850)) (node (lf 49483795300435) (lf 909815644944941070) (lf 49483795300435) (lf 49483795300435)) (node (lf 16846348531) (lf 9224011624975863758860) (lf 16846348531) (lf 16846348531))) (node (node (lf 101165808427156) (lf 7527046284777389129752) (lf 101165808427156) (lf 101165808427156)) (node (lf 67624193450011) (lf 9372080992216517935150) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 891801247240732698) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 8781316789903305113614) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122606218076303) (lf 9150422815860589019164) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515697) (lf 9298113886230101524552) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 1157552661139882058) (lf 6376087639) (lf 6376087639)) (node (lf 1056881) (lf 1125981278890541076) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13624369291) (lf 3449251) (lf 1044950569250865174) (lf 13624369291)) (node (lf 7449485359) (lf 7379481348182792060968) (lf 7449485359) (lf 7449485359)) (node (lf 61028331806795) (lf 111061479538696) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389533773) (lf 891797393312530440) (lf 8389533773) (lf 8389533773))) (node (node (lf 936845490254913676) (lf 7822176171160722800656) (lf 9002902911963730853926) (lf 936845490254913676)) (node (lf 12148056213) (lf 9371864818334892130348) (lf 12148056213) (lf 12148056213)) (node (lf 5704933397) (lf 1157509776561881108) (lf 5704933397) (lf 5704933397)) (node (lf 139104664576181) (lf 1098955282677153804) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 120407060603027) (lf 7896134288639582126104) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107765) (lf 9372080995515052818484) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 1157562553523453978) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578791611) (lf 6125012664882062114830) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 3489988645) (lf 9371927859933582409756) (lf 3489988645) (lf 3489988645)) (node (lf 47834058006599) (lf 8855392030659290234956) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 1157562558757945448) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 8781388850795878055956) (lf 3522833) (lf 3522833)))) (node (node (node (lf 86321394720901) (lf 3506559) (lf 7453223280784909303834) (lf 86321394720901)) (node (lf 1071961176731410574) (lf 9298059825442386935848) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113813078204559) (lf 725164211797442572) (lf 113813078204559) (lf 113813078204559)) (node (lf 69276682272814) (lf 1107976775717404680) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 99516071190675) (lf 7600959357463881646096) (lf 8781560015069509140550) (lf 99516071190675)) (node (lf 12416639143) (lf 9298276000423524368428) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 1157559254585868308) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8781397853597086302220) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 8043492070646436053020) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 8855337977568157040698) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356819) (lf 1157562554194542628) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658288700) (lf 7748380186566983991310) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30239724216359) (lf 6862972508620426952734) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 9150666037728258162766) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810649) (lf 738667307118723080) (lf 1810649) (lf 1810649)) (node (lf 3424553) (lf 9224263830953043476500) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 106662426919044) (lf 3490121) (lf 909817289648668694) (lf 106662426919044)) (node (lf 128104984289445) (lf 8043618172535514284062) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410416439435) (lf 9372026973210245202010) (lf 120410416439435) (lf 120410416439435)) (node (lf 134155989721252) (lf 1098956382188716040) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 43432789811215) (lf 1144031966183538774) (lf 8781596019677272358938) (lf 43432789811215)) (node (lf 16174686377) (lf 7600842279266732589100) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 666610818833612814) (lf 14027448525) (lf 14027448525)) (node (lf 7584161873) (lf 1108013059601661960) (lf 7584161873) (lf 7584161873))) (node (node (lf 30238650343447) (lf 8043483061248158040088) (lf 9224480033421971603530) (lf 30238650343447)) (node (lf 12416639129) (lf 9298086850338686091310) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 141303619682326) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 9003056020057410568204) (lf 2039929) (lf 2039929))) (node (node (lf 17044242358287) (lf 8043591149838238384156) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056831) (lf 9298276008120105762874) (lf 1056831) (lf 1056831)) (node (lf 6241820701) (lf 1044943976006484038) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889967) (lf 9003083042754686468110) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 2751602697) (lf 3473761) (lf 945864778902454294) (lf 2751602697)) (node (lf 368653) (lf 8043744273325080887326) (lf 368653) (lf 368653)) (node (lf 761933) (lf 88520081375240) (lf 761933) (lf 761933)) (node (lf 136905372803241) (lf 90162369576968) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361898509) (lf 7600761199080276983824) (lf 8781559996377811468324) (lf 44531361898509)) (node (lf 64325524299813) (lf 8855274919476792344620) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410953392339) (lf 1157552657113350158) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056435) (lf 7748299120674179547148) (lf 2056435) (lf 2056435))) (node (node (lf 972878685320454292) (lf 7527082313574408159256) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16845873339) (lf 7527172400960118521908) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 1157536165243994138) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979483) (lf 693632409685639182) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1318945) (lf 7822338307344378200092) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 9150566955237920948296) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 1157560357721391178) (lf 8523604055) (lf 8523604055)) (node (lf 2105585) (lf 7453178241490100633620) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42333143965709) (lf 3375485) (lf 1126015363751493654) (lf 42333143965709)) (node (lf 7449468943) (lf 8855256902879259574312) (lf 7449468943) (lf 7449468943)) (node (lf 61029271330891) (lf 141302814277640) (lf 61029271330891) (lf 61029271330891)) (node (lf 8322416716) (lf 891802890870751240) (lf 8322416716) (lf 8322416716))) (node (node (lf 1269907) (lf 7895981161854204739600) (lf 8560199068592405823526) (lf 1269907)) (node (lf 134702591025317) (lf 9150539918246993887276) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 1157516373631746068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 7305604284502109274124) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 102815008776339) (lf 9372080980121890029592) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 9298059833138968330294) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 891802890870751265) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034555501134010) (lf 8781343811501069385742) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 125905692598437) (lf 6862945487022662680606) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 8855401037858544992332) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 1157560360137310318) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 7453232284685629177876) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112710479126669) (lf 878288799225069596) (lf 9002749782979330211866) (lf 112710479126669)) (node (lf 3288719401) (lf 9150503887250951602216) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 1157515273583230988) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735759) (lf 1044943972181000200) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283283) (lf 9298077826646756917264) (lf 8560235114981610897478) (lf 117110136283283)) (node (lf 16577454263) (lf 7600896323561772761134) (lf 16577454263) (lf 16577454263)) (node (lf 47834326425623) (lf 141297579147286) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975031351) (lf 8560181039900245147660) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85835946946058649289785356) (lf 9371657643955939688476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228243487) (lf 9298077849736501100602) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 1157536166049300518) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 7453376396575170412558) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11678318759) (lf 8855220868584682405918) (lf 11678318759) (lf 11678318759)) (node (lf 118761216090310) (lf 9372062995410194464846) (lf 118761216090310) (lf 118761216090310)) (node (lf 1777873) (lf 945832893064773640) (lf 1777873) (lf 1777873)) (node (lf 3359023) (lf 9002920916466635718676) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90169886736517) (lf 3391829) (lf 1098968476816801814) (lf 90169886736517)) (node (lf 1044936280432255142) (lf 9371783745845017919518) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8634004080183119200394) (lf 9298276037806919712880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 693635708220506120) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431691) (lf 6346364587667236257808) (lf 7305658340891777351716) (lf 113809185431691)) (node (lf 16308953269) (lf 9297942734051098345516) (lf 16308953269) (lf 16308953269)) (node (lf 14027432137) (lf 725164211931660302) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731804368) (lf 1126034055449444360) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3691241495) (lf 7379409281792660979736) (lf 9224480053213180903534) (lf 3691241495)) (node (lf 16711622837) (lf 8855419035764380090414) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 738675003700289562) (lf 5973401625) (lf 5973401625)) (node (lf 66528440295513) (lf 666610811652964366) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 52228882915343) (lf 9371765730346996776988) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 8855355999663247949896) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 1157559257941311558) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099734106302) (lf 747678904554274836) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 1107994367903711254) (lf 40133852274697)) (node (lf 103915460010125) (lf 9371927861033094037534) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960239378634) (lf 141297176444936) (lf 120960239378634) (lf 120960239378634)) (node (lf 1117024664621449384) (lf 115454224023560) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 82209907429036952849072140) (lf 9371648630159615164432) (lf 8781596025174830497828) (lf 82209907429036952849072140)) (node (lf 11363716799950966136852) (lf 7896107278036934131756) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8043744303020015894674) (lf 1157559254183215118) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867061) (lf 9224038646573628030988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 8043618169236979400728) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528610971) (lf 9298077846437966217268) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278219) (lf 1157552657918656538) (lf 51133398278219) (lf 51133398278219)) (node (lf 69277555056698) (lf 909805195020648462) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 270353) (lf 9298077833243826683932) (lf 270353) (lf 270353)) (node (lf 1663171) (lf 9298239987019668127816) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 1157555960211685458) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 9002704743684521541652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 41784394776589) (lf 3473789) (lf 1126027458379579414) (lf 41784394776589)) (node (lf 131403519221903) (lf 8855274917277769089064) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 141303753916424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1107975676205760520) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 7379481334988652527632) (lf 9076743931454231822374) (lf 29139004497941)) (node (lf 134702322458773) (lf 9150548925446248644652) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 909808497246945300) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664330421) (lf 7453223273088327909388) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6862900449933387776138) (lf 6641539521041959993372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058221) (lf 9371900852629469298742) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 1157540563961659428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372076526007534436538) (lf 7453223274187839537166) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 125906229502117) (lf 6862963501421172195358) (lf 125906229502117) (lf 125906229502117)) (node (lf 117661570228418) (lf 9150666036628746534988) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056857) (lf 1126034058066739316) (lf 1056857) (lf 1056857)) (node (lf 3391773) (lf 9002758786880050085908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112711552835717) (lf 878304192522305566) (lf 8560036932408750424090) (lf 112711552835717)) (node (lf 3288702993) (lf 8855401018067335692328) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 909815644810723340) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485231) (lf 1126008766681628680) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136316053) (lf 9298113855443775946768) (lf 9224317901636362715206) (lf 117110136316053)) (node (lf 1515577) (lf 9371783754641110941742) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 91268122460182) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69277219209270) (lf 9224263826554996965388) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 86322065875085) (lf 6862963500321660567580) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 9371873833230728282170) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 1071947978161569825) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2089087) (lf 9076689875064563744782) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 8043591150937750011934) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 9298239993616737894484) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 1107962482066030600) (lf 1712289) (lf 1712289)) (node (lf 3359035) (lf 738675003700232214) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 581641) (lf 3539287) (lf 909818389160312854) (lf 581641)) (node (lf 376876) (lf 8855355976573503766558) (lf 376876) (lf 376876)) (node (lf 5436448843) (lf 88520216551438) (lf 5436448843) (lf 5436448843)) (node (lf 61579698176040) (lf 909808493555515400) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 783713206245908618) (lf 7895891089861657165840) (lf 7453376408669798318116) (lf 783713206245908618)) (node (lf 12550856851) (lf 8855247897879028072492) (lf 12550856851) (lf 12550856851)) (node (lf 14027399313) (lf 747686058359308302) (lf 14027399313) (lf 14027399313)) (node (lf 16577896691) (lf 7748272099076415275020) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846101) (lf 9297870665461944008728) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094124059) (lf 9298239972726016966702) (lf 4094124059) (lf 4094124059)) (node (lf 5973286937) (lf 747682203089248282) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955257345633878072) (lf 7305577264003856629774) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86440483642843358226989070) (lf 7822257242551085383708) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548473) (lf 9371873840927309676616) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 1157562556476244038) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 1044916484389912596) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10403029131) (lf 3539313) (lf 1071967769371164694) (lf 10403029131)) (node (lf 103365905588364) (lf 9372080983420424912926) (lf 103365905588364) (lf 103365905588364)) (node (lf 120960038027404) (lf 91270269943816) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846282987) (lf 135247849242632) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059469) (lf 8043492064049366286352) (lf 9003083054849314373668) (lf 114908697059469)) (node (lf 16443187381) (lf 8043699245025388494892) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 1157562552718147598) (lf 1744981) (lf 1744981)) (node (lf 68177774944308) (lf 909804095509020684) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 87421711769747) (lf 7822338305145354944536) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124077) (lf 8855419039062914973748) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 1157559254988521498) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067163835) (lf 1098956382188781582) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1319057) (lf 8043744272225569259548) (lf 1319057) (lf 1319057)) (node (lf 622664) (lf 9372081006510169096264) (lf 622664) (lf 622664)) (node (lf 17114587355) (lf 1157555961688080488) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 7305649324896429572116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112709673787531) (lf 3383707) (lf 1126034055449444374) (lf 112709673787531)) (node (lf 131404458745999) (lf 7527172394363048755240) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 1157503178955145228) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438094895) (lf 945847186716147720) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 28589181566997) (lf 7600896307069098344464) (lf 9003083055948826001446) (lf 28589181566997)) (node (lf 65424767508503) (lf 9371927868729675431980) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 1157552657516003348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618382004) (lf 9002749775282748817420) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8043618171440365453450) (lf 7526983236581629083676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091053) (lf 9372026953419035902006) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 1098968476816801825) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615709) (lf 9076536752677232869390) (lf 8389615709) (lf 8389615709))) (node (node (lf 1026915284316102788) (lf 8043555122140730982430) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4899528713) (lf 9372062994310682837068) (lf 4899528713) (lf 4899528713)) (node (lf 1827033) (lf 639588113840177160) (lf 1827033) (lf 1827033)) (node (lf 3522845) (lf 8560181044298291658772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7527046280383705464964) (lf 1135014319085289502) (lf 7453376403172240179226) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 9371927866530652176424) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1044923633632083980) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374702) (lf 1098989367538040840) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136283269) (lf 9371927853336512643088) (lf 9224416980828165046342) (lf 117110136283269)) (node (lf 3825639465) (lf 9371846805035894243374) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 111061479538710) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775308983) (lf 9002920912068589207564) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386137229) (lf 9371720694350722990108) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 8855401027962940342330) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 1157560355305472038) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69827243663423) (lf 9002920913168100835342) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 57727112224777) (lf 8043600158137004769310) (lf 57727112224777) (lf 57727112224777)) (node (lf 6040436811) (lf 8855419057754612645974) (lf 6040436811) (lf 6040436811)) (node (lf 1876163) (lf 693632409685573640) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 945840589646282774) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1204363) (lf 3522881) (lf 1125984577425457174) (lf 1204363)) (node (lf 128104447402149) (lf 7600896314765679738910) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410282221707) (lf 9372081014206750490710) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443580645) (lf 945833992576417800) (lf 16443580645) (lf 16443580645))) (node (node (lf 2080514063) (lf 1117009268907638868) (lf 9224263834251578359834) (lf 2080514063)) (node (lf 11879686289) (lf 9372080988917983051816) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 1157562552583929868) (lf 7583965257) (lf 7583965257)) (node (lf 7584211049) (lf 1098993765584617480) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822230220957683957892) (lf 5829873772398985314328) (lf 8781596046065551425610) (lf 7822230220957683957892)) (node (lf 8120639513) (lf 8043708253324154880046) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568621101266) (lf 130852689133590) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144050661371822262) (lf 9002956940865608237068) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 8117414157133615939724) (lf 8855220867485170778140) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516157) (lf 9150666026733141884986) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 1157536168196784198) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634616894) (lf 9002956941965119864846) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 581655) (lf 3375457) (lf 1107976775717404694) (lf 581655)) (node (lf 3020201997) (lf 9298086841542593069086) (lf 3020201997) (lf 3020201997)) (node (lf 5167996941) (lf 141303216980001) (lf 5167996941) (lf 5167996941)) (node (lf 136904835899561) (lf 1107966880112607240) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 6862891436130552741904) (lf 9076689887159191650340) (lf 1187857)) (node (lf 133053390684306) (lf 7527109346167288709164) (lf 133053390684306) (lf 133053390684306)) (node (lf 5772050515) (lf 1157536164438687758) (lf 5772050515) (lf 5772050515)) (node (lf 16577880275) (lf 666609712141336588) (lf 16577880275) (lf 16577880275))) (node (node (lf 118757994471572) (lf 9297933715856727310360) (lf 118757994471572) (lf 118757994471572)) (node (lf 8254873627) (lf 9371765743541136310324) (lf 8254873627) (lf 8254873627)) (node (lf 14564384921) (lf 891797397272313882) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302006923448) (lf 9002677718788222386190) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 999903581619609754) (lf 9297996768450533867548) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1515681) (lf 8855401035659521736776) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 1071967772794011722) (lf 6376087631) (lf 6376087631)) (node (lf 2105599) (lf 6051225691885624573972) (lf 2105599) (lf 2105599)))) (node (node (node (lf 909811796654784651) (lf 3473785) (lf 1071972167417741334) (lf 909811796654784651)) (node (lf 3154436111) (lf 8855220874082240544808) (lf 3154436111) (lf 3154436111)) (node (lf 44535523139599) (lf 141300800765960) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389533741) (lf 909811792090447880) (lf 8389533741) (lf 8389533741))) (node (node (lf 10403094675) (lf 8855193839290336739344) (lf 9076689888258703278118) (lf 10403094675)) (node (lf 16443154597) (lf 8855364991469339918380) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158293) (lf 738671705165406228) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 1107962482066112524) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 102814874558603) (lf 9298113859841822457880) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094009373) (lf 8043618185729653817398) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195803) (lf 747687700647411745) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578660539) (lf 7305604285601620901902) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3490021413) (lf 9298239962830412316700) (lf 3490021413) (lf 3490021413)) (node (lf 5839069255) (lf 9150539935839179931724) (lf 5839069255) (lf 5839069255)) (node (lf 17114587343) (lf 1099009158747635745) (lf 17114587343) (lf 17114587343)) (node (lf 3375385) (lf 9002749779680795328532) (lf 3375385) (lf 3375385)))) (node (node (node (lf 95117487743109) (lf 3539327) (lf 7748371185964799000602) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 9371846801737359360040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609439694991) (lf 1157509776025010188) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735787) (lf 1125991174495322120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 7822320286348798918672) (lf 9002920943954426413126) (lf 117108257235091)) (node (lf 16577405111) (lf 9372080991117006307372) (lf 16577405111) (lf 16577405111)) (node (lf 48934106587159) (lf 1157560354097512468) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511255) (lf 9002758782482003574796) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069845) (lf 8855148809891132719132) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309039) (lf 9150485882748046737466) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356811) (lf 891803996489564198) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067245789) (lf 8781397854696597929998) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154452519) (lf 7379481342685233922078) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035271) (lf 9298239990318203011150) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810641) (lf 747674506507681800) (lf 1810641) (lf 1810641)) (node (lf 3457321) (lf 7748542319452104507412) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 10000375941) (lf 3359055) (lf 945846087204503574) (lf 10000375941)) (node (lf 128105521160357) (lf 8855274911780210950174) (lf 128105521160357) (lf 128105521160357)) (node (lf 129207314768011) (lf 9298276025712291807322) (lf 129207314768011) (lf 129207314768011)) (node (lf 1908841) (lf 1107963581577674760) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 1135039060579942512) (lf 9002956948562189631514) (lf 43433863553039)) (node (lf 16174686353) (lf 8043564137036567134252) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 1157506477624295438) (lf 14027448521) (lf 14027448521)) (node (lf 7584161841) (lf 1126027458379579400) (lf 7584161841) (lf 7584161841))) (node (node (lf 47830836387863) (lf 9297861658262689251352) (lf 8781695129655400267858) (lf 47830836387863)) (node (lf 16711622839) (lf 9371873826633658515502) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 141303753916438) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393833) (lf 9224416948942327840780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 34636696870935) (lf 6863008536317934354460) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 9372062984415078187066) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 1157552660871446598) (lf 8389369885) (lf 8389369885)) (node (lf 140204578824415) (lf 9076897040647423164430) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4899086345) (lf 3490145) (lf 1044943972181000214) (lf 4899086345)) (node (lf 4094009381) (lf 8855419026968287068190) (lf 4094009381) (lf 4094009381)) (node (lf 630797) (lf 141296639508488) (lf 630797) (lf 630797)) (node (lf 132506789159081) (lf 91262015422472) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361882121) (lf 7822122127965194256400) (lf 9076707901557701165092) (lf 44531361882121)) (node (lf 64325524299797) (lf 9297996777246626889772) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211795902611) (lf 1071945231530573838) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990867) (lf 8559955859918876213260) (lf 1990867) (lf 1990867))) (node (node (lf 1269787) (lf 7379517368183718068248) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 7822338320538517733428) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 945844442769276954) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979451) (lf 738668406630432782) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270367) (lf 7896125283639350624284) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 9298140907827865796680) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 1157562556744679498) (lf 6376054815) (lf 6376054815)) (node (lf 3416479) (lf 7748326146669990330388) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217707533) (lf 3391869) (lf 1071984262045827094) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 9150404808059149271080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534031) (lf 130852689133576) (lf 52232104534031) (lf 52232104534031)) (node (lf 8322416684) (lf 909817289648668680) (lf 8322416684) (lf 8322416684))) (node (node (lf 14161240211) (lf 8043555114444149587984) (lf 8560235097389424853030) (lf 14161240211)) (node (lf 134702591025301) (lf 9298113870836938735660) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771155) (lf 891801246838079508) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641074869) (lf 7748326142271943819276) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407194820755) (lf 6198817663272125448220) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107373) (lf 9371846809433940754486) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 1157533966891794468) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034555501002938) (lf 9002704740385986658318) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 99517145063557) (lf 7379454321087469649950) (lf 99517145063557) (lf 99517145063557)) (node (lf 963883583378350274) (lf 9298122895628379537484) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778321) (lf 1126030759531855982) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 7748380189865518874644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552868493) (lf 878304192388087836) (lf 9224110711864247484442) (lf 112711552868493)) (node (lf 3288719377) (lf 9298077839840896450600) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 747686058225090572) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735727) (lf 1071965570347876360) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657349) (lf 9371864802941729341456) (lf 8781596043866528170054) (lf 86321931657349)) (node (lf 16577388711) (lf 8043618181331607306286) (lf 16577388711) (lf 16577388711)) (node (lf 65426781003799) (lf 90170758299670) (lf 65426781003799) (lf 65426781003799)) (node (lf 69277286588502) (lf 8781541968785162420236) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 85837127663781805736280084) (lf 6862945485923151052828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 9371864826031473524794) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 945847192018108454) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 7748524301755060109326) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12215189671) (lf 9297942726354516951070) (lf 12215189671) (lf 12215189671)) (node (lf 1044953874766045382) (lf 9372081009808703979598) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2105561) (lf 1044912086343319560) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 8560235087493820203028) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 122889) (lf 3424597) (lf 1107975676205760534) (lf 122889)) (node (lf 1044936280432255140) (lf 7600959365160463040542) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8634058123378647646346) (lf 9372063014101892137072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66527500509225) (lf 738671705165299720) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198713999) (lf 7379382255796850196496) (lf 7748380198661611896868) (lf 113811198713999)) (node (lf 12550840467) (lf 9371729710346070769708) (lf 12550840467) (lf 12550840467)) (node (lf 16174948557) (lf 1157509776159227918) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731607728) (lf 1126035154961088520) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5838725143) (lf 7895918115857467949080) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 9298140893534214635566) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 738678859909857306) (lf 8120901717) (lf 8120901717)) (node (lf 66528440295481) (lf 5682263785514463297550) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 52231030431771) (lf 7379535384781250838556) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564849) (lf 9150503904843137646664) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 1107994370789785670) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 891794094777614356) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 1126008766681628694) (lf 40134926016521)) (node (lf 846773498580074636) (lf 9298239963929923944478) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 10804707336) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1080992018976014504) (lf 127550328324104) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 82209907429036952849072136) (lf 6346391609265000529936) (lf 9076743930354720194596) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 9371846803936382615596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 1107974028549603342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 738667307118805004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 7822320290746845429784) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856923) (lf 9371864822732938641460) (lf 16845856923) (lf 16845856923)) (node (lf 67626206978131) (lf 1071945232335880218) (lf 67626206978131) (lf 67626206978131)) (node (lf 68177976049722) (lf 945833992576483342) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1319071) (lf 9371864809538799108124) (lf 1319071) (lf 1319071)) (node (lf 1728707) (lf 9372026963314640552008) (lf 1728707) (lf 1728707)) (node (lf 4649007398023202455582) (lf 1157559258746617938) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 3547567) (lf 9076491719979493965844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 41784394874893) (lf 3506557) (lf 1099009158747635734) (lf 41784394874893)) (node (lf 105015105872015) (lf 9150422822457658785832) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 137449758998536) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 1125990074983677960) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190542357) (lf 7527082309176361648144) (lf 9224317884044176670758) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 9298122878036193493036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319253) (lf 1157536164841340948) (lf 134704470319253) (lf 134704470319253)) (node (lf 134705544077493) (lf 7748371178268217606156) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8043492070650799079562) (lf 6715326497336932417564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685058205) (lf 8855401025763917086774) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357895706) (lf 1157552658589745188) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 7748371179367729233934) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 7379472335485979164702) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 9298239989218691383372) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 1157562559563251828) (lf 729121) (lf 729121)) (node (lf 3440925) (lf 9224119715764967358484) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112711552966797) (lf 927848736225869854) (lf 8781397861293667696666) (lf 112711552966797)) (node (lf 3288670225) (lf 9150548923247225389096) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 1157536164304470028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407411798191) (lf 945866977925742600) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 99516339626117) (lf 8043744265628499492880) (lf 8781695123058330501190) (lf 99516339626117)) (node (lf 3825655861) (lf 7600959373956556062766) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 141298384551958) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775538391) (lf 7748542315054057996300) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 103914386186389) (lf 7527046286976412385308) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325087) (lf 8043735281518988918842) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 1071947981584711718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243729007) (lf 9224263827654508593166) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57727112241189) (lf 8855247890182446678046) (lf 57727112241189) (lf 57727112241189)) (node (lf 49483258363979) (lf 9372026969911710318676) (lf 49483258363979) (lf 49483258363979)) (node (lf 9445732885817342951584) (lf 1125976880843948040) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391803) (lf 747682203089190934) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 188431) (lf 3359067) (lf 945847186716147734) (lf 188431)) (node (lf 475180) (lf 9298077834343338311710) (lf 475180) (lf 475180)) (node (lf 5436448843) (lf 88520619204628) (lf 5436448843) (lf 5436448843)) (node (lf 65977744687144) (lf 945837291111350280) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 927828394321764490) (lf 9297843639466133225488) (lf 7748524313849688014884) (lf 927828394321764490)) (node (lf 16308953235) (lf 9150395803058917769260) (lf 16308953235) (lf 16308953235)) (node (lf 16174948497) (lf 1157516373229092878) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 8559928838321111941132) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210772) (lf 7379454317788934766616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624059232283) (lf 9372026949020989390894) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 747686059164614682) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 7453151216593801478158) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572614550798358) (lf 7896044218846057807900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 7896161336625625464904) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 945866983227408458) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 1071938082556788756) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13624254603) (lf 3375481) (lf 1098989367538040854) (lf 13624254603)) (node (lf 103365704188044) (lf 6420241649148895789096) (lf 103365704188044) (lf 103365704188044)) (node (lf 120960239378572) (lf 141298384551944) (lf 120960239378572) (lf 120960239378572)) (node (lf 16040943819) (lf 137447140933640) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559503) (lf 8855148803294062952464) (lf 7748524314949199642662) (lf 114910844559503)) (node (lf 12685058213) (lf 8855355984270085161004) (lf 12685058213) (lf 12685058213)) (node (lf 5973385299) (lf 88520618328084) (lf 5973385299) (lf 5973385299)) (node (lf 65978550091828) (lf 945832893064855564) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 102815008792731) (lf 8855355973274968883224) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 9150666023434607001652) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195859) (lf 1107974029354909722) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067032763) (lf 1107963581577740302) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1351717) (lf 8855419025868775440412) (lf 1351717) (lf 1351717)) (node (lf 688200) (lf 8855365009061525962828) (lf 688200) (lf 688200)) (node (lf 14967070879) (lf 1157559260223012968) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 7453223277486374420500) (lf 3440913) (lf 3440913)))) (node (node (node (lf 95118293049483) (lf 3408255) (lf 1126035154961088534) (lf 95118293049483)) (node (lf 855780697969049742) (lf 7822320299542938452008) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967695) (lf 1157506477490077708) (lf 131405666967695) (lf 131405666967695)) (node (lf 69276749652046) (lf 1044926379994693640) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 46181367611413) (lf 8043618164838932889616) (lf 9076870032243798425638) (lf 46181367611413)) (node (lf 65425170161703) (lf 9150666019036560490540) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098997070630109332) (lf 1071945231933227028) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9150688575524852891828) (lf 7305658327697637818380) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8043618172539877081226) (lf 7600770212876601507868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341815) (lf 9372062982216054931510) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 1157559255659610148) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615677) (lf 9224110705267177717774) (lf 8389615677) (lf 8389615677))) (node (node (lf 1026919682362613892) (lf 9150359766565317345310) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259986953) (lf 9372081008709192351820) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827025) (lf 666609712007053320) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 8781541973183208931348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7527046286980976582794) (lf 918841537910636588) (lf 7748524308352129875994) (lf 7527046286980976582794)) (node (lf 11879702697) (lf 9298239969427482083368) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 1157552656979132428) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317913600174) (lf 1107996566926999560) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 6641530511650192507012) (lf 9298239956233342550032) (lf 9003083073541012045894) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 7600977388355065577518) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 141300800765974) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421719) (lf 9076707888363561631756) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 121506572181645) (lf 6715398554930970476572) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 8855419042361449857082) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 1125991177113255974) (lf 1810525) (lf 1810525)) (node (lf 69826975227999) (lf 9076707889463073259534) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 89464347826477860678582280) (lf 9297978755151535980574) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410416455883) (lf 9150666042126304673878) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 738668406630367240) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 1044919782924828694) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p36841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f45624b4f81aa04b44a1499594e2184c31a8dbe92631f5442887c8906f1ecc41b48d980220b5a440c3ad074608e2371cc4307b6313236ec8391015066e37185fb0db9039e008800c80df1eb43d487a716c22d7489987a70f5a2d743d48b6100de4852072c0d309c501be3d387ab16be039449883070366039c5a7851b0f5a2d742438881164e012403b806f132a236413d92130f7a1efc3e087af0f621ecc3ea87cb100620b40cd8120964f17cc552c5e9087d1fae3db87ea91031e9c072893101ce2d3c01a920911b1039690b87a716aa17a42f987a70f522d843d68b5d01ce2d3c3228b53087e012421a803f0f562d7c30888810bde0ebc1d48647154a01bc03a807711b2265490e8307060224c4593800d01ca04a290fc7ad0f56181c31940e78f4e1eb45ae87a916c2039c90a521b81962806007800c81db00fc00640e78f4e1eac5af87ad16ba1ea45b088810be617bc2f4864724362a9490488d9086a10fc1f8803f009201d403b860f132a48745aa80e714021ac435a84e301da2c9a073c7a70f562d7c44085ef075e0ea428f8931025a039c0064a018f521e9c5b0834b0b1e1eb45ae848b04f606d43d58b5f0f3a0ebc500521d8f521e9c5b0834b0b1e1eb45ae848b04f606d43d58b5f0f3a0ebc359851714031c7442088430f5e1ec43ea87bf105605c405a85d9025e065404291db1401458e0e4824083371ea43d38b610f3a17841d7839b0b1e0d2c2ec81710722066c0979162a4371e9c3d58b5f0bde0ea4183918d126148660e48634a427012403788d9036a484a90bc7a70f5a2d743d48b61110217cc2f785e9075e0ea409680f301ce191c322800d154a2d4c031843ea42b19145a95213891602e2908c69d0a0d483e2a78da0a41b2104905c851109d48262f983af075a01bc06252078d66145c2c5871d240b133440a8840a4071eac3d68634a4031a843024853908a214a3e8c7b70fa147fe2c7834b02e1339e673870f19b947f63988d44a3f7163c0b951f9819a0ce28fbc18523eb033400651cda39a0ce28f9c5e9075e0e8c0c480c7030d47c63568337019a0aa28f7c5fb226d450630586a3228147063d687ab0f4e470433d51ed8be617bc1f851eb819e47a6020800ca3cf0ac40e351e5844608728f1c5970292061a8f0c62d0e51477e8ef8341067a25ea8efc9750692269a8eec3b307a946ee2f087a72375476e1cd85e1035147660a381430019475e2ec878710b6209a0adc1b90b2e056a8eac1b906a20dcc1d851d38c12077a8e8c69f0c09473e13e823ca39b00f4006415b8b7617da0acc15b000e056234dc7ad09361a6a8e5c5e10bc60ec28e4c7ad0d35471e1ff8474a38b1ffc1c851c38d0e198a8e0c5ff0e0946fe25a84b70d5615e250bca17011e02344f34a17942e022c57b51ada35a0e428dec3b3001946ee23a84790c7e19f28dcc6430c0946de35482a6a36b1a9438251b38f6e20ca8d8c7b1108546be2ec87d510a220a240ac851102920be3da882f0bb146b63fe885b90ba216a8d5d0b90a9642c28d4c52f0e4d469e19986ad05d60a8a8d2c33305d6468e35682a8a34318c43944d639ac635941d8519f837646342f783b0a33b05cc15b87d7233721143f851998d4a1812092c1bb0249465e294849507e14656296918ca3270b1407f51918b32138a8c7c1bb0a6204aa8c6c1bb0255462e3c6870a8feb21743fa4fc181a203247e051898c7a18121e7c3b3079d1e2e3cf878aa30f1e842c7839102e61ffc8c2c8510fa9460e3d28691072220dc41c8802a3031e843d2864ea2ff182c302517d8d5218128bdc0c9001945e642e8818901f2174407517785aa07828bac7ad0f521e9c5f7865917cd45ce3d491311605295e2f485e101a203342bb4a55875a0e6c31f826094a31eb43d58a5714a2184452a5171848e08828b7c44107f945a63d687ab22d10a5e01482970c7a1ea43d386ad0e9614cc0f187ad075a0e6c33d867d0882097c234846f07fa361a8b6c69f0db145ae009800c96b71eb43d586150c2e2d6a8b4c6150c2e2ffa8b3c63d225b1eb43d3867a852f1ea43d38297225a1ab43a55163834e2802899c647154944b614b87a90f4e14cc89991630bf61d3418d91671b6a457c6e5860b2259459e18d911ca2cb106c1e051638bd217848998575076a0a5c8b0c6ad0c09457e26184a8a2bb03f4076c0ed0019456e27284aaa2b31ae4254515789860f028aac6e70955454e2618dd2a2670a5c3d487a70d5615ac899874ca2a300a46c3514f81b233928a6c013020d452e21383faa29317bc2f4801309c5038e0b180e2a28f1eac3d484d70db1451601d80a0a287106c1fd51418f561ea416386daa26b11241fe51318f5a1ea489a9130a2670c6c88e913f1b510a5e3d487a70bfe190414b874f226644fe299913aa27b0344006513b88420fea89cc7ab0f4e13fc382513781a20aa289ac7ad0f5219243258b1ca26717a42f085750bfe17e46d48249043a088c114822d1aa631dc06880110552077416c81f303d144c654a864515210a5e18d911d063618042fc8221043e44b41238223045a32c4640803b0022078414b800ca25f058c02b512da23a44ae10f91298452356a893c03b001944962828704a24719243258c0aa24300940148cfaa23f0924684511d8492088288dc48704f2185434851198be617bc88bc3cd07d5) (ReplayFast.packedGroup 6 0x27242c780d5245624c408f511f90020e425afc3af00762d7a52ad24f0f4e1eb4908894b112217841d7839b14aa447c890800d24a6496406487ad0f561ea43d38b4324be182c92e86daa4bf1ea43d387ad18321eac60b86b50bd20ebc1d18ce501aa03340c289c8a4a7484452a87a70f5a252c88f91211122493c006925b0f521e9c3d68c190f56305c5a186b5129617cc2f783ad075208445408b3724a6497436d860707e149763d687a70bde17841d4839b0d3a1a8417985072485496e3d687a70bc20ebc1cd92598526033403781a7021a28e292bc10d00dd49561d483a301920b5a929cd7b1abe07d4629524f8f4e1eb4908894b0f5230643d58c170bde17a41d683a9074600440078211166e47b431a860711df138c16b8bf711de2d0a890c7a90f4e1eb460c85e90bc20e8c1cd803b007a00fc64f8297067215e465e8b8b0e62303288fca550f4e1eb4908894b112217cc2f785e1075e0eb41d4839b010a06ac51c810f021a0634601806f223e448400680110422030c59b890107da02341e68be8a24300f49278d20a23f1eb43d385e9075e0e8c14980c9019a2d0c0c28cc501aa272252ad12119ee1eb43d3924f1926295458f911f08de1a0252accf7249e324c3d387ad075a0e6c130846f0cf62954928ccff0be617a421a842100d5493e3d687a7075a0e6c042824704be2c7a890d12119ed49363d687a70be646ec340524b8366048c05c92498f9621143df524797ee03ec5a152458be617bc1d683a9042a0fbc59b52439806044c03752418c1218ca91fc7a90f4e1eb460c87ab182e1acc35a8bf701ea2d0a91ec24d1af148ee3d487a70f5a30641a5858f03621e742f485e106d248ec0b887d30fb61ee43da87df10ae067c3b285ab0e5615e4606523b86d21e9c3d587ad182e0bec3d48c190696163c3ce85e90bc204cc60685790e560a5c3b282e1109a48e642e87f2a46f17bc1d783a9001e04b291ac9c901d7018402f80eb00d546be8d781708f9f20c43e75233808600325eec61517b948c63d687a704b619f2917cd8f1b4a11246de522d818e47a2915c34b02e548a606584b6a33b0c0438e4a678f5a1e9c53386112339299e3d687a714ce2eda3ffc6130ffd489e9118826a44b1f2c422882a8f671ecc3e0522390ba1f7a429c853102d4886091893102e5487e16c86f4a26713942534b5f807a476a5a7c06b16be487437185ef0be60fb489946e38dc60f8c5a7521d8bde17cc1f6921ea2671eb43d487a7177a19145db4b5fa266181c90e4a718f5a1ea43d38a7116be306290ec7ab0f521a8c16486daa42f12f41df52158a9212aa909c5ff0db148461d6839b07460ea48cf5209818a2402899c06b075a0ea41d1839b233e44ca8fdc7ad0f521e9c60c888114e1467630b8a80a29f182c0ef51338be617bc1f883b30f561ea42f083ad075244cc10b82d50c16066c36d83d309ae4842899c5f30bde0fc43d587a90f4e2cdc3228c1b177a2534582ca870c222c12621c4211b59299e3098a6697bb00dc62646eb8dd6300a5e5c7ab0f521e9c60d86eb180d2dbe3d487a70f5a30641d683a304822d7e3248ae694e31eb43d38a70969f0f746c74b378f5a1eac31d87a7182e252c5408bb70c2e2c1601c8c4c94e31914075c64b15c503a63d587a901d603a40cd49b78f5a1eac2f985ef07da18ca4cac10d0dd6343a477c6b5229d1f1630386348f6f1edc3e248858d6a0354672406b80d6220489947ff806631323f8c3ad0752085a035c7a70f522f7c3d68bd916be45043f881d516a61eac3d38bdd0f5a2f640358a710c26004444287a917be1ffc47787591b8a265458289b7144318f48b049b7875a0e6c1308265007607bc149800c932b1eac3d38bdd0f5a2f640358a710c26090c4ca863d1b7a09240f68d72932b1e9c442916092870c6c10f48ef8f561fc40ea87ad00d618d23ffc7f103aa1eac3d38bdd0f5a2f6403589948fe31eac3d38bdd0f5a2f640358a710c262d4c00887a917be2cdc0ef86b50c1618246df42b38f561ea42f785e90db6066c35084da80d72d4c00887a7110a1eac5ee87a917be17bc2f483af074601ac35886b50d662cdc5e581c901e203ec0c284dd033300f489e40f18be60ebc1d68083010200ec061406b96a6004402481bf0f561e9c5ee87a917be17cc2f783af075a0ea407888ef018600ec03589b70102163c1a581c9166e0c040cc80d3169d06660d8919c80d72d4c3d387a917be1eb45ec806b16bd03c63d387a917be1eb45ec8c430f5a1e9c5ec848b04f606d45a98049037e1eac5ee87a917be1e742f783af07522cdc1a283010332250c09680d3056e1fbc3f887af0f621ef43ff87d7016a0e4407891fb136d03c604287ab0f521e9c1d7817501e2476c0cd8a21032634f20ccc7ab0f4e2f7418087a917be0d145a98011037e17a41d783a30332034c06a89b7030a00f45b787af0fde0aca5b7c7ab0f4e2f7418087a917be0d143d68bd904f606d4442879d0ffe0e448ec800d16de04f41b18a2083331eac3d38bdd0a3e0c043d48bdf068a1eb45ec848b04f606d45a98049037e1e742f083af07360adc3f787af0f7a1f243ff80b5023e0e44042819903562882899c7a70f5a2f643d48b5f17bd310e0e48b5f8c8e2b125aec6090f5a1eac103863496ab314c00d8d7a96a70e8c1d687a70f5a2f643d48bdf0c8e)) (q (ReplayFast.packedGroup 6 0x3ce07480590f5a1ea43d385e1075e0e6c0d38a3901e6303409985ab18ce09ac4a5810d00de02bc06a8b430856351432082910ea110ae3d487a70f5a30643988291171502be3d387ab0f5a305c183851f0f5230641a5858f036201643ce85f3075e0eb40b787d50f5e1f2441481230bb202bc904426b8f4e1eb41cd85e1075e069c51c813300b217cc2f785e9075210aa079c7a70f5a01642f985ef0bd20ebc1d480f304d6252c215c129247e34f421f8b4e84d703cc3d387ad0736178407483af034e28e43d48c190f56305c2f785e9021e0434601806f04d610ac5fb84ad0aee141c32087010e9910ae3d587a9097a1acc06b8d3d198a101e164819a84d703a43d387ad073617841d781a71472043c3d58c170a3e03cc29987a918320d2c2c781b10f6a2fdc35980d702de1f5c3d884ab102e1332079c7a70f5a0e6c2f080e9075e069c51c83a3032204c45c580f317ee48444a580d708561cac19c40f38f4e1eb41cd85e1075e069c51c8131171617bc1d487b5129604a43d387ad0736178407483af034e28e40988b8b0f6a252c0c6923f01e609ac0218407169e32d2135c26b0f4e1eb4448800c8f6b1e9c3d6839b0bc203a41d781a714721ea460c87ab182e1e742f785e90a3e0c1c087810d180601bc25685070aee1b9439587b50d6a0a445a147b58696163c3b2920d0e3109ae3d387ad0736178407483af034e28e4098826b171510ae3d487a70f5a30641a5858f036201643d58c170f3a17cc1d783ad0d66145c3b2884f10ae1ebc3da88290fb61764915842b16a60ffc5f4847f2411265625684da84d71eb43d385ef075e0ea414e80c900de04a4135493187460eb411b80ea8f730e8c1cd8641067109ae086894a81e317cc2f483ad0746011411e843b01d729c403540678f4e1eb42f983ad075e016406289010faa1ea460c858f036217a40758067245503ae3d687a70bde0ebc1d480d301ae04b44a540e98f4e1eb42f983ad075e016406289010bd2318c033c04d087e2d4a02cc7a90f4e1eb460c87ab182e0124908894b0366147c1838059168603c449880f100ce1e9c3d6826b147248444a581b3112217a41d783a301d20614097803d23b226540068b8b109a05141b187b9181a1f7c2d5819e81d303c43d487a70f5a30643d58c1700b22d0c35a8067112203ac00680e91a1926563d487a70f5a30643d58c1700b22d0c35a834500ce22443ce803d23b200345c58145181a161439887648dd706cc2c780d5245503ae3d487a70f5a03ac60c40f18f5a1e9c908894b04d628e40878c030f52306402c8b4300ce295444885ef0bc21f2c28380d1001a00ec01e923502c2035407f8cc5031a323a02cc0670f4e1eb41358a3914aa1eac60b921112960c1c28f80490f52306444885ef0bd217841d783a301e201643e5899522821a8c375800d007600f48fd81851392163c1a591ff01ae2fdc673810f021a300c0378507095a0a44606874f171604cc8fe4ce78f4e1eb41d180590bd20ebc03388912422252c52a87cb132a1bac006803d030a272401f86b104d628e4024923b00de0a44676813117151bae068829324b61bac037499580ce1e9c3d6826b147248444a58891132a339c006829324ae3432673c7a70f5a09ac51c803b007a32d469e818d1a19265652a87cb00b203c403387a70f5a09ac51c921112961ea460c88910f56305c2f785e9075e0e8c3598bf709ba0344006803d030a2724571813102662e2c6068291095a01bc4ca8c0295c734d43878d4091df339c67247cb8f561e9c17784858d521c1a02cc0f100ce1e9c3d587ad182e48444a583070a3e06cc02487a91832224406980c9058a23bc006803b23f6048c3e487cb0f5e1ec43ea87bf2456272402f805900c22b8c480806b04ea121405c51fb8f5a1e9c2f983af075a0ea410b80c3150200cc48040f180ce29543d387ab0f5a305c908894b060e22442f985e907520e8c3078b5d23f60b5c92a80d3001a00f401f920717ee03ec440843501e1481e3d487a70f5a30643d58c170f3a17a42f086b3240e34f46d584a10a9615d460651fb8f561ea435182c90c0e1b6452a8b5d00ce1e9c3d688910be617bc2f484db01a2003401f91fb086a01aa3f3c8390fcd47fe0d9922091df1ea43d387ad1832163c2c589c901f62fda375c7a70f561eb460b85ef0bc2343c28386ea8fe71a8436c47c5908a1f2a170c5f3075e0eb404b80c280cf1e9c3d587ad182e48444a58011001e23bc35883070a3e1e741d683a90f8a085c307871d10861ec4400883f0f721fcc30382b304d628e452a81e300ce01bc086836905c123be3d487a70f5a30643d58c170bde17a41d483a311dd09ae3d687a711222d7c58f800d001e2d7c3d387ad11222c7c00680112422252c3d48c190f56305c2f785e907520e8c13588ee963f17841d7839b019a069a135d24f0d46450435887a70f561eb460b921112960c1c28f879d0bc20ebc1d683a90736000c3e282170c1e1c7442088430f5e1ec43ea880100ce0aa40d387a70f5a48444a581b300921ea460c812f027e47fc4e4406794aa1e9c3d587ad182e48444a5830703661ea460c879d052207ac5c58b1f06820d841c8826f04d624040338ae28f8b48443d687ab166e1f148f6524f8d46450490887ab0f520eb41d486db0c0e47b410b8b36a243003c063800c9263) (q (ReplayFast.packedGroup 6 0x29c45de85f3075a0ebc0618905019202bc3d487a7075e17bc2f485e107520e8c0968185129a033c0a2803509ba14146098c4b17f6128c60347c98f4e1ea402c805f00c21f245734a818f521e9c44983af0bd20e8c069818514ab00f48fa40e9875e17a41d191f301d2061a4bec0af0f521e9c3d58c1b0bde17a41d483a305ae138c5a286b717f5210e64d87a90f4e22041148ae68fbf1aa438247c389c62fea257c7a90f4e2fbc02c8b250cb61ea43d38bef0f5a2c94340808f196109c641d823790621f0a075c27b091602d2057ca550be617bc1f684af14aa1ea43d387ab18361ac41d783a90fbe17bc096894d060e25f4307879d0a3e1c744218845100220ac0d980eb00b20eb411b920300220acc10886a30f961b640578a810fde2d8414881eb17222c94138836107220cfc19e89cb00e22b9a540c0590f521e9c3ce83cd095a2fbc609847d0b4e17642c38583139601cc5ef44af94aa1ea43d387ab18361ac41d783a90fbe17bc096894d060e25f4307879d0a3e1c744218845105606cc075889300b217a41d18a81046e2a941e68bef08fa1a8c36c84db095a12bc609800d0b4e00f42ec81850b0e272a552ca81046e1e9c3d487df0bde03ac44987ab0be617a42f091dd0d461b6430284db01a2003425d803f007a00ec2bc863d08ed2a0652a8a718bde17cc1f64a5b8f561e9c3824a558f5625f407587ad0c6525f63d387a90fbe1eac60d8059075e17cc2f783a9025a0fc44a68bbd0c2225f24e4ca5515cd07061d785ef075207024beccdd189a046c68241c1825a2532075c7a90f4e182c075888115cd03ae3d387a901d61b5c5a2860b0c0e1ea43d387ab183617cc2f783ad0752085c1f88a8714ce0702075c60b0c0e03ac4e4897c838307046ab4a558f521e9c02c87c98c922f7a075c7c901d527263d487a70f56306c02c83ad075247b491b8bbd129a085c582497d92fa1ea406887a7112600342fd897d0f521e9c44987df07521eac0cd80d1097217e41d785ef0bd2178411b803f16be00f40949251147a15e44a6810d0e9a0a445b0497d8c0e1f7c3d487a70f56306c02c85f30bde17a426d8bfb126218441f88bbc926333742628db28fbf24c43d487a70be617bc3ef83ef0dc62ef23efc93124391f0634e83878c0e18120b6c1b5011a16cc05a87bb0f82217441c87df0fb206841c3816c926308dc498803f12f927161148d569353182c8bb497d969e252e2f985e9086924c61d982371203003c8bd48d38452355245ac2291a35224601e91208fdf1ea43d38bcb0fde301a427c0c722d5205e42b87db90621f6a3f7c1131a1d1f5e351860481ef03dc4e289a9026e25b207bc0f7142a04cc5c247d59a721a1c69a47c9875a0e8c30582408f6b0ecc302423787460eb48a0823701d72c9c07547b18f521e9c34f874e8f5f04dc6a2426b80b21eac3d38b8f0c26296a07bc135026228d2079c327043d03c607888b500a2234a078c04d009e25f2074c0f10019019e3d587a901ee03e40cd405980ce17cc02c8aa480cf1e9c3d685f3075a0ebc02c80c5120203cc2f483a300ce27240c391f3031222445a78c53190602a465a80e900822a04019894b01de0032079c3a300b217a41d787a70f5a019c4e481890f5230643d58c170d661ad492340e98f4e1eb42f983ad075e0164062890101d60e8c2f48067139206245a787a918321eac60b80f316861ad46298c83015232d42f4805907460ebc3d387ad00ce27240c38041031247cc44883ad04d5019e02c87a90f4e1eb460c87ab182e17cc1d783ad07520e8c1cd80e9018a467c480894b00ce01ac0268c2f023600cc62f8a81169e320c35a8b4314e203ce1d683a322c5019e2f4806700b217cc21d406f9a5a109c633406781e61eb43d3806f181a15c452b8066885708f407540678f5a1e9c079806717ee0eb41cd83a30752467c0378c0d0ada011444887ab0bde17a43d885fb08562cdc319800d042e004c26d442b8f5a1e9c079806700de30342b6842b0f5a1e9c079812f00ce2fdc3d887ab182e0eb41cd83a3075203a48cf894b060e147c0378c0d0ada1ea460c834b0b1e06c43ce85ef0bc2046c0b787d50f5e21048f6860f0e3a1c6c35a86e51686141c14a924280cf1e9c3d587ad182e0eb41cd83a30752467c4a583070a3e17cc1d78059018a24043d48c1903621e742f786b301ae019c3d787c91082048c38e80350c1e0fc45db47b18f4e1eb407980451122003425e87a70f5a0eb41cd83a30752467c4a585f3075e0164062890101e601bc606856d015e2edc01a842b8952312a15ac5ef0bc20f4428240af8f561ea42f985ef0bd20fc426d84d901fa181c36d406f81e601143d487a70f5a30641a581610f56305c3ce85ef0bc20ebc1d683a907460e6c299806f0b9a169c2d585a517d228e460181ab08ca141428580cf0d4e1b940ae87cb233e252c92283070c1e1c6c383884105221ebc5a187ef0d6a035415a406f8a6603cc022816100de03340ae406f8a6603cc022812f01d2058402c87ad0f4e22442f785e1075e0ea41cd80cd02ae06ac2158129015e252c06a8b4305220a64037811318061eac3d385f30bde17a42f087070a16119421f8412885703cc02280cd0f4e1eb402c88910be617a40068013087e24c2135c00d00260902057c0590f5a1e9c2f783af075204a462f80af1295) (ReplayFast.packedGroup 6 0x18ea5c8c54f07f903be91b83af0bd20e8c0774b8f8a9a12aa53cc7ad0f562eac604861714f1291e3d687ab148d2d9e3098b6696eb37342788d0896e72d2c5ba8d9896972dcc5a54b0b97da2c2c32c8be49717089c10f4b578f5a1eac5ff86e916ad2dd66c584ef19f52dce27584f11a0129d63d68a7496df136c36c4b6d848608825b2c44104861a025adca670f5a1eac5a7872f14a22e1c30b8b64969f1eb43d587a9169d2d2e6dc84ed1a1d2a166c780271a0929d653a9169174d299e3d587a700b2299c542861517752d265a48d9c95f7184c30a8afa948f2c6c523861715f106260138cf681df03bc0c44b49804e344a527c6590441293653887ad0f4e2dcc32c8b7494971eb43d58a4b16b62d243098b4a94971eb43d58a4d149e18445254b6195e21cbc58e4b5f8e5a0ff2542c7ab0f4e299c54246658eee19925a9c0111ab529de3088a76969f305453f861717692d16399873101512c3e1938220960f1d643878b8c95231ea40358b6d0e5a2da2546ca910cae2a324bacaa712ea01344644ab9845a31c252dc7a7159617cc1f985e908761eb455c8ac7151a196455249e9875a02141cd826507e617a42f083a3067215e44f48b0715da2dc41268a5a960f0fcc2f485e10af20ebc04291db08a2296c506809315dd27a61f985e90bc215e41d7808523b61ea43d38a29049a11444f48b0f161a2c1c39787ae96871cb45574b3796d6191c5b64b2588360fe2582d1511ad92bde1ed83bc95cf08b46404aa5884e3202543caab0e5e2b6a540c427190d29c632e865b00b1296e69c854f1ba128a669c83271ba12896046808f13d527a63d687a71452289432c89e89397153c1fd497d97a62f443238abc929b01ac3d687a9177e017632b8ab90c8e2f0202dcb5f0f5a1ea45848a2517ce022c479805d00b62efc3258ac691df2bdc5ce86591735239650b88e4912706c406b830302451b0e36186d10c09210e07c835b09e920e62de879a90330edc0af84bb0b8a06aa406c49f051e030a405c48d238d1fbe24a85930bed1a463d286908f8f1ea418a86cb0e4913d60dc8188895f0a1c11e41098d52034425d41038212000c081442b8bb2489c0d141c18026474a0b6c6a1076e032c26b84b8825b0c1c28f85d9244a047a095c03f082502be2938128815304b4057812b015200ec3d487a7112645ea057c7a90f4e04ac054803b112605b44e580af001905b61d187a70f5217a41d7812b015200ec44991f68257004400784f4815f02bc3d487a70bde17a42718bfb0256035c0e0412d875a0e8c593842a825702bc3d487a70f56306c1d785ef07523394096894d02562fec35b8b4505262c7c5b08cc1021a28f2095c0af0bde17a406884dc815304ac054884282570ebc2f783a902561e9c3d485f3075a0ebc0618905015217bc2f083a9073625340b688ef00662a1c10887cb0356141c51e87ef01162d840f58b2482db1ea43d3894d0f4e1ea42f983ad075e05b425780c3120a17841d4839b035628f4045808d164a2fbc1e68c0714b6043c3f78c3916c200cc17981eb150d13d605787a90f4e0ebc2f785e907520e8c16b812d12fa138c5a2894d19ca03645fd44af895e01643d487a7177a121c3d58c1b0a3605b41e1861107ca20344188849015202bc3ce83a9074613d416b897d233a2d1227ac7ab02da1ea43d3889307a601645de84871836146c1e1861107ca202c41c87cd015e0ebc2f785e107520e6c06981ab147a06bc47784ff18a604ac62a894d0e26048a257c7a90f4e2ef41d785f30bde0eb41d480c3120a00d4095894c81d332d4656870f197102a607487a70f5217cc1d683af018624140da80a901a605b41e185ef0bc20ea41cd812b0356253451e803500662ef454384f5079a2fbc257808d192604345b081eb04bd13d63d487a70f56306c28f8307015e0ea41cd8c07021e16bc686811f0f8e217440c84f50dca1c3c5e58d0516c22d7417940e98f521e9c3d58c1b075e17bc1d4812b129a147c18380e894b71a9c52d48ef815e314c3d487a70bde17a462584d909862fea074c0590f4e1ea42f983ad075e030c482848b04f602a4069924b0f4e1ea42f983ad075e030c48280a9002601243d487a7112617cc2f480e9087e272c0268bde8f870c1410040a98f521e9c1d785f3075a02a40618904815302bc3d487a711260ebc2f785e90bc20ea4096894d015200443e18c3519ca00cc54388ef16ba33342718bfb0986336406886af001a12e401e803f052e15e2477c0af0f521e9c3d58c1b075a0ea447789c98f9608523e4c6a722711f0e3d487a7075e0ea42f7812d129a02bc2f48a810f8502a63d387a9075e0ea42f7812d129a02bc2f483a3031202a43e1c9cb01ae1f0a0b6c16d0f4e1ea42f987ad0f5617bc1f687c9177a490437147c98be61ea43d385e9087e2dbc5ef40a998be30d40548c8e82db1ea43d383af0bc20e6c0b681ab147905b63d487a711262724007816d007e45ea0b6c9c901a61ea43d387c91396012402c85f3075a0ebc0618905091609ec3d685e90bc211d45f7808d02da329c09781330262304c5c88579194611243a4867b196127263d487a70f92272c2f983ad075e030c48287a70f520ebc1d485ef025a253405785f30bd20fb42718bbd17f600d406b8c348f931ea43d3889314e21f24006807300e22722538c7a90f4e)))) (q (q (ReplayFast.packedGroup 6 0x3b644488fc3248a47fa923d23f043e087418d8243193607c43ba82d90dea49162779010a48713ac277902ea48310848e983c0a47f08a486e523d848607b491dc1f3038548d65f483fd23b713948ed5177838e0c6c8bb522b83e607b2914c5330ea5489e12d81eca44b0f44910c3d70779487623783d09b0308741fc865104863602908c4c7094d483e0f8920d84860872904c3d7240f11041e847678d3e1d9c3a94c71843a19441218c70a3ff131425351e186260ec28dfc42107f143760e1821d03e6090c0f650c58446078284cc63d09470ecc8bf42f7a1320bdc86284a320ee3b2e2a5913a8947128c3568421094e2fa425e8ecb20f21c3c26386f31f520b6406482c505493b2e30582c70dc21d5c83086531d96088c8f04d0d8986129a251c4eb08420fec2a584a320e11a3e34782250ca1128e272863d076645fc1e991dd07ae11041fe83f90a96128c6869078a18b04bc86291ff237e46cc16c82c70de61c3c86e5203905e21928ffd0c523fb18f468e51fb87ae0f4268ec6ad1a3947de16c91f0a3e70b6437951e3858e46ca8f0c01103c1431627790c52045476e22091dca18b13bc275863d218a0ecc8bf902523661c3c21082ab0d7e474e25183faa18b46cc15582c7058a43147e5870f098e1afa8e3c4210781418611684270ca5343638786bb0c8a186217bc2f721363434830854b17d20ff427284eb0882477484a4d0d8d5a18f419b91f105b234345ab51a9a3ba436e22083f8a1330bdc84c90db236641d48d48be8a3671ab419b80cd054d436e16382c521b63f4426384a7235313bc810517f8d3e45fa8d0c03d018e05d40ae517b88420ef268ec33723e20d9e16c8b5685ef1cac114917b05b2087410f918123422fa48d48d1d038e0d9c17b91b2a37f47c483b4d1da3e234728d9c33b06521fd43fe81fb038546a68f89074a34313ac277901b09ca46828bdc229043a087c121831b23522fa468090770d5a03348bd4c9b8c7a326c341916f8a6645ba8d4c4eb09de406c27784e50452087c8d0c1c706360aac35682a7019a47747fb919d8882461e2a583fca2f7071c8bbc2ab054d2fa62a584aa96af1bd425587750a661d52449c533224120660678818825b06cc096485d876e46fa428c1b1230d21160228be890671464449483196ae0162416c7ab23c120263d591a08e3b1e8c38e471b8f461c6a0b8c1b102e105be0d8816e82e706c40b947878f3e1e1a3c4c79f0f111e0e3cf87828f0b1e7c3c240b3836a02ca38cc7a30e3102e60da80b8816b06d405a41238366048a08fc1b3023d04860d981208ecb1e843b247fb90121fea3eec8090fb9208e4188822902320c440847e390621f8a40dc8451035208642888208fef21443fb481f90ba207a2ecc8330bb120ae41685d8905320ac2ec482790521762402c8270bb10e4640283909007200c1c8419f835e067a0d0c1af034106760d7819c816f06d405b41a3835e068a421c0711085202e2dd880a90731e9c41c51758f5646a2084c3b7021102be0dd80ae82570ed40955169869e473a4d4c013135103ae0da80eaa2c70edc91451518372478a8a3ca7122e903160de80c4818706f4061418583720612060c1bd0181060e0dc8182830f06e40c34415876a10520d5c1b70355069e0db81a68d331eb434c46978f5a1a5a34ac7ad0d2912de1db84b6896b0edc25a44b3876e12ca88dc7a522350f4e1d983d287a30ecc1e844b9876e12e225dc3b7097510461da841088330ed420c41278376049a094c1bb025144e6350914688270ed42094417876a105a3b9c7a90ee51ca63d587288f371e9c3cd47278f561c9a392c7ab0e491c8e3d58722835306dc0d447998f4e1e623cbc7a70f2d1e563d387948f271e9c3c947718f521dc23b7c7a90edd1db63d4876c901b06f4406480183fe0e4440087e5908a1f92890c7570ea5360634284410cfd201e1c885d92366201a686c4ef2011340637a84ab0eea14cc64d4cfb84520872673c1e503851ff63fe839099bb0e444048806999b00948074cc5804a404a660c4ef2025326e31e87510eae193c342867c87ab0ecc1ea4c8f8c3a31c6342867e87ab11bc1ea41e7845208740f381c298ab08a40e142678a920ff2131c263072e099a625c01f197930e62f485f3086a329c210894c8fdb21743f64c3583d618d260ccc59002e32f260bc0270046324a5ffc7ab0f4e17bc2f08bfe98271d2c29983fc982332e42788c9298131d646df4c078dae45742714c03a2ba0b5a5ffc6a92249292e5258a6697f717cc2f783ea975b1eac3d48bb90e5a2eb25fbc3af0be60eb40614bef8c2629925f6c70f0de5292e5258a6097d315b420c4be58f521e9c2b5874a94971bb45254bdf8ae20a5a53bca771b9929163d58a4496cf15c43a54a518f562d9c5284afb9b1e37042758db294930e8c1cd82970671291e3098dc4948b291c57d8a490c2229125e9c7ad0f522c243238b0c94eb091c91e4a618f5629d45304ba98452087a53bcd9309d636d253ac7ab14ea45a453b4b758bc217bc28587ab1b2636f41ed8b7514c329d45d4861314c12f2e5e5920f1a612f2e2a685491a5929f63d587a700b230443098a7c977b17a42f08579019e15ca5ddcd81004a344a5dbc7ad0f520164605872f16fd2eae29984aa91df1eb43d388ee8e731ddc39c4b9d8c8a01aa5cdc3d703e6) (ReplayFast.packedGroup 6 0x356c7e28f591db60cbe020832f02ea003c19ac0bb00f10b3e31e8d49225a0cd419792811dba31ac2fe86030ed21c8416786de866b35246648fc71e321da412d820b03d90cbe01e80c702ea003c8d081570202041c1978335036e4782941cfbd24e63b4a940cedb1dba49fe31e8c70a4af113492b527d88920fe293dd00b00323932939c3372341426e10e821f04860c6c0f882d90dea1dd432e865921360ff290fc027003a38b28d4c3fb043a087c329853304860c6c3ab81f1243e1d3a84dc5330e9e1d5c3274d758d0e18726a4c2531a8f08240f64ce782ae06e40bc85f6998f1c9431d4c718d3e0e1a634c7250c69113691f82dd88420b74226872b18e233141248ce717d20fec1fc821d044214cc112822d04560c6c3a887a50cae1bd416f82db06521fd43fe91ff1a2a31a48d08cc699cf13948d49272889b0b74114821d043e0c6c21083fb0ca614cc3ab874f0eea490467342dd98e21cac6ba909b1a8e352421091bf089a11141fd90090a6a13bc25384bf098620a441791b110ae49e434386570dea1bbc16e871ca4f31944326822b0ec935d663882291aea49de10e8421193535d611482f71aea183c2108ba9043a0d840e381c3077a194419d82fd04da121c8c1527589ca46a2939c3f9089249a2938c6870cc20fec110864d0eea14cc18d87570e9d1d4632686610eae1dd43a7c7510bfe1d3a937c249043a192493286628ddb1bb4330526d849a0872935c027003a38ba64dc3f90cb61942638cc71004a326c8c0926a8fc71f8c1c8526b8052402a934c01b1c99499e16f82db100d326e114821f043a0c6c920824319361dd4673cce70de931c6920918118e2425684a8027201131c631e8229237e1104638926587ea12aa931d24f07a1491e31b8633063247ce2928724906b446c3b2920b10690d9e1b382a8a24308b4213912121ff14cc1fd47f785561a3611481c68ba304bc39585d121fe1c3c3fb868ca1ff2bdc87f47f784561bcc37782d906d61e240f8885f04861fdc19482208d1b0874328868d048618448f981f08ba304bc395860b0ba1448610f8653063644828c0c4211e9f0fe43d8c4410f1f0f4438bc3d722f51c56291868f87e2177c283468d8d1e460410e821f0ca2194c12183610d1a0d040f681f30c3e1c3c38a87171b8e201a2e8c5d104461d9e16381e08ba31a3c10e821f048607c416c8653068217422d1c3e101ba18f45ab924117d2496c121825904b60874110822d06361e3c931870f0b461d9c84280231e9d1d9e111860b22fe26a40048005059a0784169842107f614cc3d88767076206140de807918c9168e31e92630e1e088c92d825b16ae491c21091ff07f614cc93280090bfa180c005815d0ea6168c00281e106ae1dca932d06900463c9c4488ea2a4c71bcc930925985b207cc0f752478c7a45fc004800500160b3421083fb0a661ec40ae81b90ed11e3e5ab84a10dca10843c750bd87c6391285dc70f0d7d1da63c887689f170dec1d843e187c23b6682780191d153406210915692630cb415343e181ba0f84921893107c218f492d84a704b646fc26190f908963e2a498c3e1126235642758be91a02088c25389a9098a3ec26accecb210135362a583fa926349044984791865e35323b4c69f0c7a1d543a987910ed20ec2166c2cd040a453a498c63d22fe002c00280090c162d5c2508d010446496c25384ab135207740f0824304b214cc498820505a608841d8831b036e057a1f0d09907c246fc22091dd09ca31f21f0d25107c208b4923478f87f211043c74d4d866a0ec21f0c3b307c233060088a5498fb2fa4686909287c331fc63e83e08f1f18f48ee83d10a461a6c283878f0cf52106420920b0ec92d5e129844f840607b21f0c63d0d5a47c48d982e505d6181415f81d10762094c0f640dd87c20372134c22921410376227923f01ba428c013901281bb48fc1d980dd045a3b6c6608be920d622448ff8fc481bb48fc6ac8d5b0e56087c10e824303e207b416c830b19822fa4379906b0e1e42f48d982eb05560b2416190131f8a0ec413485d11ca60cfc08d80dc889f48fc85d444789d613bc80543e19db248fc31e9259088e113c112822b24b6090c1108b5705b20d7c0f781f324c21c5c38a81ef03e608ac11284ab0f4614f429a842124c618741ed83e11a9a201a931c61107794986377861b0eea1a14324925da1b619ea5abc31b0dea1bcc1b2870f095614f45ab525b83e207b416c86f50eea1a0c33e8d5d8922496a227d2591a01111e76c925917d248fc31e9247044a08ac92e824304b6088418d8d5d1e86345468c92610e1e1c5438b906d0d3e10841fc83fb089e111c29985350eaa201c3ba835f0de9498637982d903de07cc30f861b07ae192492fd0db07a13576115822517d21cac8fb85d18dea1bcc3cf83650e2e0ca43fa87f70ffa217c2e8878896af1cac37a86f316ae1e7c3c487170d3e219c6ae8cdca4bb07c40f682d90dea1dd4341867d08b6496e14691c8a48f087c10e831b0486491a92cd23f24af13ac27792512015494e21084c50781494627291dd249f11048df5247993607c490fc775243d42860fe81c2a0d33f844488ef09db348fc76c90690a962fa41fe84e509d611048ee90a09db318f491f8ed9214213ac68e4d01843e087418d82431a02491616c81f09db348fc1d99247045a)) (q (ReplayFast.packedGroup 6 0x1d543a68595251d11f63ba8679106911ee6d88db308420ec41fd835924510f8686790d30e1e108435e889307f50d9e63d8c7907610bde6988d2f07610b6e29a82db05ee037410e822d06ce345410e822b044a088c0ee81e103e607a41638421237e0f041de83fb098612fc260847b0a7a371c6e4926686cf0bdc10e822d0052088418d8367045617e42fd925117d210841fd83f90a6614f4010847c85ef037417b860907c213ac10e8223045a34640ee82072506398268cc011002647fc75843e181ba0bdc1f080110026490496c43e187c20ecc68c8207084249d48ff8be9043a3f4c83b822d11223b9268cc60920f10f863048d911b26430c10392c103ba077c0f7827d06aa0c247c542f785ee460410e8221045a0c6c1f083669a2b004400992d887c34a041f045d18e1e187a1b3c5d125aa3bbc21090ff23410b6e16d802906cd168e34f86d50ea50d9e16d85350b460374110831b09d6182431e86ad0c0a002c1b347f984b64b0216fc0110026494c75542db9a3218f429a80dd0e5634543fc821d044249e4111822504560c6c21083fb0a66152c83481f303d20b6416f82db06521fd48f89260a0d3494c834801100263aaa834c1dd03b217ec2fe82ab0ea61d5c40890692109204626186c08ff314d468c821d04420084115863d08420fe41fd84410a6614f42a591dd09ca1ab423ec31b0e561d543a987750eae1bd432682df08fa0ca422a88110ff14a8e8ee84c32265345631e80dd0d3e182c8bf8005001641e40f9822103d20c6c68a52619a46349c3fe51fd8e1e498283cd1e503b9346631e80dd07e6168c304907923fa35241038b5d04b6096496182b9002249e468c42b983be077415c83550d5a473c1d886050bd617d40dc81bd00124a8a166cb5d040e18246388009000a077c0ee82cd06aa473c1d885eb0bea06e40de92a3886a01ea920c22d043947f696292b0a0f3037430492c32481346674d80171bd124c635682bf1261323e21092a28b47168c17b4535991e460468c85349b030a2434b4d198486360401480dd258234626c0c0dd04864b0484190be991f03741218535258246046478d8100524b0401390229b0347f48614c8f81ba090c29a92c1191e00a42758be90c7a0374965842124a636047d482231352129c2619078a59713ac31e8243237e1104341877524b747dc37a4c8fa30214d41218c8f2482496c76592caa4b749e406e863d24e601048df8441225a19fc0528693036e009475d842124a600441fd8f970a66083a920c0dd25824ac2647c0dd04864b0412392b28a6b46041218535191e18f4920802925b64b441e2d25b03da07cc1e291bea48349048764c8fa21e4a0487743c588820f1464752dba5063a0a96bd2811f054b4694090cea4834af473550bd80523462848c7630b0a201a841c01b1cd514d685e85350ba213ac5f492812121174676590828a6b42f4121924125a203741f0842107f20fec220853d0a6a1744000801100264b5401192d70142029c95292d9a4a63ac296bd2531e494b569298fdea5a30bdc01491fd804a40c285ec5a305ee47f485e8be90052474e6ac92bd1c8942f62758d591d9642f48e951fda5a247f2969c0251c614b4627592cf89de490c8e992cd87c638c28e9c42123a60eea939ce9b0842494c1fd8f1d0a6649ca965c01b1c894b260128029003638c2963c49107a14b1606e860925870ecc51052c1840e07b295fd0d100363a128d6d1ad0f114af61f1917aa577088c4a152b98032382a95bc2c7054948d62a592348f2313948ee42cb8036382a107c60923421e4410782cb03bd4ad629984a8a567005c72c52b19cb24abe00c901aa55711bc95552ad8022449a955c3d10d3619fa954c4cb238d4a9e2779210a54b08b402a52a39dce130c1dd92a1894e4a7e1eb84e507a54a761fc86490cc54a6e21083f9250b110432e8835a3ba139437a40dda5320372041c42107f614cc068808281bb20d406e9284906b20d411492768107020c25c4835906a4a660689297a52e020e25e91c680ff020c000807ea52f1aac89fd13f09714a563a9874d06fe20e2949c7550e960d4c3b9529183d618ea947c3590ee54a361878724a517116c944c3e707a14a1e06882a6906b20d406e923f250b46fc220878f213e3944941c3dd22f54a061ed917aa4d3427c84ac01d1ca120d684a80291069450e2999142906b42548c0883524d149e631e822d084e360284ad181106a425292bc3fb0a6612e48f0c4bd078146a635583e707d2159416784b909fa134c2fb509b804a3ada836c025202941ae06584d5097120d6395822908420fec3298651077a0f040e381c30b020d1435c88349dbb1aac1db91889db742fc68cc01d1cb9345616c82a88acb156c2b285f698d700646f3476981a212da226c0272089110e06884b8865f1d4c3b983930f350b7606884ba859f1aac25d40dda4ae2fa422680dd237e110422482cf0f1e418a167c0dd24ae10841fd84a7097a14cc8df8451089211048ff844d05ba426c111822d0f1e353c7de8f53065e3b4a06ed25708422fa422682dd0e56037430791bf235208941fd853d0a6a129c25f84c3059e41ac68a8d1920da18f463883b320c6110c413882b241620dc3489278859f10841fd853305ba037492b91a9045a088c8df844123fe11347a784a7097a130c9418023059e) (q (ReplayFast.packedGroup 6 0x37145f28db32486129c3d587a709ca46d457d4be58d562f9207cc0f909e94b3e27184b698371eac3d487a70782071c26186b70d72491460d52c588ca4b12965c7ad0f4e118c33d52c59962007c68452bf996a008c6ca52a788360ef294ec1ed1af94a6e3e58d70a53317bc2f484ad09b12ba63d587a915d14a3e0f981f703da35c2942c4c309494a0e21183f8a4f31acc1df5277844229c41fe5275968a08825b0c7ad0f522d82939c00303a60a9a937d20b104d499e020815500ca027258dc01918b12c2e58d87ad0f561e9c5854d73804a35ca932ccff004a35b2930c6571639496e1258245100d49465a2821ea48736cc2618dbe96272c446db84c519c92c4626184cb19b12bb657687ad0f4e490c57a4ae996222c4c35a8ae8a48b36e43bb8dbaa487195c57852299b8a1ddc6e051fd8bde17843578506a3ef028405190dd8082069a6bcc24d0492327a4f4c9e919792a363d687a715193146124821c94a3089c86e4a499b7a1eb40f68d7918a20a5c5248a63145229428f5c53306361d3a591c70f1b312c6e53887ad0f561e9c58d86571645474e6d28b0187b6361a57ecd9d07b6371257cc65716012a365638a8d152d2b2e6ab83db1a9d2b1e53887ad0f4e2b1c32c8aca91df1eb43d388ef14e22be432b8afca347089c0e14c5198a236f40fc8d78987f07b461f8a459a96355c6ad8249148930fe8d18c4d03ee30fa8d1c1f503fa35ca8a2c6790f3543c61878726871f06d441588290f661f1405b838f0245433e0c1818706ae04127b8c5910af13b9635680c9058a0a9a1adc35b047937261d882e51ab3082c0f74c8f85061a5a3d8ca1f026226d2131c26304ca09fc0f7478f8a5214841e747518d0e194238ac6ab0ade033c25c465f8eea197a29ec70f0c3502ee12c80dd0a7a182405d82072582090c210822107f60c6c29987510d0a0ef41eb863685bf029404f820f8502031205dc259017646fc2208449041e1e3c841420f8f1e42fa05dc25901ba14f43048421237e494c1fd84490a66152c05d821d0442088c116831b0ea2191c8c082df03c20aac408820f1f5626a4842420f843a08b4110831b041e1bb600d92d2841f3b7c8d08fca8177108412c83fb0a9614cc8df84490882494c6e3853d01ba090c1248c9b14e208b43d88d671ec23b7c16f8fcb20e2451405d820e8a7b096429e8715084246fc22486ed24e2323a68ec29303b11bb68df8449191e4af43768e6a991f4604876471584b214f4210871524e2433c01290448e2b092486792bd1cb91bb694286018486491229ec2590c02323c29e82590dca1bb463e8714991f10841fc83fb0892152c8e94c7d848607c416c929a8c0314f412c80dd0c0231f406e853d0c02096437286ed2366073c0f682430e29180612c8dc7191e1bb46ac929d0892108493892431ee2033468e80410c0200326accc8f04b2090c21083f90892197492292cf0de9323e12c86ed191e088494e831b08824774272926507f614cc3a8865724b5323e376822d076609646e380dd048637240f64c7d88420fe422482df045a326c10e4715a53a11048ee871507a11bb693b82588a7b096406e853d191e31f43768011002643c263ec2590492087494e844901ba31f421092711ab11bb612482210636087411180dd03ba07840f981e905b21bb41fd92710a963b948d146ed8492087432486ed24dd31f6124821d253a110430591dd09ca31f425583f524e1323e7659075257a390a29ec25901ba323c008801321e214f2647c2591b8e03746478249043a088c116929d089247ac939804123ee17f48fa51eb84b2092410e929d0882088418d822301ba47ac8fbc1dd03e647dc0f451eb8bf217ec8ee83d109ca148c8f58bab0ea947ae37291218b86141a647c25901ba323c8df844923660b149298fca991f09646e380dd0766323c93b8223045a07746e4c1f31b9247d2647c0dd0bf217ec30591210766330464750f18492006c10e822d24a6377a29ed277045a14f477150c58b8e11ca861c3d707a5340e6828d0307610f861f09093a03e41a600c8e5c9f1703247e74ee581920b1c7ff8fb1254e424a6e4c12f007a01046e486870c36478c3878ea29da33afc00c8dec9d571d9490591c49d3f13bc2534dc99d3e01047684dc788a209346d8d29d043934c629084e30bb6142a697c4bd0775346610381ee9a2b005c00f8e3898f708b410f4c79858a4a1a449c56f019e0b3a41ac43500fd1bc6862821e8a7b4af46f34259a532096229ac6b3077506661db819888fb0edc8f542db834e029212cc0dd0a6a0b6c12c847d221e14f495f46bd86aa09f41d8453d8c12081c10e8223045a07740088f0488fb096416d92bd1d09096616d825907c3006c1e2c0251c690b3601490f085730f44291850684b318f416d80dd07e60f1430483e11a92081c5ae92c104b20b3415c8011002649e48e3844b9d5a132c78343e1a37e110472e917b07ae0f741e890be878b18f416d853501ba0f840f9821d08fa460429e91bf257a39ac1e2844b04b64b5a29ed2db21d911f68678421237e110423e8af7217d11f631e909923ba434c27291fc87c30b6c29a80dd043a088493c822306360f84008847b9e064af46f643e18c7a07740ec85fb0c160aac1f08b5703da07bc12d825905b20c2423d84c10eea11f4378870f1f0e43c422591be8983) (ReplayFast.packedGroup 6 0x4489e4b598bde17cc30783eb0bc210842828b92967b1eb43d48b950c8e2e62591c4eb094d2c1635187ab0f521b6425e83df056a2c0621083ba94bb4bac52e4adf9b56485c36c48c7848609244634a458dce0f2a30dcda91b5e190c3bb87590c0a36b434e8daa87bf361c0138cfe856b1eb43d385f30bc2079415a83df0c7a19f433d8243088211d4918870116090f7e0f281b50be6178423983df056a2c0458582430f5a1eac3d48687182a49c4325821c87bf079496b42b587be07961eb82b503ca129492f8dae890b1eac3d3848483cb0f5c30d87ad0f4e18f433e83d309ca44b4220824303ca0bee38082fb1b41186e30d83d724c5186e1eb81b51b52481c34391c30c36090c12481f3118f07b46b641e58d56290c0da83d7118e079412c8da883cb1a1c90383d32386186c272824303e61bcc0f681e5237e35b2463c6ab14861f2446386871b99290e1d99188918f0ecc35587c9036a0f5c30d860503e618f46e692072386090c124929c8f0729d465847018f521e9c11091eb07f90bee3d487a7044247ac25541b58e0206d43f982fb056a2eec29987a90f4e1d3c3c188c70f920cdc14b8d210a9635c2463c337052e35f48a0870f25c51e0e6b68337052d1c063f983d707a20ad430881b50c1e0eb41d482130c2e1eb41d1823914860b843f983d707361c04130822914891c063d687a7075a0e6c237863d04be19f2170c3ad07520e8c1cd82291ac506d63f9861100b20bec2d4851b0c2e0ad41eb860f0f5a1e742f985e1075a0ea41d183d10e02085c11c92e103da290c2c2834905c223fc4638049036a122413a88270bb220bc90587b710ca1d9405a870f010a1e0c32a84768e030bec29982b50e02090c3d487a716461d3c18d82208e031fcc1eb83d108820f4c27282b50be617841d6839b03da07c459e84770e022b7c00081cf0022004c06282b3013a45240d3871525be0f8c1fc8427185d2cf615a87ad0f4e19f431e8b2387c6316256fc7f303e20f5c1e8844107a60ecc17d8533056a1ea43d3846f0e021d3c3e58a59875a0e8c8fc8291001a07844e3c03b04791c061d98daf0c8637443028db10e0231f46ed48ff845208b4636488f8bd20e8c01d8041030d02662f985e10cee026423b43df856a36741ef8c5890872c8c6ca47f38c1e1b8a3efc89109b50bee17d842125d112962108dae85f70fec2f985e9086a0ad46d7861107ae183c3d687ab0f522f448e983d309ca0bec6d086ab0f9212b436c8a591b590bee3d587a9094a4a1425e916d1b550ad63d687ab0f5217cc2f485e10e562d9402c82b50e5a1d6417d843517a215cc8f083fb0fe636aa17dc2b50eb22d943d687ab0c960bec56f83ad074608e48a092f085f70ad45b280590e5a1cac2f485e107460e6c17d812f0af20ce45db47798eee372a17dcb65056a1d6402c87ab0f520bec3bc8c4308421f7c9288daa8fbf183c5b282b50c96016417d87791886210c3ac87ab0f5217bc2f48421085e474c6d58c77038e0ecc3e4869d007a354c36c884f09b50bee15a8843111e146c240875d0f3a209c17d91850fbd223e2108c229087108469647df8bd21cac2f083d716ca016415a872d0eba1d7c3ef85730eb2183c3d587a90842474c6d586a10db229f41e947df8f5a26fc217817085f70ad43ae851b0f3a1204417875916ca0164396872b0f5a17bc2f485e105f61f7c2b98c430dce141c5fe47df856a192c5b280590e5a1eb42f483b7019e1f7c0a3814b15b2310c3738bfd23fa12e4421800c8fbf0ad45b280590e5a1cbc39587ad176e310c3738b7d14fa0ee45bc42fb9092219402c872b0bd21784372871907120bec180878b0caa1f7c2b983b70d4e46e23efc7ad176e2d641488b3c856b2d9402c872b07ae1eb43d587a90f4e1e742f485e1182a223c28d88ff0ae6302c5a285a917962e24097864d0c9e12042c189c90dca46bc4e3813f146e0ad43ef51af83620d1c02891ae856b1e742f985e1035e0dc4417880510ca488c3c581a10caa021423b82b493931eb43d485e100b21eac60a85ef18861b9c2838c0091ff1ea43d587ad16ca305444783d7169e183c4e488ff0c0a1a843268c430e1e4bc62108daa91ff17fc3d487ad16ca223c302860f07ae2d3c4e4872b0c861b8c3d487ab0f5a30541eb85e1075a0ea41cd821722820f44237867703562fdc0748b1d146e022c47f49c9875a0ea44e4525185561a7436d4b65a5d2494430886870c8e1d643228b650f5617cc2f483ad0746450411c843515812d965b28dcaa5df1ddc3775251a5d218443d587a90be617a49288649086a2f6a976c7ad0f4e0fe41fd8441168a2db434052518842194a5b2d2510f5a1e9c10e8b6507f94bae0e48238a5d30f8c62352e78bde178435592e58d4a141a971cd7b052e375a970c3d70f561ea45a786150c222a0a626cc4d003234125d1c7ad0f562e8c52f861317414b7e6d58da12422335a96ec1eb0e0d2e3658d8d1294fb17a42f084ad0ae529ee16c82ab054929663878daa84d729641358b4514f929663d687ab0f5229ec5a2872d17122e343098a5894f71ea45db8c0f0c2629ec3978a52981f1eac3d48c0f0e5e2e028fcc5ef0bc203442834bb187460e6c8fc4baf8f521e9c5b18bb10e5e2eba96dc469004632aa96ccdbd25af0f6c6c952d58f5a1e9c1d6839b04c2097c234867aa5a3))))) (q (q (q (ReplayFast.packedGroup 6 0x119417982650dae07b412681d1047222d454b8a950e5e344c0c68d448f5f17ec2fc8be507360e8c19c92870556075c036868716920c9c69a8609116a071c68d406d8806062c0eb88ef0bf22f941d1839b00da0ce43d783ff12ea28fc524832719da009c6944a49831601b42fc8be5169228fe2fc8be507360e8c19c805903ae195447783ad0f92119413286d7049a2d8460c497580b21eb43d587a90be617bc1d683a317122e1c5b5864b155a08e40e6860b0c12075459586b51bae36fc3bb8b5b1ba61f241f547af831601b43d780d112e91ebe2fc8be507360e8c0c5806d067201640eb865511de1eb41d687c908ca099436b824d16c22bc43d78b1492eb17ec25c85f917ca0e6c1d1833903ae195447785fd0be617bc2f485e108f2010c603928680db23bc2fc85fb0be617bc2f485e1008a15b4067881902ae0ebc25d84650a161f2c21f92d500da0272201c1d70caa23bc2fd85f90f5a17cc2f785e90bc20eb41d4839b12ea100c51f8a490356069c04d84650ada033c40c847d09722c9c007801107da138c30382170dc630fc5314a4991de17e45f287ad0f5228dc524856d075e28bc232872d169129263d687a9146e0e8c1cd83391a8a1cbc5074a3f880625d40eb86550bf22f943d483ad074619643438a3f149235143ea86070c1234f411c8d1b0eb208a44f04a498806075c32c8687147e23bc2fc85fb0f5217cc2f785e90bc201142b680cf1032055c1d784bb08ca142c3e5843f25aa01dc4f7864713a528fe0eb865511de17f42fd85f90be617bc2f485e1075a0ea41cd81ab034e026c232856d019e206423e84b9164e224403a801109c60fb43038d57042e08a461f8a3e880725d40eb865511de17f42fd87a70be617bc2f485e10736016405486450c8e01ac1ff8403149206ac0d38465019e11f425c8b27112201d427183ed0c0e1b8c55b4a4980b202a4322806b0c8e1e9c1d683a313c608e411e80770c121f54067815692eb17e45f285fb0f4e17841d683a3073604bc0d3833914920164054864712ea278a524c5f917ca0e6c1d1812f067217840d381d70f5a1ea45248aa9146e283c3978b48955319645878b48949317e45f2839b074604bc19c85e1034e075c32a88ef075a1f2423282650dae09344f2832718310ebe2fc83af10311b5e65e8cb90eee016405486870eb232b43038cb483af23bc36b8b7903ae11942348aec92eb08e40ea92868daf02140ebc1d711de2d6420685f916be20642fe80d1001a17a41d683a3001e00445fb8185047201fa0ebc8ef16b210342fc8b5f10322f942fe85fb0bde17841d483a30736292419c8aa908c625d45e580d1250e142c25b915d001a1b5c0eb82d692eb0eb41d185f3010a03042f48187003e0eb41d1823d18c608b44ba4aa9875a0e8c11e839b067217840d38d091a722b9c0c68a2913a929262fc8b5f103223bc5f285ef0bc20eb41d1839b067208f45248b0708d2118c64b8ca3197a31742858327182208b45544b0787460e6c19c8dd11b9a28a45834a49875a0e8c11e85f917ca0e6c5af881906721eb43d487a717961f2c96a867d15ce29225acc5f916be20644778be50bf617bc2f083a30736105c003804309760ce45ac8463249a2e4c2854b598bc20e6c0d38d091a7232c40c68b58903301142b68416875f17cc2f485fb11de0ffc067843f080617f41d785e1073606ac40c815700e647625afc8ef0bf21eb42f98b5f16fa2eec0428b9323752f2e3d687a70f964b5433e8a28977723bc5bc8b7d16be2bb42fc88ef08d249345c9c7cb25a92df65af85e111de0ffc2fd85ef0a160b725bccd0908d2324a089ca0b13f2044c4894b5f91de17e496592c496b337443d487a7145228345098b0b8e5a2852477c5f917ca17f41d1839b108a0ce458585e1073617e42fe8845034e17ec1d480d1250e47bc47787c905e60f442fc912d0bfa17cc2f783ad07360fc431481ed04ca010c04f8415001a23ce03480c491df17e45f285fd108a034489688ef145122d61708327116923be2f985ef07da17841cd81a70bf244b42f985e9075a0e8c477843f047a10540218265151a23cc47f48ef8bf244b42fe83ad07520e8c1cd803f082a0034008800f00d20b5c04f860704ca1b8c4774b0b8bc20e6c2fc85fd108a069c89685f30bd20eb45858a4d04ca010c04f8415087e01a489e4b398c120fc2585c5f9225a2f942508d091ba22bb45968b07a2561eac3d4860b0c12372c5838dbc95db009c6c94a4d949a2bb2524caad155e191455348f38bf244b42f985ef0c1207441f586e311de29223dec23900f1109667d8d4e883f1eb43d485f30bc20eb41d1839b08ee0994585868700b22f9c5848b5f048a35e45928bbf083e1094213864b151a08e406188f3016a1ef40f6920b03922ce435a83450ec9296e1d683a3047a296c5e9822d049a3202545c3ad074608f42288ae71196023c5454b2d9b9a1f246da4b058ec6201a52ec3df160a0ad430787ad0f5617cc2f785e9086a0fac59684e514ba10845ca806b172e1a1c3738dcb1ba6436c8e04a5d8be617a421a85ef0c1e0fac52e4b2d856a17cc2f484350bde183c1f58b0507be2d645bc8a5d88421eb43d587a9075a0e8c5ca8b99172e2cf435a8613156629745964b79876e17bc2f9860f07d60eb41d18d9508422cf40118ab3196a08e45b2c23d0076) (ReplayFast.packedGroup 6 0x17e496a85890a06192c5e6805904521ea43d3883103d614f433d846907fe1d2c5fe80230e5a32f229ec1390be617bc6ad860907d62dd2170c13900da17e43d687a705c2193429e867c8c9b2ffc3d485ef0bc2140c53b8ad68a7b4834170c06d0f5217cc2f785e90a7a0b84305860907d6136492186e317490b8609c85f90f5a1e9c4e2860705c219f489445898f561e9c2f785e122490b862fc82430bd217bc03684d9044a04e42fd87ad0f521e9c1148d5b1abe19ec2618bf50c922f241ff874b17e249d4170453d8bf617e43d687a70c1e14f4326867b0cfa110496a86d70b111df606481848b13183c2f985ef07d616241148aca8b1302a43d587a90f4e2ee43098a6503d61c1c2c48b4c8daf17e496a860f044a01b42f985ef0bd2182c26c83eb0fe602a42fd87ab0f521e9c5dc8ba5148a184c8a992dd14c91936112813900da1ea42f985ef0bd208a46ad860b09b20fac6e592d909862e922c4c6e90fc114f630787ad0f5217cc2f783eb0dc62ed2112c06d0bf204e46da92cb1b161e9c3d692db0cf504e603681390a7a089432687590b1236da326c2250a7a01b432686871b661824469464d8272089403686d71b6e1cac29e82230bf21eb43d485ef0bd217841d683a907460e6c326841b045a08a41b38d55007e004420b808109b215dc0ba8b1117e91b5e03682250a7a162630588d2844b14f42fc86d70d0e1f54326841b12ea08943058588844b04e429e87d50dae1a1c32680590efa1dec03682248b1323fc01f84170a6622d2112c7a90f561eb460a85ef0bd213645fa82250456162428b879d098610a41dc8c29100e0c1430e49758faa04e436b868700b21ddc03687ad0f5217bc2f4897509b2454c5fa49758dae1a1c09c80590eee25d429e47d582721b5c34380590eee14f43ac87d51ba625d630587e1845235823eac68700b21cb445a46d7827214f436b86070c121f543ac82291abd1f5609c80a90eee17a436b86070bde01b426c853d0f5a1ea43ea8dd309862fd432483c08fab01b45ff86d70bf61e9c3d587050bf21f2c3ea87e125aa23be05487ad0f52498458647e18c121eb43d583ad07520f34108863a8fab451c2328d788daf04e41d683a907460e6c36b86b103ae1ddc6e087cb1ae6340a36bc53d1b7e182c4e2453d82721f543d7853d027201b43ea80590d0e02a43ac87e10f5e01ac2fd87a70f561b5c38284e50bfa17cc2f48607087e47fc01f890119c91f866d986071b6d1f5603681390fc21cac2fc85e90bc223bc6d986870ca2193c20d87590faa36dc2bb860b008a355420a84410cc6070c121928e91df01b409c87e10e5617e42f785e90bc20eb41d483a30736181c30484d91b6e35543ac8653083610bc3ea836723ce071c2bb8cd90556003c0ba80c7020d1f8636b87e1027222d43968652916b17ec3d387ab22b61c123f0c1390bf61e9c3d586d70e0a13942fc841b17561f5639587a9075a0e8c1cd8417008a00fc19c823d150e2d145a146d782721cac03685f90f520eb41d1839b0dae106c3d78777248a1f5420b8045007e0ce46a0823d0a9a2a1a3eac72b0dae1ebc92287770f5217bc2f485e1075a0e8c2bb87d51ba61d643ef860909b2130c11c8ace8fbf3704343864e8fab17f43d587a90bde17a43058d61085e071c64282ab0fbe066a3d7c0590c8a02a236bc7ad0f5606a43bb80a90eb214f430386091abe070c5cd83bc8a7b016434387ab0f52075c3058d57038e0f0415584bd0335075e02c80a90d0e30220d4c7511b82194c30387591ba504e603685fb0bf21ea43d381390e9606a420b86d70836376c29e8d6505c2075a0d4c6550bc20eb41d1839b008a010c01f8d4503520ce465e8265190e08f4126822d13a62a2409b8a8e8daf1e9c3d485fb0bf204e43a5806d0f561c14272841708361b5c17087af0c0e1d446e247af9b76455c6eb46d78f4e1ea42fd85f90e9636ec3058d0d1bad075e3a88dc50c0e306c6eb413983ae04e229ecdbb0f5a1eac2f785e90c16182426c8dd71b8a130c343870f17e504e636b853300da17ec2fc87a90f4e17a42f085770e9a2f7c09c8d71063601b42fe83ad07520e8c1cd8221043e090c126822d045232ac1b38d55008600440f8829d001904e618d87af0272182c255821f09de08a467841398636195445a81391a6a1f5469e8ae30a7a18640f983d70f521eac3d68c15095645642728b3f0522292a09cc4ab044212a410f813b027213bc274824d04961634115822d03461f848c284c502e522d6304821f0452457c6af47af8f5e457c6e947af8c162ea46b041d78dae14cc03681d71b76376c25584ef1a251b5e299806d0bf61eac3d3870509ca100c2558dba88071eac3d385fb0e0a01b42fc85ef0bc20e6c5ef81d70a0a069c3e592d519ee007c64f8465075f010c05241d78bf617e43d487a716cd062e27784aa80ef04bc3d385e90bc20e8c1cd872b0a9a0c9c2bb8339170a293c5db406d8bf217cc2f48403031601b4022856d019e20640ab83af087e01cc23e406d83ae01b43d78a4f0bf22f9403687af0dae2d241cd83a30672100c0c588ef0f4e0eb405486450c8e1d640358ab107fe08e411e80770c1603dc69e46d78f5e17e45f281d711de1f2423286d7049a08823d7c5f917ca0e6c1d183390806075c32a88ef0bf61ea43d383ad07524a1c8f787af0f92)) (q (ReplayFast.packedGroup 6 0x3694210843517ad20c62f9806d0f521eb43ea81fb17ce0f7c0ea85e9106210d45eb8421118d20c63d687a90fe62f5c3d487ab0f5a3054054806d0c1a310c31d86e7079a30023f9c06d12951f560fd83df03aa04e403685fb0f5a1eac2f985e9086a22d43f9860d0c761f5402c8831138a2f545df83cd179a1b9c6e9875912ea376a4e2c06d18861ddc4e284a490631eb43d587a70e0a0f342108bbe8fab0f5c2f9806d0bd210d42fd87ab0f4e0eb41d186450faa1c141e6823912991f5632386450be601b42f4843500d628fc3ea8dd7106235923eac5fb0bf21ea43d387d493a7111491447f38fe607ec45a864507f11fce3f988b503f627123f9c0590c0e22d42f9806d0bd210d40fd83df02721eb43d589d324521fcc51fc06d0eee1cb462183f693a7016430385f300da17a421a87ad0bc21f242b989d31b8a10843968bd093a717a403685e10f9215cc2fd87a70f561c1402c85f3086a1eb44e9872d0fe712943f949d38f5a2f841e68a78916b22d4463c607027201b46d281fb118e470a45ac06d03aa354c3d687ab116927163d387a90bf617e460949758f4e1ea42fc85fb0e9a0c6c3a5853324ed1f563a5853307ed07ee0fd85f308820f7c2f783f107a11e061148abe83f707ec3d687ab0e2e18ea216d1b1105110a632581c683f704e422083df03aa01b42fe85fb0bf21eb43d587a90f4e17cc2f485e11846354c3ea80a90cae16c460a8a7f07a20f5c21a8bd7085e31dc0fd8da50c0e36ac62381f51ada07bc90b8bf50d6e130c2658b411b42335c92a8891052212e43a6857883f71eb43d485f300da17a421a8bd7085210b43d58c15060a183c0fd860d242e1ac43d487ab0f5a3054054879d17ea066c28b82ab105e176442487190f02071c1178cdc8fab04e403685f30bd210d43ea88d38cae2e723eac06d03aa354c3d687ab0faa22d66d5860d0c760f5c1de864b1063071c35c83be8fab01b42f985e9086a11043d687ab0c0e36943ea864b0fe729ac5ea861707791f5603681d51aa60f7c3d587a9038e0aac0cd84bd23f60efa212cd530892353a1efc06d084a0f7a371c7ad0f521f52212c1d502721b8c538844908491f56054865715c11b8e0ea83a3075a08e403685f30bc211cc09c85e90dc62b1c8a3864b086a2532371cdb1027114d626183be83ab01b4304860b027207546d286870a6a36946d587ad0f561ea42f985ef0bd230545a7870f07d636b43e48da109b2130c5fa453580da17cc2f484350c1636ac3048da50d0e14d42fd85f90f521e9c32587591b5e1d3418d88c7043514d63d687ab0b122f5453586b30c2e0eea0eac5f300da17a421a86090c1604e42fd85f90f5a1eac3d487a703aa36fc210806b05c209cc6e087771b8a1d2c2228bd717aa19343739299179911163d387a90bf617e43a585330cae0fda170c06d0c1248bc1fc42738bf61e9c3d5870509ca182430587c91b66490c25341d588421a1c02c85f300da17a421a86090c1617ec3d687ab0f4e1e742c48bd514d60c1430b8b9503aa30a46978bc50a2e162c1398dd30e321c144249119177e16c4222882e84e70c143bb87810ea20d241398eaa83ab1eb43d5853517a904e603685fb0bf21eac3d487a70be617a46d481391b7a07546e6870505c2182c21a8dcb084216243ac8dd10e961d3494c831b0c9a191c10f464d8f5a1eac5ea86b3178916263d687ab0f522f5c537861317b5100e01e81750101075609c8dbd00da36a43d687ab0f5217cc2f4843508420b843058dcb0e1e2f6c5368bd50c8e185456083bb03aa1ae459942e180da36a421085f30bd210d409c8dbd0f5a1eac3d48d5b0c1a471c1de84bd25c2066c15581c7038a191c30b8bd4844b2cf455941398f5a1eac31d83d700da45ec6d4406d85c2089409c806d0bf617e43d487a70bde17a41d683a30472182c30481cd09b21624326874b080614cc371915f1b951b8e2f985ef0bc24b2c1f5850325a22dcc53045898bf204e411282e107460eb411c860b0c1207342f485ef00da13642fd87ad0f4e17cc2f0853d259619ec23483eb0b12140c5b98a610daf305c6c7464d8be617bc6e88dd71b8a4b2c26183eb15fa2e8a29ec7ad0f561ea46e58dbd09861d645fa8bf90c2629ca201c5fb0bf21ea43d384030e95101e30a81c285c304e42fc82e12596089429e91ff19c2129c11281390f561ea425e84c3080e372a29ec1390bf20b8496585f30bde13941e9853d04522ce46ad453d8bf20b84965813909ca17ec3d387ab0e0a37348ee87a90a7a1b9c3d7806b07fe1d2c56e821f168a374229ec5f905c24b2c1d6839b09ca04e43d591dd08ca099465883d307ae2a4c53a81ed03e618a430f8dbc85c301b42fd858916e6089417085fb0bf21eb43d381391b2619f412187a9043a0884114831b1a9e1d343058d9d1b2a2d1494242e180da2ffc09c85f90f5a1e9c29e867d00da0b8411285ef0bc2140c53b864d15a6191436b860722ae372a36bc7ab15aa1eb45698dbd17f6184455a464d8f5a17cc2f782290c8e356c30483eb25b22e9a29ec2e1044a01b42fd87ad0be617bc2f48589241a14f427582290c8e3584305860907d613648a98afb07b62e8229ed20d0bc217bc03685fb0b12140c11285f30bd208a429e8d610c1618241f584d922a637041ed8b9e8a7b0b8490686470f5a17842f7806d0bf6) (q (ReplayFast.packedGroup 6 0x17a421d858f025e1a2421282fb075a0e8c12082e10eca213442b87f50fb605bc0b884270f060cdc47f8aa706ca0ca23c1c2fb084e10946b282310dba2492170c7ad07520e8c35886b505ae0b8454e864b16610b863228647153107ee2f985e90876163c09784250c3a0ecc17d83ad0746034c427816f04821f643ed87b310ae1d9435986b505c21e0c062842111ae07ec54c804b01d51e0e30e83b322b90b862f985e908760bec3d6842105c22aea3c0c58f0bc20e6c0d3812f084a18741d9804902e21f6c42b87650d621acc35a88910bc20e6c0d381ab00821eb42f785e907520e8c4a58b1f0ef6004427182d7165e191459d477ba37a187236ec11b18b105ce2c781728d1705c407587b30fb11a262f985e9086a01aa33bc7a90f4e15bc19b874e80d71ebc03541398f5a1ea409c8abd15b6191456c413984461eb43d491230271109621282fb00da1eb43d587170c651936036913905650fde32683f6884b19dc17d87ad0f5217cc2f483ad074610d42128421047a01ac3968ac317ae0fe432b92ed15cd10962f985e9086a19dc2998b4505f61cac21280110d1210845484425875a0ea410b84248d1318741d983a307362ec48e64425989a19dc299806d056a1eb43d491ed084a2eb43968bef176919de17d861d07fa11048f683d08c9b11048ad91dc8c3b01b452e861d150906260c48d688c3b01b44db461b8f5a1ea458683f90c8a2c2229ccd790f05146e1168c8485f701b493282fb14ba36943d687ab16ba354c31a83df83e6315217dc2fb1b520f7c6d2868700da0ad43d687ab0f5217cc2f7851b1b560fc45d992791769146e17d8da907be3694343805900da0ad41d987ab0f520efc25e86d90a361a7c30d451b8f521eac3d685f30bd210d45eb806d097a1b64350869d13910f7e9328b5d1aa601b43d687ab0c660f5c31a81f30f52070c0e283bd077e0aac324864b097a066c60a86b71b550bee93282fb03da07cc1ef8da516ba31546a943df8f5a1e9c17d867d00da0ad42ff926503da07cc30f83df0a361f2c6d6451b9b4201b43d587a90e1e36ac36c84bd0c3a129a1efc06d056a1eac3d487c91b5a1c3c56f42fba4ca0ecc036824304b60bec3028a430cee477428d8dad0a72368411085e1073606ac6d78ca707be3694932806d0f561ea418d913703d62fdc1358a7d0db236ac387875912062fac0468a3a8a7317bc2f084a10a0d0bee1ef82430f5a1e9c2ff867b0882146c6d685390d56368417d861d89de33fa29cc5390d5e368229ccdaf00da369415a85e90bc212842b9822106362d148f68bae8a371f2c932451380da1a9452143dfa4ca01b43d687ab0c6a2d740f58d530452483a04dc7ad0f52016458e872d162901ce2f985e900e610ea03ecb830262270a036c06d013601f43d385f90f5a1ea42fd85130e9a36bc33e824304420874193822d045234b463b83df1aa5144e3d385f906361eb403e844596da19f2212c3ad075247b410b8a6687cb08bc5ea43df802217f452a430597920b863238bc484e704cc4ec41398f5a1ea44be409b88421e9c2fc87ad24ba01f62f985ef027201f431483f080fb01b403e8da9027207cc04d86091b4a1a1c974861c835f17cc2f083ad073611dc1328a8c813701b403e8d53045248ec09c407d80da17cc2f481af0c0e182421a807d07460eb411c87ab0f52372c6ad842104522b0c1398ac080fb06bc30483a3075a08e42f9806d0bd210d4303813903e6108418283d100fa31546af407d884218241d183ad047217cc03685e9086a08942f9806d0bc211dc2f4843500d618241d183ad047204e42fd87ab0f521e9c1cd88ff00760b8432c822f0c8e45cc130809b012e07ac50f807f00fa1c1c5a880ef0dd225040868d0e860b01ac3d687a90be61784239894d00ba1e0421242e18be601b42f484350c12181c2fe87ad0f520ea41d181fb17ae300c32642738d660f02112c06b0f5a075655f81d18cae0fe20d7c1d10c1606ba0e8c13900da17cc2f481af086a07440ea8dbd1b7e1084170806b03f609cc4e941d5827206bc0e885f300da17a421a81cd03aa10840fd822f0c220892117c7ab0f522f6c3238ac083f71eb43d587a917ae2f5435a8b3083ab17cc03685e9086a372c3d68c530d0e10841f18b94835f1fc409c41a98a9612a209cc06d0f5a1eac09c81fb0faa02a441886870cb206a431d8db11b4906a641881390faa02a432c81fb1b620f5c41881a90c9204e43ea868703f60f7c0ea806d0bf61eac3d48d531b4a181c6d59217077e071c8f384c30d6e335c6d08beb079a458a0d4c13910621a1c03687ad0f5606a46d292210c7506a609c87d5015220c432c86870d1607ec1ef81d500da17ec3d587a90f4e1e742f985e107ca1fcc5e08b0314de2f6c23b83cd01360c143828bcf143e1b9c28985ad035e0dc46b0871b107e212c42d8cdd0f0e08bc0d443e58faa02a409c88310cb207ec03687ad0f561ea42f985e10c760f945f58a8316422ee423b809717ba240a1f2c7ad0f5618ec3ea806d0f5217cc2f483e5086a2e621f2c13910621a1c61287d50152196434481fb07be0f0c036879d0a360f9436e84451b8a0fdc3bd853910550f963d485f30bd217841f2843517822c0c5378477012e00dc47648318faa07ec1ef806d0bf61eb43d587a90f4e17cc2f48be710621c141e6863b169e) (ReplayFast.packedGroup 6 0x187417d85e10736109c62e80bb190a144c23b826514b619dc5524047875a0e8c11e85f30bd210ec3d487a7008e1d3c299805d01fa1eb43d4806f166e1eb43d487b10c8e287409889b280df2a9c4bb813113b1017617d806f07f5011e0a18047052e0eb41d1823d0be617a421d800705f618741d9806d0bde17841cd86ad0c0a1d2409c8589094a098404c87cb0a0e01746a0806f18ce1ba406e822d14b22a8a02ec4a1075a0e8c11e85f30bd210ec02e80fd04e501761d683a3047a17cc2f4843b05f61eb43d4834900ba192c32483f517cd01763d687a900ba287409989b2894b0eb41d1823d0be617a421d81390c3a0bec252861b0a961f2494d461b875a0e8c11e85f30bd210ec09c83ad074608f42f985e9087618741d9806d01fa09cc47f8ab914b207c2139c27312ed12962f985e908760bec69c806f094a0fe22c4c3ad074608f42f985e9087604e430e82fb0f561e9c8ee82cf0e0a1104159854b083f01bc1fc42b385f602ec6dc40c1818205262128c8705f62a042f485e10af235142f9843b075a0e8c1cd823d067204e41168147026e2a9a02dc05f084a00ec02d81431895051e4a889dd026a27520a1c61d00da4b0a02dc03b007a0bec30e8143028a016c2c4414582860a5c30e85f30bc211dc8ee85ef0942141c3e5801f193d050e2f985e108ee10944f482fa80b700f414b805a80c312b42ba405b80760eb41cd82650be6178423b803d00ce1a2417d806100c622040a1814500b6196430d414585f6107c64f8b5d1959050e17d87ad14e2114432b84a5192e27b44c383f5026249da030c3ad073609942f985e108ee17a45468061086a19da030c3ad073609942f985e108ee0bec5e991470c960fe202fc0670d12187403685f30bd217841d683a3073605340a1888f028e45440a4806100be15d425086ab148611dc132814506922a3433b82b3187119de538913109490d2617d85890c39051e44780670d120bec30e806d0f521e9c2f483ad07460e6c3a78147030e018402f86ad0272290c13281450a960d241fa84a50b13096459644a58f5a29c457c43498be6178423b8349031a0acc4ed43498be6178423b8c3919610ace3d4818d00b6191c5134145875a0e6c13285f30bc211dc17d8c971a7211441268bd31519050e0a6861d07661ea43d381450e9e00342f483a302861df20a2c61d076617a42f083a3001a05140c280cb0ae9074e8c38d70829b109458d413d93b2042c49240c1884a0bec2f985e9075a0e8c01e8041047a10ec0608a81190e32f4077c22d00e727644658071811a0fe2033c61d07661ea43d385e1073606ac0d3804100ce01c409e813f02821d3c00684250f5201cc07784a505660d22038c07100ce17841cd81a70356010421287a90be617bc2f483a9086a074c3bd80c7019e05340948ce909b612944a080d71791074e2f985e9086a019c2f0839b034e06ac02084250f5217bc1d481d3094a0acc094834999d21b744a042b3884a18741d987a9001e213c3738c871aca08c456141d38be617a421a80670bc20e6c0d381ab008218741d982fb0f52074c007884f0dce108447f8ac283a717bc1d481290be617a421a80670bc20e6c0d3806d0f5a1eac3d483ad01fa25040fd8011018a23b41598b3503a6073c56186350b12012c63f42b380da1ea42f785e9055603541598ce509c61adc5e441fba36601b43d587a90bde17a41d483a305ae1a7c33b8b6e81fb108417d407180ce0bec3d485f30bd210d421089b480cf17841cd81a703560104038834506920d2c58f87810ef6019c4a58425075a0e8c07e84a512ee262c0e9823881fb01b43d587a90bde17a407e40718bc20e6c0d381ab00821a2403687ab0f5217bc2f481fb163e1dec4a5878100ce01c407ec69f0db61b6407e867709b501c63588071025e10943d685ef0bd212944d989b10c8e16a42c289770eca213440f855509421b9c67484db098a26b2373c61d07660eb41d1800f109e0902038c4250c3a01b43d587a90bd217842b987c90d42376c25286d90dce29f44d740678bc20e6c0d581a700821dec4a584250f5a1ea43d385e9074603bc033813f028213d43a7807119d2129462c811b127e191c49247818bc20e6c0d387a90f4e1e043c1813f02821d3a3c1c7810bc20e6c0d58b1f034e01043bd894b0f0612f43598715162618741d982fb075a0e8c007884f084209046418d5f046225da3c1c2fb0f5a0eb41d187830f5e003c21082411366191c4bb47af85f61e0c1d483a305ae46ca3c1d149084226b23c0c4251bae1acc15ad1c705f507ee1cd83ad07520e8c8cf858f0bc20e6c0d3812f0356010421282fb00da1eb43d585f30bd20eb41d18781087607ec359876510ae1f6c0b7817101ae036c213893f125a191c49282410392074c3bd86351242053452341fb8bc20e6c0d381ab010a01043c081fb0be617a421d82fb00da17bc15a82b30842138c597888512790b8635a8b2e856b0b842f0839b034e06ac04280410f0207ec3c1858f025e109430e83b300da1eb43d585f30bde17a46438171029a1f6c0068857039e1d9431a86b107e231fc27182b517451e0e3c185e10736069c0d580410c3a0ecc58f800c8f070bec213861d00da1eb43d585f30bde073c31a83f124bd05363d487a7029e05343a742e18bc20e6c0d381ab010a01043c081fb0be6)))) (q (q (ReplayFast.packedGroup 6 0x17bc2f483ad07460c6c51480cd054e01ac07382390392450416286351b7a09ac2b68db509ba14f2073c31b008e01b41da86050c7e28a40668045171a2d14077806701ce2b9a077c0a9019a0a9c023806d076a181431f8b8d0f5217bc2f48a870ada36d40779141058a372c26e8ce1098e2b3a077c2ab008e01b41da86050c7e01be0e38d5a80d72d14023863f0f4e0eb41d187590e5e372c02c806b228201ba060c41b0ca5026e02383b500da18145c680ef168a026c39680590c8e011c0358401081203041d683a30272450407e4139971a0eb41d181d716ba03f611c8ac7043503060358655008e0ed41d683a3073609845468a4d047a01d45d8800c81372e340778b450caa011c1d6839b01fa026c13081af080245cc111821a813703f45c680ef168a14cc32a80470f5a1ea42f785e1075a0e6c09c87cb0286026c5c48c0104ca2ec42858507008611941e884b90182104a09cc0fd171a03bc5a285330caa1eac3d384e50e0a050c27287a90f5a2e245d884bb0f4e1eac382813923ba2dca0a1cb8d01521ddc343922916ba1f8410d41398f4e1eac2728705171a011c3d687a9075a0e6c04d8b8904ca2ec423284bb16e503f65c680a90eee03bc5a285330caa011c3d687a90bde17841248659049a451c5c48bb101fa1f2c65c84651b32142c60084bb169503f6023853908ca0622077c655171a011c1da806d0f5a1ea41d6839b0c0a03bc07e87cb04c204e48a08143035e102c58b8659181506be8a388ee82872e343ac8b54827319541d6839b01fa1f2c130806d008e0ed430283a304720174546822919e200946a540fd971a01b402383b50c0a03bc3bb83ad074603f411c87e100ba2b1c09c872f043504e63d486e3159103f65c680ef0eee195402383b50f5a1ea41d6839b2282374c3ac80fd1816295c207840b228e23bc1308b5d0fbe04a600680110a3503f632a80470f520eb41cd86870cb2195c9148b5d04c22c342058b1681df195402387a7075a0e8c1cd8059015201ac3238401080a2f8c56e8a7104722c648a0826116ba075a037c2390c8e01ba060c3d7097a026620d83ba80df101456e4067808e18fc894405d808e1004205813880b714cc8ad4047884a016c68982fb0c3a011c4a5805d0f92019c00880c1008e252c30e805d00ce004403686ab14861f2417d80dd035d019e023894b00ba1aac17d85e10736108404c8067039e19348a48715034e01ba033c3ad0be6011c04c80c50bde0ea4009812912960e8c11e82fb084203bc02d806d0f5a1eac31a83f100ce2cf40da8d04813323fc30e894b00ba0eb41d1823d05f610843d48ac30f5a2afc03686ab148612841a488d307f1017602382fb00da1eac3d485ef0bd2178402e800f0022136c04c857501fa050c8b685ef0bd2136c5898db71a7a152c5e141438bde17a426d87ab0f520ea41d186b116220b5c5e482e1178d0266023805d001e00440fd405d808e187403687ad0f5617cc2f783ad074603f402e8241039618d41f881d307a1017607e805d045a0262077c7ad0f560f9204cc7ad157e01ac077806b05f61eb40ea80bb01323732077c05b0c3a0bec28981d11a11017602380fd00d6187417d87ad00ba075405d8c810a26321202ec39b075a0ea41d183670f5a1ea42f785e911fe004c62f84db098a0c12023c0fd1296016c02e877b0286342417d85f30bc20eb41cd80470076324c23b826508a2093457f404780d617841cd805d0ef603bc0d387ad0f5617a41d683a3047a061c02383e481df016c17d85f30bd217841d683a3073600f4020843b18c608f40d58bf71926109c077414d898e12a202ec05b05f60344066805d029a02ec687405b81fa016a112c5b506e2475a0f2c3710f11074e22083f905f505363d587a72369016e2f985e9086a016a02ec7ab0f521e9c2f785e90bc24b9c02e85750a0e1d3c14e870680bb001c02e405b80b61eb43d58bd5029a01ac30e82fb00da05149108633172e07940a18dbc828b195c8df40678f5a24944658abf0ffe290202dc2fb0842016c0a2861d0f920bec03687ad0f560ef48e383d7036a18cc921405b80ce016c2128b1b05f61ab4210806d0c3a290c2f985e9086a0bec0d780dd00df01b430e8a4300020bec2f983ad00220314037809d013e090c2208700835f0bec1d683a31b9a06bc008823d0a3608920d7c2fb075a0e8c11c87e10449051603687ab0f521a8c36c84bd0569030606e8c4280bf132c1e0405b80b61dec06880cd00bd025e00c8e0c80bf019c02f805b0182074c30e82fb0f521e9c2f785e90bc2050c2ba874f053a121428382b3035e47740a281f10882025c592807a83a710943bd8bb1177a05646a280d1084a36ec17d861d04e613940e9427397d20bea0e9d19d23b906be30e85e10bde141c8ee844105f60a5c0e98d20829326c450d813116d1030602f805b0ef6019c0608bbd176205640a440c180b61dec02e80cd075a0e8c11e85f30bd210ec30e82fb0f561ea43d385ef0bc215d43a78139053a1ab43838507056647742a58441083d017630e83b32279016e02f80670d121874036805b0182011c0208bf700ba1aac52180fd00dd017634482fb00ba01bc04cd0db22cd01be1d683a3047a17cc2f0839b08ee09940378c5d196208b40d7406f8be617a421d82fb1516296a02ec3ad074608f42f985e90876) (ReplayFast.packedGroup 6 0x6f40db88d291af17c42f58994918f231c63748d38486022c04e8c5a918f006c61648b58d5a0cb43a6489d86220c240f7488f89962212018c0e100620efa442c3e3077d220616281c080c316442dc8060909b0cac02e423f9e3206347d3423b84760e7c11f4843874a0e74184823d03b120c613d848b0d211436183851f0242492405b45098a1a1774284480981160db40d147ff876a167c21a47f3861609fc0f582148fe30c1c38c41ab8b9606aa3f7c02125651f862a684a88fbf17fc3eac1f103de0a94154837504fe0c44161805c8f9714a429083d28f9315ec2bc85bb0f7313f48ee47b18e161c1c27d8728853717ec14d81e08f5f176c2f384768f5b08cc11a805c8f570dfc2e187030f351ea6021846508291e9e8ee867f0d0218f4135479d8bae4b1c34c469b8d364b1c8e4478387a2477429183f0875b0a0c1d685d707a11e0631f846908291df627684a68ef707bc1bd830902511de63b787730bb616543cd87548e8f0fc41e947018b2a1dc2374c37f0f311b9e18681ee8dc716f43a387968dbb0e0c29c46d78e9e1d5434f87728d8b171c35ec37f0f2d1a261bc87968cef19ec326c68305064722324c3d123ba03062dc80c08c3b1264062461b88460ef22fbc7590d8117ce93787648bdf152425444f58b3a13d22f4c3e307791786290850a8baf126c34c458984b607c221ec1dd06aa077a21cc43d0bce10e22b2c5c70f31154e1ee83bc8a7b0c6431382168a73171c8a2451b8926030a289c631042d140e2dd85c1097512961ed83be890b15ac16740c18a460302241c30b081d11161be85c5035510961bb81aa883f17242e58682881f0a141a7805c8817132c1df4409840e18e21ffc013037206ec064919287cb13644d484da877706f40db81bb128a2274046891687631abc25b43ad892219c414186988753126c34a43a38a420e6e2e0806c86cf19f43418d5d03d90d262b58416860b1ab4153430186ee16fc0a881a685f70b1c15142e98d5a0a92170c0430c82105a15ac6fd25190ace2928726853b174c2ea85d70e5e0d9475542998632202214bc3010d6a1c62135c5c304d509ce05180a10b8a0df486e426b86fe1c0c3cb40538056014a117c28f0189082e35182c3054507ee335869683d3472434b81d78ee218f40eacc710ee5074e00780fe839f18240ed41b58d8a0d64302863d0ee106be2c98599097106262f2817f09aa056e0838101062646320a1c20b05d207ba023c0471b9104a602386bc81df011c8d440e9808e339a073c0470ac9030602387ee8153011c0ad4077808e4752036c0470bed017602383b080b313ac1e54047808e016432083b500da458202cc04700ba17fc02c807700da4b2c4db407780ba17fc023805925961a8c8968469257e01742ff804700b24b2c35486a3171a01dc5a2831b0f5a1e9c33e8243225a1eac3d48759015203040738843182a303c10e864907fe088c11740e780ba17fc023805925961abc5c687590bc217bc35485030d4644b423487ab0f52008c0748cb9195613ac60240c180ba011c02c85ff225a11a496586d680ef01742ff87ad0f4e111402cc05d0d462e3403b80a90182016403687ad0f56039c32381d70c6a07cc10e82491af62d740e18d5e81cf01dc0548759171901de02e86a900ed026e20d8441082901de04d8b8d00ba17fc023806d0f5a1eac03b8dcd01ce1a8c077875922aa1c3c299854d1b7a34e43198045019a0f5c20c84170882106c52286531b2608a45738b532379039e03b805d01ce1a8c6e540e781362e343ac84c30d7501de5c6805d0eee01dc3518dd280ef2e343bb809b0942011c1da87ad0f521d6403b8d41008a0334073814303122b8409487e0831301b43d687ab075a0e8c111823924321f7a0a1c09b09421ac45c687590bde17a426c81ae81cf2e340a1831b013612843bb80771a8203343ac806d0f5a1eac3d483ad07461964073863503e6062415082d903d235f45ae81eb04721f8454a41898d622e343ac82ab22a61b020a1c05d171a1d643d687a9075a0e6c0c48299171219640a1826115e5062604d8b8d0eb206243d587a9075a0e6c0d78659028609845758ae90d6e2c820d7c7ad0f561ea460a8b410d6e2fd20c4c6b1094217bc2f484d881df1de46e9409b80ba1abc04d40e78d0e48a204dc0e700ba1aa404d40e781522e3402e80e70eb21a8c6db40e78d5e0172060c7591b95026e9228db480df01f4519406b8266269a033caf315ea1cb4577405d971a011c1da806d0f561ea404d86050c7e01743ac8dcb0db64504155806700dd0176035809b008e01b41da86050f520eb41d180ef0472019c5578bb10182011c3d48aaf0f7201145c6805d01ce104a02ec7a90f5a2b845618483025e1eac57280a9008e18fc61383f30f3a17bc2f4805d0b52160c0c481af001e48dc67089270a3e201440f85530942131426d8ace835f10bc6404189808e03f6022818881df01ac04d804700da0ed4302863f171a1ea41d683a301de03f411e803f002206bc5d880d1019a2e0c6da854d1a7106be0238189876a003207ec0470c7e45046e5806d01fa106c3298ae70022078415582c519c204e626586c081fb03f4573821e81fb011c1da806d0bd20e8c01f801103c2020416291f5030903be0358b8d01cf14cc39b406b8136011c03683b50c0a18fc5c687ad0f56)) (q (ReplayFast.packedGroup 6 0x147c18385eb07421cac3b8806b0f42151c29d81bd035a06e42fa83ab016620bc307884923921c643ad88070c4e04cc453827b1345189e0de81b7117209ec507431f8bd60e84395877100d60e342f183990f321e5c3728627063d1d760db81b9142204cc4d2406b836e06e40354627837a06e4216813306da229c4c0848b0cde268a216c1bd036e22e4245847f141e19b4503438d836e06e40dd89090266244a18fc389071a151c29d81ad0a3e20bc424842c80df1cac2f1839900ce1e5c37285eb07421dc40de81b7035a17d41d581bb00de47243c5831f141a237c5c1893517022dfc3d0834b060e147c13d86270f6e1f4466e8193031e0c960758163023d0c7e0de81b7035a0c7c19281a3026228c451988bd0eba28ba3c5c1bd035a06e40dd89a113862704458890d137e0c7c192875d8f420c1c28f827b19ba189e425842d8eb21c62037c72b0bc60e6403387970dca1e642f583a10ee206dc0dc860f00de0c7c192842d0c4e27040988a308c4f068c37281bd035a06e43d183070a3e1c6c41f8847109648e441b8cdd0c4e02cc3ae81310b6616bc0c888b1137226f4171826f0cf21c0c4bf475d8caa06f40db88bd106209bc517866f13d5189e32a81bd036e143c09888bd106211fc517866d1445143e32a81bd037222c4418847f137e19b44dc442d8bd60e843958771036e06e41c7875d13850e3e098858f1465068e0db81b903762464098890c81671e8c183851f085a1c6a037c655037a06dc0d681b90376283446f8b83134224d45c087a10b1e0c1c28f871b108e212441b883116fe19b45b885b308fe20ba033c5eb07421cac3b881bd036e06b40dc85f5075606ec07b879f00de189c50688df1706268449a85b50b1e068c287827504f609dc1378a8716fe294c0338d81239218b4317867117022d8c5b8851f006a1224046882b071e1ecc0b180b28a1f06e44d085eb07421cac3b88b830b1e0d2c0db8a0d0b6a0dc40dd8935037a237c3cf81ad0bea0eac2878cdd10ce212c3c586e510062dfc8e4860f105a2e043158b6309121474403482d8bd60e843958771170606ec49a851f0eb21c72401c1ad19ba20f40dd8935037a237c2f883a7091620c4403860f0a3e1c9c5c0450f836e28342da8371037624d40de88df0f3e17c41d381ad06060be418382ff14a62d1c5c08b290fc62dfc24588030e4e24f437286fd16ee1e2c5bd850f2405200e30786310d222d8c41d851d105d1f8e2fa83ab0c5a47220d1c5eb07421cac3b881b7037203dc037862713422e0c1a58a0d0b6a0dc40de88df0f3e17d41d586550d2e2dfc32c827b0916019c0dd8935037a237c0db8a0d035a0eac1cc826104ca02140d18b4703d6294c01983030d9b02dc3d988028347043417c87e3034501be0db81b90e661cbc0374627836e06e4396806b80d6284a2bacd2b084e319229ec2ef0d5218f43c687070aea0a9400581f103de181412983190c4e45fc29e45758d520bbc31e878d116a1c1c8f8918b062a20b44a6874b066616e40f786270d9a18141da83b70aea07c42f5825300b920b63c682ef0d521c1c36581ef0c4f0bbc354878d0e0e462c29287290c7a253419988b50b12189c41682090c0a19ec02e91cb076a0ecc2fa8474929b0bbc35487070a4a0a8c15491370e9a1d5400586cb129a07bc30286270f6122d619688b506b20a8a4c3c30905e5260e3e5806c8f7b0eac1d081b9037a1ef24bed13323b925d626184c51f8d25c6066832b054d1d1e49d8746929b16e4282494b849a198a28bc5170d661c624a2c597030d25063cb927f0f3524fe2e281a6927b0c54367872892770f4c24791dc9273105c2468418926701fc2c98434925f12f4083405380a6037a2e5c5cb0f2d24b616386a30dc121161da80cf108a15b42ff84ba8907190494943a386e60784241914e859f123435581af0d560b3c1d184b89257131425449298c7e1062493c2070c6d248e0de81b9074217d42f583ab086a248603f89170471247e130809c922f06f40dc801100f523164628035124524563c6867a92170b1c8a748ef801e040246bc1bd036e027a463c1bd036e22a6232809e81b70f7406d48978e3e1b6a258c7590ca5036e06d84b1037a06ec44b81b911de22a2258c8c7001e12c465f48d38f8a447a258c0db037a06dc45d81bb0216225a06dc8c7001e036c6198019197d04561a5876481b7231c46981bb036e24540dc890b0006000406d8155126604c408a40db8002000c008800f037606dc48a81b91216036c0ab893b0266045661d801919d5036e0dd81b7122a06e448585f10bd6045415580db126e136c46b84b11272245c48f8117005a30da48bc1bb036e24541d381bd0756084415281eb013a24a40458903986200646484115837624ac148811519de30dc48181f30389240e0dd891f03ea07bc6794115837624bc0db81151229234e4778001118e00444698033036e06e44ad810b186d234e1d381b703720eac477895b12e2084446981eb132204340158c3691ff1a8c15248d3837206dc4ad81bd013a260c0458c3102363242463c1bd036e245c45d88c711fe27ec4698903139e07ac4f38001013a022462d491791a6042c6304903806630b2469c1bd036e06ec44b8915118e23fc469892f125207ac48f802d185923fe63081b703760454088891491df035c1df48d38002) (q (ReplayFast.packedGroup 6 0x1240258163028e048c12087cd037e1f9c3e1424f860609dc0198391049e08dc15b4389837a06dc45e81ad0bea0eac34b866d085a288c05189eb08fe28941b08c1d0d9909d60d18303037a06dc09888bd04ee00cc19f81ad0bea0eac3cf8365049e33741c8816310ce08dc05c85cf09161e2451786550d2d05260db806f026206f445e88790346019c0d681b9074217ac13a814907120be418382ff13fa28c44fa87e3145e122c28980f70a2e1b9437e8a2d0b5a1e1c432882f071e14e636587728a2f06dc0dc813110f2144c07b81bd117a122c19f85f1074e06b43e38727251a0e3c519874f0c1e1ac46ec876510aa215c41b882f0efe20c2289c5f10bc60e9c1cc86fb0e4e2504946414986420522216c5f5075619bc34b414980de04c413a81bd036e22f403381ad03720e842fa85eb07560524137827b13d628bc0fd8697067a1954338866f1432288c07b86d7091216c43b88789071e480a0a4c06f026209d40de81b7117a0cfc0d180670be206b466e911f072221643e28237063e28640a489f5085a28c414c86b10d960e3c287c765146510b60378131036e05244fa81a3037a22f40d68275067e447c3e28391046e0c7c50c833d145e337442c83a10bd610b43b986d509e628aa0a4c1ad00de04c413a833f223e1f140d180d50292048a279c0d70056048a216c06f067e04c403381b703720e841d5838f14661d9435a864713ea4bac0a3433d8bea0eac31791c8863f00d424482e382460ade0b180b884eb06dc3d287a3145e1f8c518414980de06dc09881a3037a00ac45e406f83460e9c0de81b7035a06e41d085eb075606ec4b288b106c601bc4e187730d62052436586c9131a040c4dd833b05fe036428c8c1f049e25cc3f189bf04f6447c3e2919b02460adc01a81bf0a2626aa127c03304ee234c09141498bd60e840dc806f13861dc43b9869f036e25941b18871034617d41d589c1060e147c0a491c9137e09d439d824f067626343698604849f06e40de88b104f6147c18387a30d6206b466e87fd0722212c91187ed046e1c743f886111356093c0dc81b712ca17c42fa85b30b5e26e488b89bc849f178c1cc86e50f3619540dc81bd116209ec0db8965049e261410e8539045a26e404680ea849f20240458025049d09d60dc81bd11620eac2fa806f1386068c4e083070a3e05248e489bf04f61e8c2f583a10ee61ac40db896506c6019c0d680f70b6a0c7466e886710961e24343871c829306e44e087a30bd60e843b887730d6206dc4b28363037a22c443881ad0bea0eac307927f0c0e1c7434b884b137e09ec66e833d067625e44c692eb0c6904662f183990e761f044a0406f836e06e44b28363037a22c40d185f50eae0d0403789c1060e147c08c874f0292183c171827504de09ec4bc8985137e19bc6c042e38eae1d3c28f83070f4206e40de88b1036e25942f181ad073233743fe884b102620f43f6871b0dca1e6c32a850f230626fc336866f137226142d9808d08aa00a412741498eae0c1c28f81190e9e1e840dc81bd1162178c0d685f507560e648e489bf04f6122c66e8391109608dc3e781490e36460c37286550f3505263ab874f03720eac2fa91c9137e18444d58859109606f4458848b0a3e0c1c3d081b712ca019c0d6864502920b8c3b285d90d661ad40ca819101d6038c08f42e38a3e17c42f185f50bd60e643b087f10dca1e6c21a843f07d600fc231892882331e840dc81bd116206dc4b280670bc606b42fa83ab073204643cb80f70b6a0b8c30791c9137e09ec34391ac85c706dc0dc89650b6a1e840de88b1035a0b8c4df827b09163374403884b0ec21c72171c1b7037225942da87a1037a22c40d685f507561a5c32a878910c2219443391b119ba1c741378761130a20bc338847f137104663d081b9037a22c403381b7035a17d437281190c1e1c6c41f884b10b6337413a826f04f625e44c289bf1b0219bc32a878501ed046637280670f4206e40de88b10be206dc0d685f50bd60eac8e48dc3137e1a1c13d8cdd10ce212c3c287190a2e03dc35889bb09b2044e354810981a20aa4381810880df0d043d08757036e06e44b28363037a22c40d180670be20e9c0d685f5075601bc3a780f70226472439387291b8626fc37286b10d0e09ec3c2885f10ce482c66e876505fe162c4c686cf1375044e03381b9037a22c462b8035006626ac3188972816300cc62b406f8eae17c42f183a7073201bc3cd87970e4a18f434f875280df0d043d081b7037225941b181bd1162068c03381ad0bea0eac37286fb1326043417c8d110f1a1a5c4df827b0ffa48e417140678bc60e6439580670f2e01bc37d86f901620c9c0db81bb0bd60e843958771037a06b40dc85f50756283446f8b83134224d45bd8b470f42163c1a581190a2a16bc17c83690eb2342c38f91c916fe09ec245880681631cac2f183990f2e1b943cc85eb07421dc40db81ad037614ec2a68547063e0e3403587a1016204cc216811314161454414881b09e502c63d081b7037a06b40dc8959114e263c4cf810d05f20da428a84f3103a45e43af87d10ffa20140588120863f06dc0dc878a80df019c2f583a10e561dc40db81b900de0c7c3c5c137026a1cc44b5431f8e56178c1cc87970dca1e640de81b90eba0c7c3c5842d0266229c245847f134619b44cd478b871a) (ReplayFast.packedGroup 6 0x1bc1c681bd036e06b40dc83a10bd606ec09985ab114e023407b879f0162268c245807d0ee21dcc36b86b10c8204343ae86c90d9626744c481030b02146406c882719a620542a584cc821b17ac1d0807d0ee2023436b8641037201bc09985f5021a06e403781330162268c2d581b7011a03dc3cf81bd114e122c1c6851f00ce06b44178865149e059a086c583086a266203ec10d037a06e40378133114e02c44d1848b04f606dc04680f70f3e01f42d5838d00ce06b4035874f0b0a373c3438dc302921d74183851f100e20bc3b188490e3905260de81b9114e315c01a8033132e18c44b7410d837a06e40378133114e02c44d1848b04f606dc04680f70f3e01f42d5838d00ce17c41d381ad074217ac32a878910c6219441b86910c1e047c3b8806b0b0a20bc28f875d021a1ca208fc3a10bd618f436b410d8d62217c9058865035a06e42c28765105e0d1428c89890d9e2672058c1b70372023407b879f00fa06f40378133114e21bc2d5838d00ce17d41d5869723921954307812d0f1201ac3a7886110ca219c2c291b1021a1d743f180b112dd04360de81b9114e06b4183851f0e3a20bc3b1847f19ba266c13786711301023603e81bd037201bc09988a710de16ac03385f1074e06dc0d685f5075602344d18697239210b43368667025a26044cd80a3029201ac137808b08fe32ec3d0878d24fe32dc3928cb30eba1c443898b04811b06e4037813310de0e3403385f10bc60e9c1cc808d023e05ac3ae8513131e0434688878d04e905ae0de81b90266229c4c0848b0f4a16ac1c681ad0a3e05ac4029223021620220b5c1b9074217ac2c289a7031a1dc208fc06f026606e403e85e30732047a046c07d00de04cc2f181b90732023408fc79b0f321b9408f875d02d616144d3818d8e7605220b5c06f071a147c18381bd037204cc453848b04f61e9403e85ab035a0e842f583ab0166201c4178613109225bc38c86b10ee601ac8ef834525d6262208fc5e307321e6c0de81b90266229c245827b0f4a21bc2d5838d074e06b41d085eb0756144c15b898f133e043417c85151a0e1a1c681871f0ee6342c848806a811b06f40dc8133114e122c3d2886f0b560e340d686550cea19e44cd808d0292047c3ae8513056e263c4cf810d0a2a10aa08fc51f023d05260dc886f074217ac2c28581134e2674098c6c30ee5047e0de81b9114e122c13d87a50be206b42fa882f100a20ec407869108aa183c30883c307de265a03ec1bd037201bc09988a710de0e340db838b06e2064c0c7836d06d203dc4c0898f085a144c4d1875d091600ac286406f836e06e40378a0d023e2dfc03e837106da03dc2168aee80fb06e403789a1036e283444185f50756047c5bf8697239204b403e834b0b1e19540dd893502622e0428f8307029206f446f8067035a05ac07b85b50f122194433882f19ba11fc1378b710ce22bba0b5c5f507561a5c0de88df036e28340d6842d0cda2bbc5b8826f0b6611fc40341678b6a07920b2c8410e3904b61d085eb03ad047e0dd806f126a04c45c0851f060e05240dc89a1037a237c0db8a0d035a0e842f583ab04f6122c096807d0ee21dcc0b3811f06860d1c0b2816916522aac925803325d6294a0b3c883037624d40de88df036e28340dc83710326063c1b6836901ee14345778b47023200cc3f98a52823f0644245827b100e0e440b3816b046e1f3c075818d023d064613d8190825b09ec28f8307069604b40c8c197032a06441c882370f9e0c92096c34b0b1e122c13d851f060e201c2ec8193031e1edc0758163025904c60a4806f110606ec49a81b9134206f446f81b7141a019c2f883a7035a0e842f5838902620c0c17c82ff14a62d1c59487e30a262dfc07b848b0b6a07543b98725053201f43728b630b1e147411241d5837624d40dc89a1036e28340d686b10d9e1b2c5bb807d0b1a14642f9414980de220c0db8a0d00ce06e41d085f50bd60eac3d2879f0f4230ac5bf80f700fa1cec0ea91c8826301bc1c78389026206ec49a81b9134206f446f81b7141a019c2f883a7035a0e842f583ab0722471488f82370f9e068c90587e516c6093c529803310662ddc0a487730e5201f4307862b04022dfc0df848b0c8e02e455580490481093e037838f071204c40de88df00ce1f8c127848b16fd0e3e44181b7141a06e41b8836901ee144c5a34389837201bc4d081b7141a0e842f5834306962ca429c807c849f06ec49a81b9134206f446f81b7141a17c40d68391238a1f3c90581a316c60a640a48b770b1a146406b88070322047a0d1c7cf046e147418f41498d621b2403e858f0ec904c60de88df04ee09ec52987e316fd01be03381bd036e06b40dc81a300de04c419f8879117a05242e685d50ba6146428a851d0a3e28ac5168a191462093c15b80f707120e3c66e827704f6274419e8a2e871f17c40db830305fe27444fa86cf05310e262f883a7036e219c42c87870dca1c9435886c90a1d0ade2f885e3074e0e6437c82758e4e2504392424f836e21e40dc835f06ca27f428980f6829306dc0378131037a22f443c833f0346019c1d381ad03720e840a489d1006609dc181827501ee0e2451787a50916093c1af89fd0a2628c430982b7249602e406980d50f7e27d48d887e50e3a1f0c35881bf05ad0ade1818277006606dc0dc83a10756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c41af829712ae144c4b440e5837206dc43681bb120e145428f8963056e25a205ac06f00d604dc0db81bb037204d448382ff0bd60e843b9896b0682161404681bd114201f44b3848b04f61e9403381ad01ee1d3c1b28dcf1baa0e4440386450cae1ae44118515094e0fe42a840b3811a06e4037806b026e06f40db8135114201f44b3848b04f61e9443681bb120e019c0d686b1016625ac2c283410eca215c41785190a2a147c4b0896312d21b3c15b895501ee0bfc14e40b3811a06e4037806b026e06f40db8135114201f44b3848b04f61e9443681bb120e06b41d085eb0ee21a7c05986cb0daa1b4c4b489610c0a0c1c28f85810e7620bc07b8365063a0e42059c5eb07421dc404681b900de01ac09b81bd036e04d4450807d12ce09ec3d281bb120e019c0d685f507560e644aa833b05fe02cc07b86d706ca19041c88cdd046e219c3c4865912a6099404280eb009210ec11e895d009e051a059c1b9036e25542f583a10ee21a7c0de88a1091621b40dd89070bc606b41cc879b0e761b9430286c30d8e258408189690b020364059868719bd0236037806b026e06e40db813510da178c1d085eb073216942d485450a82169c4b180f712be02343cd87990e061bfc0b586410c0a1d4c3b986d3054502360dc806f00d604d409b81b710da0e842f5808d06820cec4b589550ee602c636981b4811b01ac0378137026a06dc0dc85a901ee169c4af867912a60d8432a81bb120e21b42d28963056e25a418381bd114201f44b3848b04f6019c0d691830c22256c1e6818f04d6366c0f880291afd01f6037806b026a04dc0db81b90bea0eac34b807d0b52169c07b866d12bd01f6037806b026e04d4046807d036e06e443685f507561a5c8e4812d12d60d042c287a1037a22840dd890700ce17c41d381ad105e176442b87e90fa21d9435880b112b600d405a89690e4a315c3c6874e816b1ac40db81bb0372241c2f885eb060e1acc09180e512c102c6358808d036e06e443685f507561a5c8e4812d12d6183c0de88a10376241c1d383a1021a0cf44b4894f060e1ad401982770f86255409181bf01a60b5a046c1b7037606e4483851d0a3e256c086896880fb01ac0db806f026e04d40dc886d0bea0eac34b91c9025a25ac1a087a10caa06f445081bb120e019c0d685cf08fe12244af895b026619c408680f712a625a41b2826f060e46b2035c06f00ce06f40db81ad03720e842fa85eb07560e3403e887512b222e40b9808d0eba0c1c05885cf091611fc5078a070d2e04cc33881e90caa03dc4f2806b06de09bc1a591ac816301bc1c6808d0eba147c1838173036e06e403e89590b0e06f445c8067035a17d41d580b101ee16a441785d910ca1edc3e880b50d2e19543c4838b063e06345018033067a273205ac06f071a02343ae851f035a06dc0dc807d12b2161c0b980b101ee16a40c840b182e601bc1c6808d0eba147c0db81b900fa25642c381ad016217643db81bd1172064c5038195085a2794137808f02ce02d20cac1b700fa05cc037838d011a1d7428f81b912b2161c0d680b10323176418381bd032222e20c9c17300de0e34046875d0a3e06dc0dc807d12b2161c0d680b10bb20c1c0de88b902660646313802b031b1f443db82e2816301bc046875d036e06e403e89590b0e21d41c680670bc60e842f583ab073216942a285410b4e282c5038133141e02c40c686730322063c3b887971b8601ac32386ff0c26051c30289cd039a08e20c7c78d031d06460db83cd08c6280c3088da2831f17c42f1850a831b147c0db81b912b221d42f183a10bd60e643cd87990dca1bfc0b586410ea618143b986d30d621b444f987f114120354902416b8bc617d423984ff1b3d02c603e81b700de169c50381330c4e1694505838d011a1d7428f8307037a22e40dc895910ea178c1d085f50bd60e6430780b10f361e6437286ff0e3621240d18a03079a431432081658f821dcc3a940b18c1e01f431381b7141e01bc1c6808d0eba147c18381b912b2161c0de88b910ea019c32a812d106201ac41d834b046e1f6c0b286b10d6a191432389f3140a02c40a341338bea0eac3368696811b05cc0db807d10ea01bc0dc813302d602342d285a914160adc07b4173836e01f443a806703720e842fa85eb07561e943cf87a11856283c07b8a13239204643b9416b836e01f40dc895910ea01bc1c685f1074e146428a851d1412282c50182b701ee0434313816702d61c9c394893d0dfa1b244f989f900d60d1406a82ff06d621420b5c10d0c4e06dc5078133037a22e41d583990c1e18c44e68033060602e43df82370fca20ec0ff869103c6195432c826113c9059e0db81bd117206e44ac81498bea17ac024804d087e2812086c5f507560432099c1b7037a22e42fa83ab091612245078a03021b18ac8e4408d80de06dc0dc807d12b2161c0de88b9071a06b42fa83ab105e209c2ec8857230a1edc3e8808d141e47243f1862b139a280c13b8303063d023603781b7037201f44ac8587037a22e41c68067074217d42f5827b011a1ac43b9806b0c8a191c5028147016227cc3758049087d02c60db81b912b20d2c0de88b9074e0e84058804902e602e4069803305ae07244e640b18bea17ac21f408d836e06f445c81b912b20e842f5811514261dcc36486cb141227cc17f84f280fb) (ReplayFast.packedGroup 6 0x17c42fa803f0832118c1f540d9836e06e40ac802b1a56108450280d58bea17ac21a40b980de06dc5068587037a22e443a80b1011e01f40dc81590056178c2fa85eb073234dc3cd86871a6602cc320873b1a56284c1a58645140a0fe421d845100921a2a059c6a5074217ac0b240b1811e01f401581b7037205641d085eb023e1b5c32080b101662852058c1b703720564015807d011e047c69b86871a660e842f586d70c8201bc0de83ab07320cfc05885870166230c05c8265010a1a2c024804b047a278a05cc1b707420eac4f882490432347c4f192c1047102ce69b81451a5502c669b8d2b036e051451a408f805606dc0dc81590bc60e646a1808f01621e6405987310e5e28d2059cb0b141902c60db81b902b200ac6a1808f0eb234ec03e86470bc60e841d58399016602e4506887513aa279439680b1142902e62f181b707420eac1cc87310e5e21e44ee89eb146a02c63cb8675016102ce0db81b902b200ac6a1808f0eb234ec03e86470bc606f41d083ab073202e4398872f10f222f44ee8a35011a1e5c0598a22817306dc0dc81590056350c04787591a7601f432385e3037a0e841d58399141a21d445c89d50e5a023450a8a070f2e02ce33980b18d3a18143058238811f06dc0dc81590056350c2f583a10ee201f40378c211466284c2c38733067e28f40478323036e06f4460827b035a0e443ed817100960134329408f837606dc48e887d05f20c1c4ff85131475023612181bd036e1104046407d805606dc0dc8159037a0e842fa85eb075601f43b88d43011e1a5c0588a33142623043998a3d085a19b406a808d13dd02c61d585f5036e17ac1d0807d0ee200ac0dc81591a86023c8e486970bc60e643ac8d3b0166283443a872d01622852059c5e3036e0e64398872f10f228d4058c7970cce1f02047ca0f145e1cc451b407d8166023c037802b036e06e40ac83a10bd606ec05c863d00fa035448d887b146e02c43b940d5836e17d41d591c90cda21dc0968a26817302cc047802b036e06e40ac865f1a6d02ce047802b036e06e40ac83a10bd61b5c32091bf1a55023e037802b036e06e40ac83a10bea17ac1d58399088202e4047811f0dae1a5c69b8641145e28e432e8d2b13da0fd413280b31439023e22081bd036e17d41d580d50d2e472421680a3192a0364460808f13dd03660de81b7074217ac3b980d9011e21a409640d990e649fa06ac441037a06dc45f8a370e7603544f6808d8146023206ac5eb074206dc51b877310f606ec48d87750372090c3308d37016302c436189f70206035466140b9888200ac0db81b902b2178c2fa85eb07560e643ab874f00fa1a5c69b879b145e1a943a986411a560fd42288a1d192a02ce21d803b11ad01f63ab806a80df00ac0db81b902b206f42fa83ab12b2259443688a100de259c34b91c9025a25ac3988d430e9e10b433680b280df06dc0dc896512b2056401585e30bea17ac1cc806f1a6e01f44b587310c8a191c6a1895d12a21d3c3cd86a50ea61904695843b00c60fe4220845111ae325205ac243013901f60db81b902b200ac0378d370d0e34cc43683a10bd61dc43b9811912da1b5c32c86570c8236c4695406f837206dc015815900de01f44b540b392a6028c4af808d811e325203ec5eb07421dc431e8773037206dc43681bb120e02c4361895512c2040c06c8cc280df06dc0dc896512b2056401587570e62350c035c63d00cf1ab43a9402b8be20e9c0de81b7035a06e41d085eb0376019c037806b026e04d448388a100fa259c3d2827b091602340598655005603dc08f83650ee21e244b5885f10c6216c2c28341241620dc40287650d22147c358860f0e5225a2015c0b30caa02340dc806f00d604dc0de81b7026a228403e896709161e9443681ad074217ac072802b106220ec41785850b0225ac4b087710ee61cec361402b80de01ac09b813501ca02cc04681b9037a06dc450807d12ce122c13d87a50376241c03385f1074e06b41d085eb0756183c01586e50f1a1dc44b585850682191c4138829105e051c90591b10eca1ac43948969060e184c14b8391129e25541af81c912ae0bbc109402b8c1e03940dc81bd036e2284245827b0f4a21b40dd89070be2178c1d383a10bd60e643cb87270c7a25a4183802b016a02e42c2858112d604c44b040b981ca06e40de81b71142122c13d87a5035a20ac3d9801f016d00ae0dc81bd036e22840dd802b120d02d60dc81bd036e22840dd8907035a17d42f581210f9a1f143d988290172160c024843f12b902ce04681b900de01ac09b81bd036e04d4450807d12ce122c13d87a510da06ec48380670be20e9c1d085f50bd602cc3b9896b0b0a0d0405a80f70e9e0d946e786450cae1a1c4ae895f1b8603ac28a851d0a3e258c4ad89690e4a189437b843508021812075c1b7037606e448385f1035a2014403885b05f20c1c3c3895712d21b9494640b5837201bc0358137036e04d405a89550bd60e843b9896b0b0a02340de88a100fa259c245827b0f4a06ec48385e3035a17d41d583990f361e6407286a50ea620ac32087b30c8a191c4ae8147087608e402481c9017200cc4a740b580d606dc0378137026a06e42f583a10ee625ac1a08585011a06f4450807d12ce122c13d87a510da06ec48385e3035a0e6417f80b50f361b940728829100e)) (q (ReplayFast.packedGroup 6 0xfc0c841b5805206d20eac3dd077d0726219806c836b009c79841ad804a3cca0d5c0251e6d065e19c9165032d068e23181a187a2477420a80c1818210620cfcf2109963e1a0cbc39f069e0d440cac03f0bf2105428d807e8327149c1e741918bf205aa0c7c0271e5d063607f9195020d062695a841882e7130c2628f2682d712a40b3c3c10a66106c20b416586e62132074c03d01d1052630583a2828f003c0c441458616210a09bc63d233104562c78114826b182c49641338d5e0b72098c0230fdd04b631e89148247000c14d4121808622a208fc00f0805047613e81fa823319041a4410f8c121022086c6a305f5042e3578c7882130df449f40f78086231a078c3850b9503ae1c281aa81cb149415a40d9893e08ba06bc0d1076102e61bc86e2816b1abc89b40b38d5e4a1a056d1c71ea902ae1ae808f8b361dc2046c57d0bb615ea045c6a30dbd021e355860480fb00fc20b4071844e071a037c6a709fe12ea033c469125101363bb86f4805706dc0dc8159037a0e842f5802b009a021c0378223045201fc68b80ab0bea06e404381bd00de088c0db8159005608a468b801100f200fc695803b0bc601c404581b900de021c0de802b045601240268067037623c446e88ad113216ac1b1858700f901c60db81b902b200ac043806f044606f41148d17002201e401d8c95007e34ac228808d1a6d01be037841b07420eac0388239005606dc0dc8159010e245c01f80b88117023c23b407d82e21f4c911810b033d01be026802b036e06e40ac81bd00fa236c475806f1156022c6a1407d87420eac0388239009a00ac0db81b902b206f42f5807d01571dc46a180ab015a02cc398872d11c502ce4708733120902b6058802b036e06e40ac8d430bd60e843b885e307321e643cb86a9015902c62fa85eb076a10d2056c04d005606dc0dc81590be206f42f581bb015a34ec3ac88b3113e0ffc0848cc309ba035c47a40ad8bea17ac30586050c7e10d2055c02b036e06e40ac8d430bd60e843b8804d037a21ac46f88fb0e5e1d6447e8d3b0d46182c16382fb0a261b6a03ec071010e018c1d083ab047201f405580ad009a06f443581b70372056401585e30732190420c813311f202c469b879b0d0e02cc69940b18c8201340de886b005606dc0dc8159074e0e842f583ab07321e342318d3f1a4a063c8bf88f70ee613ac3a986ab05ed02b603e81b70372056401583fb1a5502ae026802b036e06e40ac81bd074217d42f583ab023e1b5c47e86971a6e190405588f880fb01f410f40ab83a234aa03ec0670b561cac038808707420eac11c8049009a00ac056807d0b0e0cfc0b88557103e1f4a03ec3630b561cac055807d0b0a194a056c5f50bd60fcc21a40ab837a06e41d085eb06820cec45988a5058e1dca047c655011b036408f408b80ce0d8c3958087009200ac2c3833f02e21f4c3fa832880e3021c024804d005606dc0dc815900ce17c42f181bd037601fc44a88c9119e228c20d83630b5601c42c3833f02e21cac3e99223103e06840cf85570aaa03ac08784a11a6e233408f878d0a0d021e026802b036e06e40ac81bd074217d42f583ab18ca08f41168087087615d44654087836e06e40ac802b009a0eac1d0823d18ca08b40de88c9119e01c439588a3067e161c03385ab06c60fcc03ec557104a1fec1944071837a0e842f587711a861cc4468404d805606dc0dc815900ce01c42108d2b009a010c043404d883606f40dc83a10bd60eac1cc84170826190431f87711a86159449081bd03720e841d58c65047a013411680f112f21cb44bd4071836e06e40ac802b00ce06f40388223045208b468b8c65002201f403c4071805606dc0dc815900ce17d42f5808d011634ac21d8071021a3252043c0871929022e0db81b902b200ac0458c95043a010c0de81b70169022e033808b0439023601581b7037205640338c21035a0e841d581bb011e319411e8977124a2af455385870b560d8c19f808d1a5602c439582e10aae32544128821015602b43ee8cdd104e04740b740b1874217ac3b88d430e622b0a046c3f9011a0872047c1bd03720e841d5807f0472245c03ec03b007e32540388d2a80df06f41d085eb0e561cc43b888ec80d715241fd4067805606dc0dc815900de01f404780b100ce01ac1da80f70e7617ac1d08773037a06e409680e5044608a41168d1718ca00fc008807881cb17c43c683a70e4e0ed48bf8d33037a06dc1d083ab047222dc4ef861113ae0394632804d077903de2f583a10ee634dc34381191a6501ae0db81b902b200ac04780b100ce34ac035865501b31e3412c8d3e80d71cec2f583a10ee606f40dc85f5017201ac1118229045a345c632917f0ffe01fa05cc4211a5501ae69b80f71a55019e0378067067e02c4047807d036e06e40ac802b0bc60e640358d370f361a943a986411a5602e406c864501ef03ac64a80f7021b00ec86d88d681ef06dc1d085f50bd60eac21d823d13b103ae22883f881b3178c0de81b7074217d41d58a33118227842c3823d00921a2c042845108ee289a05cc33f037a06dc1d583990c8e08641168a33118227bc2c3868b010a0992035c06b011d019e04780b90c7a019c06c808f017218f4058878d036e06f445c887500fa01bc01581b902b217c41d3812d1a661c9c5088611140603940a48c6481cb) (q (ReplayFast.packedGroup 6 0x2b40b3826503da18a41e083d10836079423b4167a5164594061807e81ff3cd400c8e04815b07240ca40478c1a227406885fd05ae003c006803f01fe011c17582ef052202b207fc3ab0bd617d40dc81bd01fe20d2056c5fd001e003401f8891113a17ec2fc805d041235240f683850ef204a4140929500fe05fc07d87c90971011e0f780b504120e34023408185561a347ab8325015a3d6c2fe803f010200340078166810303240404241848201f2181c0c71e4509063fb8240859f05d4080429b81a217ec25b84f709fa12e42fc855903f60a641d081b9074e23bc16b4299807e072403684570829084e40680c307ce18ea100c419082a16e42c9857683af11840e440ff86aa08e2054c07d01fe02a20c7c3150e5103fe07f803f007a0aac34681d6830b00740c240ff831e03442fe8a0101fd07ee189819f8a4e463207fc19f01fd01e60dc81bd00f1050e1ed836281ff03fc0a1830283af3d541b7838901ba14f47ae4143868e03fe0c780d1055617e401f80ff1ee632840a140ff83ae03fc1af41d7807e063c06882ab0bf23d6c64c8275067d063e1b283610556063c1098f52831f063c07fc2ab0425020644e8003007e0b5c1cf835706aa0202054c0a901a203fc25e81d7036a3db42fd913e83af03442fe803f03ae28041c841d781a207ec2658029007e17f45008f1a81ff01f405480d101fe3dcc1818ca1055617e401f814384ea17dc7bb40ff80fa0aac100802901fd02a6054836b028600a47b24143898607ea07fc2131ed102a616781d7060e3d9203ec32901fe12f42fd807d0536032c8b184b9053202a42dc860d0a4e142c0a1918c853701f4306829b06c9025e04b8f3c86cb0dac1af84c306c90dae7b984c31edd01f60cf814700fa0daa0cfc19f07233dcc2658f1c856b17b428541e5892601fa03ec1470c1a07942fc803f056a0e8c17181c900fa10542ac845700d9072621881c885c711843dc42b5856a067e00e819e8103020403c84310185067e6fc84cb1c1905ce7ad84cb1e31051e0b9819e81ff0ca417180ff028e02a6054860c871b0dcc147436d8bf60db21c5c5e70f5e1e0a0a3c14701fe0b8c1b5832886db13dc3e584b6828f03fc17183290c1a0e8c2fd803f0bf2034405982a5071a0bac0a3839109720b741b643499e5e0c7e00c8dfe81ff0b8c07f831f06910e267a98f551eb20dc6210927c86df3d0c7aa8f5f0842272a1b6c03f052f106449c839a81ff0ca407f82e2851f0dd40f8424f8bb6177427141978bce17b4271414b896e0e2c25d40ff81fe18342fd80d101660a94172833d06de035c1c683730b2217b42f885290a56052a0c2c0271bf503fe07f85250a4613e42f885ed0bca18342fd80d101660a94172836f06e6052e0a38435032e0e7c104863b0d263604147807f029606120cbc37301a201740b2832d06d9051e2b5856d032d03fe2fd833d052e0dba072c1bb01fd02a600780a909ee13f406585fb01660a9417280e5049e07b41b883d107ce051c8c7806d01ff06e407f4371879a0dc41c4424f841201dc12740a9819617ec8b191dd127612ec26a87cb0b7602a403681bb01fd0e261e6863b092219c434b436b8c1a0e242fd80d1054a0b941b58385035e18a421a848d07a10dae1d1836b071b035c099838b8b22138a1b5c0d10bf60a94059837305ca0e8c1c485f909fa11141c8836b07160e3425c879b07a2138c2cd862907ce1d2c0f680e904ca0e7c19c43918bd617d41c843a389ee0fa41e9439189fa13dc481806c871f0064618438ba5163524061805d00ee0e2a1c6c5fb01a20a9417580b306d612e427185e70b3a1ebc6a4804701860e2e1a7807e871317ec27f83d323ba24ec312862907d21c2438281ed05e219e42e3856508ee00fc08c84330ad6138c2594385835e10d42f68495092e331a1b8c2830c750db62bc85dd0b724b3a1b5c5fb01a20a9417582e501660dac8d9832d0ab6011c0c2820906da07b21b7c0d1026634c425c436b86d60e7c104833903da052c1b6c27d050201fa1b5c16500ee01741a7807f0186179c2ef857886c70f74704433f8bee3d7a19ec0d1067d0b8e1948363067a08bc171829b0c190b8e7c382e31e410a6e00785fb01920d0415282e505360fa48c7829901fe05fc26c429b87a60f442e085070a420a6a1b1c36306d33dbc1b2c0271e6d0d8e0eb830303ae0d1a1b0cf7306bf009c79e434986060d1e01382b6868b07141df86170d7d0cf62fe8f57067a3d541a2889103523d0a1a2c33d1eaa3d5c9298f188683032419fc2ef05490cf60eb8f5682cf3c640a6c5f902ce0532194c329003600946fd433b804a3c52194cf3100323802192cf5b09863d5a18fc03f0bfa486a183c0291edd0bde1658f66859f0bdc1674303a38e3db217fc0d105490bee193911c85f31ba438442f7805206b2171c2b104250b762c88599082d0b3e8e38f62856f471c79a41ad835a3d820f2c4bd1966132c0f242b5807e17f47b984c309963dbc90d8f1c853b118c8ee429b8a4e0a660078104852f16e4285422fa26608ba13bc649083109d62b58119059e106212cc3d7077d093e8c680fe84833d440128f2e846f009479e422fa1860efa115cf63004a3cd2112c4e10bca137a10cc1c50d6e187a109c3c108521b02100c0291ea107ee0148f6883d3152489d41e5837606e40818c8a83af) (ReplayFast.packedGroup 6 0x151600385a8813317e400380988a3712842fc80070986051c67182768133129c25484e50a660f4c20b83d7013114667658fec8833151429c8ff28643182c0668fb509860c842fc860b1f6a130c3048fb1000e16c47d98687095214cc20c844108ca252c78b4321a38e15d2125c1690c1618240c485f7098603247ee88851c3505a6125842102d20c82228c4a101750c8606480cd1a9a3e9a156c4510cc505a60b485d304950a6606680c91f55092e064824a84db48340f6424b8bf2001c308824b0b0e3efa0ebc1d70ace157c14c424b8c22184c0b48025049617e40038ccb003e09dc78d424b8bf2001c2d4801f0452065479484ef067e106c5d5841682d303240b48421019a3534680851a848b03347d341698192172c31280cd0b6a25f40b485750a323efc6688cd50452070c0e3821f043a009400c826d05fa0ab4190880082d317e42c084650c4e007c30b8f251e3232246468229085e490402b91a302d2071c01280190496091417e88008c4f007c78b45b58b9618942fc80070986338c2da8fec8c4b17e400386b10c0e146466d85b5803e09dc2da45cb8312172c2fb84c3019206242fc85851fb1185e0238e988c27006470e4611803e02a22fbc0c91fc1172e0c486b10192172a2eac0191c8910ae1ea846f04b61624913842b04e5174e210833e8b9f340484245cd8032398a2e5cfe10c0e3f722dacf270c0e3c8a2d9c189003239a20ebc41903ae105a2d8c6090bf2169a2d7c0191c9d16b61f18d748b57008479345a981ee09da2d3c00708c6068c2fa87828b2713149508384863f007c18f4587999209dc00f8f188b0b001c0b54583803e3d520c0c18102051606001800708c6068c20a85eb0bea1ef421f4565a0ca031c7df4455803e0d8a214c70906fe159219fc229067d09de3d4846504ed0626068836108aa0624214860b004e03240669253056d11560c484290c16009c304903b08aa40fa15bcf99056e14e47c8457d81a2403a28bc0d10a2d15ee18787288a2703442894575819203347d6457181a203348444557a01e033c7fa45559f2a031c7fb4551888202922a3cfe9018e422a2a2cfbf0c123fa229ecf9d018e3ffa1e4c54b07fa0f245f4453b9f32031c7fd4539898606a228fc0251f991476014901c8a373ec43038fb48a333fb43038fe88a2f03247cd434589960d1228ac0271d7d144e0668ffc8a1f17240d3428181920a02286c42f077913e6121924089e7131426182b689c30ddc0d344df898a13761df83c7094d136e21783c0896713142618ff2894b13142618eb283ff446c0ff87eb1079125e2178af688ab130c252444d80463cb2140c0cd1f5d0796066908e831303440648455031210a4304844d07b60a0420581e4889b0624226448d804e3ff223fc21503b111563058428886715c420c4431845203ca0c2c023030910b60648f9288570a2c10b42b781923e820c4c42b004e10a40c4860b056d10ae0118027085210ac1ed85350882182c79e846920ae470c6ba824303e607b40149024885710a400380270c1618242fc9051098612a429984170836154c71b44298786008c05444098eb22042203c2290329100e2fc867687eb009c7ce4189898606221f7c01d00520ec60138e2e842f07b40f8830b042d08660fe821886c706140d6433f867e0ef20d6cf330032380a0a6c01d1bf502a606880a9029a0d8c0d6860706d603241c883ef076200641f5902e87df494c70d43eb898a22120d6c0d106d60324066814d24f60fac1f783b100323fe40d6903287df39c470d81ad1c890fae7ec8e692056439c08d82b1098e03821d8c0191f2d0e6e2a5892a872339a400c902a86c703441b080c90152053400e83628713009c8064385898a0efa1b7c3dd08150d8e0138e1324a638ca0a6c0d1029a0d8c1b5d02d06cb00647354363829a03441b0c01d06bf009c71a435585621a321a3c02720990a060138f9a83cb009c824414d8502053406481e51f2e006470d429b803239ca0c8d03702e7006473a414d88d21104140829b0c0e05340648173000e06442628fdf238608a41218249038648ac7e541738192001c0b98fdc85030a6c140814c867f101c32843258bf21e34326812c8503181c14081e5004e001c2fc84150836032457b8f9c8503032430384690882084c14080271f3a0f6c8e18d75048607cc0fb81ed1f290a06064828085370a6c1924329898613147f043258192001c1098fe109860642183c027056f007471d429b8426032400381910986009c7d04281804e3e7a0a6c0d1029a427c0689094829b05340648fbd04271314056414d829a181c10942418702069a109c0c9042613140138f928427009c252901083cb13140c4414d83ca42940648fbd098e001c0a64189800e17e40c441e5804e03244ba8007202a05347c941b58ef24a520d6c4c7035102a60688369015203240d680271e3a494c7b641ad856e131478a419585de483a0bfc2e503e102a606883690192001c0548f1d02e713140c840a9819202a4056c007032102a626280271e2902060da81ac80fb148426d404780fa02a4120889d010203441b685fb0c1a011c1cf835706aa02b425e84b7053613fc392817f03e60aac16081c502e505fe1c2821300fd02b6056808082cf16ec7b840ad808e0d541ab83a1073e0e4c30680d106da17ec160814b09fa)))) (q (q (ReplayFast.packedGroup 6 0x3fdc262897d08ca10622aac4a10b26011c34980cd01920adc66185550c4d1b1e00b8e2e8ce7007c78d465d8032007c6fe4555800e119413b83d10f0619041f5c5e70bbe12542bb841283cb030405681e50cba0fac2aa86c70006011c00392530de219cc10392bd0a79155605680c103ca0fac32e86c724a61552363c0ad0182079476583eb8cba011c00180070d8e19cc10386d11c660fac81d46c7a03a19762c9865d0192033476580191c2919762c986138192184a2bec0191cfd159600c8c4483cb07942be91810ac90ea634e86d283cb02b4765857d0cb9030605684a1008e078c36581e5004a1be406083a90016001c37486ea87531be406086c70df6118c1d446c7800e119407b80990df61baa060c6f90182011c363470389861f82363c4a10d8e078c00580070dd2416479d832722e10306003846501ee0f448ee809909ca03043208b8f20b11bee262897c8df31be42c982b68df3011c00586f90c0a19042c98249161e1bd237ccc510446048a37bc46507a247741eb84e5095614cc95384128deb03247d246e988c618fc04c91dd0c0a0e641d585e30be203dc12f85070dfe1a0a371c0c9019a3eca369c71f0dbd030607b846501821ea2100c4630c7e02648ee86050402178c2f892e48c4b12ac299841283cb009436980ad0d96164c29d842103c61b8c26186250dd20792378ce13018e38aa0f2c3f70a92401c06381e48dd3426400d86e90dd73e7c06390008dd3314411189a91c251b8e01286d3015a164c8e3853a8daf008479a46d3804a02b476585930da303247cc46cf819203347dc46cd858e1bc2365c57d004a10b2364c0470d8f002c34846c189863a7a122c0c9048919760648fbe8afb164c056451980423de2056c51901a202b4023857d01a2146432e457d8afa411480f86938006081c33c4519815a0344349851881571b7c05586da8d7f0f9c34b4693808e000c01280191d0631243338e5c8ac3072403685610825146606885188d2319048b0468d8032396a345c4e50099199e960820703be1dec0ee4619a582081c12190788b6716cc7fb801b1c5516ce01280191c8516b62ab90270b4f006c71e45578032009473240ad815a03442ab846d008e1a2c0f9860f0c32169c2d985ad0b95186605680d101921862236c46d0a2d18668c08fe68aaf02b47e0436586f21e6a0f2cfd7004a3e920d1c59f087d02b6056860f0b4e068c056866701a20d942ab80470d1607cc34381e50c3235d479b83d707a211044a5468b800619e60ef829303dd18660f98d7507c619e20f2c047000e11942d483d10bfe19041eb83bd077e106c25e84cb03ca104a1b2c0cd20cd068e05680d1000e068c32a80990c7e0d9407b8611804232a20d1c0ad0cce03440238003000e068c30890d1203e007c7b2846507a20f5c1de83bf083612f426587a90826434c2ff86410c3118460d580470006001c23283d107ae0ef41df841b097a132c3d484130bfe190401286110c3241220f2c00303ca155c30cc6871aea18640f9870d087a1c0436c4557819a42320d1c1a30aad19e600f8e068ceb11bc12d87a70b1119ce0ef81dd087a07bc0f6889d04fa08f41bd89230f5919be8c090aa8cdb1b8436c83150565169e31f85a68ccf0344056812f0c1e146c32f8663803e185a32fc0e31e6d146e003846507a247741eb8523077a106c3d484130c8216e42bb85e707e1075e32081d6835700840d541a3804a425a0c4c025207102b606891810a3640e204cc63f0345021e3208086808f062404c8047015a195e0648f968b0f005c71840ad8312011c04c80ad019a3fe2056c189008e0264068902d098a06a4056902a8133011c32b8099056f03240668f908133011c32b8517025e032404c8f9d0c0e0adc2c38f15002e384a04cc0c90cae011c8c08f99000e17e40648657008e32fc2c38f1503463e7c0d084410131197600d8e348caf164c06880470cae161c30b8f368caf011c8c086288ae315c4797464d802e38ca324c0212039191e1268b0e8c8b0344823462981a240e2312d003018e3e8230bc0171c69184680080cf208d174e261822e8ae3005c71643a980423cea1b2c0071ade068c8684325802e38e2125c0211ef9011e01280d1008d026612691c2808f02641b2824b008e41a2054c403064a4482023c571008e182c304801f0132108400c85d301a6132c11291bf08820f4470380a907523a0c74287830d0e12545e245d3803202642e5c0c91c3d16ce0648ff08ae3011c305809900323a1a023c0470132146600c8e5084970d9404c801f0a3602642c380e38032381a054c6090bf22d5c12d92aa808f007c02391810151011e04c80d10192007c2d9824b0a3203342b8851b09960ac435880d1037e161c07180471d39146604c80d10b66007c28d80d10b0e146411490a11c0d16d62178e9c8b67007c054c1bf015115c60c4907f0ae23d222d8d2091ae915c62c3857088db00947c5445d88da117403645018a0211b48ee451b803239da1b2c09903120d9228ccf830c0e3e1a20cc01f1e89092e7f385871e4105a623591dc81330264929824b02d216ca190c42f045a1d42125c5930131084e369874c82d3084c04cc0c9049605a43058609037e0c8404c84190a323b2c4428e1c8a3305a4305824b0642026426185188133092c0b4860b003e146c04c45878bf2) (ReplayFast.packedGroup 6 0x1d862488671191d1d7e163860b03b51d7635482ef0e151d5e05a898701650ae615c85088e9b03340aa873b86fa0aa2287c09d0a1e028217fc6af05fd1cde35486ad0f291cce0a482a68e3b1a8425c471b86f60a0c02e411d840e18240ed811d25811c6608d80e0852f148414b47138b2214842dc806c8df30c2418786da8deb181c3eb4561807a1582339c0110ce50fae24783ea8d23000c9334087876a021a298c3b50d2109d632082748607182418141a98c0e06a219ec6a7067910ce0228432832714c40c94419804a106229ec6070a791bae1d991268dc700fc04c46758cea489c368c28d0d35199e142835d0479195e2118ef48c63006c73446278bbe02a230cc43f082517de23183d08b5300642c2ce1b0026393229dc0191cbd147600c8e5889e71824333442d803239921b8c0191ccd0c0e0028666856f0ed4919429988ca0f42100c0430b5106a634e8896822f13ac8ff405983520a6410082b700b213149298b2320810166023800b022e04dc14c805904020adc26f853b06e21baa15bc0ad00b20a64279820124a640aa100c5f70353016414c82b680b3016414c80ad040213140d484dd205508063688059822e1904100842d0c4e011c28e82990006016430c8302885b045c32082010a3a0a6491f842c8a3b0a6431886570b0a13140d4851c8da30a6476586d08caf045c32082010b0b1614318c299015a195c31386e280b3002c02381170c82466414c80590c61189e05682990bee195a2c2c2990c4d01661ed800700b1026e2758d0c80b32bdc04d80588533009c14c44338c8210ca14cc0ad0b0a1bd437c925305311be6066907c8deb161405682990bef045c32082008b0b009c08b85850c8202b400c8ecb1cd116160138117015a011c0058585098a130c8e885f68b0b002c023811723323a7c05681a90b0a43a2378c01d1c7d19ce0ef81e1040a1eb2178c2f104ae07c22eac42f1dbd14fe31c828d0d2d13ce7fc80c71f2d12a600e8e56868739c400c9032826b18fc34b41178686045c0568672822f045c01383430dea153419384a9097a13cc10f87370eae04d4114842c822f0d0c06480ad1fca045c7cb434389be0d0a273c5d51ff10d0e05680cd0de2421c6938d231ff2131425484a70a6e14fc27383c1077e12042178827230a391408d80e101be0d0c0b846f189be02b426284a90a9a0642371c4c5035240aa313c0290c4d1b3e2a690ea8ce70adc01382988c8b0074715461389de01322e5c5c30f25160624e83f08aeb091c7c2455580323a222a2c0191c21147e2f185f10a0e1d1a28dc54b0315145e00c8e8c8a27006474a446d80423caa1fbc54922bd0cfe00b8e3e853f43c436f42458f361d2a100c4c50b0904be2628e9e815b034405640c1804a4122056c0c10016011c14f8691040204bc37c8245015a0cfc1148c51043e0c9c86b433f8e26191214fc0d1048a460406081892195080606880c10a2609140128200848b48fc0564201819a41ca060c59301a20914236800b008e0a7c06080c90402091430285450d4619cc01081470b09030614f80c11d96091419f4201853e03047658245015a011c097800b000e0cfc10080c907ee1904114801f18a23c6c7eb84650f222e3a1fbc0250a350cfe064851e853f030476582450c4e0a7c368430381923e7214fc0ad060606fc2c0829e860718fc14fc55504523142122c047048a1ed40568229053e483a140c54d04ef0c9c39c4245848a145c00c85ca848b030476582450c8209dc00c8117019238a208bc54d064e2e3c08b813a84ef190431f80ad0452483c2aa86f50a9a0c9c39c82ef0c61091630986d08183030413b8025056d030606082b7000e460400f85750b52032438d40c185020fdc37182b7015a08a48c085750c821b3c060824509de070c92c804c81830a048c0857507ee1b8c05680070182183c19f830308361bc2060c0c9230215d415b801f0e32030438dc0cd1e2d0306320828107ee17fc02380cd01811c660668fb087ef18fc31e857507ee1b3a389c02521a10306003846501820f448ee86fd02120fac0528c8f18691c2623291dc8df3011c37c4703820632fa364c4bd0d911bee01280211e7d1be6005800704011b3679f85478032383a1fbc54907ed14f62ff871f236a1cec36d43f788420fda214c4290e090c0e056822908821b3429e801f0a8e119418146cda47a470a29ec4410a7614f423291c3049a1b32378d1dd00b6104a366cf2d018e3c52181c3031e9510ae2379227085619d431783d08d931c3436f463181923e8a313c0c91f2915560648f9e8a3703247e94277819203347d44245819a03247db423f803e404a060c1f103de1194280825707a21e6438386310c4d02b605685930181079600f90168183030413b8245025e02b40f2842d0d9203247e4823f064e153409d4277815a03040f2824508ca001c07b82770c82477427280c9171e3f22122c245018302b42c98047015a03040f285550a36002c00180c90d223f5c19387030d9a3f52374c019003e3802365c0192045146e2c984a1025e011c349851b01921b2c791801f1f391b2e250812f008e1a4c31384410a36001c005820101921b2c8e1824303da07cc6ba83e30da737e400f8e128d97388c00c8f9e8c4f001c1e887830bce177c2fa84950342104c32085768aab032406685551f52)) (q (ReplayFast.packedGroup 6 0x31d4066804102a645bc04f4079805606f40dc807f001201cc07b838e80e700ac0138743188101c60138d8880c7009c639402b8e9232440728cfd0056106c0de81b9001201fc2138c608057184401580e519f900ae0de81b907e6002401580d500fd00ae0de81b700e201cc015920d014500ae015807300c633cc23780e880c701e4015c3f30bea17ac21d8d0700e200ac1f9800900c617d41d58697157e07443a08ac480c70fcc004807110fe341c0318d0b00560e9c1d085f507560e646388d030d32036e3438abe80f301cc0de81b704b6436c051407380e20fcc00481bd036e17d42f58c91086e01ca038c22d18c100ae1f9800900c6342c0db81b9080a43fc23c8c61019a055c000807121fe250c0154071844e33bc305876680c701c463086b100c6036c03c803b0c21036e1d383a1001e2362038c0db00c60aac03883ff19dd036e3a48c9101b6039607b83ba81b732fc35880490be206f40dc85f50bd633f427184370996108c47489ad0096002455d40638c22036c1e0842f00c5036e0dc81bb097a132c3814063837a06e4630803b01ca03dc67c806301b630da072c6b101ca32fc26581bd037200248b2807e88eb03348f440e58be206e42f581bb0206003c26c80cb01c9054e0db81b902a5036e2f885f50786036a03cc1bd0372018e03c806300f5073611380f281b70fb406d4075840e0bbc0f7400980ea00241118194801307341db80090fa20e841d58b64839b178c2f880750a0e00243e88223037a06e41d083ab0a3e0f548ee8475039a110400380030d2608f403d841b07f2369c3a88da28a3f002403a83a10756271c3e7447587420eac1d992ad0479054e020815680131f442f885e3074217d41d581530766002428391dd08ee073451085f704790736304851e801318440a9800900ea0eac1cc81ed04ca1f441ff85f10bea17ac3ea84052586426430484e30f060b74220853307fa007c65240098d5e034403a815307661f442f185f503960734103800d001211dc3c1415382a60eee61b801d19f1054e3e883ff02a617c42f1850b0bea11d40138c411942365c6678d89023613bc1dd4743803233e20a9c7d107fe17c42f585e30a16035c099874309c61abc06883b70fa2182c16387870c0a054c006474387420eac008823c801300243a14749802e30da3a1c7430c09054e0a9874908091d0e2f183a10bd60eac31e823d0f3e11e203ac0750e86359c0138cf28e8701d4074c029004a33e203ac1bd036e0e841d58399047a01d401d87cd123d01d6074840500ea1d0c96187d3195d1d0e3e887430be217d430483f124c51d0e1d083ab047a35ac3a1803b00423292202c5e3074217ac1cc840481d30e841d580cd0fae08f43e885f10bc606f40db81b90bea004401e86eb00f603a48a18ca48faf03343e885f10bc606f40db81b9074217d41d580211ad608f4008803d00f6450c07447d587420eac11e803d12451f4e0108d768f9b06f40db846f013d17de2f185eb0ae611e203ac3a1075601d44e385f6880b0ce42bc802a80eb01d41d583990caa09840de81b7013a10123a1c3a10756248c11e47418e8a1d0c01545658aca33f2308cc37002e32422fbc075080b32440128c9c8163240c049c017003e30da01cc039113501d600b80211879018e0498063016201d489e840488f300ac2f885e3036e0e842fa839908f11016202800d00b218446b74405924606f40db840508d2027a202c1bd036e0eac1cc891e8127018c49180750836024c15b80f700b203446c485531891024e3e8806300ea024c202892307560e6413285f10bea02c43a083f10bee003402c87cc8e831824349800c880b018c05880752279024e03180b100ea024c056800c8127018c4918405016201d40498047001910162f885e3036e0e842fa8399080a190401584798672033407440938bea1f4411183ab01264b048e440938162106c3a080930bea17c41f6892708f21d446c644798aa649b461840938bea178c23c85f107da06f40db8d91189e32bc1ee8a170fa6235404988ba8fa706f40db88e48e83178c1cc867f0cfa1814405802b0e8245f43cb47d187420eac11c47cf8bc606f40db85f5013a027c12d84728f9b362400e8c488f931aa415247c7850a08521bcc37906711f1635192b68f8708140f747c18b82141a39dc2c70c16022a1bbc6af01a20ddc39d45bd8b7a04ca3dfc13305ba14842e0850a8ee70bbc3dc476f8ede1dcc2ad859b05b91ef6285814a8e4f1c9c159852b096d1ee60f7827f03e11ede12881ec8f5f094c0f6828d0f4d1ea63b787010e5a1dc23aec67d08d61e5a296c79b1072170c09945278a4e14b425b418f8d521c1c3ae8525031d0d0635483408383081c0e047a5851603123d1c5210b3601b23cfc03d007e15e23ccc32d06091b3e3cc907d0d9e43823ccc79921ea153c83f47998a961524843479186e60bca399d1b709eb07b417944458d460b1c399435b850a0d6a0acc2870516076207dc29101a204cc16e80fb02b20574020844486af0d5c27a472d89a61c720cfc30d033d06ce0d981b1121a243c39689108f171a8c00587d4889f0944227478985ce0aec15247878d460a9a3c2ce810eff0064821477b80363a023bcc77920de419c2a490648ef346ac2a7854d21551dd617581a68887260c23c42dd8d5e110a14bc2dd052d) (q (ReplayFast.packedGroup 6 0x1f462ac806c8f9f1b6c370852b21e11f361c682a88f130df40d3421184fe07ac108474d854e1c0c3e44241819e09020afc30b02bd01c62ef8070831f0bbc0c743ab86960eaa091c39502451d06198874c83a7031c0e94489892a23ca017c489005d1c6e303871a8bef1aac2fb40e985aa03a239bc0c90f111a4e30486928753181c1d4439986160e622f1c0c90e6d02261a980888a0b1a9c3a041d1819e0742279c52909e50eb61d681ec848b1ab42f18244839314140e447c387ba0f6c13847c1825a0ae23d6c42f25491e8e2e085c30cf51e7e0148fe08f37148c24e806c86cb027c23883648f2f08b4628478d804e405a38ac39f04c10eae08a858f07550ffe1ff8715218e13b486a471589de13c485f4247848e093486c436588be01b20fcc5c306c907de0138fca83eb07dc0fa81f8886f17942f684368b1740b40118f36899b162c266446b89fe0f3a19ec33d05de11aa36ac5b90a1617942bc46118c2212da2d1c2bd05860172089c56f0e2a46cc19b91f10daa168c3a7837f0c7a044c296478b8c8215ac208442789fe118421383d28e7f010c04c41ff8c2a07fa2cec27f06f607ac13042418ada011440c84130bfe118422b84b909761094290859d00d907f604f82410141058602b83c102c224ba0fac1f503fa3f42137c26f1f421314824426f8986132c7cd4035974a251c01a88f483ef38840fb8e16807301647414033806600e44734033806e00cc49b40898e7e1c02017c02f04de022405b45058bbe17b428247819dca0b1438182e88ee710440e491dc8ecf11ac17f4619808a158c2ef85db0c311d962b185df0bb604cc2e086188e931f14878873a8e870a94235c0b5071b0d341c687b908d51cde160879883a705d40e946dd808604f2235c89d00b9103e350873f081d114e247849d013d105622c8414889b0f4c3e083d0877711ac1dd4341859223fa0bec17d031908ce1a08755058a0a9c152818d06e60d4403b815f03b207b411991ce85e30bc43dc805c87070b940c64341858a0d020aac37306fa055219ac0c900110a4e01d8334850703440044215841a07720afc2f304060172091c39705d60852058c0b101d70c6c5b640b18706090c3aa81230e6e02c43a182c5057e0b1c02e827f0506094414982a905de1e6c41c87950dba14b43a480eb0bba170c29881dd0e4a4774000863502be1d94226802708a6412c05d903888a73b2c81e8f352076114c8e1444d804e11323b2c4e70eca40ac819853920591d963b290e121d20ca474f4765803e3dbc2288f7485270a4c3dc474385460a9c0f5874282470e0c3aa825300ba0afc09182a3054e07ac3b2874282470e0c3aa825300ba0afc12185fb0ece07ac15091e502451d9e3aa825300ba0afc12191e503b51d9693982a7008e10f21aec00b008e2882058c3830eaa09f402e835d01ee45a4058873724e60a8c17781eb10721e5421e85f90ea51d5617287c28e9317e40da474380063472249c78906820bbc3b982a9092607c23a0c0030e3f13fc2ddc4bb096e477449d85bb0b221f2c036414b8d4e13fc0a544cd8eca214c2664149807e0522297c52f0e491afe31c86bf0c691c6e38f869d0752166c36d4713807e04f2381c37303c2077c18580d484bf0e4c1cf825e8dc710bc11686528aa710bc2a9429585220a5494a41018b420402358c09d08760292212c157084a057234cc3db07c639aa0e8c5fb0ada074425d46738aba41aa330d0cf020118460fd810083a317ec2fc856d008a074425c45f78ad612e2109c5fb0bf20a4410945f58266074416e45f1851a0c2c02e45eb8f1a18f433e45e386661d541bf82a88baf0e0c3cb45bf872e1e5a1ccc37301a909c641882710731002600487c48acb1a8426b91628ac30a3431785d68a3f17e490944f38b321254036439989160e62271c229045a3b4a249c34d06ea017223cc1e103be0a84147c28f01a91176237827307a905a694583a300da13f40b4445b8bf2491a222c22d20c2110e398821e8877124c3d244278a5e123c036440f895a1b820fccfbb03f23f0a0fbc1f71c311016966902e87ff406c81384eb203d0eee22d806c8757205c0b743a784fa09821d0c0251f410e6613d80b6871f16ec8ee43038b7e171409942df8d0e19820b3c4b702ce12ea074c01301d10a5e3208200825b123c24d812c84eb0aa4152838d069a0172004c00908890996004878a84c700243d141d780121c6a0e8c009052d07260048712837b002422141bb80120c0a0dcc0090ce506de00484f2834300242b04165801206820a9c00908b9052600481d6827b002413a41298012072208cc0090dc50266004809881ef00243d640ef80120592074c0090291039e00487de81ab002420740b1801204a203cc00901dd01ce00480e680db0024036405d80120172033c04300cd01c602081a505bd018e2248b90801301e406a800880571abc26b82c90dc10026015801f0012018c021890280c700ac0318009023201cc65480f700e101ce00480630c82105c299841500560eac1cc807301ee118c1328025193a07c4177818b196d00262b281bd0372002403f802b003230b4211822d0161039613181f08127010c3c0406380c601e40498565080a033448181530a66452a058c02b036e06ec09e4079816203dc03940638056024c03c8c5b00c606f40db80f7080a) (ReplayFast.packedGroup 6 0x64c2cd8753020e1d2a380c4c5079d0c16113821f038e0c6c155830484b3110412c402b81a200ac0b6805106a61c0218ac725251a0c5415244ed89da48523e8c03b14011f061288d468c8b009c32247b18ab641aa3d5c3bb0f5d09ce16484d70fbd02fe27e84f700da13cc12880bf04e516ce05e81fc842f1adc10b45278a4e48fc2d9458fa5161eac1d180d108221f9c2c747ab8d4214aa3d1cf4d003e4002385c4230e151e6e16c804c8f3301b41f385d68f17003c37544498892099a221c2290886194a3b9c37306720e74179474589d64852246c48d20fd0f3e21183c084b309641e747438846495a39fc4210e151c7e39e87ce8e2b00ec480470b87820fec25e853305b9175e2eb83d28e0f09d48b0470583e21aa405887b08e0746943d546ff8d520bbc3e646d183da07bc12182d90cca476c02646a78b461e1a341c6af0c160b1c3e280b301121f3a33bc207058e0a0c3af80b3002245a4960457780260b142bb43798e0e1d141bc4661926201722ebc4f307a1171e35787428b7f13fc208457b849e3dc22bbc2ff0e0602ca2b3c2c70c161a8c3e287cf0246057c1a982a68abf1a9c38f452b8c0e1ed2294cffb0032391a293ce4100323fd220bc55b0e59068e20b89390345082602e820905e507de0fb8f9489e713dc0a944998b8e1e4a24ac5c100d9119e27983d0824f149c09344638e0a15ec385443d8e12119402184ad082510a61ba87150671109e1bd8680811f0d4c047441588b2119a0fdc0450ada07ec20944118d5e03442dd44038a52148c06b432fa08240ec387903e8237046c81542db80da1494295885c853b0a2c24c88f285131a9c213842884bf1a1c7764241845a08a476b41af808604040368413025206bc0678186841f004407641fb88ca09020fcc04303fa1e6c1e84193a52607e41974107800e041a0c3c1fd018a083c1cb82da823303143d280d9074a31a2083c4ff03f10416021841480b7001c2318105053a18fc02d8410820b118c0c340998a8a3d0201fc01f1d7d001e231800707a20f5c31f8118800f07ec0038099008a041414e85b90aee179c23183d1007e041c31f819304be10f41448609080616fc34d443d8c5e1b42144c1dd087a0a2212fc19303f6001c04c8045020a0a742dc85770bce118c1e8803f020e18fc39f83b5092a181437f86830cee18bc0db825f03b912561e885231671064e0fd800701320114082829d0b7215dc2f3846307a2148c31f83b50cf6064c37f8b390c0907ee0038099008a041423183d107ae00fc0fd850d092907ee0fd83bc892b3c2c2188ece88670b5c152434d85520d3415241fb885e3b5a0c9c00708c618fc33f867b0f46175a0c3c41b24490416231863f23ba0f4427b83d7020a040408cd2a7082104162ef800708c618fc24d867f0cf6477427f85d68203158c3e840a9845a03ca003c101076a18fc34f8605000e118c93f80a8800f046400384630bee061c3c5410188c60f4414e8523000e040408285f723221e2a082c463020a4892096c4cb09b5041623183d1053a148c31f841b0822159c2af810500d9001e00380988203118c080863f07a210442af8567053a148c036878b020b04b42834101820e03b408284630866041c14e818703f604043304149802e392a082c799020e0414231878f02920a741e8863f030e1e2c20887730ace1f020c3c3d1092a166421f410780020262082c463086618fc0828107032605240c389450b4210423d1c63f0f460a72144d1cf047a0a2433f42058406081402e479194a23c2a390c5d1253e2fb22f9c6a3058e1cec3e282a707521c843c8458f8c0e1a8c0738d4905ca0bac02e85a3054e0d4c37044c1a066130c816405185921e1a027c1b10b1e17ca025c04b115e013c4d6404b80960144474437f81a21b72109c5f90d5a0ccc05a80b306fe084c2604503808e17ec2814801860613823ffc15f03b11ff63bb82de8ff7108475e47f58a56035a119c013046508661f1821911091fce0128ebe86130a9c154875706120e4c16b4181858213540c047f180523bc23f7c0251d891fb676387eb803237d23f4c0191d6d1f9e27e84d300d91f7e02385fb0972181c1538089061d1eae2d182e88e9f1ab415487530e9e18f43d5452d81a20e4c1cf832d0fbe1d3c31e852c8edf03443b783590f311d762758b8e8d8b09ac36242538bf201743d7825303da17c43ae46c58d8a47721abc2c112e103ee16e80cf016a02cc0ae80fb06ad097e12f91ce8e4f130c26e46fd88463d3a0c1c1830b2e1cb2187c0d10d5e12dc17f819b061e1bf439347cd8f9a0a923f2c04101490c46185831105fd0846185821080a7058c02946b7872e1ada189c0470bf60c3418982a48fc7182c90040ed876a03b23dcc2ef04eb1ee402385fb04ea227415242e98f320ba4172805c8fbf1ab41548753054e0d64184805c8fb70f5c22083ce88cf119c03647d780323952374c0250032392a35cc01f205902be37380ae8d6f0a2c28746b58dd21ad456686b915c91ad635b86b5159d1ba65508a9f0d662a6a363c6c7004a1ba2363c6c71e62006c6fd46c78042007c36346d7804a1b5a373c3170dcd16c60f881ef048607cc2d891c28b9b173481247d5803e40c2313c0191f4110b6216902681530f448ee85230c4e0ae409680a88fa708a4936453f8a7e18ca308c611020d))))) (q (q (q (ReplayFast.packedGroup 6 0x59636380ff01a2016c0c984110ece157c27282d902ca07943348f4083cb016c2a2416581fe016c0c9801f0c8e0cfa09dc01f00423fda083c01f010e03fc02d80210849024611080910275011607f805b019e01140b2408781fe079404380ff00b6128408341e581fe19042518006824f0344357812681ff100407f419b8afa41020b4c75509a1052632184ac800f16fc0a480070d9905260a485c3000e05241e181690e96016c7a8841103261d9c272879b1ebd05260b480070292066c0f281d102d1079602d82cb00360bec6fe419b800e066c3a6814982d2001c0cd81e50dca016c11f8f6708221d9c27281491e7508fe06886af047e1ce4299813309ca013416c87f7054908fe06886af06360aa416c868b08210796372805b01a21abc7b584110f9a139416c85451e81052616c8544800f0084003814902d2001c3cc805b01a21abc20887cd09ca0b642b8823f009a0cf40f24007804205a412381d1000e016c00f836d1fee1096814864720450db61a9800701a21abc20883a305be139427e806d02021cb483588110f9a0b6402d836d009a0c921b6d05d06aa3e921a9c00701a213fc03780d70ab20a24235878f0ee50b7e22b9288848f00841a98247247e05a406881d10abe05a402d907b0c8e437a123c02102d207441a9923f02d2016c16f9075048e2c3a16fc35302d248fc00f805b20461ddc12682de86a7007c010923f033640a2135c5cb0b7a1e4a115c56d008a17d20e8c56d03f60b740dec41b23c1066e3cc8169837a46040e88169045603443579181067a10443e68f7f09ca0b64135845b03363dec5f68f7c82d346040e881bd01a21abc115833d0f9a46941a982e502d246040e8822b06da06f20e8c1d123020cf42129181037a118435780d10f9a1044135845b03360b64272801f20762fb481f44618e0e0344357833d0f9a4694172835306da05a60b48d490ab601743b7852c86db20141a9d2c306da1abc06883530f99109600f9040837b46042c1923f230206f411541d1a302007c32440ffa30203fa0ded181003e1f4c81e41658ada07ec0e885ff02ca24e423081bc8803007c8c0864c837b10942d081bd00da13dc25a41d183a207ec2b685bb0f6a12e427e840108cd1dce1f381008e9b00947a047298a5e18d22c1c58320191b9e373918c8e0f007c80681e720391a0e00f864c884f034435782a90eae09ac21344f58d5e08cc34144338bce065c2bc82dc8427034449886af0aee0b1410982a50e0e05140af91cf09e90e56179843285af1dcc16b430981a21abc18442d7854a0d3416b8395067115ee099857b01ad1c1e16280130ffe0a9236cc0d10d5e1f14163860b01660dcc179839d0f521be234dc1df0f8e0782341c0d10d5e15dc162810b00260a941b982f3073a0c4c19c81d3028919c68a6835b83be0d6c0f045478c1a46e22a2c547257201342a2429585ca0bac174805d06b20a52330c6af01a21f3416c870717da1c2c7634565850a07b226bc0191d210eee5f69057009a41721a9c703082e1eaa0cdc0d10abe1abc3e6841109ee43c417282eb0d8a0eec1cf82c30d3602cc1a987cf033617e426986828777157c3d4805d04a61b643d784d3077513465ab866088c70b941758b5701de0be602e82bf054d0a7e06b86af0ce21594268872905f2118a139c4d70aca13dc357827306820b2414f4259897a14cc12c83fc8e0f40545288ec48e0b00440044683877619ea2b3c0d10d050de62ff837888f30bbc382434b840e159a027c34b009d0a2602d828886171d5423c402b84e600aa104c30b04111ade1d98706868b0ac41a2427f84fe1ada13cc6a90e9908ce064823283ff09e40ff42638bb6098a3ccc05b03250b3e06382ce85d3469417444938192124a1c7c5b9071d044e066811282db03440b640078942001a39bc3b7227912b61db87e2839312b40e4467d8c12249a1b6c04706d90d06064834080a3032402846718d521cda23cc27508f11846065861086e30dc4814466b8d4220342dd866589ee1e62300c6010cc9171e827804d20a5163e813804d2045116e06885c70746157c20886af0b1e203c22d4669809a3cfa317c54f04ed188e2ae8595a42e0b722b8c5711ebd098e2ca826305b9116e31783cd08b619c4948445b879a07b422d86230cd21ed222dc45b0cf918be1e887a70c4218bc3da866b03d91e9e3d3867b03d617e431a48199f4a102c82e48178fae405a40ac2d909ca145e76c8517009a415400c8e8e8a2f145c82948138c1a190c3da4571802e395a18fc31f0ae1204671e80171e7d203e392928d1ab12036067855d0e59110e21084432275202e0f385818036009471641fd8b0213f40fe48099fd61e2c77d4807a46a149a402c60d25851e6627e879880f3105c03c85d690070c5412285f90a7d1a7e00d8e7c8a571a7c295456f89d62fa2207c01b10050cde0128f988333003c0cc4113912615bc08983370ede1d3a0b6c16d0aca09cc02882c9081d1ec635587b09007009471947e7898a3fa23efc4c509863fb2003c6ab0c820ed40038c710f6a041e02381068ea700a484140fd818e03f220cc4191e591d2e7a9805b1eb1170e00d80211bfd121612180a08907170c24140ed801e03b2083c5f7090a1aac2b5864100de13f40834193810e011c24284fd0ad601bc2fb8641076a0914361876e820f) (ReplayFast.packedGroup 6 0xc49568799027203c40d9c1b30e163ae20d9c70b18d5061e00380d10272159c0d9813280f3001c35780d10b7619942f3826309fa18241d183b3255a24c403c92c30ab604643a78803066620041e681870146000413091cf042906be2328845032f13f427b86af000e11940c981af0ada065c16e4213800e04cc06b857b0ab210f40cb843e837b04cc2b3857a8367001c068811305060b1c3e29099082e00040598373021213cc17980a5074a09820bcc013042504763048755040e4b0422786770e4a18d412b805d057e047209dc7550f9a113c07782eb05f104e64988755234a03fe227805c81e3396c00c901c81c303fc80c40b9804a006c71f406f857a0a92036c06f07a100c640580d10d5e001c1d9806d0b7613f4332815100620384237921d07ae049c31185e704c6034407886f50e5a134c10c851f0c56109c05c833904ba1a02093c5e701a21abc003878b0ce6135483581870b2e000430840e1806201b40438151000e1abc06885bb0cca179c131857f09ca067c093825508fa04ec2ae817b002a0c2416e8179066212f41ca82f501c209cc35780d10b76139411382d9054a0aac184831b04d606f40d98019203a33d481190250e724bbc7a781390442150c388841d0eb6496a139c73f1f9903867178e4b1cce398c7308e190562013408880e084ab001c35780d10b7619940cf808709ca149c07882cb0e5a14cc11382d905520c6c0de87390d95089e0de80190b1d06f600c9028833f179c06886af000e1e2c33984d520d6165c3088001033e0d34154880108520ce404e83970189067e0cf810902060aec179839706f6031404e403180da054400386af01a216ec33285e704c613f404383a30f9a1b9c16c82eb0d8a04fc22d8181043205ec293877504aa1abc06885bb09ca089c01881bc844f1dfc0268019207900c600386af01a216ec272870b00620134193854f044e006401d8ec2806300647a7881920ba3e941dc82b10061095635780d10b76116c3e682d909ca1cfc740804d1cf50916193854f044f08841fe82430aa105ee06880410aba0cac0bd815c84331abc30384d305861b820a8c0070d5e03442dd86650bce098c27e83a3076601e42ad87b1062a1d3c296831b066604fc1ca83a506220544237921d144218f43108b6d0cfd054612285f90d7d04fe3e682e504121edc02e406d80da054c0a8806d0d5e001c1d9867503a2151c06886af000e1f3416c841109ca074433a80bf03fa04fc0dec01920320134809415180da05440a9ce4b003240220a8c06d000e044c039803b082213940fc8799027e034435787cd05b21bcc00c832f0cc2404209fce4f0dfa3792036c1d100d903c606886af05ae0c22036c00705120a7c03682e3008203c4237921d07aa0f5c20183f10936114c21381510b2903c60038041076603c40de8153027e408410c9024837b089c38590a12199054e77382191dc504fe003804101a21abc1d9890106120cc41958395074a098409f813301ae14cc18084bd0fca221422083fd219904fe09f855d05ba12f4442853a81e303443578e5b1cbe398c3a183451bce240470c406d84e60a2414f80d10d5e001c171804108fa203400a815309ee13f4279806d037a02f490e83650142126c1bb80f104aa109c33d85a3065617e415287a90f9d06f6406813e82a7001c09980d7071e133c0368153017a027c1bb83010ead04fe003804109ee13f4279806d017a028404f83770eae09840a8813f04fa0b740de807e84b304cc12c80d685c7001c29382e3243a0f541eb840307e213f42f385790b290b8e16580192052407431790228597396c733862f1cc10a7e06886af000e104433a87cd09ca0b64165829f0776171c82a429f800e19d420880d10d5e1f3405f829f04d22052165c6af000e19d41d98547017e006414f40bf81a21abc00387cd05d60b94208880d017e03bc2d182a6853f034435780070f9a0b6433a841109ca07f45288df1009a37da0fec0d10d5e001c3e682eb082200ec16582470bce098c0fe428982260a2414f873f20390a7e06886af000e10440fc80730f9a139401d82d9053e0b7e7608bed1d890a2608982888597001c01d84f709fa13cc2d9806c85130a2400c82ca80df01bc00342cb8e7e396a144c0d10d5e001c20881f90f9a139416c807300760a7c00c8288853f034418242899be62fb46f7407381a21abc00387cd05ca104427e91a5034e13dc12382e900ba0a441ac874f0ab601cc22985d6848f094413f81ec83f3034435780070f9a091c20841d1800e0b8c232841103a21e0c2f381f8848f105c05f8702847f45dc10f41fd8b46134c18741e5804a169a0c9c1e5032507ee2e5849923b9079640680cf000e15b40fd85d7232e1c720c9c6a1000e010c23282010e1217e427e81f90ab2134c209859f0cd9021e1d18087000d059637e8ec88297050403f413b819e19ac003410780323a5a07fc0191cad021e232820105be0b8c2ff81ae80df13dc0fe40458846272a003c00700de03fc02d80450f45001e003806f008a1064003804500de04ea003c06f000e021c2088767008a139416c865d200e0134802406f81fe016c0b2806f05ee041c037c00702ca021c07f805b08221d9c27282d91a2a151479d4007810e03fc068805b000e13fc282835300de035c14185590ac60a2414f878f0295)) (q (ReplayFast.packedGroup 6 0x3af2081c103053600646fb410382ca410a070c0e10206099c2d7410384ce4032018c10902ee00c4081836114a23baa0aec093056d040e9348031821205dc0ae817900620a245288272806304240bb82450412096c913828303e606940818027038608c40184209804e294475e84491d8505e60ae810902ee1bfc0bc8251041208545288ebb1de61b04778421594a2009c763809b1d8905e615b809302ee1bfc0f681f103e60b6410a817923463bbc75d86131de505e68d180271d8605e47634215848a294477a420980a208541a0415d821205740bbc0411122003c0ba86030e821f341ab82e500ba09442b2829282bb0a7c15441038b120bac12d817f244e1bfc02087c1041203bc160817702060572158c4a921510aa690f90a91da602fc84e429f8212034c15b921f0b52402a14ec34721e90a6e37e87848303060405f87e91bc90a365288f008207096c0bf818d012615cc2f285910dce040a144ca511d750a0e02087e5013a10ec0f6427d8a9e0c9c3bb8b910442110432d824307a230342b081ec84ef1554825422794a23bfa084d23f0211064e1ef86d08213089c21580af03250196032810884e700646f44269a1d6440c28d903684cb0a6c81a4263a1ca1ce48744261831640da12ec3c9048d0966013905e83cb44d488a40e781ce079413242559dfe013477d4247804e410a122c0270de108fe5288ece844f48fc0d940e78dea0794073421585ca03ba109c229047d079617582e5033f03bc35341278e5218da049c04308d2096c04980a1053a07b2057d21f03ca049c057866f0365055e35680ad0f9902be2c080af02a6016437f40af824e06040938655015e055c3eb865501ba02ba0abd00d08a2405a093c655036602bc14b831e815f02bc0934111898a055a057c0af0dd204420abd1330e1104460cf80af82ae06cc40381570366033437f81fb04261f5c06686ff09de08542a4877704ce0134220811123ba0ae405785b91291085627791ff1f91084e9298f9280e3477403882b882af0c7c0d9815700b21bfc08490b1215e149c3bc827682131bfc15b82010e12119402185ff07a21f3429181090a0e091c09085b90912104a0abc18100cb033437f8041076611d4384846507a201e429185070ad20694038806502ad07f606e90a683f30eb4146879c83cb001c93d41d187a20fac3c141c9845a3b520dec01f1c5906ce90f927a835f130c26d419f901640220cdc2dd0bc204ca0cbc56d097212ec290850b0b8218620c9ce530032404a0c3c1c90a1617140ab41819c9e0064806417b845a49b20bcc4eb009905b63ac864e82a30ed4448406f85ce01ba015c16d0055052626183ce827700641374139803e38d2093ce510032403a08ec0071999046626284da820f0b5433840bf8a92452a043c6fd1d5901e6020800723ba027c0d282b880e7007c81c406d8dfa3c1a003c5bf000d00c67608de104d23ada003c06d010e00c40cd806d00f2001c35780d1006216ec03983b3255a19942f383a30c121ed408e81b3085a00947d18ec720b6108c02f407980f200c42d3802500f300c4216807900621fb4528881680f3001c018803b085a001c35780d1006201b404385bb02a219943e682eb027e05ec2938109033601e4122905e80f300641228e9680e701b400386af01a216ec33284fd07461ec4093846f033e1f3417586e7030204fa036c03103ca01cc0bc800701a20ecc9568079017e041c0d7806d0425041e05f807302f200c400380d107664ab403c86af085a104409d84fd08661e0c220819b25061fb205fc073000e03440188139085901ce01881e503a200c421680730fda1c2c0cd40738d5e001c33a80790076204c089807280f3064c01880790b5a001c33a81f9029101e60188079085a169c018855700f3064c01880bf00f2149c40b810714a23b1a083c57d03f2041c2a7914b0fd501e605f81fc806301e40188119000e03441d98087255a103c01281bc823301e400383b30062061c020884f035e065c08c41bd8e16006c6f041978062061c06887c5058e02cc1b986af12e2057c95d875e830f01e40f1800701a20ecc01892ad030e05e40de821309ca01b420781e3030e065a0dec03102f201e40f181870f32046608c80251c6640ec7cc888f207d0466018817900f2078c0c3800701a20ecc95681bd0232139412c411981a21abc08c41bd804a01e20bcc00701a20ecc956817909e9061e0c386d8832f001c06883b3255a13d4357802502331c2c7608ea71d8a0b7c2658a7b217501e600380d1076600c495686af032e0e8c04386090b76181433285e7023a06cc08c80f100f201042ae80fb063608540de8eb8842b001c63581bd88460fe41108441090901e600380d107664ab404386090d5e16ec1d186050cca179c08e80f100f206f48148ff7008a3ae20decc6b0032399c0228e428367034426985f2832f001c06883b300621abc0de8041109e04ec0d981af032e40720d7c1af000d065e0cb81330ada1a320cbc1970d1906ce0188007037a1abc068813b07664ab40d941bd800e03441d98031255a085427a81bd044e1b6410980f100db001c021846500d9089e20881d109ca089a0dec031000e03441d992ad042a13d41f981bd09ca06cc113c031000e034435786750f9a0b640a4851717da0eec26b804d0a25085600380d10766) (q (ReplayFast.packedGroup 6 0x88410f8243044607642f880290bd60192038c071223a441c846802118f6053c3758f0482b306b41104071a23a43bc0389106801b003400986ad058a178c772831b066601641528009004207943758145223a088402e824302b2117400d85d31d21079600d85d31c1906d61d9922c801b00a40ee85fd002601640048021003600347388e031a0200ec02181b483bb004c064878083a3004c06482c504f10736320852a8393130c68684e5237e1f6c58041bd81ee07720dad0e7035e3ba20d9c01b1cd2114473541ad849215d20d2c0250b15066e71a80271cd506562e291dc832700843a641918bde03cc294418b8052439a0c2c029220106063aa847882fb001c2264177819a05da0bcc007033505963b58218829b001c3df406f8d3a01ba09fc00f059d02460df8090806300c406e412f818e003c0ba81d3061a0632084c0c90541040e31f822a81db403c003900a81bb02441a4813f012303b406e8091000e053479940ed8122001c22a40dd80460372071c37506710376048801f002e001c71840918122037479b80dd0122038a06ec01f0c2e024608181650122042406e80ed0e8a3d0206ec09101ba3cd4084c0270207040c04880dd1e6a460479941038122016406e86ff025e040c06e809102ca04bc0bc81091eed05e606e8091230204be02c86ff1efe0164360817d1ef9040e8c08f748123008c06e810302ca007c097902b012240dc1fb805920661a8c3e682eb05ca067c6a4902f257a38c2097d18101ba1a0a081c01f01ba19346e3832481bb0374081812f00b60da2097c0230206016c06e86b88207037432f801f01ba1f4c82340ed80b21bfc79f40dd81da061402d81ad00b60372076c18500b21bfc08181ad01da01642e98f8f045231540f981c703da0aac12187870636086a076c16501da3cec0c98f4081db13bc0978059094e29442628ea101da3c92097c4ef00b23a7c0978d0d14a205e435187cd05b2013479580ed1d4905e60a380ed1d45040e081801f00b205e40bec6a3042505e63e985d320ad05963568059042505760138e3c821315240c58f328123149c08483270a9a0242075c1b501d607b20abc3b50c7e18120a7cf850a723e3209fc017037a37fa02ac231085e0152084c0171ce9040e00b87d31cdd03be0578fc481c3006475d40dd803e161a06dc3b70d420e1a049d21f015e428a046c0ef0d21018e031815c80cf0064824404fa21644243909104806300c4049842b009e1a9404684070926019a046c0590dfe013e04980ad009e0234018404f809e00c4049842b052e42ac85a80670d5a055c05684210f16178c175823b048210e409f81f901b642ca027d23f012610ac018872b052e460485790ad1aa2016405780d30f16072476a84db085e1b8c26184bf077a015c3288487009e0eac27485410955024e081810924d208a40ca90f30062024c06e90e08127038404941098126040c9348109004e101c825410981c200c401380dd2071040e02c809281c3011c2988030812700c40d9808d8d5a084a038d281221d019687080bb21e500c603280ad0061019e05790b480cb0194934829d086200c403280cd0919019602c803080c7096c2c4806708d218fc1d7814f083e1e22018c10900620194031878b085601c404985270dfe07ec0468791064e05e45288f0504fa3c22049c03100ca01c4293808d00c610ac85c90b521561bfc0fd827d216d01c6049806380ca01c4018852702ca0424031825b0b12489c0f9817f05d6040c07091a31dd50386018806500e2149c0b2810900c6096c2c4922703e605fc175810323461452031c29d0dfe023403187d10c061f3428482e505d61e540be80e121c105f63e8800f064e153c441829106720d440c640e1a20e442c81c877709e22232031c32700c603820bccb8b1ded018e0e68ef700c63c120b2c06524d101c60328031021249a41da87d1053a08fc193807101c32e2c775407194a21452032c031021201c43c5842b01c2149c0328165246a153437f878b01a60c9c113873914a220220b2d23505190196018807102121e2c070852703020192070c071012704243c580310086119438483d103a20fac3e080c50242028412b893e80e300c40848093011a1bfc038825b0b12489c0bf852705d61424070810302f209a414481f323463bcc277816482f305e412e41038076003c13f805d058205f2070c5090a4e02343bc82b101c2429c223816511121f42070c3890e8a1e32038c6ff0062024c0468109034a01c4293854d064e040c00787d10c06220c3e6829106e60ce41a8838280e300c437f80930a4e01c436780e080e31bfc03840938062042415b800f01261bfc0d2819103ca153437f832702f2294477787391de505e6193817883cb07945288ecc83cb294400e8de2832309140c841a5a43e429c83190a3050242a20bcc75d171600746fa4165864e15345bd839909c62b42081c54d0dfe0c9c081826302ca2e2c7794165839a18bc77741038dfe040c0e6875d08923c42081c3270eba2e2c77f40e184c2440a038c2470a9615bc0f24065a46a42c2018c1090dfe05dc018806500e21104070810300ca059437e8ed082cb294477b41039dae4a0c85540e18dfe04240bb803100e21104032842b01c2040c0b281790fd61bf42be417989de29441338efb0c0209520b2ca5104ce) (ReplayFast.packedGroup 6 0x104c090814a80df49ac958405f803a3862012c1e725920094002831f00de119403e92a300be014418d911d000a016c662407d863e016c08880ee80df001408e4025800a0c7c964802500de0164057878b00f902be00280af1daa1e5c85640af800a1bf484d407d815e0014662406f804a001418f92c9243a0f5c02c806f0f1645ec1c28fbe80df001418f921d07ae01bc2868ed480df001418f8717243901b6252844a804b0014014802501d9017e002906c8043033c0cb401b81823a0a002c005004219040f192c9001b0804363400b802206f2002c00b004206ac00681c90236001400d815700be164c70e405f8016008408d81ab001a001416381c902ae14ac1d986090d5a062402c92ad00121f143c3893100020ccc39e86f900ba493c0d64005858e18240d483a90e360014361807d0a79002e08d805f00160164004801100de01b4262801b09b637aa037c021001a006c92984511c4d002e02f80210236061484c800b015a002202fc0210236478c163860b03c600140b8813701be016400487c50f0e24c403780010022017402f859d0171017e3af9169095e017a06fc11b0c160b1c06f4185830a00820c4c4510df506160d581578036055a0b8c6ad06660bb415140df8042001409b91b30d5a078c005869b03be0e74173831905460de4302400b8356004406f4005800a002c13c4157805206cc739411b881e072400d80251a0238ea06fc01b1bda1e5c74240c1a22207447f740b98516017a043c2c70f0e1f1430586a30f9e023c3b885e50e9101960a385b50781017e28786c68043072402c8021041e017a010c1c900be003404382c700ca008405c80030f0e0c6c02d801b223a388a010c1c900be019404382c70172000c3c3831b0042006c88e805b0222382a032c087058e182c0e4805f0172000c3c3831b00ca1a8c0ab40b980b20022043c1c900be4b24043800d003602e47128465254502e6010833a810f072402f92c90042006c0888ddd035e3832032c02900360192036c00d066d017e207805f039201640048011004a006c05c80bf1bc1017e02f8087002201b402c86eb0dae021c008805f00da003402c86eb018216ac060801100b21bac00683f708d90306262801100b21bac2f78192810f021c34f806d0ba6017a043c06d001a494c043800d0741021e26183cf0bde3ad202fc06d001a03043ef805f1fb20efc1ee8e1c80bf01b404380c1001a1f7c0c290e71b06361487580491a1a457c02f83bf0b4a14442a68537090217643ee8409055e05c406f811b1cd1061626f806c818300a468081e92201021e0368087031601b404387270c61021e00680870f3e0fdc0148fe4810f021c0c280bf0fe1021e39384c50bde195c1e0406d83560034036801b1c3d01b60f2806d010e00440d580250c521bac28c408783564aa4060406d83ca06ac0439109035601b2043c08703560622043c00d0356079404381ab09960f0421187f283cb06ac00681e521c244247f3836f1ced07960d5800d03ca06ac95482cc83cb00a47ed41d186de43b20e4c01b03560f120dac2bf12e106b6106875f095e473c05041ab8052001c3764135826a18da0d2c1a5000e1b542bd41a585ba093c0bc4191800e1ef20a2c0451d7504f601280291c61048602d8465024202841c083a682170004001813c8197377c9298dea80d71bf470e4065a23a39ba006c06502160b1417f83730aee182400681e3019601ac0c840cb801a01942bb810b058a0bfc1b981e3002618240a281a50672032c1db91d9031906961cf834f08fd03f600980fc80e3126c31a406580e2004c0648065056e06aa0c8c14f067105866fd8159910a3ce2038c06500e2174c00980c9056e004c0648009004208da038c065076a032400992330052004c0648009058a00340108f331eee3dcc2618e9f0fc23dd47a38279029e01c2035c013073e0e74168815880cb004c19a800d0026078c032806b0bf6011c30482c5054a0a9c1b9814f06720e7c1ce8159846a11fa0a7c2c5008e004c0ba81d306260632035c06500d6004c16281e104460324010821f06360a9c30180250fa23cda035c06b02b200340f4814e82b3004c16281e10446077c006915f00360584299854b043e0c6c8d08e4880d7004c064815900d6092a0acc013058a07840ef81d101920034261815902c3130c11182c522be064429981d323420c5c19880f682b344340108f8116461bac875406b8dd6062a032c00d00ca18240ac842102c211ec0358f131e1e130c58083db03923bd20b0c609001a05840d2844507f5069688992810dfa43d20b0c06b001a00a41e086fd098644020acc60902b23bdc77e8ef9098622146f54159808e004c116842f058a0582032c06502b206943f94159831201960068159035a01941fb87ee835b05640d2c013058a07841118423058a0324009816082b3004c16281e10d3e00343bd82230026130c0c88727004a1b5c0da902a829f006c74a4065803637da006c00d019601942fb84bd0dba1c4c0038029004201c626d8e9a80cb019400680cb252d01960068029004a001c815400d80ca3b9418d800d00e2016c14b815880e30194064800d00260adc0d240658026003406486ad058a00240ee91b31dca0c6c3048071054a17e419985e300ca0084110821f0486088c0ec85f10cfe006c2378e0680cb)))) (q (q (ReplayFast.packedGroup 6 0xdfc3859040818b03140a840e181c237a2089c303060205e2060c5df05690206102800a80c30f741ed8dee808b094412b805c80570114030802b00fd01860898025000e046c958811302360fba015c0dd04b605fc9138589008a0edc23a804100560cf41758183050a0a2c00a80c1013a117c0a68141126501160308005031601140788131244d011604086450102062c030860b076e3b740978027003a38fc0228de082630cf40ad40818102062c030860b000e0edc76e812f09ce04c40a29036826305cc00c80451bd10206003839080c3001c03080dd02620202030c06100fd025e1f78096818b001c36a814c812b028c047c303034d01861db815724fe181c01586a1000e162419e92270f82096c175813f0b460604269808f10021b6c3168159002a1cdc04a80a3029a01840a84095812a031434085df0d11056601d850f014a02f4238815882af00ac2938007032600ec0ab823b08721cfc0ca84e31fb23ba40b1842f12ed06560138ebd092e40ea0c9c19300f60fbc0c9d22704b6085a0b5c4c502d506460138e12827f1da436a813e830b177c2f68184831f063c6f581191ced063e9298ded1d06186c37e8698831b126c34b4137826e17b400380b88317001c01c418984be3bba03bcfd11dc6003c83a4003800601da08dc0030235061e0018704815f000c05740878006021a0c2c0030321039e00180e68307000c0cf418180061a9a0bec003030d05de001821282eb000c14a41718006118a0b4c0030e05059e00186fe82c3000c3e6415b80060d2a0acc00305b5055e001818282ab000c17441518006059a0a7c0030f89052e00187868013000c00441478006063209fc0030e3904d60018732825f000c956412980061baa08fc003056d0436001916a8213000c498410780060a9a07ac0030d42133c36f8525096d03a622c80c481ab004c70c40d19dc2003c7e7404ba192001c02540c98006083a056c5f90269019e00280f0806b03bc01a405980060a82028c051068203a40158030809f001c027404b845e435a023c5c9032900e6042836280070164001401b8e1a1bca001c00301a20f82001c0d10062012c13b80d10062000c0db801b121600e409180668073034401880031216080c02382c703c21a8c0258755036e06e402e80d50cce1f3c105401b81a200c400181b70192041c0f98039015a006a033c06703e1006e34c801a80cf095c33180348073034403380f50071041e06880310006011c33c40f58ba23a1a033c0d100ce1744032c0192089012e03282ef009503960038085810a008c22a8586819b0d843938306818f189c71240c3884637a2058c3c1077a0ca434c90ec8157001470c80191f29024604886c680ff0fbc03dc007004a4ac203ac61d013d00f631e867e801f003c0558151004a03c2007c07f016205d401e82bb058201fc3a0805d00f60fcc00785e50bda10d2007c07501ea05d4063800e80eb066409f80c3058201d42cc811f00f608e2061c13f07e60b2416082bb02ea00f403f84d90e8217b402e843500f5003e007815a80f705d401e800f00f60a1c08f40b1818e04bc15240ab80ea05dc06e4099804603ba04bc0071cb2001c957407f8c06224203bc013020d01d60668011007a05d4162814f03be074c0f0831701ee0cc40aa810880cb1d5435482ef0f9207bc1518003008e0a3c0f0404b9a320b1c0c780b103e100d61b1804b008e17ec05582a704ea0bac06e875501ca01d430586090e46025c04c82330172049411285e50bda1db40328b5704a6016c0618077069e10d435a807f0069019605c85ed012e037409b820f0ba60192055c04b01ba182c04b860901ca01d415582c50219012e06e80e500ea1d54055809700960aac16282bf025204360868f371bf6130c0ac410d821a383c79481470e3104a61038d1902524b02086c10d1f0612cc70487191e45043604b81472175012e025822301ba0394055809701321d5408682eb01ee174c04b85b50961043602580dd03de072c056830a809703740f080110026037407280ab028e08bc0324035817200d41e983d7028e0efa01ac225012e148c0a38759009600d46ee40b98e8e1a3c0be40ab80ea1d5435182c701d602e439d80ab0db61f2c2cd83e481730acc8ba83d280eb1bfc3dc80750006033405c409981ca0262075c2c7040e1a4c96081cf0e0a45a43c340e581ba1ab4072807501d63e2405d8f790a62011c119820f00c903ae06e80e500ea04340a580eb0d6d052e06e85f90c82077478f80bb1e5103ae06e875505d6055c07280750d5a1ed40238931040a03aa086c0e50296025a072c3b301ba0b1c84c917f234e058408682ef01c9043630582c7234e06e435681690006242c0f081110cce1f3c0864169858e182c35687870e3e1f120b0c60b058e469c0dc82070d264b040e78931239d055e1ae84d08297131c25384e507a60f5c205407580ea060209bc38b0f0611dc2ee84950e8d02e616380b903c104a60eb8126824300640b0411da3e61fd4392411b8d421f1416389710cee0bbc043411186660cb410240ef800e0d8a076c06301b900ce01988c514bd038e1ae91a502d1037e1ae8168819f00440db40c18082028205cc2ef021a07c41a780e2815f15ac3558007097617dc290850b0bb6120a03ec501007a1c2423284fb07a20684094849d08a6) (q (ReplayFast.packedGroup 6 0x2473887230e1e001c73985091c6213bc5f4888b08ea3912026c0290036013473f809b022e39f40288e1c809b057401480270e8a0132022c007027a01140188e59000e018e01883b0808b00a409e80451cb2399404d85cd0012045c06a40458052006c3aa80631cd239b40dd92c1025e01146f480bf021239d2031c063011601d40468e8b244e162409180df1c6e13b4747408d840e220491381171c45022e74687f91d25018e0ae806300eb39e41038881022e3872031c449004e013600380bb1c7d00a6003819a8037006c02680291ce501360038e8900860ed40268e73021a137c713404d800e00c4732401b80ea0094046808f009a045c2758007006234342e68607094e12f470c834105920b6400d808a809b0234026811f0022035408c8de6809b18242758043076a018c68c810d05b2045c7118531009a38a2047c00706bd01fe0e391e700fe087a046c0071cd6001c72c80310c124b0429882431cea38c458784ef1c8a343400a83428107173403dc6a302ed01d6003807500f6010c046808f1cb2020c72e408f800e01d403d808d0ea6010c04192d2811b39cc0148e6481072bdc1ed84eb08360f2c220862480ff1734155831b029501ee00383b50062047c097807b1cd6125c6f6407b800e00c400981bf00f637a408c858480f7057408b819080eb009408f8e5f000e00c40098e211cda3a3408b8e8280e3001c018820703da0f443b0867c80af3c9402d8f1e8083004409486c68077001c06640038c16000a017c007001e41c485f8ecb01e100ae1ad8146802b001c018814f058e1a8c8f182ef12e203ac04340078356025c00a86af0ece00ac0b880150056040c3b382e5067a1abc1db80dd244e096c23a81f3005e044c18180b302f20aac299803b000e0714041909c807744ec0e28388805f01043f2809d08be0a2c04687a480571d9c1758015067a023c02b80ed01ba489c12d802b00e200bc01d40718d5e0312015c015076e288402b80dd244e07cc076802b067a18346a48155055601c40e2921e80e3071400381fd2139015e00a833d0d5e015c059823301ca03bc0319227005604440d240578ece0bac00a833d000e0afc0af9227007100be2f385df0af205e200ac015016a0bfc1c6802e802b0054017c3ef00f50086087807107d900560108007067a0bac172805701ba1f0402e809301660554089802f0c0e036c028816501ea190c08f8043082a005404f83af017a07ac1f680ac805f008419e80930166044c35782eb05ca015c06e87c100ba25c40aa807b243e047403f83df0bf2008406e87c1067a1abc1db802f0bce177c0c281790af21c5403a409385d60b94010833d00ae03743e0805d00f6487c35782ab05860b0408e8185038a07cc017407f867a0b94010805701ba1f04175807e80f7024c3b3807a812701ec19e809280e3081c3048071021d024e03d82eb05ca008402b80dd0f820174049860701b6014407385a302ca05a404780f50c86047c0218415002a027c05e80690202104a049c07b05ca0474175802100ae03743e0805d0d5e0edc03f85f902ea024c01785e70bbe06140bc871506ae023c2bc80758086116403a8104805f00840038697005e18ea049c007004201ec172805701ba1f04175807f0bf205d4357805d03e6084404a809912e20d5c15581c5012502660f98007076e01ec06e808f0076140c0a68473081a1ac438a8c55012500ee05180a500761e9204ac6af0bce177c0c2817906ae15e40478459075d01fe08e805d0d5e008403f8211013214fc31981850922127c1ab80948133001c20183ed091e12742ef91f680ff049c0c6863880af00840038609040e03ac093811d021e126c017c40307d900860038039000e1abc01083b7007604bc480817701250086003807f067a00bc01080ef00ae3bb477781891de609343fe8ef501320ab47744057805e00840778057000e1f5202bc02102f603ba010c02f000e008487b8eef085e17a47374021804200bc00380570e1602a41bf832121f902a601780070642438a02bc00701c10086003807f067a00bc1db872b04d6008421c805708ea01040548533016e12f406b80c10d2a02bc003870b21c643a4343842f0eee2f6205bc02f000e136c057d13b1dd102a600382dd026603ec0bc852102fa0cac2ed80f880af01fc19e802f015214cc16e84bd005e001c02b854f09b63ba2054c00700ae0c9c39c8ef3229643a202bc00700ad008619e86af000e010c0108765015e14cc00380a90e720c9c02bc057210102a600380a921f502be19e81788153001c02b832701e608b477987771bd21cd432585e880af0c84766402f80ae00bc00e80271bc1026619e80ae80af015c90f86af02ed015e04c83b7025d00be116842f016e02a426d83bd0ca613242658763254a015c0b787d90f6600ba05bc42f045a015c26d80a90dc610bc05b83bd022a21543d987ad005f00bc92040b7845a10bc952865118f61cbc3988323085e0ef41ec8553091609ec3d0858d0362490401180b70f861eec3d9865b244620ac013819d078e16da054c42f0782046c08580a9094210bc116821f0ca60ef418e83d9225e1332085c01d085e08b426d8af70ca60ef435992a52482194401183c704e2196437740af86fe042c057800901b9046e1f780a902360cf412c411b87de0cf4013802301de) (ReplayFast.packedGroup 6 0x1c32f400f800e197c09085931bf1002600180370002005c0038009045e04e2004c00d000e007c00b86d3098a38d2000c003006e003c00081f10486490400a800900260f8c00081ef03e61624011800d070a35d47584015800e00240008589004600542d88f04802b13e40f84013800e00240008589002616c47424013804600341178029098a387437e8dde8013001c0008d1900123a0c00685931c4100260008d1900460034009801500023464009800d0dfa00a43f38008802b164c7574013800e000468c8064801f004c007800a802700dc001800d0046000468c8013001600541ed8385003a125c6ef40158016005426283f4802b0efc59183dd1d19004e00081f1048607bc0f9875505e2002c68c80230076182c169869d003a004c1ed861f0d920efa009d2411bdd0006000875505d60afc07f40018002081c00a81ce80130efc11780528003002416c80230eaa0034019837d005a076c0f081f3040607ac10280010072059c0c181b50bfe0064011800d0036080401580128033001c00c813b1109006600c800720a609bc8228b23005d00e60d3850f0bbe1e92016c03306fa1d542fd844f00ba059c08381b509c2011c016800a8067002416c8023001a00e42fc85fb0c16113c0b381070636004c110803b0486002c01981ed03e600aa01cc1db03c207ac00086b08067010c1d780e90139004e003806d002600e400585d30402471c77b402b8dfa013c3ef822e801300ac1a7800900160144003800d0446008c13681cb023e00cc01e80411d0e04b470f4041800e04ec26d403d89b6130c26280c68067001c03680390782174c3fd8019006500e6003806d1be62214786400984464834015834f07261d5409a81cb001200ea016c01d003500ae011844f0479008e025812e802b088c90692c08027001c0368061077d00360098755058a08cc2fd81e10056088c07b82eb001a087a007c00706c1003618d8058800b002c0118034800700dc0168003000a0dc40338641001a01340008013002205ac70c8ea90aa606bc217800b0b9a17a400a4003806e00b4006800324a602aa001c037005a00340028039001e10848ab83c10b9a12f40014039806e00b4006800506e234042e689a90446001410e82431d9610848df865119361104342803d20ed00360068039000e001407886fd00823b8201cc007000a3b6a006c007000a0dc400690bd00150036320800c805b00dc016803880a30b1c0a5404d80a2019a016c037009a019c016801300a3047c363402d80a200b2029c3dd0015014601b804d00ce131400281f700521b1a026c1e90073001c0029092806f001c2c0803102a500ce00384211ced00be117800a805b08bc26e800a8053010c37b4021805e08a4010802906e203cc03f8fa8804300840148370804308a462a80d3005a008404180f303e6130c3ac816d0a6a1aec342861507ae1c3431d8076805f00b41148021005e003c62a81c703e60aac8d9837100f61734261875902da14d435d86850c2a0f5c386863b1dc500be1148021005e01fc754402f8452071c15591b306e2110c0788c55005e002c02f800b005a13143be81d51c5d00be03f81bf03ea0244094829908ca01f403c83e907ce01a40d0838f025500b6003802102ee1a8c35685cd06e20d54068843120e500861168021085e071c1de865103860bf40ff803725490086217822d00de00840788c9b19f50086048804308ca490412180a1014e015200ac1cd1fa1002e00386ed001600c4958400b805e0384003836b00160e4400a8423005a455c010402d80a6108c00a80330bd200b2019c05302ce00540198fe11fc61b047cb40338846014c16285e922ae070487c402d80a203ac7ee4021837e16140048e70802b01342118039098a034c029800b005e059c00a802d004238c473986c11ce100b6003842301610086003822502ce1d543048207024e049406c80330a5e008421b88e9005a29a201cc00b072200bc1cd803880a7001c005800501e242fc0a485cd0012004c3808fca809b002c1c8404b8bfa180c02282eb02c100be003836b001600bc1c840458eaa06e415f8080805f494c0c3802f001e3b2c2e7402f800e061c0228167005e1d543918fdd1fc23f8c11283290a721c3c7d5888719810116002800b01e200bc86092bd1cb100be003800b000a033c07890bf24a600bc7e5400b8016011400292b080730464766400b800e0dac002800b2562059c132400b8072001400585cd009603f47e5404b800e001437283ff2421002e005804b077e3a7c202404b800e00e41da84c509863f84009922d00961302005c00b009a081c4408328809b001426185cc80170014005901b000a1472005c6090dca1d541038881024e049474f8d1905d6002c06c80071f2e38c4103822500660f5c1c2404b803e00d201cc4e7000e0dac01c80050012061c00980451cb23b7c7e584c50baa014a022c2c70296002400086a3029e061c305816702b603ac3af87cf069e02240438641034500e61a18005008a012c72c8167003600e2025d15f0a66130c3f08019002e455c20d804d00960b84363404d806a0b8481b4045800e0daa014c6ad02ed006e003813d003600c472c8007027a018c00dc13d00360ec409e8e59003706fc02280290036013473480750b0a13141e08011018501d63aa8e730c1e))) (q (ReplayFast.packedGroup 3 0x16c0c74013800e381c1f18f82801f002c00883d700e2004c06483d1088246fc0074013800e37b41f18f028023001c005850d002245ec00780c9007d00460038e9d019245ec7bc400f800e01cc005c0350016001c00881b701921d540b382eb0172011407b81370bba17e407186bd04a60d9c15f81eb03b1002e005800d001e164c02d801702f6388a007c593001d002e005800d0b264b041219241001f005c6ef400b801a005c0658007031e01aa004c037000600040f78207001a002404280070016050c32f800b004e0e1478a4009806e000c00081ef040e0034004800f002613146fc8f230b620f8c8bd80568027) (q (ReplayFast.packedGroup 1 0x8400040038006001c0184003837e00060018001000a00dc00180010012001c005800d00220f5c0388013001e0124116842f002e387c74187511d0a) (ReplayFast.packedGroup 0 0x250006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36841 : (runProg 6 (evenMask 217) (s36841,get4 s36841 0) p36841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h54 h57 h68 h75 h85 h89 h98 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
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
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s36841 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7303 u75 75),(R u65 Z20 65)⟩,⟨Z1015,Z5257,Z1015,Z1015⟩,⟨Z1900,Z5858,Z1900,Z1900⟩,⟨(R u113 Z2516 113),(R Z6735 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z4512,Z7455,Z298⟩,⟨(R u96 Z1235 96),Z5414,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z6088,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2838 u115 115),(R Z6862 u68 68),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z507,Z4900,Z7795,Z507⟩,⟨(R u32 Z1426 32),Z5555,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R Z6268 u75 75),Z2232,Z2232⟩,⟨Z3041,Z7015,Z3041,Z3041⟩⟩,⟨⟨Z716,Z5104,Z716,Z716⟩,⟨(R u96 Z1606 96),Z5744,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z6448,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3229,Z7151,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3735,(R Z7326 u75 75),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5284,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 (R u34 Z1930 34) 54),Z5895,(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,⟨Z2666,(R Z6758 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R Z349 u67 67),Z4751,Z7533,(R Z349 u67 67)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5441,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z6897,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z590,Z4943,Z590,Z590⟩,⟨(R u21 Z1480 21),Z5584,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2269 112),Z6300,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3093,Z7046,Z3093,Z3093⟩⟩,⟨⟨Z748,Z5143,Z748,Z748⟩,⟨(R u96 Z1650 96),Z5770,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z6604,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7185 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3859,(R Z7375 u75 75),(R u65 Z231 65)⟩,⟨(R Z1147 u118 118),Z5318,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1977,(R Z5994 u68 68),Z1977,Z1977⟩,⟨(R u113 Z2724 113),(R Z6779 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z403,Z4782,Z7599,Z403⟩,⟨(R u89 Z1339 89),Z5478,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u34 Z2141 34),(R Z6172 u75 75),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6926 u75 75),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z648,Z5027,Z648,Z648⟩,⟨(R u32 Z1523 32),Z5648,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,Z6344,Z2308,Z2308⟩,⟨Z3144,(R Z7067 u75 75),Z3144,Z3144⟩⟩,⟨⟨Z894,Z5184,Z894,Z894⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),Z5794,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),Z6668,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,Z7208,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z282,Z3883,Z7398,Z282⟩,⟨(R Z1196 u85 85),Z5376,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2014,(R Z6038 u75 75),Z2014,Z2014⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6814 u68 68),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4857,Z7769,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R Z1381 u25 25),Z5504,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2187 u98 98),Z6220,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2997,Z6964,Z2997,Z2997⟩⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,⟨(R u32 Z1574 32),Z5707,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2330,Z6396,Z2330,Z2330⟩,⟨(R u54 Z3175 54),Z7098,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R Z934 u81 81),Z5220,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u34 Z1830 34),Z5828,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u112 Z2475 112),(R (R Z6715 u68 68) u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3462,Z7262,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7307 u75 75),(R u65 Z30 65)⟩,⟨Z1022,Z5261,Z1022,Z1022⟩,⟨Z1907,Z5863,Z1907,Z1907⟩,⟨(R u113 Z2552 113),(R Z6742 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u3 Z306 3),Z4676,Z7461,(R u3 Z306 3)⟩,⟨(R u96 Z1242 96),Z5420,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z6101,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2843 54),(R Z6867 u68 68),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z511,Z4910,Z7800,Z511⟩,⟨(R u96 Z1440 96),Z5562,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2239 u75 75),(R Z6280 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3049 u115 115),Z7020,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z723,Z5116,Z723,Z723⟩,⟨(R u32 Z1628 32),Z5748,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z6574,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3235,Z7156,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3759,(R Z7331 u75 75),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5291,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u54 (R u34 Z1936 34) 54),Z5942,(R u54 (R u34 Z1936 34) 54),(R u54 (R u34 Z1936 34) 54)⟩,⟨Z2670,(R Z6763 u68 68),Z2670,Z2670⟩⟩,⟨⟨Z354,Z4758,Z7538,Z354⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5458,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6142,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6904,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z614 u75 75),Z4969,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R Z1489 u25 25),Z5603,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2279 112),Z6316,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3104,Z7051,Z3104,Z3104⟩⟩,⟨⟨Z774,Z5147,Z774,Z774⟩,⟨(R u96 Z1654 96),Z5776,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z6616,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7189,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3863,(R Z7380 u75 75),Z247⟩,⟨(R u21 Z1161 21),Z5337,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1989,(R Z6002 u68 68),Z1989,Z1989⟩,⟨(R u54 Z2750 54),(R Z6792 u68 68),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z4802,Z7604,(R u89 (R u65 Z440 65) 89)⟩,⟨(R u89 Z1343 89),Z5486,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u34 Z2153 34),Z6178,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2984,(R Z6931 u75 75),Z2984,Z2984⟩⟩,⟨⟨Z653,Z5050,Z653,Z653⟩,⟨(R u32 Z1534 32),Z5668,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,Z6351,Z2312,Z2312⟩,⟨Z3151,Z7075,Z3151,Z3151⟩⟩,⟨⟨Z920,Z5189,Z920,Z920⟩,⟨(R u3 Z1783 3),Z5800,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2436 112),Z6691,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3433,Z7214,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z286,Z3984,Z7405,Z286⟩,⟨Z1201,Z5383,Z1201,Z1201⟩,⟨Z2019,Z6045,Z2019,Z2019⟩,⟨Z2816,(R Z6848 u68 68),Z2816,Z2816⟩⟩,⟨⟨Z491,Z4869,Z7774,Z491⟩,⟨Z1395,Z5514,Z1395,Z1395⟩,⟨Z2201,Z6232,Z2201,Z2201⟩,⟨Z3006,Z7001,Z3006,Z3006⟩⟩,⟨⟨Z679,Z5070,Z679,Z679⟩,⟨(R u32 Z1578 32),Z5720,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,Z6416,Z2336,Z2336⟩,⟨Z3191,Z7104,Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5227,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1852,Z5834,Z1852,Z1852⟩,⟨(R u112 Z2479 112),(R Z6722 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3514,Z7266,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3686,(R Z7314 u75 75),(R u65 Z67 65)⟩,⟨(R Z1036 u68 68),Z5265,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1918,Z5867,Z1918,Z1918⟩,⟨Z2645,(R Z6747 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u3 Z317 3),Z4720,Z7475,(R u3 Z317 3)⟩,⟨(R u89 Z1281 89),Z5427,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2064 112),(R Z6106 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2865,(R Z6878 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u3 Z520 3),Z4920,Z7820,(R u3 Z520 3)⟩,⟨(R u96 Z1450 96),Z5569,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),(R Z6290 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3055,Z7032,Z3055,Z3055⟩⟩,⟨⟨Z737,Z5128,Z737,Z737⟩,⟨(R u32 Z1642 32),Z5752,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z6586,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3252,(R Z7173 u75 75),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3763,(R Z7366 u75 75),(R u3 Z150 3)⟩,⟨(R u54 Z1114 54),Z5304,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1954,(R Z5958 u68 68),Z1954,Z1954⟩,⟨Z2674,(R (R Z6770 u68 68) u75 75),Z2674,Z2674⟩⟩,⟨⟨Z372,Z4763,Z7545,Z372⟩,⟨Z1327,Z5463,Z1327,Z1327⟩,⟨Z2115,Z6156,Z2115,Z2115⟩,⟨Z2946,Z6913,Z2946,Z2946⟩⟩,⟨⟨Z621,Z5001,Z621,Z621⟩,⟨(R u89 Z1504 89),Z5621,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2286 112),Z6324,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3115,(R Z7055 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5160,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5782,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z6630,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3333,Z7196,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z267,Z3875,(R Z7385 u75 75),Z267⟩,⟨Z1180,Z5363,Z1180,Z1180⟩,⟨Z1993,(R Z6016 u68 68),Z1993,Z1993⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z6799 u68 68),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4811,Z7614,(R u89 (R u65 Z452 65) 89)⟩,⟨Z1350,Z5494,Z1350,Z1350⟩,⟨Z2166,Z6201,Z2166,Z2166⟩,⟨Z2989,Z6940,Z2989,Z2989⟩⟩,⟨⟨Z660,Z5058,Z660,Z660⟩,⟨(R u96 Z1548 96),Z5678,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2316,Z6371,Z2316,Z2316⟩,⟨Z3155,Z7082,Z3155,Z3155⟩⟩,⟨⟨Z924,Z5203,Z924,Z924⟩,⟨(R (R Z1814 u67 67) u115 115),Z5807,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),Z6700,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3439,Z7221,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z290,Z4172,Z7414,Z290⟩,⟨(R u32 Z1210 32),Z5389,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2023,Z6052,Z2023,Z2023⟩,⟨Z2823,(R Z6853 u68 68),Z2823,Z2823⟩⟩,⟨⟨Z498,Z4878,Z7779,Z498⟩,⟨Z1404,Z5538,Z1404,Z1404⟩,⟨Z2209,(R Z6240 u75 75),Z2209,Z2209⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7006,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z695,Z5078,Z695,Z695⟩,⟨(R u32 Z1582 32),Z5727,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,Z6424,Z2341,Z2341⟩,⟨(R Z3208 u118 118),Z7139,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5234,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5845,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u112 Z2483 112),(R Z6727 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,Z7274,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3716,(R Z7319 u75 75),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u21 Z1044 21),Z5272,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1923,Z5871,Z1923,Z1923⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6751 u68 68),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z342,Z4743,Z7495,Z342⟩,⟨(R u89 Z1287 89),Z5434,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2071 112),Z6114,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,Z6884,Z2891,Z2891⟩⟩,⟨⟨Z531,Z4932,Z531,Z531⟩,⟨(R u96 Z1457 96),Z5580,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6295,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3075,Z7039,Z3075,Z3075⟩⟩,⟨⟨Z741,Z5139,Z741,Z741⟩,⟨(R u96 Z1646 96),Z5759,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z6596,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3261,(R Z7180 u75 75),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z161,Z3830,(R Z7370 u75 75),Z161⟩,⟨(R (R Z1143 u85 85) u118 118),Z5309,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z5968 u68 68) u75 75),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R Z2678 u115 115),(R (R Z6775 u68 68) u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z379,Z4773,Z7551,Z379⟩,⟨(R u89 Z1335 89),Z5473,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2134,Z6164,Z2134,Z2134⟩,⟨Z2965,(R Z6919 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5015,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R Z1516 u85 85),Z5628,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2303,Z6336,Z2303,Z2303⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7062 u75 75),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5167,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1723 34),Z5786,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2428 112),Z6648,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3341,Z7201,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z275,Z3879,(R Z7394 u75 75),Z275⟩,⟨Z1192,Z5371,Z1192,Z1192⟩,⟨Z2007,(R Z6028 u68 68),Z2007,Z2007⟩,⟨Z2796,(R Z6809 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z475,Z4848,Z7619,Z475⟩,⟨Z1360,Z5499,Z1360,Z1360⟩,⟨(R Z2183 u98 98),Z6208,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2993,Z6953,Z2993,Z2993⟩⟩,⟨⟨Z667,Z5062,Z667,Z667⟩,⟨(R u96 Z1558 96),Z5698,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,Z6386,Z2326,Z2326⟩,⟨(R u54 Z3163 54),Z7091,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R Z930 u81 81),Z5213,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u34 Z1820 34),Z5813,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u48 Z2471 48),Z6710,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,Z7257,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z294,Z4236,Z7420,Z294⟩,⟨(R u32 Z1219 32),Z5408,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z6074,Z2028,Z2028⟩,⟨Z2833,(R Z6857 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z503,Z4894,Z7784,Z503⟩,⟨(R u32 Z1419 32),Z5547,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,(R Z6258 u75 75),Z2218,Z2218⟩,⟨Z3031,Z7010,Z3031,Z3031⟩⟩,⟨⟨Z706,Z5097,Z706,Z706⟩,⟨(R u96 Z1602 96),Z5734,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,Z6436,Z2345,Z2345⟩,⟨Z3223,Z7145,Z3223,Z3223⟩⟩,⟨⟨Z999,Z5247,Z999,Z999⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5850,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2507 113),(R Z6731 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,(R Z7298 u75 75),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7304 u75 75),(R u65 Z21 65)⟩,⟨Z1016,Z5258,Z1016,Z1016⟩,⟨Z1901,Z5859,Z1901,Z1901⟩,⟨(R u113 Z2518 113),(R Z6739 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z299,Z4536,Z7457,Z299⟩,⟨(R u96 Z1236 96),Z5415,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z6092,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2839 u115 115),(R Z6863 u68 68),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z508,Z4901,Z7796,Z508⟩,⟨(R u32 Z1430 32),Z5557,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,(R Z6270 u75 75),Z2236,Z2236⟩,⟨Z3044,Z7016,Z3044,Z3044⟩⟩,⟨⟨Z719,Z5105,Z719,Z719⟩,⟨(R u96 Z1607 96),Z5745,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z6569,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3232,Z7152,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3739,(R Z7328 u75 75),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1095,Z5287,Z1095,Z1095⟩,⟨(R u34 Z1931 34),Z5922,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2667,(R Z6760 u68 68),Z2667,Z2667⟩⟩,⟨⟨(R Z351 u67 67),Z4753,Z7535,(R Z351 u67 67)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5445,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2084,Z6136,Z2084,Z2084⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6898,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z591,Z4945,Z591,Z591⟩,⟨(R u21 Z1481 21),Z5585,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2273 112),Z6313,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3100,Z7047,Z3100,Z3100⟩⟩,⟨⟨Z749,Z5144,Z749,Z749⟩,⟨(R u96 Z1651 96),Z5771,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),Z6606,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7186 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R Z7376 u75 75),(R u65 Z233 65)⟩,⟨Z1148,Z5323,Z1148,Z1148⟩,⟨Z1978,(R Z5996 u68 68),Z1978,Z1978⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6780 u68 68),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨(R Z404 u68 68),Z4783,Z7601,(R Z404 u68 68)⟩,⟨(R u89 Z1340 89),Z5479,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u34 Z2144 34),Z6174,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2978,(R Z6928 u75 75),Z2978,Z2978⟩⟩,⟨⟨Z650,Z5028,Z650,Z650⟩,⟨(R u32 Z1531 32),Z5649,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2309,Z6346,Z2309,Z2309⟩,⟨Z3145,Z7068,Z3145,Z3145⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5185,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1765,Z5797,Z1765,Z1765⟩,⟨(R u112 Z2433 112),Z6670,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,Z7209,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z283,Z3884,Z7402,Z283⟩,⟨(R Z1197 u85 85),Z5378,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2015,(R Z6040 u75 75),Z2015,Z2015⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6815 u68 68),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4858,Z7770,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R Z1383 u25 25),Z5505,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2188 u98 98),Z6222,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2998,Z6965,Z2998,Z2998⟩⟩,⟨⟨Z676,Z5067,Z676,Z676⟩,⟨(R u32 Z1575 32),Z5712,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2332,Z6398,Z2332,Z2332⟩,⟨(R u54 Z3176 54),Z7099,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z936,Z5221,Z936,Z936⟩,⟨(R u34 Z1834 34),Z5831,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u112 Z2476 112),(R Z6716 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3465,Z7263,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7311 u75 75),(R u65 Z32 65)⟩,⟨Z1024,Z5262,Z1024,Z1024⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨(R u113 Z2557 113),(R Z6744 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z4684,Z7462,Z308⟩,⟨(R u96 Z1244 96),Z5422,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z6102,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u54 Z2844 54),(R Z6870 u68 68),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u3 Z517 3),Z4911,Z7801,(R u3 Z517 3)⟩,⟨(R u96 Z1444 96),Z5563,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2240 u75 75),(R Z6282 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3051 u115 115),Z7021,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z724,Z5118,Z724,Z724⟩,⟨(R u32 Z1629 32),Z5749,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z6576,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3236,Z7160,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3760,(R Z7362 u75 75),(R u3 Z146 3)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5293,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u34 Z1937 34),Z5951,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2671,(R (R Z6764 u68 68) u75 75),Z2671,Z2671⟩⟩,⟨⟨Z356,Z4759,Z7539,Z356⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6144,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2936 113),Z6908,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4981,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u89 Z1498 89),Z5604,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2280 112),Z6318,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3105,Z7052,Z3105,Z3105⟩⟩,⟨⟨(R Z775 u75 75),Z5152,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1655 96),Z5779,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z6620,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7193,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z261,Z3864,(R Z7381 u75 75),Z261⟩,⟨(R u21 Z1163 21),Z5353,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1990,(R Z6004 u68 68),Z1990,Z1990⟩,⟨(R u54 Z2754 54),(R Z6793 u68 68),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R u65 Z441 65),Z4804,Z7605,(R u65 Z441 65)⟩,⟨Z1347,Z5487,Z1347,Z1347⟩,⟨(R u34 Z2156 34),Z6182,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2985,Z6933,Z2985,Z2985⟩⟩,⟨⟨Z654,Z5053,Z654,Z654⟩,⟨(R u32 Z1535 32),Z5669,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,Z6352,Z2313,Z2313⟩,⟨Z3152,Z7076,Z3152,Z3152⟩⟩,⟨⟨Z921,Z5192,Z921,Z921⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5801,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),Z6692,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3434,Z7218,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z287,Z4032,Z7407,Z287⟩,⟨(R u32 Z1203 32),Z5386,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2020,Z6046,Z2020,Z2020⟩,⟨Z2817,(R Z6849 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z492,Z4871,Z7775,Z492⟩,⟨(R u89 Z1397 89),Z5519,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2203,(R Z6234 u75 75),Z2203,Z2203⟩,⟨Z3009,Z7002,Z3009,Z3009⟩⟩,⟨⟨Z680,Z5071,Z680,Z680⟩,⟨(R u32 Z1579 32),Z5721,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6418,Z2338,Z2338⟩,⟨Z3203,Z7106,Z3203,Z3203⟩⟩,⟨⟨Z967,Z5230,Z967,Z967⟩,⟨(R Z1865 u98 98),Z5835,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2480 112),(R Z6723 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3515,Z7268,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3688,(R Z7316 u75 75),(R u65 Z69 65)⟩,⟨Z1037,Z5266,Z1037,Z1037⟩,⟨Z1919,Z5868,Z1919,Z1919⟩,⟨Z2646,(R (R Z6748 u68 68) u75 75),Z2646,Z2646⟩⟩,⟨⟨Z320,Z4732,Z7476,Z320⟩,⟨(R u89 Z1283 89),Z5428,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2065 112),(R Z6108 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2873,(R Z6879 u68 68),Z2873,Z2873⟩⟩,⟨⟨Z522,Z4926,Z7822,Z522⟩,⟨(R u96 Z1451 96),Z5570,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R Z6292 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3056,Z7035,Z3056,Z3056⟩⟩,⟨⟨Z738,Z5133,Z738,Z738⟩,⟨(R u96 Z1643 96),Z5755,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z6588,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3258,(R Z7174 u75 75),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z158,Z3764,(R Z7367 u75 75),Z158⟩,⟨Z1133,Z5305,Z1133,Z1133⟩,⟨Z1959,(R Z5962 u68 68),Z1959,Z1959⟩,⟨(R Z2675 u115 115),(R (R Z6771 u68 68) u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z375,Z4766,Z7546,Z375⟩,⟨(R Z1329 u25 25),Z5464,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2130,Z6158,Z2130,Z2130⟩,⟨Z2958,Z6914,Z2958,Z2958⟩⟩,⟨⟨Z622,Z5002,Z622,Z622⟩,⟨(R u89 Z1505 89),Z5622,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2295,Z6326,Z2295,Z2295⟩,⟨Z3121,(R Z7059 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5161,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5783,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),Z6632,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3335,Z7198,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3876,(R Z7386 u75 75),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1181,Z5368,Z1181,Z1181⟩,⟨Z1996,(R Z6020 u68 68),Z1996,Z1996⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z6802 u68 68),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z459,Z4812,Z7615,Z459⟩,⟨Z1351,Z5495,Z1351,Z1351⟩,⟨Z2168,Z6202,Z2168,Z2168⟩,⟨Z2990,Z6950,Z2990,Z2990⟩⟩,⟨⟨Z664,Z5059,Z664,Z664⟩,⟨(R u96 Z1549 96),Z5679,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2317,Z6372,Z2317,Z2317⟩,⟨Z3156,Z7086,Z3156,Z3156⟩⟩,⟨⟨Z926,Z5208,Z926,Z926⟩,⟨(R (R Z1815 u67 67) u115 115),Z5809,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z6704,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,Z7223,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z291,Z4200,Z7416,Z291⟩,⟨(R u32 Z1212 32),Z5401,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2024,Z6066,Z2024,Z2024⟩,⟨Z2827,(R Z6854 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z500,Z4879,Z7780,Z500⟩,⟨(R Z1411 u75 75),Z5540,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2212,(R Z6242 u75 75),Z2212,Z2212⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7007,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z697,Z5083,Z697,Z697⟩,⟨(R u96 Z1599 96),Z5728,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,Z6428,Z2342,Z2342⟩,⟨(R Z3210 u118 118),Z7142,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z989,Z5236,Z989,Z989⟩,⟨Z1871,Z5847,Z1871,Z1871⟩,⟨(R u112 Z2484 112),(R Z6728 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3572,Z7280,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3719,(R Z7323 u75 75),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5280,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6755 u68 68),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z346,Z4744,Z7497,Z346⟩,⟨(R u89 Z1290 89),Z5436,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u112 Z2073 112),Z6116,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2892 u118 118),Z6892,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z567,Z4933,Z567,Z567⟩,⟨Z1466,Z5581,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z6296,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3077,Z7040,Z3077,Z3077⟩⟩,⟨⟨Z743,Z5140,Z743,Z743⟩,⟨(R u96 Z1647 96),Z5764,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z6598,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3262,(R Z7181 u75 75),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3831,(R Z7371 u75 75),(R u65 Z221 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5310,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),(R Z5970 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2679 u115 115),(R (R Z6776 u68 68) u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z382,Z4774,Z7553,Z382⟩,⟨(R u89 Z1336 89),Z5474,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2135,Z6166,Z2135,Z2135⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6923 u75 75),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5016,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1520 32),Z5634,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,Z6338,Z2305,Z2305⟩,⟨Z3133,(R Z7064 u75 75),Z3133,Z3133⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5173,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z5787,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2429 112),Z6652,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3392,Z7202,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z276,Z3880,(R Z7395 u75 75),Z276⟩,⟨Z1193,Z5372,Z1193,Z1193⟩,⟨Z2009,Z6030,Z2009,Z2009⟩,⟨Z2797,(R Z6810 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z478,Z4850,Z7620,Z478⟩,⟨Z1369,Z5501,Z1369,Z1369⟩,⟨(R Z2184 u98 98),Z6210,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2994,Z6955,Z2994,Z2994⟩⟩,⟨⟨Z668,Z5063,Z668,Z668⟩,⟨(R u96 Z1559 96),Z5702,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z6388,Z2327,Z2327⟩,⟨Z3165,Z7092,Z3165,Z3165⟩⟩,⟨⟨(R Z931 u81 81),Z5214,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 Z1821 34),Z5814,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2472 112),Z6712,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3456,Z7258,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z295,Z4240,Z7421,Z295⟩,⟨(R u32 Z1221 32),Z5410,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z6076,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2834 u115 115),(R Z6859 u68 68),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z504,Z4896,Z7785,Z504⟩,⟨(R u32 Z1420 32),Z5548,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,(R Z6260 u75 75),Z2223,Z2223⟩,⟨Z3032,Z7012,Z3032,Z3032⟩⟩,⟨⟨Z707,Z5100,Z707,Z707⟩,⟨(R u96 Z1603 96),Z5738,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2346,Z6440,Z2346,Z2346⟩,⟨Z3225,Z7146,Z3225,Z3225⟩⟩,⟨⟨Z1002,Z5248,Z1002,Z1002⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5852,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2508 113),(R (R Z6732 u68 68) u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,(R Z7299 u75 75),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7305 u75 75),(R u65 Z23 65)⟩,⟨Z1017,Z5259,Z1017,Z1017⟩,⟨Z1905,Z5860,Z1905,Z1905⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6740 u68 68),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z300,Z4620,Z7458,Z300⟩,⟨(R u96 Z1238 96),Z5416,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z6096,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,(R Z6865 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z509,Z4903,Z7797,Z509⟩,⟨(R u32 Z1431 32),Z5558,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2237 u75 75),(R Z6272 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3046 u115 115),Z7018,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z720,Z5110,Z720,Z720⟩,⟨(R u96 Z1608 96),Z5746,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z6571,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3233,Z7154,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3741,(R Z7329 u75 75),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5288,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u54 Z1932 54),Z5930,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2668,(R Z6761 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R Z352 u67 67),Z4755,Z7536,(R Z352 u67 67)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5453,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6138,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2930 113),Z6900,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z4957,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1482,Z5586,Z1482,Z1482⟩,⟨(R u112 Z2274 112),Z6314,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3101,Z7049,Z3101,Z3101⟩⟩,⟨⟨Z765,Z5145,Z765,Z765⟩,⟨(R u96 Z1652 96),Z5772,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z6608,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7187 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3861,(R Z7377 u75 75),(R u65 Z238 65)⟩,⟨(R u21 Z1152 21),Z5330,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1980,(R Z5998 u68 68),Z1980,Z1980⟩,⟨(R u54 Z2748 54),(R Z6784 u68 68),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R Z405 u68 68),Z4792,Z7602,(R Z405 u68 68)⟩,⟨(R u89 Z1341 89),Z5480,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u34 Z2145 34),Z6176,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2979,(R Z6929 u75 75),Z2979,Z2979⟩⟩,⟨⟨Z651,Z5030,Z651,Z651⟩,⟨(R u32 Z1532 32),Z5652,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,Z6348,Z2310,Z2310⟩,⟨Z3146,Z7069,Z3146,Z3146⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5186,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1770,Z5798,Z1770,Z1770⟩,⟨(R u112 Z2434 112),Z6672,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,Z7211,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z284,Z3885,Z7403,Z284⟩,⟨(R Z1198 u85 85),Z5380,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2016,Z6042,Z2016,Z2016⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6816 u68 68),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z488,Z4860,Z7772,Z488⟩,⟨(R u89 Z1388 89),Z5506,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨Z2999,Z6967,Z2999,Z2999⟩⟩,⟨⟨Z677,Z5068,Z677,Z677⟩,⟨(R u32 Z1576 32),Z5713,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2333,Z6400,Z2333,Z2333⟩,⟨Z3181,Z7100,Z3181,Z3181⟩⟩,⟨⟨Z941,Z5224,Z941,Z941⟩,⟨Z1843,Z5832,Z1843,Z1843⟩,⟨(R u112 Z2477 112),(R Z6717 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3510,Z7264,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3658,(R Z7312 u75 75),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1028,Z5263,Z1028,Z1028⟩,⟨Z1912,Z5865,Z1912,Z1912⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z6745 u68 68),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩⟩,⟨⟨Z309,Z4692,Z7470,Z309⟩,⟨(R u96 Z1245 96),Z5423,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),Z6103,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u54 Z2852 54),(R Z6872 u68 68),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z518,Z4916,Z7817,Z518⟩,⟨(R u96 Z1445 96),Z5564,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2241 u75 75),(R Z6284 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3052,Z7024,Z3052,Z3052⟩⟩,⟨⟨Z735,Z5122,Z735,Z735⟩,⟨(R u32 Z1631 32),Z5750,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2361 48),Z6578,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3248,Z7167,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3761,(R Z7363 u75 75),(R u3 Z147 3)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5298,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u54 (R u34 Z1941 34) 54),(R Z5954 u68 68),(R u54 (R u34 Z1941 34) 54),(R u54 (R u34 Z1941 34) 54)⟩,⟨Z2672,(R (R Z6765 u68 68) u75 75),Z2672,Z2672⟩⟩,⟨⟨Z357,Z4760,Z7542,Z357⟩,⟨Z1325,Z5460,Z1325,Z1325⟩,⟨Z2110,Z6148,Z2110,Z2110⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6910,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z617 u68 68),Z4982,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u89 Z1499 89),Z5608,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2281 112),Z6320,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3108,(R Z7053 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z777,Z5158,Z777,Z777⟩,⟨(R u96 Z1656 96),Z5780,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z6624,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7194,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z262,Z3873,(R Z7382 u75 75),Z262⟩,⟨(R u21 Z1164 21),Z5359,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1991,(R Z6008 u68 68),Z1991,Z1991⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z6797 u68 68),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4807,Z7606,(R u89 (R u65 Z449 65) 89)⟩,⟨Z1348,Z5491,Z1348,Z1348⟩,⟨Z2159,Z6184,Z2159,Z2159⟩,⟨Z2987,Z6937,Z2987,Z2987⟩⟩,⟨⟨Z656,Z5056,Z656,Z656⟩,⟨(R u96 Z1546 96),Z5670,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,Z6365,Z2314,Z2314⟩,⟨Z3153,Z7078,Z3153,Z3153⟩⟩,⟨⟨Z922,Z5197,Z922,Z922⟩,⟨Z1796,Z5803,Z1796,Z1796⟩,⟨(R u48 Z2457 48),Z6696,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z7219,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z288,Z4124,Z7408,Z288⟩,⟨(R u32 Z1206 32),Z5387,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,Z6048,Z2021,Z2021⟩,⟨Z2821,(R Z6850 u68 68),Z2821,Z2821⟩⟩,⟨⟨Z495,Z4874,Z7776,Z495⟩,⟨(R u89 Z1399 89),Z5534,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2204,(R Z6236 u75 75),Z2204,Z2204⟩,⟨Z3018,Z7003,Z3018,Z3018⟩⟩,⟨⟨Z692,Z5072,Z692,Z692⟩,⟨(R u32 Z1580 32),Z5723,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z6420,Z2339,Z2339⟩,⟨(R Z3205 u118 118),Z7137,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5231,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5836,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u112 Z2481 112),(R Z6724 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3536,Z7269,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3708,(R Z7317 u75 75),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1040 u68 68),Z5267,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1920,Z5869,Z1920,Z1920⟩,⟨Z2647,(R Z6749 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z330,Z4736,Z7492,Z330⟩,⟨(R u89 Z1284 89),Z5429,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2067 112),Z6110,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2887 u118 118),(R Z6882 u68 68),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u3 Z529 3),Z4927,Z7851,(R u3 Z529 3)⟩,⟨(R u96 Z1452 96),Z5577,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6293,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3060,(R Z7037 u75 75),Z3060,Z3060⟩⟩,⟨⟨Z739,Z5137,Z739,Z739⟩,⟨(R u96 Z1644 96),Z5757,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z6592,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3259,(R Z7175 u75 75),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z159,Z3827,(R Z7368 u75 75),Z159⟩,⟨Z1138,Z5306,Z1138,Z1138⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z5964 u68 68),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R Z2676 u115 115),(R (R Z6772 u68 68) u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z377,Z4767,Z7548,Z377⟩,⟨(R Z1330 u25 25),Z5467,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2131,Z6160,Z2131,Z2131⟩,⟨Z2959,Z6916,Z2959,Z2959⟩⟩,⟨⟨Z628,Z5007,Z628,Z628⟩,⟨Z1508,Z5623,Z1508,Z1508⟩,⟨Z2300,Z6328,Z2300,Z2300⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7060 u75 75),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5163,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5784,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),Z6640,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3337,Z7199,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3877,(R Z7387 u75 75),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1184,Z5369,Z1184,Z1184⟩,⟨Z2002,(R Z6024 u68 68),Z2002,Z2002⟩,⟨Z2787,(R Z6804 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z471,Z4816,Z7616,Z471⟩,⟨Z1353,Z5496,Z1353,Z1353⟩,⟨Z2169,Z6203,Z2169,Z2169⟩,⟨Z2991,Z6951,Z2991,Z2991⟩⟩,⟨⟨Z665,Z5060,Z665,Z665⟩,⟨(R u96 Z1556 96),Z5692,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2318,Z6376,Z2318,Z2318⟩,⟨Z3157,Z7087,Z3157,Z3157⟩⟩,⟨⟨Z927,Z5211,Z927,Z927⟩,⟨(R (R Z1817 u67 67) u115 115),Z5811,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z6706,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3452,Z7224,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z292,Z4212,Z7417,Z292⟩,⟨(R u32 Z1215 32),Z5404,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z6070,Z2025,Z2025⟩,⟨Z2828,(R Z6855 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z501,Z4887,Z7781,Z501⟩,⟨Z1413,Z5541,Z1413,Z1413⟩,⟨Z2214,(R Z6243 u75 75),Z2214,Z2214⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7008,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z702,Z5091,Z702,Z702⟩,⟨(R u96 Z1600 96),Z5731,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,Z6433,Z2343,Z2343⟩,⟨Z3211,Z7143,Z3211,Z3211⟩⟩,⟨⟨Z992,Z5242,Z992,Z992⟩,⟨Z1873,Z5848,Z1873,Z1873⟩,⟨(R u112 Z2485 112),(R Z6729 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3589,(R Z7293 u75 75),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3724,(R Z7324 u75 75),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5281,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u34 Z1925 34),Z5883,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6756 u68 68),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z347 u67 67),Z4745,Z7531,(R Z347 u67 67)⟩,⟨(R u89 Z1292 89),Z5439,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2074 112),Z6118,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2921 113),Z6894,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z581,Z4935,Z581,Z581⟩,⟨(R u21 Z1474 21),Z5582,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2260 48),Z6297,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3078,Z7044,Z3078,Z3078⟩⟩,⟨⟨Z745,Z5141,Z745,Z745⟩,⟨(R u96 Z1648 96),Z5767,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z6600,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R Z7182 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3832,(R Z7373 u75 75),(R u65 Z225 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5312,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z5978 u68 68),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2718 113),(R (R Z6777 u68 68) u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z383,Z4779,Z7561,Z383⟩,⟨(R u89 Z1337 89),Z5476,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2136,Z6168,Z2136,Z2136⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6924 u75 75),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z645,Z5022,Z645,Z645⟩,⟨(R u32 Z1521 32),Z5643,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,Z6340,Z2306,Z2306⟩,⟨Z3140,(R Z7065 u75 75),Z3140,Z3140⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5178,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),Z5788,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2430 112),Z6660,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,Z7206,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z277,Z3881,(R Z7396 u75 75),Z277⟩,⟨Z1194,Z5373,Z1194,Z1194⟩,⟨Z2010,Z6032,Z2010,Z2010⟩,⟨Z2807,(R Z6811 u68 68),Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4851,Z7627,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1370,Z5502,Z1370,Z1370⟩,⟨Z2185,Z6212,Z2185,Z2185⟩,⟨Z2995,Z6956,Z2995,Z2995⟩⟩,⟨⟨Z669,Z5064,Z669,Z669⟩,⟨(R u96 Z1560 96),Z5704,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,Z6389,Z2328,Z2328⟩,⟨(R u54 Z3166 54),Z7093,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R Z932 u81 81),Z5217,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u34 Z1822 34),Z5815,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2473 112),(R Z6713 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3458,Z7259,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z296,Z4248,Z7453,Z296⟩,⟨(R u96 Z1229 96),Z5411,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6078,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2835 u115 115),(R Z6860 u68 68),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z505,Z4897,Z7786,Z505⟩,⟨(R u32 Z1424 32),Z5550,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,(R Z6262 u75 75),Z2226,Z2226⟩,⟨Z3035,Z7013,Z3035,Z3035⟩⟩,⟨⟨Z714,Z5101,Z714,Z714⟩,⟨(R u96 Z1604 96),Z5739,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2347,Z6444,Z2347,Z2347⟩,⟨Z3226,Z7149,Z3226,Z3226⟩⟩,⟨⟨Z1005,Z5253,Z1005,Z1005⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5853,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2509 113),(R Z6733 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,(R Z7300 u75 75),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7306 u75 75),(R u65 Z28 65)⟩,⟨Z1019,Z5260,Z1019,Z1019⟩,⟨Z1906,Z5862,Z1906,Z1906⟩,⟨(R u113 Z2550 113),(R Z6741 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u3 Z305 3),Z4664,Z7460,(R u3 Z305 3)⟩,⟨(R u96 Z1241 96),Z5417,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z6100,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u54 Z2841 54),(R Z6866 u68 68),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z510,Z4904,Z7799,Z510⟩,⟨(R u32 Z1432 32),Z5561,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2238 u75 75),(R Z6278 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3047 u115 115),Z7019,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z721,Z5111,Z721,Z721⟩,⟨(R u32 Z1627 32),Z5747,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z6572,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3234,Z7155,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3758,(R Z7330 u75 75),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u21 Z1101 21),Z5290,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u54 Z1934 54),Z5938,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2669,(R Z6762 u68 68),Z2669,Z2669⟩⟩,⟨⟨Z353,Z4757,Z7537,Z353⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5455,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6140,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2933 113),(R Z6901 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z4964,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u21 Z1486 21),Z5597,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2275 112),Z6315,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3103,Z7050,Z3103,Z3103⟩⟩,⟨⟨(R Z773 u75 75),Z5146,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1653 96),Z5775,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),Z6614,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7188,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3862,(R Z7379 u75 75),(R Z244 u85 85)⟩,⟨(R u21 Z1160 21),Z5336,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1981,(R Z6000 u68 68),Z1981,Z1981⟩,⟨(R u54 Z2749 54),(R Z6785 u68 68),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R u65 Z437 65),Z4795,Z7603,(R u65 Z437 65)⟩,⟨(R u89 Z1342 89),Z5484,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2146,Z6177,Z2146,Z2146⟩,⟨Z2983,(R Z6930 u75 75),Z2983,Z2983⟩⟩,⟨⟨Z652,Z5040,Z652,Z652⟩,⟨(R u32 Z1533 32),Z5658,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2311,Z6349,Z2311,Z2311⟩,⟨Z3147,Z7073,Z3147,Z3147⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5188,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u3 Z1774 3),Z5799,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2435 112),Z6689,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3432,Z7212,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z285,Z3886,Z7404,Z285⟩,⟨(R Z1200 u85 85),Z5381,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2018,Z6044,Z2018,Z2018⟩,⟨Z2815,(R Z6817 u68 68),Z2815,Z2815⟩⟩,⟨⟨Z489,Z4861,Z7773,Z489⟩,⟨(R u89 Z1390 89),Z5508,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2193,Z6228,Z2193,Z2193⟩,⟨Z3005,Z6968,Z3005,Z3005⟩⟩,⟨⟨Z678,Z5069,Z678,Z678⟩,⟨(R u32 Z1577 32),Z5714,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2335,Z6414,Z2335,Z2335⟩,⟨Z3190,Z7103,Z3190,Z3190⟩⟩,⟨⟨(R u3 Z942 3),Z5225,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1850,Z5833,Z1850,Z1850⟩,⟨(R u112 Z2478 112),(R Z6718 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3512,Z7265,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3680,(R Z7313 u75 75),(R u65 Z66 65)⟩,⟨Z1030,Z5264,Z1030,Z1030⟩,⟨Z1917,Z5866,Z1917,Z1917⟩,⟨Z2628,(R Z6746 u68 68),Z2628,Z2628⟩⟩,⟨⟨Z310,Z4716,Z7471,Z310⟩,⟨(R u96 Z1247 96),Z5426,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),Z6104,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u54 Z2853 54),(R Z6873 u68 68),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z519,Z4919,Z7819,Z519⟩,⟨(R u96 Z1446 96),Z5565,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z6288 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3054,Z7026,Z3054,Z3054⟩⟩,⟨⟨Z736,Z5127,Z736,Z736⟩,⟨(R u32 Z1636 32),Z5751,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z6580,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3251,Z7170,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3762,(R Z7364 u75 75),(R u3 Z148 3)⟩,⟨(R u54 Z1113 54),Z5303,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 (R u34 Z1943 34) 54),(R Z5956 u68 68),(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨Z2673,(R (R Z6766 u68 68) u75 75),Z2673,Z2673⟩⟩,⟨⟨Z366,Z4761,Z7544,Z366⟩,⟨Z1326,Z5462,Z1326,Z1326⟩,⟨Z2113,Z6154,Z2113,Z2113⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6911,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z618,Z4992,Z618,Z618⟩,⟨Z1502,Z5618,Z1502,Z1502⟩,⟨(R u112 Z2285 112),Z6322,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3109,(R Z7054 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5159,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z5781,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6628,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3331,Z7195,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z263,Z3874,(R Z7384 u75 75),Z263⟩,⟨Z1173,Z5360,Z1173,Z1173⟩,⟨Z1992,(R Z6014 u68 68),Z1992,Z1992⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z6798 u68 68),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u65 Z450 65),Z4808,Z7612,(R u65 Z450 65)⟩,⟨Z1349,Z5492,Z1349,Z1349⟩,⟨Z2165,Z6198,Z2165,Z2165⟩,⟨Z2988,Z6939,Z2988,Z2988⟩⟩,⟨⟨Z657,Z5057,Z657,Z657⟩,⟨(R u96 Z1547 96),Z5671,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,Z6368,Z2315,Z2315⟩,⟨Z3154,Z7079,Z3154,Z3154⟩⟩,⟨⟨Z923,Z5198,Z923,Z923⟩,⟨(R Z1812 u115 115),Z5805,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2458 48),Z6698,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,Z7220,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z289,Z4148,Z7410,Z289⟩,⟨(R u32 Z1209 32),Z5388,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z6050,Z2022,Z2022⟩,⟨Z2822,(R Z6852 u68 68),Z2822,Z2822⟩⟩,⟨⟨Z496,Z4875,Z7778,Z496⟩,⟨(R u89 Z1401 89),Z5537,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2205,(R Z6238 u75 75),Z2205,Z2205⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7005,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z694,Z5077,Z694,Z694⟩,⟨(R u32 Z1581 32),Z5724,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,Z6422,Z2340,Z2340⟩,⟨(R Z3206 u118 118),Z7138,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5233,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1869 u68 68),Z5837,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2482 112),(R Z6725 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,Z7272,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3710,(R Z7318 u75 75),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1041 u68 68),Z5269,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1922,Z5870,Z1922,Z1922⟩,⟨Z2648,(R Z6750 u68 68),Z2648,Z2648⟩⟩,⟨⟨Z336,Z4741,Z7494,Z336⟩,⟨(R u89 Z1286 89),Z5430,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2070 112),Z6112,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2890 u118 118),(R Z6883 u68 68),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u3 Z530 3),Z4931,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1456 96),Z5579,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6294,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3061,Z7038,Z3061,Z3061⟩⟩,⟨⟨Z740,Z5138,Z740,Z740⟩,⟨(R u96 Z1645 96),Z5758,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z6594,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,(R Z7179 u75 75),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z160,Z3829,(R Z7369 u75 75),Z160⟩,⟨(R Z1142 u85 85),Z5308,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1972 u98 98),(R (R Z5966 u68 68) u75 75),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2677 u115 115),(R (R Z6773 u68 68) u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z378,Z4769,Z7550,Z378⟩,⟨Z1333,Z5472,Z1333,Z1333⟩,⟨Z2133,Z6162,Z2133,Z2133⟩,⟨Z2962,(R Z6918 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z634,Z5014,Z634,Z634⟩,⟨(R u89 Z1511 89),Z5624,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2301,Z6334,Z2301,Z2301⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7061 u75 75),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5164,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5785,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2427 u175 175),Z6644,(R Z2427 u175 175),(R Z2427 u175 175)⟩,⟨Z3339,Z7200,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3878,(R Z7392 u75 75),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1191,Z5370,Z1191,Z1191⟩,⟨Z2004,(R Z6026 u68 68),Z2004,Z2004⟩,⟨Z2795,(R Z6805 u68 68),Z2795,Z2795⟩⟩,⟨⟨Z472,Z4829,Z7617,Z472⟩,⟨Z1359,Z5497,Z1359,Z1359⟩,⟨Z2172,Z6204,Z2172,Z2172⟩,⟨Z2992,Z6952,Z2992,Z2992⟩⟩,⟨⟨Z666,Z5061,Z666,Z666⟩,⟨(R u96 Z1557 96),Z5694,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2319,Z6380,Z2319,Z2319⟩,⟨Z3158,Z7088,Z3158,Z3158⟩⟩,⟨⟨Z929,Z5212,Z929,Z929⟩,⟨Z1818,Z5812,Z1818,Z1818⟩,⟨(R u48 Z2467 48),Z6708,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3454,Z7226,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z293,Z4224,Z7419,Z293⟩,⟨(R u32 Z1218 32),Z5405,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,Z6072,Z2027,Z2027⟩,⟨Z2829,(R Z6856 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z502,Z4889,Z7783,Z502⟩,⟨(R u32 Z1414 32),Z5543,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2217,(R Z6244 u75 75),Z2217,Z2217⟩,⟨Z3028,Z7009,Z3028,Z3028⟩⟩,⟨⟨Z703,Z5093,Z703,Z703⟩,⟨(R u96 Z1601 96),Z5733,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,Z6434,Z2344,Z2344⟩,⟨Z3222,Z7144,Z3222,Z3222⟩⟩,⟨⟨Z993,Z5243,Z993,Z993⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5849,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),(R Z6730 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3591,(R Z7294 u75 75),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3733,(R Z7325 u75 75),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5283,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1927 54),Z5887,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6757 u68 68),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z348 u67 67),Z4749,Z7532,(R Z348 u67 67)⟩,⟨(R u89 Z1296 89),Z5440,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u112 Z2076 112),Z6120,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2924 113),Z6895,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z588,Z4942,Z588,Z588⟩,⟨Z1476,Z5583,Z1476,Z1476⟩,⟨(R u48 Z2261 48),Z6298,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3080,Z7045,Z3080,Z3080⟩⟩,⟨⟨Z747,Z5142,Z747,Z747⟩,⟨(R u96 Z1649 96),Z5768,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z6602,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7184 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3858,(R Z7374 u75 75),(R u65 Z227 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5313,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z5980 u68 68),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2719 113),(R (R Z6778 u68 68) u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z389,Z4780,Z7598,Z389⟩,⟨(R u89 Z1338 89),Z5477,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u34 Z2138 34),(R Z6170 u75 75),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6925 u75 75),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z647,Z5025,Z647,Z647⟩,⟨(R u32 Z1522 32),Z5647,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2307,Z6342,Z2307,Z2307⟩,⟨Z3141,(R Z7066 u75 75),Z3141,Z3141⟩⟩,⟨⟨Z883,Z5183,Z883,Z883⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),Z5792,(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),Z6664,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,Z7207,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z281,Z3882,(R Z7397 u75 75),Z281⟩,⟨(R Z1195 u85 85),Z5375,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2013,Z6036,Z2013,Z2013⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z6812 u68 68),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4854,Z7628,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1378,Z5503,Z1378,Z1378⟩,⟨(R Z2186 u98 98),Z6218,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2996,Z6962,Z2996,Z2996⟩⟩,⟨⟨Z670,Z5065,Z670,Z670⟩,⟨(R u32 Z1573 32),Z5706,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,Z6392,Z2329,Z2329⟩,⟨(R u54 Z3167 54),Z7094,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R Z933 u81 81),Z5219,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1828,Z5816,Z1828,Z1828⟩,⟨(R u112 Z2474 112),(R Z6714 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,Z7261,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z297,Z4336,Z7454,Z297⟩,⟨(R u96 Z1232 96),Z5413,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z6080,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2836 u115 115),(R Z6861 u68 68),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z506,Z4899,Z7791,Z506⟩,⟨(R u32 Z1425 32),Z5551,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,(R Z6264 u75 75),Z2229,Z2229⟩,⟨Z3037,Z7014,Z3037,Z3037⟩⟩,⟨⟨Z715,Z5103,Z715,Z715⟩,⟨(R u96 Z1605 96),Z5743,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z6446,Z2348,Z2348⟩,⟨Z3228,Z7150,Z3228,Z3228⟩⟩,⟨⟨Z1014,Z5256,Z1014,Z1014⟩,⟨Z1899,Z5857,Z1899,Z1899⟩,⟨(R u113 Z2515 113),(R Z6734 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R Z7301 u75 75),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36841 ok36841)
