import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s32854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 1044943972181000228) (lf 57349)) (node (lf 30239724199943) (lf 7526983234382605828120) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502125765) (lf 909815645347594260) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621220008) (lf 1062957271447273484) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 5033517067) (lf 734173610880778264) (lf 8560199085085080240196) (lf 5033517067)) (node (lf 97318524477583) (lf 6862945487022662680606) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 141303754555460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107185) (lf 91268994875406) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108257235077) (lf 837764099630121004) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655833) (lf 7379535393577343860780) (lf 3825655833) (lf 3825655833)) (node (lf 2023647) (lf 7305577260705321746440) (lf 2023647) (lf 2023647)) (node (lf 3187075) (lf 891794094777778196) (lf 3187075) (lf 3187075))) (node (node (lf 981886983818403978) (lf 1080977171206242382) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325175) (lf 666607520298729480) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 1108015259832909832) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 8781695096670051434518) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 135255903027236) (lf 2483200005)) (node (lf 57727112224777) (lf 6420178592157042720796) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 10805788698) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057873069) (lf 15570108428) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603766799) (lf 734173611149213724) (lf 8781695123058330501190) (lf 25840603766799)) (node (lf 3288702993) (lf 6863008537417445982238) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 13557309514) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13872528070709319761976) (lf 8560181040999756775438) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1252017190694215686) (lf 981880387217866798) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 16711622825) (lf 7600878309163263246382) (lf 16711622825) (lf 16711622825)) (node (lf 1777877) (lf 82472499068936) (lf 1777877) (lf 1777877)) (node (lf 3178765) (lf 8707773011286746021908) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 7600743184681767469072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105535) (lf 10805641224) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 81366276538380) (lf 778321) (lf 778321)) (node (lf 3457327) (lf 91269800181786) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 129753513033766) (lf 4765048839)) (node (lf 1044936280432255112) (lf 7527046286976412385308) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 44535388921925) (lf 141303082745892) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298226494919463764140) (lf 5682272792713718054926) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927828394321764490) (lf 756694358199435294) (lf 16510435402) (lf 927828394321764490)) (node (lf 3959873589) (lf 8855355976573503766558) (lf 3959873589) (lf 3959873589)) (node (lf 7583965201) (lf 2105590) (lf 7583965201) (lf 7583965201)) (node (lf 1144052859522465978) (lf 1108015260235563022) (lf 1144052859522465978) (lf 1144052859522465978))) (node (node (lf 84628054252200188107210772) (lf 837769597188259894) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 9298140900131284402234) (lf 4094074925) (lf 4094074925)) (node (lf 14832853147) (lf 8560036922513145774088) (lf 14832853147) (lf 14832853147)) (node (lf 3293461) (lf 882787994900398102) (lf 3293461) (lf 3293461))) (node (node (lf 86441664369572614550765582) (lf 6862900443329807499280) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463588810756) (lf 111061479538700) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105561) (lf 135249996726284) (lf 2105561) (lf 2105561)) (node (lf 3342661) (lf 111061009776666) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110512261243017) (lf 756694357259911184) (lf 1044946171204288554) (lf 110512261243017)) (node (lf 90673421238059478307651596) (lf 7822257242551085383708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990906280989769924) (lf 141300398063658) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773485231) (lf 8781343811501069385742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 792721505079378056) (lf 783718705078321192) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1499191) (lf 9371846801737359360040) (lf 1499191) (lf 1499191)) (node (lf 1531274456747122708) (lf 6124958618387998687240) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 17114783983) (lf 8707556838504631844884) (lf 17114783983) (lf 17114783983))) (node (node (lf 50029859659787) (lf 1135009371618508858) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341815) (lf 9372026969911710318676) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 1107993269600026632) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 10066673686) (lf 3522845) (lf 3522845))) (node (node (lf 270353) (lf 9371720687753653223440) (lf 270353) (lf 270353)) (node (lf 13893181639) (lf 747686058359308302) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 294924) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539277) (lf 107756703268900) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1044946171204288548) (lf 1138821)) (node (lf 1324087980348203014) (lf 7822176175558769311768) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 114912455614601) (lf 10805739540) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958123) (lf 909835981346619404) (lf 1958123) (lf 1958123))) (node (node (lf 111061010333835) (lf 810737553325326360) (lf 127556503011396) (lf 111061010333835)) (node (lf 131403384938639) (lf 7600833264370896437278) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300559) (lf 1157552660871446598) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057660081) (lf 1044913185855193102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136283269) (lf 954857689941966892) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120639541) (lf 7527172396562072010796) (lf 8120639541) (lf 8120639541)) (node (lf 2023575) (lf 8781316786604770230280) (lf 2023575) (lf 2023575)) (node (lf 3260675) (lf 135249862672404) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025429) (lf 1080983768276009050) (lf 33537051025429) (lf 33537051025429)) (node (lf 9371806279240076607646) (lf 141296371269640) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 78067741605900) (lf 8523603999) (lf 8523603999)) (node (lf 3457321) (lf 129752439291926) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 11140415526) (lf 13221568645)) (node (lf 97318121824393) (lf 7526983236581629083676) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486230763086635018) (lf 10804871204) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139104396091621) (lf 135255768793100) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863667727) (lf 810737553593761820) (lf 1108015263993659462) (lf 43433863667727)) (node (lf 7583703057) (lf 7527109338470707314718) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 141303754604618) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153058410315186392) (lf 1107994369514323982) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282175639) (lf 1144009973803499566) (lf 12282175639) (lf 12282175639)) (node (lf 4228341787) (lf 9150512897748741242926) (lf 4228341787) (lf 4228341787)) (node (lf 14564368585) (lf 747672307484622856) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 127553281785876) (lf 3211535) (lf 3211535))) (node (node (lf 17044242358287) (lf 6346382602065745772560) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105533) (lf 88520618311692) (lf 2105533) (lf 2105533)) (node (lf 1056849) (lf 891794094777597964) (lf 1056849) (lf 1056849)) (node (lf 3350935) (lf 1062934181702877210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3473789) (lf 909834881834975274) (lf 40133852274697)) (node (lf 1342104577746755594) (lf 9297933718055750565916) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 42336231399437) (lf 2105380) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 7231799294908138962958) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9346855575561) (lf 819744752982736926) (lf 130857453863016) (lf 9346855575561)) (node (lf 168229171806260) (lf 8043735266125826129950) (lf 168229171806260) (lf 168229171806260)) (node (lf 14027448465) (lf 74769206706184) (lf 14027448465) (lf 14027448465)) (node (lf 1711438235534458940) (lf 6124994653782087483412) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 101715094462613) (lf 954863187500105782) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 8855365006862502707272) (lf 8389107757) (lf 8389107757)) (node (lf 1794251) (lf 1107976776925364232) (lf 1794251) (lf 1794251)) (node (lf 3326231) (lf 10066624534) (lf 3326231) (lf 3326231))) (node (node (lf 122606218076303) (lf 8855148803294062952464) (lf 122606218076303) (lf 122606218076303)) (node (lf 112713432342661) (lf 141303082745868) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445732885817342951584) (lf 891797393312530444) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293511) (lf 8781713113267584204826) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900812294652502148) (lf 819744752043212816) (lf 135253486813226) (lf 900812294652502148)) (node (lf 15839133869) (lf 9297996768450533867548) (lf 15839133869) (lf 15839133869)) (node (lf 1062970472298815684) (lf 141302814277674) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1080995317913600174) (lf 882783596853886990) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 936845490254913672) (lf 900812295390167080) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 3691307031) (lf 9150566937645734903848) (lf 3691307031) (lf 3691307031)) (node (lf 14832803989) (lf 7453124191697502322696) (lf 14832803989) (lf 14832803989)) (node (lf 140204310388959) (lf 882786895388770324) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404368998033204142090) (lf 954873083104755784) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228309039) (lf 9372081028500401651824) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 108860778528776) (lf 14832853197) (lf 14832853197)) (node (lf 3473695) (lf 8560172038198548529174) (lf 3473695) (lf 3473695))) (node (node (lf 1319057) (lf 8043618164838932889616) (lf 1319057) (lf 1319057)) (node (lf 48933166964805) (lf 1044923633766301710) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 11140382732) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539279) (lf 129749620178980) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 135253486813220) (lf 1089541)) (node (lf 100066833784994) (lf 8043555118842196099096) (lf 100066833784994) (lf 100066833784994)) (node (lf 119310502109321) (lf 88521021095962) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 13288128524) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143965709) (lf 918823944382414872) (lf 1108016363371085892) (lf 42333143965709)) (node (lf 1071961176731410574) (lf 6715398556030482104350) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 1157555959406379078) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818463007429755056) (lf 135249460019214) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 954862087250813060) (lf 1135001675037114412) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416639157) (lf 8855355984270085161004) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568620961942) (lf 675614713312362504) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3350935) (lf 8707745989688981749780) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 1135039058432458864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1056831) (lf 891801246032773128) (lf 1056831) (lf 1056831)) (node (lf 14967070879) (lf 891790796242665484) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 16510009366) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3408249) (lf 8781541983078813581350) (lf 1543577607)) (node (lf 128104447402121) (lf 9150296715071022415900) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314784459) (lf 108862456250404) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057627309) (lf 5534689832924518449166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81605370723245044522893318) (lf 918823944650850332) (lf 8781695125257353756746) (lf 81605370723245044522893318)) (node (lf 16174686383) (lf 8855274911780210950174) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 1157555961956515948) (lf 5436465225) (lf 5436465225)) (node (lf 17114833115) (lf 111060204470286) (lf 17114833115) (lf 17114833115))) (node (node (lf 13745439023113) (lf 918833290969448500) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107355) (lf 8043618184630142189620) (lf 12685107355) (lf 12685107355)) (node (lf 14564270233) (lf 909801896485879816) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 1108016360149860372) (lf 3408145) (lf 3408145))) (node (node (lf 52228882915343) (lf 6862891436130552741904) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 88521021014028) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 9932275724) (lf 1827025) (lf 1827025)) (node (lf 3473729) (lf 8560172040397571784730) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 13153894442) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 7600842270470639566876) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 891803996489564198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648379043718479918) (lf 8781325797102559870990) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 82208726765350394861289480) (lf 927831144039825438) (lf 1108016366055440492) (lf 82208726765350394861289480)) (node (lf 31339638464533) (lf 9371927861033094037534) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948553) (lf 1044909887320064008) (lf 16174948553) (lf 16174948553)) (node (lf 16980484317) (lf 7453160227091591118868) (lf 16980484317) (lf 16980484317))) (node (node (lf 7969714099905612644488) (lf 1135007172595253302) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685107357) (lf 8855365009061525962828) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 1044909887320309768) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 8560036930209727168534) (lf 3490073) (lf 3490073))) (node (node (lf 8191075032088930599054) (lf 6641602564839673528336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026932878649892996) (lf 1318924) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15705342114) (lf 91262015537164) (lf 15705342114) (lf 15705342114)) (node (lf 3490121) (lf 882796790993436708) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1812045835) (lf 927831143100301328) (lf 1071986461069115434) (lf 1812045835)) (node (lf 1433647) (lf 8043699236229295472668) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 1318954) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856946281) (lf 1071934784022020110) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 981877088682983464) (lf 46731190542357) (lf 46731190542357)) (node (lf 855785096552431766) (lf 9372062974519473537064) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990910679573102740) (lf 78074452492296) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1056893) (lf 9932406804) (lf 1056893) (lf 1056893))) (node (node (lf 120407194837147) (lf 1144024267454660680) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 88521021857818) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 8781559980984648679432) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 1107993270539550742) (lf 3195173) (lf 3195173))) (node (node (lf 29140078338053) (lf 9371864802941729341456) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 10805690382) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 127550328487948) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391835) (lf 891820483057057828) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 135255500324900) (lf 4630585349)) (node (lf 31338833174565) (lf 8855419023669752184856) (lf 31338833174565) (lf 31338833174565)) (node (lf 7969930299079227113608) (lf 909815645750247450) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1639378441600868428) (lf 1071967769371164684) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 81000834017446539126980612) (lf 1080953530968047640) (lf 8781560015069509140550) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 8043564129339985739806) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 1044946175029739594) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114783927) (lf 8781532962685419290638) (lf 17114783927) (lf 17114783927))) (node (node (lf 30238650343447) (lf 900815593925050414) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 9371873825534146887724) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 7305586267904576503816) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 7453376399873705295892) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186389) (lf 5756068777307456864272) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564861) (lf 1044909887320236040) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1071934784021839884) (lf 17114587343) (lf 17114587343)) (node (lf 3391789) (lf 1062934181702828058) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 8707908129171172032550) (lf 2617368583)) (node (lf 1044936280432255142) (lf 6862945485923151052828) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1053955576194228362) (lf 127550328438817) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9298240007368016167116) (lf 8559955861018387841038) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938927759) (lf 1080953531236483100) (lf 129755928952906) (lf 96217938927759)) (node (lf 11879653521) (lf 7600959365160463040542) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 15973228654) (lf 7583965261) (lf 7583965261)) (node (lf 15772377275) (lf 127552879132686) (lf 15772377275) (lf 15772377275))) (node (node (lf 48929945346057) (lf 1080962877555081268) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124085) (lf 8043699252721969889338) (lf 4094124085) (lf 4094124085)) (node (lf 1558297154291458074) (lf 135249057316872) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3522833) (lf 8559982887014198624278) (lf 3522833) (lf 3522833))) (node (node (lf 86440483642843358226989070) (lf 9150287701274697891856) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1613893) (lf 91270269943820) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 882787994900283404) (lf 1810641) (lf 1810641)) (node (lf 3178821) (lf 8560181047596826542106) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 1062958370958917674) (lf 110512261111941)) (node (lf 33538124898317) (lf 8043600157037493141532) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871749) (lf 1157554857747251238) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735759) (lf 6125012664882062114830) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82209907429036952849055752) (lf 1116982328389730334) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103366442524820) (lf 7822230227550390878248) (lf 103366442524820) (lf 103366442524820)) (node (lf 1794261) (lf 5460875831733246869512) (lf 1794261) (lf 1794261)) (node (lf 2089087) (lf 82473304375316) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 927843788759089210) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 9150666037728258162766) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 7305793433487435923464) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 891795194289405974) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 7600833256674315042832) (lf 1318945) (lf 1318945)) (node (lf 43435608825863) (lf 725162012908371982) (lf 43435608825863) (lf 43435608825863)) (node (lf 129757943210180) (lf 111055640756236) (lf 129757943210180) (lf 129757943210180)) (node (lf 3293515) (lf 1062940778772611108) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2885804043) (lf 1116982327450206224) (lf 2015274) (lf 2885804043)) (node (lf 34637770743823) (lf 9150566931048665137180) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197556239) (lf 1157554859760517188) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279995991730552880) (lf 7305658328797149446158) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10182981059645553156100) (lf 1144006675268616232) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1107989974220062870) (lf 9371729710346070769708) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16577667271) (lf 666607514057605128) (lf 16577667271) (lf 16577667271)) (node (lf 2105597) (lf 8781397857995132813332) (lf 2105597) (lf 2105597))) (node (node (lf 120409073901723) (lf 1080976071694614604) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 74775447830536) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 8781695088973470040072) (lf 16980353181) (lf 16980353181)) (node (lf 3326245) (lf 108861718052886) (lf 3326245) (lf 3326245))) (node (node (lf 1315079681447600132) (lf 6862891440528599253016) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 99135164195684672269221896) (lf 725164212334313492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117024664621449416) (lf 16509124620) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408225) (lf 1071964470836232228) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 1062958370958917668) (lf 90117)) (node (lf 1324087980348211239) (lf 7600770210677578252312) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147973) (lf 1044923634168954900) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1071964470836232204) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403045515) (lf 756694357796782104) (lf 8781560013969997512772) (lf 10403045515)) (node (lf 131403519221927) (lf 8043537107742221467678) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929432590) (lf 909835987185123398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074449) (lf 882783596853936142) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136316053) (lf 900814494413422636) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639543) (lf 7527109346167288709164) (lf 8120639543) (lf 8120639543)) (node (lf 1826967) (lf 7453151213295266594824) (lf 1826967) (lf 1826967)) (node (lf 3195139) (lf 909808493555695636) (lf 3195139) (lf 3195139))) (node (node (lf 981886983952621706) (lf 1117005968225271886) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819226783) (lf 725162012505718792) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 130851011411976) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 127553416003606) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 2015268) (lf 4630683653)) (node (lf 89464347826477860678582308) (lf 6715326497336932417564) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1663051) (lf 17248239642) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 135255500324876) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789811215) (lf 756694358065217564) (lf 127556637229126) (lf 43432789811215)) (node (lf 7583703085) (lf 7527091324072197799966) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 17248632906) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775456441) (lf 8707754993589701623822) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1252030384833748998) (lf 1080959579020197934) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 16711622809) (lf 7600896323561772761134) (lf 16711622809) (lf 16711622809)) (node (lf 1777865) (lf 1107967980832210952) (lf 1777865) (lf 1777865)) (node (lf 3244301) (lf 8781559987581718446100) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853224602) (lf 8043465042451602014224) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548473) (lf 17248092168) (lf 1548473) (lf 1548473)) (node (lf 761937) (lf 747678904554258444) (lf 761937) (lf 761937)) (node (lf 3277107) (lf 882790193923702810) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3391869) (lf 130853024677926) (lf 1122313)) (node (lf 32438747504683) (lf 7600833263271384809500) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162635) (lf 130852689133604) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298240007367613317292) (lf 675618011847245838) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 927837190414786698) (lf 774708756708950046) (lf 8781713156148537688168) (lf 927837190414786698)) (node (lf 450613) (lf 8043708244528061857822) (lf 450613) (lf 450613)) (node (lf 14027448525) (lf 639585914816921608) (lf 14027448525) (lf 14027448525)) (node (lf 138554170359994) (lf 130851414065166) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 84628054252200188107210760) (lf 900819991971561526) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 9371927876426256826426) (lf 4094074909) (lf 4094074909)) (node (lf 14967070923) (lf 8707610875103090622472) (lf 14967070923) (lf 14967070923)) (node (lf 3211543) (lf 909809593067274262) (lf 3211543) (lf 3211543))) (node (node (lf 87421577519247) (lf 7526983229984559317008) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463857246212) (lf 127554154201100) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777825) (lf 84664811470860) (lf 1777825) (lf 1777825)) (node (lf 3162439) (lf 8707908122574102265882) (lf 3162439) (lf 3162439)))) (node (node (node (lf 756688309946753156) (lf 774708755769425936) (lf 1062960569982205994) (lf 756688309946753156)) (node (lf 90673421238059478307602444) (lf 8043618171436002656284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697860) (lf 108862456250410) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773255855) (lf 84671925010446) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 936836693155233928) (lf 810740302842593320) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825655847) (lf 8855364989270316662824) (lf 3825655847) (lf 3825655847)) (node (lf 12544200349672429617172) (lf 639585916695986184) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114783967) (lf 84672327663636) (lf 17114783967) (lf 17114783967))) (node (node (lf 50031738740763) (lf 1144016570873266234) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 9150666044325327929434) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 7453376393276635529224) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 135249996890134) (lf 3359007) (lf 3359007))) (node (node (lf 1319071) (lf 6715398548333900709904) (lf 1319071) (lf 1319071)) (node (lf 13826064583) (lf 88520215838734) (lf 13826064583) (lf 13826064583)) (node (lf 66527500509225) (lf 16509075468) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 108856349114404) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1062960569982205988) (lf 1335429)) (node (lf 100617059377319) (lf 8855193843688383250456) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 135250735955988) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 1044943972181000204) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217674763) (lf 819744752580083736) (lf 129755526299716) (lf 42334217674763)) (node (lf 855780697969049742) (lf 8043555122140730982430) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967751) (lf 1062958374515998790) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789224625) (lf 1062927584633110542) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810733705035423876) (lf 981879287706239020) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3825541145) (lf 8043681230626878980140) (lf 3825541145) (lf 3825541145)) (node (lf 16577716423) (lf 81372987424776) (lf 16577716423) (lf 16577716423)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443))) (node (node (lf 51129237069845) (lf 1117012565295038554) (lf 51129237069845) (lf 51129237069845)) (node (lf 516157) (lf 747672307484598280) (lf 516157) (lf 516157)) (node (lf 1827035) (lf 747675606019325964) (lf 1827035) (lf 1827035)) (node (lf 3522857) (lf 1108015260772433942) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 8560172046994641551398) (lf 13221666949)) (node (lf 128104984289447) (lf 7600770212876601507868) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486237360156401674) (lf 17247322148) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 132507057823917) (lf 15972810764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81604190059559036492267526) (lf 819744752848519196) (lf 130855172161606) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 7600896314765679738910) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 1157554862176436328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315055288) (lf 8560199055398266290190) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12282224791) (lf 819754099167117364) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 8855419035764380090414) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 74769609555976) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 129752305074196) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870935) (lf 6420169578360718196752) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515697) (lf 81372517662732) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 909808493555515404) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375425) (lf 1071941381091835930) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 1044942872669356074) (lf 40134926016521)) (node (lf 1342104577880973322) (lf 9371720694350722990108) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 59928551710733) (lf 91270269976614) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856700463) (lf 7305586271203111387150) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854093) (lf 837759151492251678) (lf 1108016365787005032) (lf 26939175854093)) (node (lf 1482805) (lf 8855419026968287068190) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 747672307484426248) (lf 14027432137) (lf 14027432137)) (node (lf 1711438235534327868) (lf 675621310784782356) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 101715094462601) (lf 981884785264377910) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107741) (lf 9150512912042392404040) (lf 8389107741) (lf 8389107741)) (node (lf 14698504347) (lf 882780298319052808) (lf 14698504347) (lf 14698504347)) (node (lf 3408153) (lf 135249996840982) (lf 3408153) (lf 3408153))) (node (node (lf 105014031999119) (lf 9297870661063897497616) (lf 105014031999119) (lf 105014031999119)) (node (lf 125908377247941) (lf 130852689133580) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 909811792090447884) (lf 1925349) (lf 1925349)) (node (lf 3342663) (lf 129752707727386) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900812294652559497) (lf 837759150552727568) (lf 1071984262045827114) (lf 900812294652559497)) (node (lf 129754989985965) (lf 9371783744745506291740) (lf 129754989985965) (lf 129754989985965)) (node (lf 1695823) (lf 141303082745898) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 891790796242845710) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1220629) (lf 918826693899681832) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 9150666016837537234984) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295802005) (lf 8559928836122088685576) (lf 14295802005) (lf 14295802005)) (node (lf 9445881518900173848766) (lf 891794094777729044) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10404369013426501148682) (lf 1080973872671359048) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309023) (lf 88519813898248) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1107994369111670792) (lf 16980353243) (lf 16980353243)) (node (lf 3490079) (lf 8707745990788493377558) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 7600959357463881646096) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1157552657113350158) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 107756703268876) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391829) (lf 130849266024484) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 872488965) (lf 3162479) (lf 1062977062656868388) (lf 872488965)) (node (lf 100067236438178) (lf 8855211858086892765208) (lf 100067236438178) (lf 100067236438178)) (node (lf 128106595131529) (lf 88521021145114) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 135253218344972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217707533) (lf 927831143637172248) (lf 16510386244) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 6862972508620426952734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 13288874054) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114800375) (lf 7305793436785970806798) (lf 17114800375) (lf 17114800375))) (node (node (lf 954862087519248516) (lf 810743601377476654) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639145) (lf 9371864818334892130348) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 8781532965983954173972) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736280084) (lf 1144046257687216240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 1157533965012746248) (lf 499769) (lf 499769)) (node (lf 1827023) (lf 909805195020582924) (lf 1827023) (lf 1827023)) (node (lf 3260715) (lf 84665214205978) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 108862791794726) (lf 2617319431)) (node (lf 128104984289417) (lf 9297870667660967264284) (lf 128104984289417) (lf 128104984289417)) (node (lf 129207314800843) (lf 141300532297764) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127590605) (lf 7231790287708884205582) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365067) (lf 927831143905607708) (lf 127556905664586) (lf 87420906365067)) (node (lf 11879686313) (lf 9150422816960100646942) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 15839010924) (lf 7583965263) (lf 7583965263)) (node (lf 17114833083) (lf 1107996568537612302) (lf 17114833083) (lf 17114833083))) (node (node (lf 31337759301653) (lf 927840490224205876) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325083) (lf 9372026952319524274228) (lf 12819325083) (lf 12819325083)) (node (lf 16711884953) (lf 1044909887320260616) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 16509992980) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431771) (lf 7526974222785304559632) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 2416189452) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 135249862492172) (lf 2105567) (lf 2105567)) (node (lf 3506497) (lf 8707745992987516633114) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869319544422404) (lf 3441023) (lf 135253084110890) (lf 79791760605869319544422404)) (node (lf 33538124898341) (lf 8043564128240474112028) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 1044926379994693665) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584177088541343790) (lf 82472901722126) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 82209907356971112272592904) (lf 954852741804097566) (lf 16510713964) (lf 82209907356971112272592904)) (node (lf 33538661720085) (lf 9298239963929923944478) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027399313) (lf 1062924286097981448) (lf 14027399313) (lf 14027399313)) (node (lf 16980484285) (lf 8559964871516177481748) (lf 16980484285) (lf 16980484285))) (node (node (lf 7969822190145161576596) (lf 1144014371850010678) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 9372026965513663807564) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 1062924286098227208) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 8781397859094644441110) (lf 3522841) (lf 3522841))) (node (node (lf 8191210140627843104918) (lf 6715389541134645952528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276696404100) (lf 1056780) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906709733) (lf 2818867212) (lf 15906709733) (lf 15906709733)) (node (lf 3162443) (lf 891803990382395428) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2885787659) (lf 954852740864573456) (lf 15838576682) (lf 2885787659)) (node (lf 34637770743847) (lf 8043708243428550230044) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556295) (lf 2105386) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991999184976) (lf 9529753614) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46732801155093) (lf 1080956280485314600) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287311014) (lf 7527055302971760164908) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777863) (lf 1107963582785634312) (lf 1777863) (lf 1777863)) (node (lf 1056889) (lf 135249862623252) (lf 1056889) (lf 1056889))) (node (node (lf 102814874558603) (lf 927853684363739212) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341855) (lf 108862456733766) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 111059801817096) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 7453376400973216923670) (lf 3227941) (lf 3227941))) (node (node (lf 10773132750418941878276) (lf 9372026932528314974224) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 48933166948361) (lf 9530515470) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803241) (lf 129749620178956) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539291) (lf 909834881834975268) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1409392645) (lf 3309935) (lf 15838576676) (lf 1409392645)) (node (lf 22542605918217) (lf 9372026936926361485336) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 1044923634571608090) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639371844329504812) (lf 13556596748) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 81000834017453136196747268) (lf 1116982327987077144) (lf 111063962566726) (lf 81000834017453136196747268)) (node (lf 3288719377) (lf 8855220868584682405918) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1157552661139882058) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654621749430) (lf 107761669537806) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 30238247673863) (lf 918829992434565166) (lf 30238247673863) (lf 30238247673863)) (node (lf 12416622745) (lf 9298239971626505338924) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 7453160220494521352200) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 8560181044298291658772) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 5829855753602429288464) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564857) (lf 1044923633363648520) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 9529573388) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 1071941381091786778) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 8781695105466144456742) (lf 4764852231)) (node (lf 1044931881915957384) (lf 8043537106642709839900) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1053962173263995018) (lf 127554154201124) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 9298240007368016167084) (lf 8781316789903305113614) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113810124972175) (lf 1116982328255512604) (lf 1108015264262094922) (lf 113810124972175)) (node (lf 16174686377) (lf 8043681222930297585694) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 17248927854) (lf 5436448785) (lf 5436448785)) (node (lf 139654890078426) (lf 1108013061212274702) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 48929945329673) (lf 1116991674574110772) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124077) (lf 8043708259921224646714) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955624935450) (lf 7231871349203642138632) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178773) (lf 8707556839604143472662) (lf 3178773) (lf 3178773))) (node (node (lf 86441664234464075638292494) (lf 9371648630159615164432) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 10804871180) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 891795194289242124) (lf 2105565) (lf 2105565)) (node (lf 3195205) (lf 8707755000186771390490) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001391241) (lf 734170311808974864) (lf 1071965570347876394) (lf 92919001391241)) (node (lf 59926403964941) (lf 7379535384781250838556) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629963) (lf 1071947978161569825) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203907735727) (lf 693632410759413774) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316511015049) (lf 1134996726899245086) (lf 97316511015049) (lf 97316511015049)) (node (lf 12349513876) (lf 8043618178033072422952) (lf 12349513876) (lf 12349513876)) (node (lf 1786068) (lf 5534662808028219293704) (lf 1786068) (lf 1786068)) (node (lf 1720445434923434046) (lf 1107967981637517332) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 32437673631771) (lf 981886984287633466) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 9298239990318203011150) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 7453367386077380771848) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 909809593067323414) (lf 3440925) (lf 3440925))) (node (node (lf 270367) (lf 8043555114444149587984) (lf 270367) (lf 270367)) (node (lf 1468216364308684806) (lf 725164211931660302) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1908841) (lf 127550328438796) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 1071947978161569828) (lf 3342667) (lf 3342667)))) (node (node (node (lf 5033287691) (lf 1134996725959720976) (lf 7453376426261984362564) (lf 5033287691)) (node (lf 61026049810447) (lf 9298140883638609985564) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197523471) (lf 1157555959272161348) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279994892218925104) (lf 7453232281387094294542) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86321931657349) (lf 783720904101576748) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 7527091331768779194412) (lf 1515577) (lf 1515577)) (node (lf 14564253847) (lf 6124985639985762959368) (lf 14564253847) (lf 14564253847)) (node (lf 2105593) (lf 91269397528596) (lf 2105593) (lf 2105593))) (node (node (lf 837756402579759242) (lf 1117004868713644108) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325179) (lf 141296371073032) (lf 17114325179) (lf 17114325179)) (node (lf 9298154428528259072156) (lf 127552476479496) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162407) (lf 1107994370051194902) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 7526974227183351070744) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 88520618442772) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117024664621449384) (lf 891820483057057804) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440993) (lf 13153894436) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 1071965570347876388) (lf 90119)) (node (lf 1324083581899038726) (lf 8043492068447412797464) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 110514274869385) (lf 1157552657516003348) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941739) (lf 13153894412) (lf 1941739) (lf 1941739))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 111063828348996) (lf 13624270987)) (node (lf 131403519221903) (lf 6862963501421172195358) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 1157536168196784198) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 891790796242894862) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639465) (lf 8043618180232095678508) (lf 3825639465) (lf 3825639465)) (node (lf 2023623) (lf 8559955857719852957704) (lf 2023623) (lf 2023623)) (node (lf 3227907) (lf 1071938082556952596) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 1144027565989544014) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 725164211529007112) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 16509894664) (lf 8523604047) (lf 8523604047)) (node (lf 3326247) (lf 1108013061749145622) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 882796790993469478) (lf 4630814725)) (node (lf 89464347826477860678582280) (lf 6862900449926877265948) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033081294923) (lf 91270269943844) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127639725) (lf 1071986461069115404) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863553039) (lf 774708756574732316) (lf 8781713137456840015942) (lf 43433863553039)) (node (lf 3288670225) (lf 8043600158137004769310) (lf 3288670225) (lf 3288670225)) (node (lf 8781587041621250719886) (lf 135253486813217) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905775325369) (lf 8781541969884674048014) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1252030385236402182) (lf 1116988376039227438) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9150418326558640242840) (lf 8043618181331607306286) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 2040025) (lf 8559982879317617229832) (lf 2040025) (lf 2040025)) (node (lf 3293453) (lf 111060607123476) (lf 3293453) (lf 3293453))) (node (node (lf 990895282853224596) (lf 5829873768000938803216) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1548465) (lf 141303754063880) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 81366679191564) (lf 729169) (lf 729169)) (node (lf 3309875) (lf 891797393312661530) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 16510140454) (lf 13745036271623)) (node (lf 10994520702001000833034) (lf 8043555121041219354652) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 51132458688581) (lf 141303216980004) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 6124994650483552600078) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318991) (lf 783715955963707422) (lf 129757942218856) (lf 927837191354318991)) (node (lf 483381) (lf 8855364983772758523934) (lf 483381) (lf 483381)) (node (lf 14027448521) (lf 666607512983797768) (lf 14027448521) (lf 14027448521)) (node (lf 139653681987770) (lf 1108016359747207182) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 84628054252200188107194376) (lf 918834390481076278) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 8855355999663247949896) (lf 8389107765) (lf 8389107765)) (node (lf 1827035) (lf 8781397851398063046664) (lf 1827035) (lf 1827035)) (node (lf 3227927) (lf 1044917583901655062) (lf 3227927) (lf 3227927))) (node (node (lf 105014032031895) (lf 7600770206279531741200) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111747322053) (lf 141302814277644) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 84665214124044) (lf 2105553) (lf 2105553)) (node (lf 3211591) (lf 8781695098869074690074) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900803498022609028) (lf 783715955024183312) (lf 1071967769371164714) (lf 900803498022609028)) (node (lf 12617908397) (lf 8855274910680699322396) (lf 12617908397) (lf 12617908397)) (node (lf 1062970472298815690) (lf 141300532297770) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1144046262788374734) (lf 747675606019506190) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 936845490254913678) (lf 819747502097350696) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228309031) (lf 9150512894450206359592) (lf 4228309031) (lf 4228309031)) (node (lf 14564368581) (lf 7231763262812585050120) (lf 14564368581) (lf 14564368581)) (node (lf 17114783935) (lf 747678904554389524) (lf 17114783935) (lf 17114783935))) (node (node (lf 50031738707979) (lf 918844286085726280) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341791) (lf 9372026973210245202010) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 8560181037701221892104) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 7305793441184017317910) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 7527055287578597376016) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 891801246435426318) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 1062940778772611084) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408207) (lf 111055640805412) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 1071967769371164708) (lf 1335435)) (node (lf 819750800968704162) (lf 6862963498122637312024) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 128107132035269) (lf 10805755926) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925323) (lf 1062958370958917644) (lf 1925323) (lf 1925323))) (node (node (lf 15944059559941) (lf 837759151089598488) (lf 1108015263859441732) (lf 15944059559941)) (node (lf 1071961176731410598) (lf 8855211861385427648542) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 1157554859894734918) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107209818288) (lf 1071934784022069262) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 954848893111279748) (lf 1080958479508570156) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8120639529) (lf 7600977387255553949740) (lf 8120639529) (lf 8120639529)) (node (lf 16577716375) (lf 1107966881320566792) (lf 16577716375) (lf 16577716375)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 33537051025421) (lf 1144034163059310682) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 747686057956655112) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 78068144259084) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 130851950936086) (lf 3162411) (lf 3162411)))) (node (node (node (lf 107762072748165) (lf 3252619) (lf 8781532975879558823974) (lf 107762072748165)) (node (lf 101716168335497) (lf 8043492070646436053020) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486237360290619402) (lf 107762944606244) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104396091597) (lf 135255903027212) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81605370651179753903570950) (lf 837759151358033948) (lf 1108016363505303622) (lf 81605370651179753903570950)) (node (lf 11879702697) (lf 7822257243650597011486) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 1157555961688080488) (lf 1712209) (lf 1712209)) (node (lf 1153058409375531192) (lf 8707773007988211138574) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 100066162573463) (lf 837768497676632116) (lf 100066162573463) (lf 100066162573463)) (node (lf 3959775259) (lf 9150666020136072118318) (lf 3959775259) (lf 3959775259)) (node (lf 14564368537) (lf 882780298319003656) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 1108015260638216212) (lf 3293455) (lf 3293455))) (node (node (lf 52228882915351) (lf 6641530507245635469328) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515681) (lf 88520752545804) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 1044916484389896204) (lf 1827037) (lf 1827037)) (node (lf 3408193) (lf 10335109146) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 1062957271447273514) (lf 40134926082057)) (node (lf 1417261) (lf 6862972507520915324956) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 141298384584742) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 7453160223793056235534) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361898509) (lf 900809546275553310) (lf 16510681192) (lf 44531361898509)) (node (lf 4094074917) (lf 9150566932148176764958) (lf 4094074917) (lf 4094074917)) (node (lf 16174948557) (lf 882780298318807048) (lf 16174948557) (lf 16174948557)) (node (lf 14020102025498287898684) (lf 7231799298206673846292) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 101715094446217) (lf 1080963977066709046) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107381) (lf 8855419050058031251528) (lf 12685107381) (lf 12685107381)) (node (lf 1794203) (lf 891787497708011528) (lf 1794203) (lf 1794203)) (node (lf 3424537) (lf 7231871356900223533078) (lf 3424537) (lf 3424537))) (node (node (lf 122606218043535) (lf 7527028265980833103888) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026937276964864197) (lf 130850541649932) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1876131) (lf 1062934181702746124) (lf 1876131) (lf 1876131)) (node (lf 3424585) (lf 130852219371546) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1138699) (lf 900809545336029200) (lf 15570108458) (lf 1138699)) (node (lf 15839232173) (lf 8043681221830785957916) (lf 15839232173) (lf 15839232173)) (node (lf 44535523139599) (lf 130852689133610) (lf 44535523139599) (lf 44535523139599)) (node (lf 1144045712696787118) (lf 1044913185855143950) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 15944596496389) (lf 927833893154439208) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802505322663) (lf 9298239969427482083368) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 8707502788712033533960) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105473) (lf 1044916484390027284) (lf 2105473) (lf 2105473))) (node (node (lf 87421711769739) (lf 1117002669690388552) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341879) (lf 10805583884) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 8560199052099731406856) (lf 14832853149) (lf 14832853149)) (node (lf 3522847) (lf 8781532967083465801750) (lf 3522847) (lf 3522847))) (node (node (lf 29140078370853) (lf 7600977371862391160848) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 1062938032275816462) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388457) (lf 108856349114380) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424597) (lf 344100) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 1071984262045827108) (lf 1409359877)) (node (lf 1384489) (lf 7527091320773662916632) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 882794047985975322) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 1044946171204288524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217805837) (lf 954852741401444376) (lf 8560199086184591867974) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 7379481342685233922078) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491851) (lf 17248600134) (lf 131406606491851) (lf 131406606491851)) (node (lf 140204444672183) (lf 7453367389375915655182) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1237015) (lf 819750800632234030) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 8855364991469339918380) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 675614713715015688) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 107762072190996) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280076) (lf 1135043456478969976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 909815644542287880) (lf 499761) (lf 499761)) (node (lf 2089183) (lf 1044913185854963724) (lf 2089183) (lf 2089183)) (node (lf 3309867) (lf 882790193923653658) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 8781559997477323096102) (lf 4764803079)) (node (lf 128105521160329) (lf 9371657643955939688476) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173398221003) (lf 111061479538724) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139104127590573) (lf 7305577264003856629774) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387275) (lf 954852741669879836) (lf 1108013065238806602) (lf 96216999387275)) (node (lf 11879686289) (lf 9297996769550045495326) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 17248911468) (lf 5436465169) (lf 5436465169)) (node (lf 16980336827) (lf 8707908115977032499214) (lf 16980336827) (lf 16980336827))) (node (node (lf 48929945346069) (lf 954862087988478004) (lf 48929945346069) (lf 48929945346069)) (node (lf 104466222637210) (lf 8043618185729653817398) (lf 104466222637210) (lf 104466222637210)) (node (lf 1794139) (lf 1071931485487136776) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 693636808403271702) (lf 3457297) (lf 3457297))) (node (node (lf 34636696838159) (lf 7600761199080276983824) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105505) (lf 10804822028) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 82465788182540) (lf 1826977) (lf 1826977)) (node (lf 3522881) (lf 8781532969282489057306) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92918464454789) (lf 3473791) (lf 909835981346619434) (lf 92918464454789)) (node (lf 24741897609229) (lf 6862999529118679597084) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 1044926383820439590) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648386740299874350) (lf 1107967981234864142) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849072140) (lf 981874339568369694) (lf 16510730350) (lf 82209907429036952849072140)) (node (lf 103366442524820) (lf 9372026940224896368670) (lf 103366442524820) (lf 103366442524820)) (node (lf 16174948497) (lf 9126903816) (lf 16174948497) (lf 16174948497)) (node (lf 139104127525053) (lf 8707538824106122330132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7969822190145161576584) (lf 900822190994817082) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058221) (lf 9372081008709192351820) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 1071931485487185928) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 91269531746326) (lf 3244315) (lf 3244315))) (node (node (lf 8191210140627843104910) (lf 6862963493724590800912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276964839556) (lf 2105356) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241477) (lf 107756703219724) (lf 15638241477) (lf 15638241477)) (node (lf 3195211) (lf 909818389160312868) (lf 3195211) (lf 3195211)))) (node (node (node (lf 5033271307) (lf 981874338628845584) (lf 15972810794) (lf 5033271307)) (node (lf 25841409253391) (lf 8043735265026314502172) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 16510099498) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991999184944) (lf 135249459970062) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 46732801187861) (lf 1116985077504344104) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287310998) (lf 7600842279266732589100) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 2023641) (lf 5534689829625983565832) (lf 2023641) (lf 2023641)) (node (lf 1056881) (lf 7231871355800711905300) (lf 1056881) (lf 1056881))) (node (node (lf 120407060603019) (lf 954875282128011340) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325111) (lf 1319041) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 1107996568134959112) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 8560181045397803286550) (lf 3260709) (lf 3260709))) (node (node (lf 1315075283132653572) (lf 5829873772398985314328) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57729259970569) (lf 17248141326) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 130849266024460) (lf 132506789159081) (lf 132506789159081)) (node (lf 3318163) (lf 1044942872669356068) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 2483134469) (lf 3342703) (lf 135255768793124) (lf 2483134469)) (node (lf 57727112241189) (lf 6198817663272125448220) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 1062938033081122842) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639378441399271468) (lf 135253486813196) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1171471) (lf 1134996726496591896) (lf 1107996572295708742) (lf 1171471)) (node (lf 7583703087) (lf 9297942726354516951070) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 1071967772794011722) (lf 131405532684431) (lf 131405532684431)) (node (lf 1693423836756377656) (lf 1107993270002679822) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 30238650327047) (lf 927837191689322542) (lf 30238650327047) (lf 30238650327047)) (node (lf 16711622837) (lf 9372026947921477763116) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 8559964864919107715080) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 108861583835156) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730837) (lf 6346364587667236257808) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564849) (lf 1157554855733985288) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 135249459789836) (lf 778333) (lf 778333)) (node (lf 3506477) (lf 10335059994) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 127554489745446) (lf 2617434119)) (node (lf 1044936279962468488) (lf 8855193845887406506012) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1053962173398212746) (lf 141302814277668) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8855504637150434525356) (lf 81373390077966) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113811198713999) (lf 1134996726765027356) (lf 130855440597066) (lf 113811198713999)) (node (lf 16174686353) (lf 7600977379558972555294) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 141303754899566) (lf 7583965257) (lf 7583965257)) (node (lf 139654890078394) (lf 8781713106670514438158) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 48932092846101) (lf 1135006073083625524) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094124061) (lf 8855419042361449857082) (lf 4094124061) (lf 4094124061)) (node (lf 14832853195) (lf 7305658325498614562824) (lf 14832853195) (lf 14832853195)) (node (lf 3227925) (lf 84672461881366) (lf 3227925) (lf 3227925))) (node (node (lf 86441664369572614550798358) (lf 6198817656675055681552) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 42336097181701) (lf 17247322124) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810593) (lf 1062931982679457804) (lf 1810593) (lf 1810593)) (node (lf 3227973) (lf 8781541976481743814682) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110511187435657) (lf 734172510832263184) (lf 13288128554) (lf 110511187435657)) (node (lf 26941055082509) (lf 7527109337371195686940) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 17248337958) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507191861423) (lf 7305604285601620901902) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114908697059465) (lf 1144003926154002462) (lf 114908697059465) (lf 114908697059465)) (node (lf 12617949332) (lf 7600959370658021179432) (lf 12617949332) (lf 12617949332)) (node (lf 1744981) (lf 5682236760618164142088) (lf 1744981) (lf 1744981)) (node (lf 1720445434923302974) (lf 693635708891643924) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 50029859676187) (lf 1080966176089964602) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9372062995410194464846) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 8560172030501967134728) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 1062931982679621654) (lf 3473693) (lf 3473693))) (node (node (lf 270365) (lf 8855211853688846254096) (lf 270365) (lf 270365)) (node (lf 179225227747334) (lf 693632416597884942) (lf 179225227747334) (lf 179225227747334)) (node (lf 66528037642313) (lf 129749620129804) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 11140382756) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2885902347) (lf 1144003925214478352) (lf 108864805060676) (lf 2885902347)) (node (lf 61026049777679) (lf 9371927859933582409756) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330831) (lf 13154656324) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507192107241) (lf 8560036925811680657422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339658901) (lf 810742501865848876) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 8855256905078282829868) (lf 3825655861) (lf 3825655861)) (node (lf 16577667223) (lf 666607514460258312) (lf 16577667223) (lf 16577667223)) (node (lf 2105585) (lf 1107976777730670612) (lf 2105585) (lf 2105585))) (node (node (lf 981871590655615114) (lf 1135019267223158860) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819292335) (lf 725157614459142152) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1108013060809621512) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 111060741341206) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 8043483061248158040088) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 88520618491924) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992018976014504) (lf 909834881834975244) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473761) (lf 135253084110884) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 141837671120900) (lf 3211625) (lf 13288128548) (lf 141837671120900)) (node (lf 1324087979945549830) (lf 6641584554839210524696) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 128107132035271) (lf 1071945231933227028) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 135253084110860) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 783715955561054232) (lf 1107996572161491012) (lf 13624369291)) (node (lf 105015105872015) (lf 7527046288075924013086) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967755) (lf 1044943976006484038) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057856721) (lf 909805195020812302) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136348821) (lf 927836092177694764) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 8855274919476792344620) (lf 3825639449) (lf 3825639449)) (node (lf 1630359) (lf 8707529810309797806088) (lf 1630359) (lf 1630359)) (node (lf 3252619) (lf 9932455956) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 1117009266760155220) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 88519813136392) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 666610811518697484) (lf 6375989279) (lf 6375989279)) (node (lf 3424553) (lf 8781713111068560949270) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 891803990382428198) (lf 10000343173)) (node (lf 89464347826477860678565896) (lf 7379409283991684235292) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 43435877294091) (lf 141298384551972) (lf 43435877294091) (lf 43435877294091)) (node (lf 130307900154029) (lf 15838576652) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863536647) (lf 783715955829489692) (lf 129755660517446) (lf 43433863536647)) (node (lf 7583703081) (lf 7379535385880762466334) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 135253487263818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136904835801273) (lf 108861181181966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671562903) (lf 1135002774548742190) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 7600959373956556062766) (lf 1531963) (lf 1531963)) (node (lf 1777817) (lf 84671522357256) (lf 1777817) (lf 1777817)) (node (lf 3326221) (lf 1107996568940265492) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 6198808649475800924176) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 88520215609356) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 882786895388639244) (lf 1056857) (lf 1056857)) (node (lf 3359035) (lf 1044919782924959770) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 891820483057057834) (lf 22541666230281)) (node (lf 1342097980676988938) (lf 8855211860285916020764) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 59928551710789) (lf 1318948) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 675618012249899022) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837191354310794) (lf 810737553727979550) (lf 1108015266275360872) (lf 927837191354310794)) (node (lf 483383) (lf 9298086841542593069086) (lf 483383) (lf 483383)) (node (lf 16174948559) (lf 675614712372756488) (lf 16174948559) (lf 16174948559)) (node (lf 2072701) (lf 16509943822) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 927841589735833654) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 9298077857433082495048) (lf 4094009373) (lf 4094009373)) (node (lf 14967070875) (lf 91268592222216) (lf 14967070875) (lf 14967070875)) (node (lf 3277079) (lf 1062931982679572502) (lf 3277079) (lf 3277079))) (node (node (lf 105014032031887) (lf 8043492064049366286352) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840344261) (lf 129749620105228) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 882790193923571724) (lf 1712289) (lf 1712289)) (node (lf 3227975) (lf 127553684439066) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900812294115631236) (lf 810737552788455440) (lf 13556596778) (lf 900812294115631236)) (node (lf 129754989985965) (lf 9150422815860589019164) (lf 129754989985965) (lf 129754989985965)) (node (lf 1062970472097464516) (lf 111061479538730) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1144046262788374702) (lf 78068144439310) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7674638256168252850312) (lf 837761900606865448) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309015) (lf 8855419032465845207080) (lf 4228309015) (lf 4228309015)) (node (lf 14832804037) (lf 7305550239107557474312) (lf 14832804037) (lf 14832804037)) (node (lf 17114718399) (lf 81366679322644) (lf 17114718399) (lf 17114718399))) (node (node (lf 10404224882845128286218) (lf 927851485340483656) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341883) (lf 9372063014101892137072) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 8707754990291166740488) (lf 14832853205) (lf 14832853205)) (node (lf 3440927) (lf 7453367393773962166294) (lf 3440927) (lf 3440927))) (node (node (lf 1319065) (lf 7527091316375616405520) (lf 1319065) (lf 1319065)) (node (lf 44535120453701) (lf 909815644944941070) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598065704) (lf 1071947978161569804) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457359) (lf 127550328487972) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 10872766596) (lf 3244397) (lf 13556596772) (lf 10872766596)) (node (lf 95668787273890) (lf 7527046284777389129752) (lf 95668787273890) (lf 95668787273890)) (node (lf 114912455598217) (lf 17248206870) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 1071965570347876364) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 900809545872900120) (lf 130855037943876) (lf 24740957921293)) (node (lf 1071953480082833550) (lf 9297933719155262193694) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405666967695) (lf 1071965573770756166) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464106941382832) (lf 9529802766) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 954862087519273109) (lf 1116987276527599660) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120639513) (lf 8043699245025388494892) (lf 8120639513) (lf 8120639513)) (node (lf 16577519767) (lf 5682272789415183171592) (lf 16577519767) (lf 16577519767)) (node (lf 3326211) (lf 8560172037099036901396) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069837) (lf 1117024659922944112) (lf 51129237069837) (lf 51129237069837)) (node (lf 516145) (lf 88519813185544) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 882783596853706764) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 1108016360284078102) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3375481) (lf 107763280150566) (lf 1006706695)) (node (lf 128105521160359) (lf 8855148809891132719132) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416455883) (lf 141300398063652) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091565) (lf 2015244) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81605370723237347941498886) (lf 900809546141335580) (lf 16510402630) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 8043618172535514284062) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 15570575464) (lf 5436465229) (lf 5436465229)) (node (lf 17114833131) (lf 8781559984283183562766) (lf 17114833131) (lf 17114833131))) (node (node (lf 1253401) (lf 900818892459933748) (lf 1253401) (lf 1253401)) (node (lf 11584834534455803985946) (lf 9372062977818008420398) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711885001) (lf 891787497707962376) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 130851816718356) (lf 3375377) (lf 3375377))) (node (node (lf 34636696870927) (lf 6715317483540607893520) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 141297310679052) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 1062930883167813644) (lf 1827033) (lf 1827033)) (node (lf 3440961) (lf 7305793443383040573466) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 1071964470836232234) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 7527055294175667142684) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 1157532867514368038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648386740367253582) (lf 8707538820807587446798) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 26939175854089) (lf 918823944785068062) (lf 130857722298476) (lf 26939175854089)) (node (lf 3557072917) (lf 9298140884738121613342) (lf 3557072917) (lf 3557072917)) (node (lf 14027432081) (lf 891787497707765768) (lf 14027432081) (lf 14027432081)) (node (lf 14020102025498287898684) (lf 7305586274501646270484) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 119307280490633) (lf 1116992774085738550) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107373) (lf 9372026963314640552008) (lf 12685107373) (lf 12685107373)) (node (lf 14698504347) (lf 909801896485928968) (lf 14698504347) (lf 14698504347)) (node (lf 3473689) (lf 7453232285785140805654) (lf 3473689) (lf 3473689))) (node (node (lf 7010483411371519295630) (lf 6420241635954756255760) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 954875284611965060) (lf 270348) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1925283) (lf 10334978060) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 16510042138) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006739467) (lf 918823943845543952) (lf 135255500324906) (lf 1006739467)) (node (lf 129754989985965) (lf 7600977378459460927516) (lf 129754989985965) (lf 129754989985965)) (node (lf 61028331806735) (lf 344097) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 1062927584633061390) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 954855490918711336) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 9372026945722454507560) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 8781289765007005958152) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056895) (lf 1062930883167944724) (lf 1056895) (lf 1056895))) (node (node (lf 102815008792731) (lf 1135017068199903304) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 88520216551438) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 8707773004689676255240) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 107762206408726) (lf 3178789) (lf 3178789))) (node (node (lf 24741763391493) (lf 9150503874056812068880) (lf 24741763391493) (lf 24741763391493)) (node (lf 57729259986953) (lf 1071945231530573838) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 111055640805388) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539285) (lf 16509124644) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 2483101701) (lf 3244399) (lf 15570108452) (lf 2483101701)) (node (lf 26940786663461) (lf 8043618169236979400728) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769540) (lf 891801247240732698) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 1062960569982205964) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000833945388945089052676) (lf 981874339165716504) (lf 8707773038774536716358) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 7600842271570151194654) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 141303754571846) (lf 122609439694991) (lf 122609439694991)) (node (lf 16712130743) (lf 8560172033800502018062) (lf 16712130743) (lf 16712130743))) (node (node (lf 17044108140551) (lf 837765199141748782) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622839) (lf 9298086849239174463532) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 7231799291609604079624) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 1107993270405333012) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 1144050655733727352) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 1157536164036034568) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826975) (lf 1062927584632881164) (lf 1826975) (lf 1826975)) (node (lf 3326251) (lf 891797393312612378) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543626759) (lf 3473785) (lf 1107996570148225062) (lf 1543626759)) (node (lf 828759099802173576) (lf 6641584557038233780252) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 981897982156300426) (lf 141300800765988) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104127393965) (lf 7453151216593801478158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113809185431691) (lf 981874339434151964) (lf 8781713139655863271498) (lf 113809185431691)) (node (lf 16174686381) (lf 9371783745845017919518) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 141303754883180) (lf 5436448841) (lf 5436448841)) (node (lf 17114554555) (lf 8781695092272004923406) (lf 17114554555) (lf 17114554555))) (node (node (lf 31337759301641) (lf 981883685752750132) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 8043681238323460374586) (lf 1548349) (lf 1548349)) (node (lf 52232909840411) (lf 9127100424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490065) (lf 7305604289999667413014) (lf 3490065) (lf 3490065))) (node (node (lf 52228882882575) (lf 8043483056850111528976) (lf 52228882882575) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 17247272972) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 82466190835724) (lf 1810649) (lf 1810649)) (node (lf 3547567) (lf 107762474844186) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325701) (lf 3506559) (lf 1044943972181000234) (lf 92919001325701)) (node (lf 59926403964965) (lf 6863008536317934354460) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849541) (lf 1157552658723962918) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090799) (lf 693632410356760590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82209907429036952849072136) (lf 1080953531370700830) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12617973941) (lf 8855211866882985787432) (lf 12617973941) (lf 12617973941)) (node (lf 8855378520966094717072) (lf 135249057120264) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153060608667254972) (lf 8781325800401094754324) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 7969822190145161560200) (lf 918836589504331834) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058205) (lf 8855419053356566134862) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 9127149576) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 882787994900447254) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843072142) (lf 7527046280379342618640) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 725160913396727822) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 108856349065228) (lf 15906676933) (lf 15906676933)) (node (lf 3244363) (lf 1044926379994693668) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1812062219) (lf 1080953530431176720) (lf 135255903027242) (lf 1812062219)) (node (lf 61026049810471) (lf 8855419025868775440412) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232104534031) (lf 1157536168062566468) (lf 52232104534031) (lf 52232104534031)) (node (lf 111225898279995991998988336) (lf 7231871352502177021966) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10182981059645284720644) (lf 1134999476013858856) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1107986675685179542) (lf 8855220876281263800364) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1777815) (lf 5682263782215928414216) (lf 1777815) (lf 1777815)) (node (lf 2105599) (lf 8560036929110215540756) (lf 2105599) (lf 2105599))) (node (node (lf 120409073885339) (lf 981896879892283468) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 88519812939784) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 8707908112678497615880) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 8781541974282720559126) (lf 3309861) (lf 3309861))) (node (node (lf 1315079681179164676) (lf 6346382606463792283672) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 57729796874249) (lf 135250735906830) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 344076) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375457) (lf 1062957271447273508) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 4630618117) (lf 3375473) (lf 15972810788) (lf 4630618117)) (node (lf 57727112241161) (lf 6346391615862070296604) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 1071945232335880218) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873101) (lf 1062977062656868364) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 17043571204103) (lf 1144003925751349272) (lf 8707908146763358076998) (lf 17043571204103)) (node (lf 3288703017) (lf 8043591150937750011934) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491791) (lf 1157555959674814538) (lf 131406606491791) (lf 131406606491791)) (node (lf 13872528070709319761976) (lf 7453376396575170412558) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10256632915856673923078) (lf 954858789453594670) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416524441) (lf 9372080991117006307372) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 8707538817509052563464) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 8560199058696801173524) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084564) (lf 7526956208386795044880) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564833) (lf 1157555955245629448) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 675621309442588684) (lf 778329) (lf 778329)) (node (lf 3522861) (lf 135250265276442) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 1108013062822887462) (lf 4764917767)) (node (lf 8560118009301034123400) (lf 6862963500321660567580) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 129749620129825) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 1107966881723219982) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206245908618) (lf 1144003926019784732) (lf 1108016363773739082) (lf 783713206245908618)) (node (lf 8855234388183685070992) (lf 8043699237328807100446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 2015393) (lf 5436416017) (lf 5436416017)) (node (lf 139654889947322) (lf 129751902421006) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 84626873552489231146975240) (lf 1144013272338382900) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 9150566947541339553850) (lf 8389107771) (lf 8389107771)) (node (lf 1810651) (lf 7453232278088559411208) (lf 1810651) (lf 1810651)) (node (lf 3277077) (lf 747680004066017302) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614550798350) (lf 6346391609265000529936) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459208065542299652) (lf 108862456250380) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1777873) (lf 10066509836) (lf 1777873) (lf 1777873)) (node (lf 3293509) (lf 108861986488346) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261177481) (lf 734173610343907344) (lf 135253218345002) (lf 110512261177481)) (node (lf 59926403915789) (lf 7600896313666168111132) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 141303754309670) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485263) (lf 7453178238191565750286) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114910844559503) (lf 774711505823563816) (lf 114910844559503) (lf 114910844559503)) (node (lf 103366442524820) (lf 8043681228427855724584) (lf 103366442524820) (lf 103366442524820)) (node (lf 51132995510293) (lf 639585916293333000) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093889002892771967038) (lf 7231817312605183361044) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 50031738724379) (lf 1116994973108994106) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 9372081009808703979598) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 107761266884616) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 1071939182068580374) (lf 3490077) (lf 3490077))) (node (node (lf 270361) (lf 9150359758868735950864) (lf 270361) (lf 270361)) (node (lf 179225630400518) (lf 88520215789582) (lf 179225630400518) (lf 179225630400518)) (node (lf 66528037642281) (lf 130849265975308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 135251070599204) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5033385995) (lf 734172511369134104) (lf 1107994373138202692) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 9372026939125384740892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100948774286038799349235726) (lf 17248583748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107217) (lf 8781397854696597929998) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525703317) (lf 819749701120606252) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655849) (lf 9371765739143089799212) (lf 3825655849) (lf 3825655849)) (node (lf 1827015) (lf 7231790284410349322248) (lf 1827015) (lf 1827015)) (node (lf 3162371) (lf 882786895388819476) (lf 3162371) (lf 3162371))) (node (node (lf 981886983952629915) (lf 1144026466477916236) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 725160912994074632) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 129751499767816) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 1107996569074483222) (lf 3227943) (lf 3227943))) (node (node (lf 30239321546759) (lf 6862900447727854010392) (lf 30239321546759) (lf 30239321546759)) (node (lf 114912455614661) (lf 891801246838079508) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020815994978472) (lf 1044942872669356044) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3490145) (lf 909835981346619428) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p32854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc37e8b7b166620c43d686f916d20d2c0ee86fb16ce1bb42e283b50766049c0948ad515fe0c0c1b5839715c2051c08180e916c227cc28b82a50d422bbe57785db236d2b8637b86fd16f62ccc3b281dd0df62d9c2e285c1076a0ecc1d78157175e478c4f9805b01ca2b84300809d180a2f140c381b8a3c71bf437b82a505422bbc8b48b1c975f1bf437b805d00c227cc1528aee96f71eb43b2874b0df21bdc37e8b690696077437d8b670dda17141da83b30612478450d91e30b3e146c5a78c0f024e04a456a8aff06d60e5c0e0809d01ca27cc5bd86fd0dee17041d7838f054a032c57781c100c22b54093815496f71bdc37e86fb16ce478c28d8b4f0b3e1d2c8f08a1b06121eb43b286f916d20d2c0ee86ed175e049c0948ad515fe0dac1cb81c1054a033c577806116f52b8602d805d15c1478e37b86fd0df62d9c18486ed10621a728f0c30903ba147c0778140a3bf077c2b280ef23891e264138788a387077c8e1474d906a1d323d7c7af072d47760ef814501b2476e3a688350e6547660ee815d0b06475e8ac8194a3ab20e43a8c8010ea1474e14e867aa3a3021400751cf8dfa1bdc1448666972f0fbc2398b96a39b322464d84731959472e0948154a38b0d2c0cb4ae18dfa1bdc57085dd23892b8637e86f715c22d3a8e4c7630fed21462d587358e9a20d43fd47178e2e1cd238dc71b0fe51d8e4288762a38f00ac1ea51c3828a1d640cb4b1f8dfa1be437b91c3163e2da28e2c5e315dd2b862ef8ae0963f185458f51c38dfa1bdc3088617163946fe37e86fb0b8a170420c85f8a33b104c1e84b55a33a07da5a9c6fd0df608c42fd47398e361ce2589c3b30dee46fc37c8b550dfa2d4c1d4826f1626184c5e451c1a32e2fd28dfc6f90dfa46fc31f4825877e46740fa47598eb221143a546438e2e209231fc6430b9618fa8dfc3b3237b0ea413247cf906e209c3e751bb805209028d6c3b923591e2e38d878aa3730f1423451b787660ebc12051b5810e003a8d9c3dd23630f048d7c7b90f8546b607584f0a3570aa4260867aa3530d1436751a78696159435086cf234b20c48d1c8451085468601283c30f821de40fc519f8f2e081a8cec7770f7f1fd43df47538e361d4a635c3a9075e0b62624c3af07520b5a5e4cc6b179209546204aff97aa1bdc1d983a9189231cc132825515fd466e03d8428a333020c0c14c81838605f238ec83d0e391e163c28c8107b9465e041800e82eb15b40ba81a2a32b17cc3564a49a32a0cfc19d8a48a32b28fc1a48a68a3130e5c34f88330f5d45d6265918882e705cc00746338c661742271c5ab22ea138a8c9c5ab0dba213c3fb5191985e1b7a8b5c6fb22d5463e0f2835106ea0eda8c6c37d22f543661d5839b21b1462e1a68334a3130f1420c46918dfa13443485187878a15bc23045ef8bde17428c2c6fd0d21460e21784a2964f1eb41cb4ab98ce2194254acab9014a028c54a4ab9957202845934c2f985e0e5a8c0c1eb046d45fe0f5800e9dfb0ba477e517d8e36200a8bdc20b05e12bc637786f315e120ce38a8832a2b316ac3ac88450ff106468ac81908f3321143cc51798c1617428bbc1e50aee068a8bac7f90fd721143f547ff8e321ffc2d55171869245c28b9c3c509e145c62b0861704c611443ce87df90021f7a8b7c397229230be3d5884f90a2213a3a1c83f0e85084e0f582128eab20b43aa4c2d985e30b41db516d8baa0f4a8b5c5f70d592ed65db8bb5076d45a6159835504c9459e0f381550b820eda8b2c60522a1458e30291618ba617428afc35505ad45761e28420a2b718142e851598ebe0e5c38c87b2989b312c62683b6a2af0dd419a51558df215d436b51538a5a0552882c429220a09228a8c5d70ba105560f38154839f078c1bc81cea29f1dfc8a6c82d0e551e9e42887a6a29718242e846df8dde161436f51498dde1b7a8a3c8450eb1451637a867922870e5c41288270f61450627584da8fc721443f1480d907a203289fd105221144f6885878e8e03091c3c68701101a187289dc701101a18625afc7810e8f20643a34b5b8dfa1be437b8b5f0c922d6a3e4c7f50f9144e6887842c8e0b1c140035137810210b489ad105049544ce03c827504951e5e3b7877a8e231c443cb51318f2a1c36003870b8e1a1c2a88bd117198144be3888784a22f07ec88b512d8f0a0f7c640c7110f951ca641f8728974b0f941f583ef19022e94895c02907a11f5e41687d6a25300940fc4791804a1c1e3c881f50e0e1dca3bcc7110ef1449e12b912583f2448e3b7878ca1eb001c87a81f88e7720f439d512181262f2288fc4030bf144760208206a23709dc1235119807209f41044cbd997a11cc64b51178df61bdc1d783a10d36142417850eda1da1af288ac187003603e23b7c83d0edd444e16781f88e4320f43905111805613ac08947a390321e8a887c0070fae44364168704a2171df41025109810210aa883c02503e944163ca87d98fea1f62881c473220310b487fc3df21fb43a43ea50fb8fa61ee641e87b8a1f307dc87bc00721eb1dbc41e86fea1e7008403f825f089643c60c3809aa1df111c1e150ed87520e8419a50eb8412438412550e9907e1f12873c82d0f21439613b90dd21c70824870c78f0efb20fc3be50df88e60f7a86ec07d04ee092a86dc041041143660f5828aa1af12f415385e10cf1) (ReplayFast.packedGroup 6 0x1ea43a447278f521c9a3a0c7f50e811c963fa87248fcf209c3f347dd904e1f723d0c8270f411e6e413879a8f9b20d43e647f1908a1fc23abc8190ead1cfe40c873e900720b44074723905a1c8a3fec83f100d1c7e41f871e8ff720f440245ab900616aa3fcc7fd0b551fde3fd85aa8f671fe42d547b18fee16aa1cbc7b3072d1bfe3d88396800f1bfc003470f8e1e001a381c703000d06ee0ed81ba837b076c0de41bf83b606fa0dcc1db0371035e0f080d68383076c0e044bd897a2da25a7c597169d2d962c68b6496cf1bdc5b34b4383d22d0a55bc1e7156d1b3e1a286ce93c307844f051ab8dea46aa8bac52922e9461e265918696b72d145ad40e983d203a2071c1e901c503860f480e081cf07a407341a183ca0682072c1e901c9067e0f2819e834707940d141d783c6075a0e9c1e303a51a3e37e868e8d1b1bf434650d78dea435a0abc1e702ad05460f3815082a7079c0a9420f83d6083a36bc6f90dad1ab637d86ac842307ac108420d83d60832375c6f70dd51aae37d86aa8d531bec35441d183c607420eac1e303a910760f4841c8253079c094517786b645da3c3c8350f0d45f636386c28f6b0e5c2d5917d0f691eae3d58396a37f0e5c3db87b4a04f070c8cc44ab800207d2252c27d04f6409a14ac4ab0b621292147c28f073a0a525e2c077178946f65a991bea36343a43b84a7d808229f2880c03b2201460e02a80be8e131c240034c65a3620f6a630c02507811cb63fa872c9697319463483eb18c12d2637c86f723052b7637e8add1696178c2ef8b4896971bf437d8b590bc22d2a64fc21f040d2d8e37c86f70a921aea574c02507852b7637e86fb15b92b7e37d8ade95cf327c5b18c9095bf2b9c57485dd15bd46de1ef90e90f1d327e23c847b19092d8e23a8c9e969b0f7c32888170f8d195632a87c6902f20b440b4ae78dfa1bec5a68b630bc62b9a8cec2090e17001c3858782a24300740fa4b5d8082448232ac82d102e1952594cb5d165219245ac51838d761af41d483a10a9a0cd289fc54b08792b961ef87c5800e1f1441f870295bb2b8c57285dd15b9205641f8814a24344b4104510d996211cc64651058102441257acaf70c8e2bd2635c44b04b62d1a5fac3eb077d2d1e89f8248968b193432580fa93cb27944f680a913852c2605180a515312a565a38b090c262d124f5ca9513d52f160d480370e5702c4003910d0e552e8e0ee80f1061605125bdc0490542023c8ee4b698dea0a9c2f0867a96cf163c375414d829a044220ec4d5057a039a20dc41b0b7e10725b2c4c323052d8626585690b9119e637a8678969f079c09381d69687134c0724b33853a19da0d2c1e503492c7e1a586cc963b00a42ea919c825304a418a8ab69627175c1e84aff8a46164c26285c895df180c336476d877612dc228471b8b5647240e043f98a2a0eec1fc4539837a14e438d876c95c307840488563032d2b560ee8347011e065a568c3a7074a133c07446cf8de215743674735861e147c2d5873502812ade293815294ff09cc8a24a7d8f0a081a535c02b001d292e1e783d30bae119251ac26508c218fa50dc0f10abe470a4f9c8290e6f200439b49e18552130406a49bb84ae30f2421c565238a1d6436747ed805210141e846a183be0c3c28f814123aa1a823afc56506961b3c0c9875990961c66400875e8e2b101403441098212003a2e0c5c114fa29ac0b18a348b83170455b815d16851c4e2ef830d0d83450c33d45c182be056c56843b5876a26ec04a89e0876b02440498a4a82eb101403240fb875216ec1da86f70dfa1c4c53f81a501f6009c0d189930df2003c0b98b7b02ea32d430286c081f72f5438a86f70dfa17141d983b501d227cc2dd83a90e2629fc0d181a50b822e8c0648bf5010603ec50d8049169e1c64015846108d210643038493087a05c406047198dee1bf41da85bb07521c4c53f81a30106210a07dc6f70dfa1c4c53f83a90b760ed40d2899301f6003a38ac6f70dfa17141d983b501d227cc8de8b130dfa1be437b8b1d0c7e2c7c89047138dee1bf42e283b507661c5407489f30e262c4c0488bd48e2717145d785bb08ca183c37b86fb0dfa2d9c1d983a107520ebc38981150e2a459c50d830f0a3e0ed407489f30df22da43768ba3234e011c57747158dee1bf4021871516c21c6450d86f916d215941a587ed0df62d9c28f830f0eb203bc5708b328eb307743ac47198fda2ebc38981150df21bdc37e8b69069615940ee86ed0b8a17042dd83b507660ebc1d4815301d6064c3af871910961b3c3078afe8fdb1c4c08a86fd0dee16cc1da83a102b2074c56a815d09b22d9238ac713022a1be437b86fd16d20d2c2b286fb16ce1bb42e083b5075e145c36588470e2a1fb427080eb01e22f123acc1450eb2064a607c027001d3016132863a978b054c50d4baf8df21bdc2a4860d0d75210e4c9800e8f5b0d2c2b286cb234a1a72389c6f90dee1bf45b485650f5a1c4c3768843178a1bf437b83b3075e0ea41d0826f163a2ebc6028bb504ae2ef2602cbaf0dee1bf41d483b304de2c7412d825f18552ebe37b86fd0f5a1c4c42186f916d215943768bae978b183c5d7d1a918922cca5bdc60f0b8a16ec1d983a9010e2bfe1358465163e2c4a3d6c6f70dfa077437d8b670e962dec59987ad1436147c187814115c303ac63547ad981e)) (q (ReplayFast.packedGroup 6 0x1bf437c86ed163627745238b110aae078425f834b0122475a595c6f90dee1afa573c3a90df21bdc1d08ae6960f0f942ed85dd0bc64afc57183e30d7204a401386f90ba214d437b85c50b660ea41d0800f0c12129c0418ae7866a1afa571c5c50b661bdc37c86b90a6a1aec30484a10bc617741f285db146a1bf42dd8ca3192a32ec1f5847318fe2b8c23291ba8f6f00a423283d08d7328d42e285bb19821ae464b846517491ae62ed85dd0bc64afc2e886090dee1bec284869b198216ec1d983af07520e8435c812922ce009c62487b715bf13642a68a198346044a3dbc5c50b66128437e86f90dee0ea41d086bf16ae0cd457391c08d73171466085b30bb617742f192bf0ba2182425086f70df6142434d80fb18f2146c1f286fd07421ae456f8a1916ae1edc187858516561a741b8882f905e213c36e46b987ca28d437e83b3075213642a686b924422d2c1338c2d04ae308c58352bf8dfa0ecc1d781eb047223ca63cca35196e141451a85c50b7632342328c78a44328d42e285bb244144ae0ee8347012a475a63cc3e5146a0fac1f78c7922562e728ddc3d107660ebc8dd51518c06454295cc6f90dee4ae295ec081226b44d463b52bb843a081295cc6bb0d7a14d41939136a56f07ac2e84825804a2092915c08124554ad630185d0a45748ac2144cad995a0fac64852b3835202c2958c215220d33062828cc096c70bd41084a35946a181c5b152af843a49c28f3c27d007208128cac0770e19456e28782f0993723cc47c864911c12cbe4948647124528d65978a348f231e441244b29a3461eca58ccb190dfa1bec37b8b2898ef02042144c2398e60cb46114c3d80de479a602c06f23292d16385820695eb1bf437b8af4965f175c37e86f907660ea43028c04965b07ac8ad4b19968a1bf437d86f7165a191c5974af9993632141f58c76946b1bf437c85c50b760ecc1d48a3495eb2c6457a8af8985b0ecc1d783a9074230f461683eb18652c665a286fd0dee2c543248b18a55b01cc12352ab806a1f12954c3eb077e4a9e8d783daa54b180c33252a38cc61baa950c2af01c94a7e0cf81a306ae044294ec57325370d440d1529985220ab410852978706075294ac061063e055a949c54d09b51f163e283daa5230f942fe528f818e030415780e8a39309c48e4528d88e610a2945c59909414a268d18b26a4d7205c3eb90e7010211e413d926b048d4a1e22383c308564a1626e853509b54a0e8988248a5030de419a41698e121d5c0b4527f8a9a1b1293ec6c50d7a15ac929527ba262091a93cc4cd230949de00387b921dd49d615b868ca4e7069c09242f980760be2938c03d040d49be26383e2a4db19a415e80c2a45748ac3ed526b8852185432852698e2220728b6c41322d9499e1e184dd09b5499600c80310e09498e382923b0fae2dea930c4db09e648fa92fc48b2451497687b81f4a4b71b1435d925986a61b5a92bc5530785495600b820b234d494e1ac86d6a4a30c5c35552438916101c1f14b6989b60f3c2a2924285f311d45b442f785f20e6c17b4b6996d20f6a29cc5830a71493e26e924da40a0f0a925c4e909b5492627584db079e13cc1ff923e96f70f945bd524781de0512922c5fd0bf20c8435552438a461442920c21d19a148fe29f85450b9148f636186d707321baa91dd205077d48e601880150e1148de263868ca46b19c42f25233850648c6115820ea45f0d7c361522d805e3922396c72d0f291c9e1df80990e4e1f02915c711048d48a61ff83e2a44f100c1f152258436474a911c27b048d45b6014916ca44311941e6521f802e471290ec76b072d486e13a80390411486602083dca42f1f9c3fc52158bfa17e4909c32124231494355520f8baa1742906c1472417009c0345209a1f610a2903c19b005948163dc8006a407006c38641f984ae07e2900c275048d47fe1f783dca3fb085410850ff807611d487f8428a3f704c400a803123f3048c3a38708a3ef00bc38651f5838602fa8f9c213041e071c8f8c31305e947be1988333076d47b62998110a3d715e41af81a4a3d320c48d186caa3cf032404c51e584ae47628f1c4c723c52dee5bd83e2a3c70aec8c251d98442474e00b81f4a3930b8410951c580621c328e1c289041d469e109821104e208548d351a988d60f8a8d3c707048d465601780c900261c143918098a31b091c8bdc21504e2083a5d1c7ff10ad2dee235842896d310a41f2843f07a12cce38190e907b9286e01d8a1a963f112c2144a1b88ea0f7a422c6771087190c3fc453983b614e2389c2a70e2506460ee8190907f12fc5bd47ad8de21eb239ac1df0e6920f60ee8842906b1bc48d3482d8ab24762413c3132319206628c8a1a8ebf07743af480f8a322e8a403c6f516650536013814c8d431bcc35043f9896e0fe238ac0290e291db62ad876c900b1bc458f48018de646a23fac6f523a51f4637d91948f6f0c4c8bd469f8de61a7a0cac1dd0329064e0ee8192832f07740cb46dd8dde1b7236dc6ef0db503460f080d081a70784069469d8de61a72364c6f10d9103660f080d881ab078406a46758dea19d2339c6f50ce519ee37a867a828b077c0a2414183be050209fc1df027d050e0ef81428d971bc436546cd8de21b3233bc6f50ced1e7e3db879e8ec31edc3b047a990021f423b5c8010ed51c3e3d4870e8e93) (ReplayFast.packedGroup 6 0x1cc5e0518f977601d463351718e9a1eba8b5c58906e606fa8b3c34b0d95456e38e8006a22f0eb41d382d48df703c407786faa21b08b464b806a9913132464450ed86320c44108426d88160f8a134c269074a09b2660c03b197b11d4572472788921c9a65dc06900c6148c26983b6996f0aa42608678996b0c3c28f814323b6035a3fbc4bb0ab61fda11fc313055a082c11f4cb1861e1a72656c59b03ad073e0e783790a060752655c3810b2a1a643754ca9810a124c21c4ca38c1219a2348c69124de461264bc3150421325636b85ad0ad61bac3624c91870e166c0ea4c8d899203a2644c2af017a03922ccc3850b313216332866d0562461263fc3e315bb162c56e4c7b862a0bc263cc597252d31ce59486ca98d3112490483c298bf15dc0d24c5d8192014262cc2890425315e2b783b688cf130c253446388ce16e42314c4f80b6055a626c69b1893149435645998b324a8a622c0a1009d3106118820e986f1a645b34add8a462b72619c3170d5930b61bf812b0b2e075a615c2b3069e0b72613c18716fd308e03c870e97d70f940354bd583d2078c05f4bc9805604325dec4c70cba0ac43474bb787d617941ed8baf8f9220225d2c0270bae13ac8e383d309b610442c58adc973f165c0e84749824a0f7c3a487ca973b14845cbc593076d2e4e333866d23c6083a5c4c54908752d862238c76968b0ba45a24b5b810a2d66306843a96af0c5c8b186ac96ab1a5c9284b53864245aa111c78b237e0b941114b518aca2d2e8d186cc9693159404a8617032a1d643664b4786121a72595c0c50186165c095837f0106074a58dc2bd01d12c6629981528caf188432b868c95b3009c0d24a378a661ab2503ca0715b203c451b4b178b9a17ea58ac54909b52c4633e8668960f15a42b784da95ff13a4089810d0636055257cc22f05d6084202ac05524912bde02a926095eb015491f4ae780aa47ba56ec05516c12a2e02a8afe8b9301548c743b780aa172216ec055076d0b6e16e83a305b501565d78054950b00ec1ed4a71887e28d6235843893772bf456746fd82ba29a237dcb550781015666080548df323dc479861311bd1bde2c48373232517161b991488b7729c455f815b167116ce2a6817c8887287c545815f15090ece2e786ba875f028c050922a8753173c35d81790d790e860ca89e101f71c5c3ae40b78cf227cc06b4055a22e328c37e86f70b8a16cc1d983af07520e8402a846b0942128c30491cf0cce02dc626405595ce015407d8c570df6110c51a8ae700aa32ac37e86f90b8a16ec1d983a904ce2c5c58a861108ca2c3237dcae700aa322465186fd0dee473423a866b05122faa221cae700aa26ea07dcca307660ebc1d483a101f6313451a8c5915ce1bf437d85f907ca17ec10a83b3075e309c11b825708262be462740fb81f60ea41d98a3504ce2b9c5a986fd0df617ec6518c730102110c8868af715ba11cc12b8b9324aa2bd257bc443146a328c8868ae70dfa1bec5a98c73010217ec10a8c91173e311401a8257002e4972221cae70dfa1bec5a98c7319460ea41d98a3504ce17ec10a86f908862e7c6588c4504ae005c58a8b1703ea184457b444399462b9c37e86fb0bf20f945a98c73010228d42218c41173a323400b92aa88872b9c8de83b916a61bec37e85fb042a110c3e38773160e2e4c619825723a52c1e5738b530dfa1bec2fc83e50bf608541ed8001006a2e2412b81f48887020437c86f721ce1f5c63b842d0896110c29a8b07064e1afa583c24b04920a645ad825722e12bf65a0815b14f52be6223882495ef31dc3ec8776905f20bc34f4ae78b961be437b86bb0a9a1bdc37c85cb21d92b8e01283be95bb30dc2398c32937726ec6344ad781022d1a4ddca35137632aa523c079015d284e87483da93bb200c30d47b7843629f2396c54b08751bb639680b08d7301dc91d40b784e24ae202acca3016e015451a86fd0b8a16ec2d98c950dda1ae42508cbb0ce211cc2328b508ddb328c05b844b17a91ae66398c950b8a16cc07d846b094631dc3ea90e907b6010462e8609239d03ee37e86f70c12199205bca351969015602a860916910156660805507ca1bec37b85c50b660ecc1d084a1016e2c6414680fb0d36082c56e86b908e6325235cccc10b6603ec37b86fb07660e8402a85c5094202dc58c828d0d360f941058add0bb62be4642922109d62e5c094802900d103ee66080550b8a16cc25080b7195232f407d41738c2e091a07dca350dfa1bec5ac8671196d02de2e28cc107ca176c51a85bb192232b463d83ef0f6e2e7a02ac05515c61bec37b83af074202dc8ad869a816f445c62f40558bba178c2ed8a350dfa0ecc1d783a900aa09041338b5715ad015e94981d280ab015c1f285db0bba178c95f8ae307c61ae40b9820f00aa01941d985c501ca02dc007405587520ecc51a826701f6160428d86fd0df21bb42dd802700aa06945ab89dd16362bdc5098a4703c212fc14d855706e20c3c1a587b482e717742f183a9076628d4133805701f61ae42c0851b0dfa1be437685c50b7611945ab8b1b15ae284c58885570416077c25b87ff15fa215c1b686dc80af2c1c108805b00ae0ea41d98a3504ce1ae429a85db0bba178c95f851b0b8a16ec5738159165605cc2328b4b16af2f245ab8c2b04b62eda5abc25704be2ef25a5c0fb0b02))) (q (q (ReplayFast.packedGroup 6 0xec457e51e983c607a44e085c70762130425f8ab1154e2bf62f8918494d309bc0f181e50b4e28942ac81e9138227e40ec85c707621ffc2d5884b0e721d4c5348ab1230a4bac2f88a81154e0a9418592fc94d309bc0f181e50b4e28942ac83a70b7a1b5c37e88050c264b8c22147358dae2ad2330c6090d89169e2d38657a3121afa2d3c1e903ca09bc0ae89b103c6171c1d885a714ca1a343658659149a031405086e117ed169e137815d03ca0e9c2de92e925ea195c13789f90a3e0c3c0f481e502ba26c426082a90dea169c2c181d9074e16f41d887b50dae099c52446578aae1b5c53445a783d20794137815d136227e40f1838f06e606bc0d5836f06d617045268a570d961a5453292f5098232d40238661147109be0f181e50b4e2abc39a8b3d04de0dcc1b785c10d962c92137c1e50b4e298c0f18aaf0b8e0ec439a8b3d0d1a462457e834b0aca19140f38a1704de2cfc28f830f0cae07a44f481d923d217042c4914910ae21643ff91bf096a0a6c59d865d164947a62e383b10d1a07a44f481e3155e07643658659164a2cec14d8587096a1ed22e2c5890b892b368f4869e8e6b079c2d38a1704de2cfc32b81e514c607a44f481e3155e07641d385bd0dee2b320d9c1b309820aa43da83970316063c39b875113c206a40a041b3855206ca37bc2a90a3e0c3c1a586f7036706cc0d881ad072e1cdc3a892f08def0d2c2b284c10552147c18787b50b5606bc0d5873913c2061c39a426f8cae169c0f38a1703ca298c0f489e903c62abc2e181d9074e16f4137830b06022b6c59a92eb0d2a2cf42e084c10dae2d4c57e8b370aca147437b46578b4e078c55781e5074e16f43788acc84df169c98392ff0cae079c50b81e514c607a44f481e3155e170c1d681d9074e16f41d88397164e1b248d18b370dae1ab457e85f10aca201459e861304de2c12983c1e3155e07941b9836b0b821a5459a52ff83ca169c53181e3155e0e9c2de834b159b1b5c57e46c98ea21cdc28e92fc8caf07a44f482a505522b6c9758b3c8b4f07a40f181d903ca2814364815b067a271c32b859f0b4e147428f8abb159a2c2497485c126064c148df82a505522a0c97f8acaa60b170c0f1830b16a62a0a981c8590db94ba62e183ad0d261aaa584c1e303ca0d841b38aa5153f1a542e0465783c61b240ad81e9138e0cf450283ad03ca0e9c32b8a83008e0a9418593030b822c2456584c125d2477407580ef05be2a7a974c1e303ca0e9c1d8808f24eb09bc2214b6f86160a94023839722e21cdc93a4b0983d2078c4e381d90b8e0ec434686590d962b0c0628a99096a2c241b18b6f25d14c0e502830b03d2078c0ad89c7054a011c19e81d90b8e0ec4377836722e246fc1cb818710b21cdc06c85a10982452456586450d19195e0f186c902b6281432b8301061e2a9456686970b86494234ac5c30d2a494232bc6c902b6078c0f2865706c60d841b38a99154a1704330c20b23124c0433086c2a6030ec41cf828ca3130e9c2de86d68d97171c1d8865b0d19195e364815b03d2078c4e381e50b8e0ec436582a105360aa42218a991596195c346865b0d891b2e364815b03b2462419e91bf109a0e9c2de86d70d920cf40ad81e325da1b2c56752ff8b8e0ec42fa9184a5fb012425f92fb828a49d60c380d8a313078c37a86f315964bac5664a7b8c1a1742364c1e5074e16f436486d714f545c602382a522e2051253cc043083d1b260f181e5145a0d940f489b7140a171c363833f25f629e435f86c90bb64624150829b055229145298a770cb649d28c4c51f061e1bc40ec91888d930c3c28f86f103ca07a44db81d90b8e0ec48c28a77055246fc41d869f109a1b240f283b10b8e461453b85dd14da21340f186110b761b2c0f285c70b7a15748dc8a74a5f71b1c35f86c70b6a0e7c34986eb25f3182436152f783d2078c4e082a915614bd60f181e51566057453346fd83c6079437e52f383d2078c4e084c1096a2ac432c8aaa93f3078c0f281e713f205744ff52f193c2061c0a052ef94f2056c56652ed82b615945674a0583c607940f38a0502b627f2975c5c7076217cc8c252e981ae4b9e38b86fea5cb0464180921d03811bf637e8ab4a5c70e9c1d88266a5c3306496fcbb10896307296ed2c500821f2c1ed52db8a420eda96cc02301ea0f0a900c56d0341314e12a81f4973301e49004b8b98a62e6410e8b8a98a7086c1108c52a5af09ec32852d58ae20d7c07f81a4a5a700740128450a5a315b40d152cf8256165c0e952cd863a1ab2965c2b501d14b2603b870ea58f01f438752c580821c3a892d12504914b0e1ae82ab04c94b0630286c48ddb1bb412552bf8876130c21e5277810249da95cc029079d4a8e2b4846498d701cc6355261898e1a3a92ac02f08f244e2924c4dd022548fe13489049903002464052218c1a496a200c40107a52e762618b07173a136a904c60b087947be2c6843aa3c7100c2ea85fca243097c89051db8dc219928ebc5c70b7a483c2e885d308d1474e0f481e30181473e2e181e90b8e079c031806b0052105a8e6c1e903c6124c06047978f2e07d28e3c549231d47060f181e500da471c5f380772381471e0f181e500da01fc03d85b317b5464e0f181e50b65463e8c9918ea38316cc60c51bda37a319c03e8c18a37b01fc0408c12a3770ba462851938102) (ReplayFast.packedGroup 6 0x10c023804915b62cdc365c5ef04811b0615484c10d811b1e260884323551abe0f181e514ee056c5654661808e0c2c06c818d237d194e1d78653167d197e1d781e303ca26ea32bc3670db9194e0f181e525dd193e1d781e303ca2cd4550815d14ad18ce02286050d8607ac30cc6050c650f263168664875f078c0f2817f18410dc6301867d0ccd09be301916082e71264904413d855219da07dc7590329032e15484c110890116022826f03c607940bf8c13183a07a41d385c70b7a0ec45d8826b04b6032c23292e113ad032e0f181e502fe09bc02283b1074e09ac60e8c131762096c0f489d513b626a419e855902e6160c0f3899d075a108c29d87f30ec2064c07580ef05b22742022c26f03c607940bf8c1302e630740f481e7008a4b7c60c80fb001202140658bb117b62e1412d844d0142027c0518065182a4ab41f281750f1e284c60b40fb887e2d62065c085176203245ed404583c607940bf826f183a304c0228257182101162e385bd019611941d883a704ce0112066c0fb01b1011606581e303ca05fc1378c1d182605cc2e385bd176211a4039813d019a092451f8795011a0dc40228bdb013e1c32022c2490f1a20343ca81e7008a28321b8c1e7141a00a41e48b8500922c0209ecc13176201cc0f281e7148a28440468371027a4ab43ca878d101a0ebc01483c9170a012458543af83ce2844022c3af170a011438643af810a07a40f391d300ca126430d8413183e19c460d437183ca29140468c1300e62f6c050809f027744c495640cd82e6160c1b2842303c607940bf826f183a304c5d88073019a2f6c0df87650fe204ec380813d810a07a40f1865e8277155c29d40cd84de078c0f2817f18262ec40398173183a0284123878d101a1874306917c819709bc0f181e502fe304c0b98c1d16e207641d383b103ce2ec413580731482283c5878b03011a15642c18365067a04ec60c8b5b0a762f6c3f987f1019603343b091bf0f6604f40c9413b96e207641d781bf0eca1da43b191470e2e064c30c84b506e21ec4123813b0f1a035c40682a90c351866214922b0fa61f6c14d880d0e1e186c02284c101ad169e185917082e716f41d386d70b4e18640b981e303ca05fc1378c1d25f21b0c3068c130c9e194c30881e3074e171c2de83b108ca09ac543465383c60e9c1d8826b151d193e19e81e903c60ec41cf86130486096c56789cb153a15641d0809d052118660f1865702e607940bf826f183a171c2de91e90c1a1abc55a861108ca2aa21b8c27103d2078c235837082e7169c0f181e502fe09bc60e866115821b6432782710d962b143318c1f0c321b1c32986c31036207430687d90e2246f460c8c1302e610a2327cac10cc2078c3278a9723722a6a327cac10cc2078c1d385bd0c9e29a456981e30cb24624563464f84de078c0f2817f074e171c1d8868d15622a346094619983a307c0f181e90b8e0ec434689c90db2193c409880d0c3202445d84ac18cc209bc0f181e502fe1b1435f860d0d8e46f45604a8d848609ac5464ac198323074970842922761f4a330c26f03c607940bf85c70b7a0ec457e8c730cc21b14346860d15822b2a639c46b03d2078c63986cb018a2f6c8c489cb014a2a721b8c0c506e131ce2de83a703c62b4e36b8ad295fb09bc0f181e502fe171c2de83b10d8e29a43468acb0d861834560cc19084a11945604a698d8e4be22d3c26f03c607940bf81e90b8e0ec44d28a69145e1a348c486bf0d9619642d34a6983c607940bf826f183a171c2de91891466184451486c30c1a119232fc271017d169e51080c514560dc60528bda84df0e9c2de86d70d7e0794137837102c6078c0af85bd074e1b5c519833f0aae197c0f489a50b4e28bc26086f503b20ec439a87b3234649d4366473583ca078c0f389f50a3e4ba4518465f84de0dc40b181e503c6057c2da83a70b7a0e7c2c0857f0b8228ac975837104de058c0af81e303ca16042e0857f0cbe28aa2d3c26f06e2057c0b181e303ca171c1d8868d0b4e16042bf85c10cb228aa2d3c26f06e2058c0af87350b4e078c0f2918914660cfc2ab86f103b231ca39ac1e303ce07944fa851d0a3e289c57e8a308b4f0dc40f1826f02c6057c0f285c707621a348c48a33067e1bc432281e9134a079c4fa81d90b4212d425f8a2b144e46e432e8afd0b822884518836705360c3c8b7437184de07a40f181d903ca0e9c2e385bd076227e42d38a2513821cd453492f5061e4bfc2d084c1096a2ac4555868d2372197436b86450b822a4c37e837105360d2c8b752ff8cae09bc4fc8a6925ea147c187873503c607942d38a250ab2076497f87ff10721a72985d2fb2613010c12052fb8ea61ce497d52ff84de078c2d3857f15564bfc32fc65f23d149d630992749933078c1f08491154e177464c51e9874e16f48f452ff8b6a0e9c2de839f25d71bac97592f18b6a171c28284a0a5d718348f4c6d70d8546e62e383b10cb21a32534c73503c6169c13781e523d246e453492e38b024ba42e0473583c6169c1d385bd0de21cd28dcc1e30b4e079413789f90b860eb428c851d155a2a9c97485c123721ab457e92f703c62ac48f481e913820ec41cf85db0bee2a04023830b01b21ccc39b87871052089433c81fb0c8a19241468a92a373078c0f489c103ca28942e385bd012246e45544afd8b8e)) (q (ReplayFast.packedGroup 6 0x18ac31088b70ba1062e0d481b110a2050a076c1e501a203b404e81e3145a07a44db80a114a6028c539818d03130ec41cf8663052103b60f381e501a227f40f489b701da011c51d804914da010c45b8045075a0ec430286ca81db170c1d68189031607940f480d1136e03b40f18a2d03ce27f41d6839f196a045408c82f514b106260f281e901a226dc07680d70e5e213c39b8a6303c628b41b281e713fa0ebc0c48653196a04640d68a590dba1a642e04189831207940688a6303c628b41b288b7008a07640c7823f072e0cec52282638c4a18d42e8423f83ca034453188b7075e011437a86af0367181431485d0831f079c0f280d113fa0c040c78a588313062435f418b8d56194a0c4c1e503c60ebc32f81890ac216ec0688a2d03d226dc0c58a730366028452986630c664c020d9c0d103ca062c539865f0312157453a81e3075e15842dd859d14c60cfc37880ed145a0d940f389fd03d226dc0ec92e514b21a54329830f0dfe1c5c06b8043009229b41f0917483170794068865f0312157453a81e3075e15842dd859d14c60cfc37880ed145a0d940f389fd03d226dc0ec80a325ca296434a8653061e1bfc38b87e701ae010c0248a6d230e45d421183d708fd062632f81e501a2298c19f86f103c628b41b281e713fa0ebc022860f03b21b34420884d109e46fc180830f14b2194c34a85c10b121b72076c1e501a2298c0f18a2d06ca079c4fe81e9136e0ebc022860f0b8607642d485a3097613042dd86af0c6218b432f8a490d9a21348df830b06020c3c51d8a590ca617cc61940d1875e011430781e903c60624502815b138e06cc131818b071a0d8c58486530a3e0e4c32f92ed100a211c424884d0e9a1c5c11f814525f6050c0c380ed096a2f14068423f875e06240ad81e303d2271c50281b304c6062c1c680450c1e0e4c976865f100a212c3648abb1092190c1b18a9906c22a940218047150608fc2ed85f523561aba1c9c3af031228140ad81b304c6062c58486530a3e078c0f283670b820d8c54c8361154a0cac0f489c7067a011430785b503b2171c1c986af09820e542218637157e02442b186f710521cdc3ef87ff01aa113c23b809d08462b0c33184a68def07a40f189c709820ec41cf867b027a177c3228a830cc3082c14643958982023c130879d0f321cdc41080d90cf6010c02385db047e2a0a1c9c1e303d2271c3168abf01222eea131c1e903c60ebc0c4815b138e011437a86f10d5e2b3c3168abf01222db20d9c1e903c60ebc0c4815b138e0aa4357804503ca0a84221862b0c4223542e8418b83c60ebc0c4815b067a28140ec81e50316167c28f851d0ca62aec97493050b8246fc981418b83c60ebc0c4815b140a062c180830f154a194c0c7c695031b4b04022418b83d2078c1d7818902b6271c19e8a05008a183c2e181d903ca171c37f91bf164e0e5c3cd87dd0c8621348a387510d922aec0c78b6f031a06cc3da92ed0ac6062c2af85bb028a2b243168043078a1abc21085db0d8106ce1d78189067a0114307859d072619dc35781b303d2078c1d7818902b6271c19e8a05008a183c0f2862f0c5a110c55f808f04c62b5422892d30df50e4e2ce809d03c60ebc0c4815b11aa07a44e380450c1e16d42e3864508fa2b0c25384230c0e1b0c30c8abf0122113a0c6c1d903120cf4593818f237e213437f871703d2078c1d7815b138e011430781e5031a03542ce808f0122110c2dd863703671b3432f418f83d2078c1d7818902b6271c19e80450c1e079425d84c10b761abc3168b510cbd063637f87b50e2e063c06a418983ce285c1ca86530a3e1bcc1c9818903d227a40f18aaf12b60ebc02281d9031a2cf415484c1036606bc0d5836f06d632d4592864f0c0a010c023804915b62cdc2f7823e831b078c557895b075e01140f285c7076206341b9836f0b822c9416cc65b22c61a3a0c6c1e7142e0e54329851f072606240f489e9008a07642e383b10cc2176c347818d05b22c140478bd0831b079c50b83950ca6147c379818903d227a40f18aaf075e011430781d903ca0a8414d8b05164a0634318865b0cbe2ce42e085650d9a12ec2c48b288cc31bcc30788350d3e2d0441d862f237e0a845824395872606240f489e903ce285c1d780450c1e170c1d681d9260e2dd435685db0d822cf43e885f115b601ac0238ba08727079c50b830f0ca60c04327895b008a170c5ab42d9831a197c2b281e913d2078c55780450c1e16d42e38393167a18c459c84bb01220b6438b87dd01aa113c04e80a10146108c5928b3b0cba129a16cc1e913d201140c6865f07262cf43188b39012206240f38a17075a0e9c3ae8ae123be03ac16c8b3087271594378818903d227a40f38a1703c62abc1d780450c1e170c1d681d903ca1bdc26086530d5a4c1c2ed91ab105220ac3218737237e19841808adb0c9e2d4c34a8b370b8214742c487f8831b06240f489e903ce285c022862f0c6e2cf459c80910ac606343ae819701d6445c0778b30831b07a44f484c10552011430785b50b8e1c5c3ee864313c2113c33b809d08f2108c32284a7167506261d7804507260e541a3818d068606241a58b0516622d043178b3d0e0207a44f484c103ce285c022860f0b8603648ee87370a3e20a4329867b0bb64b32380cb05008a18940f489e903ce285c4ad83ad0762) (q (ReplayFast.packedGroup 6 0x16ac3668165146506360f281e903c626940ec818d0b5612ec2608a290c6228ba0c6c1e303ca06320c4c09f075e0344076815f03c6079c0f2816313ea0c3c0f489a50de601140ec818b088606240c6c5570aaa28cc31b8a2883130ebc0f281e301a203b40b181d9013e1bcc0af81e9134a079c4fa830f0316110c45080450312098c519418b86760a848df4189813e0ebc06880ed02be078c0f381e502c627d4187851f03d2269437980450c1e076419f86cd237e212c15482a10ffe28bc22184bb0c6228a20b2c1e503d2078c4d284bb098228a43168a2e827f1fac3a540ed83d2079406883af01da05744d889f9008a05942ab85550aa61bf452e8a610c4604fc023818b147104fe02283af01a205942ab86fd01da05740f2855514ba188c2a98a6103d226c409f8a65013e27e4307818d013a02840518a4d14be0624362418b83ca297445681e9136201240c585ef14b506360f481e513621304154830f0a3e170c2de80d70e661cdc3a68829028a46ac07585dd09e20f1452d418b83d207944d885c30b8e010c024915d14b505960f481e501a20ebc076815d136204fc53284c10552160c04f89f9061e147c37980450c1e0eb40ec83b1031a1b1c2d58a390bb61ce4984818b01ad04fe0f280d1075e03b40ae8583013e27e428f86f3008a183c0ec818f035628e409f85ab0ff21ffc39c87530fba212c0d78a3f035a059452e41af831e07a40f289b113f20c3c28f860f075a0e9c1d8862f0dfa200452a82df01d605140218049048217d452d41ad83d207944d885c30b8e0a8404980d908a2010c02483b914b617d42104165831e183c0f286310c5a292436686fc827f03441d780ed02ba07940d58a3903d226c404f89f9061e1bcc02281e3097612d425f8a5d14be296c31885f5147e04fc15085c106e605920d5c045075e034404f89f9061e147c379815d03ca07a44d881d913f2160c0c7818d0976297431686fd0c62292402382a50c1e059436681ab108e1d340a1418f83ca155c2aa86fd0c5a29720c6c047054a062c2d5873901ad05960f481e51362183c0ec85a309762974318862d14921bf48df884d0d9903b60c681e301da2a040f489c1013e03441d7804502ca12ec2608aa91562187c31686c282cb27e40f181e91382011c15281e5144a1564465830f0a3e1bcc30781d925f620ac2d5857f155605845589163027d05862ef91aa81db078c46581e9138201142e383b101da4bdc14d8a9305b20632076c18d01a2078c0f28a250ab2232c04f83af13f20c3c28f86f3008a03b48b181e303ca28940f489c10b8607642e383b102c22ac4347813f0c8a4bcc32d8aab0f6216ac54987e30e721d4c97d80a509064bf402183d7083e2a9a0b0c3ad03b20ec4260930b0b5503b60f188cb075e03444fc809f008a183c2da83ad07620e7c2d085370afe2aac076813f1562058437592f10d321814361861904722d6c0c4821282c3078c0f28a2503d22704187851f0b86171c3228c99027a20a441586c925f629e4553413f8b8e0ec432c868e81db078c4659162813f03441d780450c1e170c1d681e903c607640f281e7013e05742ac815f138227fc559813f16a61ab43e88aa70bb603b455892f70a3a1bd48d588290d921ffc1808581153e193a09fc0d1075e027c0ae81e302be2a041d780d1013e057c0f381e302ba27fc0f489c1008e0a9455988cb008a183c2e183ad03ca1ab4076813f01b2023c04884431552189c8eb413f83c607a44e083ad0b861ab407685db03ce27fc02382a5061616f439987370e9a1f34414880f0cf62ab455885f1154e14741fe91ad028903b626084bf156217c4553409f81a20ebc022860f0b860eb40f481e5035a063c356809f01da27e44d8813f02c2130425f8a650be2296a0b0c1e903ca26c451c8047054a058406b413f83d207944d88a39008e0a9418581e3144a0eb42e186ad0bb6183c0ec83a7013a06a405181af14be059453286f523561b04414882b0ea21e2c09f822701d60b4c16f8a5482cb16d40f485c703ce17c433e806b0952143c5c1416183d207944d88a39008e0a9418581e3144a160c1d685c30d5a176c0ec85bd03ce1ccc39b87390e9a1f34414867b14ca17c40358a5b16d614741fe85ab028a0ee42a980eb09e22982076c3ad0b86034435685db075e07a40f181e503ce058c4d289f50362287402380ed145e17c40358ba081db078c0f381e5075e03440b189f503d2269402382a506160594022860f03b21bd426091ab103e20a4415884f0e6e1e2c06b80d9044e089400e80390e121c1439f872301da1cd432b85c081db00743a8830b0ffe05142aa8553222a07b404d409f875e03440d683ad0b861ab42ed80450c1e03b45a9823f03d2078c0ec81e513f226c45128a6514b605842c186f5055213048d5851d009220a439b87a90ffe035c06c83fd0aaa154c04f801f249908fe1d685c301a21ab42ed83af008a183c0f481e303b207940f3816502c626944fa8a2f144e1bd415484c12356147402488290c861cdc3d480d701b20fec1fe803b003e1c3c3e081b10ff2155492b41b181a20ebc0f181e525c506b60f181e525ea058c518418f8b860eb435540ed8b860eb40f280ed0fa2299a076c0d1075e170c1d681e303ca058c3e88a3081a3011406880ed075e079453181e9136e0aa435782a1148a) (ReplayFast.packedGroup 6 0x1e54517475b8f9a1d6a585d0730ba641b2584c07f160b01f48334b039d7e174c75c4b01888e2b2a3f7c27b04951d863b087ee95fb1c2c8f34adb893612341db469585861a52569c2c722492b3e3bb8acb8f7e1f645bd8ae2959301fc0408fa8958f061407c4ac580e2364a561c0731b952b060188cde93ab1c344ea4abf889a01bc9264abb807a493240bc81707850e0635e83810d852ad612b8ab2953b00f454e4ab3806e09ec93d46b9806e1ae2558c49d051231648e18b2b00be0f8a557c75702d52ab619690dc95570a2c334449385b2124a552c2e9223118ae12b8818892732a4249862b07c52a867db85d71f952a7e1bc81d2953b087492e4a9b88ea44024d8c9b10baa175c8624a998dae1af254bd0b30baa4212549d01b0ba6405a547cf890ba63e0a40cc07d1031027e04f91d502852a3682085d32079277603e89dc9507418c2e9906095033cac2e98f2894f342cc2e990b894ef3c7c2e98f2094eb1b8435e4a73804a007c6ec4a6d87d648ea534c03f1e91299e167912494cb0074039825521e9298e2e98e2094c309543cf8a5fa1ea1e5452ec2c50491296e23583de94b322dc10e8a578ef61dbc5064a5584be43d2529ce210baa3812526cfc70ba63f2a524c44d04be026a522c6e10d89290610e847e8f2f08743cb92ba85df0bbc8d34a3f889a493251dc0710e1d27763cf832d13b928e66e9801f1fc128de1448b92946b018c5a180689467389c2eb8e0494630b3c6d84a2f88fe45ec9564a2d844a1e2c4154a27859e3c1a512c06f0e19288e01a803f1a41288678a80211ff5287601f8f3e942f00940118ef0942700fc23d827b03521702506c021059e07da502c2cf13ff095c03e832d2249203e00b880e93f30b3c87a49e984ae1ddc3ca89e1a31a441a4eec7950491276e21f8a3507b527563ca8b9893a311ec57249cb88f62d324e4d14d0161270612b8b98937711ac57249b7807646524d8d08b0ba642220fcc021059e07e245bc2e9255d16ae17085aa90a3084c189820e908b3c542ea8f2890330cb4124433d867a2062421c3eb1a65210610782130626090240dc3db175e48d23b2c0351035186e3b2861a8cc3487c330483fa146174c853483d8a4e054240dc3ed07b5063e0c78066902f27743de481387d64a9c0c541638ca2058c95d480f8062203687b91e4900700f44014805802e008467f480384ee49ea3fcc1ab006248123fbc38303a518ce319866c8fe70fac3b787b90ff6441c0c586150bc90f861368231041e084411f83e08fd7087410d8cea8fc7111c93147e185ae0d5c08647df84ae01f487a47d18636149c0aa47b184ae469a3d4c52109e11e7e01f870c8f3b0d3416b4799863604323b2c8030ee508ae1ce83ab04562d8a3afc1770e711d762e586990d8a1aec1a991568ea70dd416e474b842647c4107474984620842393c3750e4d1ce61a881a08e6b10f495f8b968e4f0ddc10947138b7216fc27847018dc21aea37ec22d04211bee2e586650c521aea37bc7c107811bb672f8e6108e6397236ece47065a3902363c48b0cfe328a300c1e703ca042a1f0c3e10d8e1802365c2af01cd19761678e3c8c030f8430084c70cba1a32364c7c107851b1e15886008d83149c03446af8dc21a6a34ad1fd03ed198e21e8c7f087119863bb81f68cbf159c2b7843a8caf14ac354465380fe1c3a327c3eb243118d62a4838f173a10f2319c271257518ae56e843c8c4f042c8a981128c4b10fc1f2923a84470bfc11142f980f60be2311c1df25c918860f086c08b4f07842d3461f80ea1c9a30cc07b1981170603c86ec8b7700f45a245ab807e1d222d4c5632255168e379871281a30d8406845a183c21fda02ac02b00a9160e03d90fe8a63147441f4483869620f20b2c2a902c9032e14e80ca88ff00746294451802630f2221c34916910ff6378875e813f147c04f413d898204f211ec56522cd08ee11e83ab04750ebe30491da872b147c65843938c062c421c7c60d17110e3612d92ac87030e0461b438b808208121b1c56510090cfe19087d086570dfc96742df8a564b3216cc08523990b4e1c38cac84c70c8c51b423f8a4a2d520d8c4d5163506be1918b18835b14c494a41ab80320fd41e0418f863e054a0c6c67d0bf5062e1f58ae283130e741d582f082cb130406a89f30279058e40b877e82c3146c2ee869e81db0aac14540d186720bf437f40cb8c9619e204fc30f0d3d0116022809f0c0a1b0a04fc1e303ca0ebc06880ed02c6057c02280cb0a6e16842ce809f03ce27d418788a103d22694379860f03b2181430c85d1145218d42218093089e1f845dd832b0315032e0f181e5075e027c06880ed02be079c0b189f50a3e07a44d286f3008a183c0ec8189071606ac0658a330d9a212c3ff84bb098228a4517861f0d85032e022809f0de60ebc06880ed02be058c0f181e703ca27d428f818907160d845118363144206ac0c7879f06560e3c0f489a50c1e07641d8839f02ca1fe432181ad145206bc221862f145e032c0b0818c835f024c13041ad82ca183c0f181e50c5a06b451741ab83c6079445081aa835b07940f481e3134a0ec41cf81610cee063650e86450cc106260f181e5075e027c06880ed02be079c0b189f50a3e2284379804503120634221833b031e06ae2ab855514661864514418f909a183c0f181d903ca))))) (q (q (q (ReplayFast.packedGroup 6 0x266e0f481e303ce02a4052899a940311248844169981a00f401f8c50823b00dc0d48168823730340f181e70236047450052bf822e1c32557ca91155e2e9a958c02722fd4abe12d89dc979730345d88bbb17962e9c5df8a13865a284a956c27511f54aae12a8246a54f00ec386526f8fb631da528c08f14a1480e0f181e50a96021c0be4c0d952230328f8c3ad076208e22f7c1e90bdd2c7e03a8b1ea1c701c490150dba2b601423c2d0db00821e1262ac27521c644ca5c6c25522092bce5ff8187177d27964f291f118a9293e628926f1719279610d821f187526ae0f481e303ca26ac4f292a715e6023c52752a78142029455e4be197c244ca94ac02503ed4a461d3839f0a92011419a927b2325278e041919285272f9462885b503d2078c2e383b1073e323c14984a904fa278a912c5c303d2171c0f39225083149ee1d3839f010e0cd25e4c1e503ce13ac5e4527583d6483a937c3ef18a9497600b821b21f131ae2ef86a094fb08541f28a7c9523142465f49cf97ce2f8c6358bec935707a40f18a9124ba26ac04a89bf0152273a4d5c1e903c607944d580a9134949760f181e50126028c0488a1e952327640488a9093b307a40f289d9012a26d292bcb950262300292acb9117ca2d5c647521b8a120bca870d0e11906495464750e188ea11ec64e4be1a1c2486a590ca21085a49545f74a9183c6079452880a11455278e59089e301462a425eccbe317c22f6c59b8bd8a4ab11cc23c8be48bdf079c03285ef00c5491611b85fca45709d43cb522580c608c420b5209804a07a40f3923b000e0f943b792b100d548160198c7ea3fb0b2c30051f18442087c6124bad808a0e9c1cf8334955f2eec5d68bb1065a2aba8f6c3b1074e09928f4c17d0669479e00f923aa3cb07a40f38064a3bf09d41c551db8046007c5d451cd8b660cd24f5c47b07da07a40f189eaa39716d40f481e30b8e02fc06082890941471629a8327008946e6040910f18ed13be13b8473245513b627684ef076d46b62bc81a4a34b0c7c55b452b8a5647b28d1d19504260e0c16e519d87d646ca8cac211055a084a296c2290502083a0a9c52d02a5463615c80e89cf739ec73f84731cf146262908571076d461e3028609246d45f62c286ef0552191c8b7517181fe2ada61fc4c308c2118c2ba863a8fe310942aa87b30a771fc429d416d82da07525e3c3ab04c92ece5d98c3f04aa2f1a8b3c1eb05e14586446800ea2bb031c0725153899e118289fc2b504c944ee466800e9767095c12d8bb2a25f0d6c132511786a20cd2877d1a50d3d31962bc86d6976f1354877473d8e461cf2512c039144920de1ad82dd05660ad40314807862a445a3cdc3152395022e020821d004a0fac4098bb722760f6c63284b90f861f2c3b787fb225e07dc2f38207040a0d04181851725ba022c13088370d390986151879b0c86098413b8806a277204c30a8bb686df0dbc0df475386221d4a895c03916f5448e13b8204a233042c08885730345445e29391ca82a7040c0a9416b80ee05aa39ac65f0e69119e2c68466a21739cc7a481a91f39440626a868ea1ff15e40d150fb81fa0682877c2bd01c9439629786a8a1bb04c400a80f698e7174c63947358a421cd2380c6090e0143161f792aaa08311cc0b2503d8ace14842c583b69cc339841e9442b80ea1124215502583d640a280bc5950d8939861ea8add09b5397e2e68319063a17fa62bc3d307a2148462b4e5d8b9a4912720c40724de17e26e5d04f04fa4092660c92311f6184c4934cb584ae37d2658c5d314f532b612a89d49953021c6e14a9b810e3e4a3dbc3ed0f6d188e1b58622944301ec54d46218dea188230fc01f0c3d285e50b8a208c6b183431a44838de2120a59dc60d1675032e25980ca831b174c0c64175805205d2396c0870e59314e0438c52994709d47384c9f86360b5a363cb3d23861b1c348c2bb0d2132661a7833498bb0fd41108c5c8133012c04c4c7fa1ee4892249c085092519463288bae98e719f42fc4baf808243a43be83db175e0e2a62cc44924991cb6306872c98a7183489f4c3d84ae2772143c2ed050e084a61bc64b0bc928ee00f8a3a87270a241c9420d85c208541064c33803e375a37bd2c50ded30863c191e6983b00cc10d8ab1a2161c0a363c49d05122ac41f185230d8e108260ac67d0bf92ebe10a9290972f0c4c1794b89870e1baa5c1c06900ca0ae411c46518cde1942385c70b22312dee385921a96eb00e46114b6f8066327a5b1c0731b252d8600c91c482d706a40b54b5b84aa11fc891881896b308041254b5780f649525aad19f03e92d4e7bf8f2714b242d230dc61b03e92ce63e087db16712d3603b803703522d343844b0181022c024eac07913a92abe03b803703522abc3844b518346043a5a6c74702492d2603e832d0e1a1e5486e4b45880e1a325a0c49d04d92ce6223807f16712cfe1bd86ea967b12741448ca2967718248324b3996f60efa59bc03d166d2aa619681a915512cde19682e921c92cd601e82e923392cc601c8abe965741642e9905695fb087401c8afc93ab00e44ea4a49830e2922594c07d065a00e48989132964f00e49644b2580320fd4018923a963713741e047cf8d3e1f3c1fd45c183520cb42e04b01960227a258cc257048d2c4621f86b8961f2d8487d90ee945f09542248acb0eee) (ReplayFast.packedGroup 6 0x2b941f2846b00d619a452782711669097643481fd10c9043e948810e82cf2a441d6839f05e230348dd8292823b2a4412e410f821e025c08e816707aa0f4c21f83e50a0a0e9c1cf8335008a14d48de809902d21c3c3e587db07ba318c8848c8284bb2f645f74167874e0e7c19a84d9008904761cf810f012e0ec4004800b0052452c1468bd514de0e9c1cf8335008a14d48de8097179202642828bcb0e0a1d5408e81671831047604c8a6f0e1e1f6c5909254821f07ac2e88099181a0e9c1d8839f066a011408786070862182c219826b150e14141488bcb13562f6c5f28be3255e2fb2087c1eb22961744302810f001214142e383a7073e0cd402292a323da14d404c85b5076212848e58291155e26ac4e78bdb065a2f8a087c09703d60e9c1cf8335008a174430285c7021d045e19692cc821f4a8c26c83d4815b300423c8c068133025c04c801d00422f245d44099812e0eb41d383b1073e2ed400d8bc917f5025e5149203012e02645148117074e0e7c19a83e3085e011204bca29022e025c4f5809905b22a8c63e843f07ca102c537923a812f025c514809905b22a8c63e810f17862fa400f811d030e300c056825d004e0f948f2425d981a31f45888116815b2a8c63e8c0d012e28a404c82d9021e2fa401b8bc3003e1c148a681a90b86171c2108b9b019202b2087cc0d012e28a408b809905b22a8c63e843f164a09741f2810f23ca2ddc5be801f023a309c514809905b209741f2810f23ca29bc6068c7d022e10fc5518b2503ca079c5bb801f143d043e606809718fa045c21f8aa3164a28a404c82d903ca079c00882d116ee29bc5be924d023a13740c38b7f021e2e1c1658a65171d0b46008825d07ca303404b809903d2079c03591f107c611ac16883f1978a47245a642d19452026416c8bf084bb31f460680971452045c04c82d9154610fc168825d0022009c35c83bf14762e9c5eb87bd030e1c8c04d825517c50b466068c7d022e10fc5518b251452026416c8b7714de479a12ecc0d012e28a408b809905b231f421f825d23b61ae45f8425d83ce0ec4514811701320b6451a821518fa10fc606825d000200dc1df87c10ef22f7c8fe81f684bb045c5518c7d087e1eec91d409798fa28a408b8bb1003e303404c82d917b600dc5b88aa3087e07a40f181d903ca079c387870d0f821ddc04b8b8507e201ac0328215004e30445fc8ae315d207dc904851509be0d0416880f325b209744fa8999036e06d425f87b487e331f451481171762007c606809905b22f6c01b8aa30c49025e5518c7d181a28a404c82d917b600dc08b8bb1003e1c148a6872316e210fc0ec8c050192025c1a38419247649341f283f107e6157c0c991470f6606dc056d1a90159106604c8c7d181a045c21f8aa3164a306c51482d917b610645d880c90c0e07a40f3813110b6475a20cc5bd0b8e11a408b4099822e171c2de84690bde10645518c3118fa045c5df801f087e07a40f38725042a02640b48c512476086c5364099981a28a408b8725042a31f45df801f087e318c12a8af3172200c4932923b0e460262579c1eb1962473a536cbeb17211c9663e8bbf003e303408b843f03d2079c631847f04aa1ddc412872516c20f9404d8b9100ca009c57945ef954617ba4f5c7bb18f917be63e87bb181a00fc63e8117087e493426e8b15145110665518c7d022e10fc60685c70b7a305c01f84691762106400f8a6d183510665d68c17145231f42e185c707620e7c30385d318260024006808517b6452c2f78c1f05222e1420c89ea982728a43038bad087a15245144bad822e28a42178bac95472a8c5d8807318252a8e03e8071177529be95f8c0c947731f408b843f181a2fec5ef8c1100461ae2514c1170b8e16f42304a15933e27dc04889fb812a26724fbc1e903ca079c4cf89f70126266208ecc0d006e1c243ab811c822f31f408b87bb803e2f4208bc11702371524306804524f610ea08bcbd10236463c60683a7073e47b44df87bb133e045c38787db13f6304c60c8a15221127ee8c78c0d23da26fc3dd899f022e270e9279292937f270c4df499f83ca079c4cf89fa941f020c2d9499f83d2079c507808f133d059e0388c0d18022f9c0c3811d8352059c8e2811c943f493c08649c383d2078c0f28a1f1452023c4e14a1f83d2078c0f280950126269208dcbd1023632846388a3b0fb605641d3839f142a28023ddc4491941046e3dd811b065a31c23ddc1e923da30340f38c67178230d412a89bf022e287a08dd1ed181a00f4002811b1772312c2248a6f04aa309208dc1e925ba05640f183a7073e1eec05f80c104e211ac08d8449177644dc50ac535066a011208dc271181a00c400281e903c6079c08d9135171e30a421487d30f722b8c1f2806b04162a8c08b8a148f7747b46068031000a1eec5bb8b8f170e112412a8a6e8f77002496e800503d2079c0318065042a08c41f292250d8e2f4422483bf0f761ef43e087fd21ce1f5c3bc92df1852310c61d8c77186e092a96fc47f18e14b76606803717e14afe018803716f9474e01890f4950f02148e94a1fa5ba26724dfc1e903c607945438a1f012226fa586c0a9259929be60681e303ce09245078a87257e1e524f6c1e903ca27b4586808f14dd4b760f281e713ee0244507515b981a00dc039915aa59f09ec966d1310495)) (q (ReplayFast.packedGroup 6 0x10cc12a906308924132219cff70892402a218c379231510a60f58ed905d23bea200c00b03d616dc2d7852112121494291852709f613e448783e31206221417b840111fe10a40db8065057208e41cd831903ae053447e88c301e6046476c44018936123408d85cd001614842008909093a173c24981eb0266149429384fb09f2240c487888505ee23fc21481b700ca0ae405d84610d1e230c482890d02320eec2ee8f68885307ac11d88df0bc601346be44218552035a104c02b09d60112092c03d05d208245af8124883308a411680c487e715e41af81a0876f34dc1dac2cf1a150ec63048a44875b130c20683d0874f164c1e884c305210e7e38382488617102c03342dd8c1a124a16cd12d07150b4626284d1075d0a4e4b285d0808b01147304291808a315a13cc04509d909ae022918884b3011439a4251808a40f2105c0450ea507a602292da83cf01148d141e5808a20da0f1c0450cc507660228ada8393011431a41b7808a32ea0dac04515b905d60228b9c82e701145d24169808a30aa02ac04500a9059e0228af68273011457a4135808a2b9a099c0451515046e02283b6818b011416e40ad803e467204cc08502e5025e04181c9251d01ae03a8c68808b025c5e4806b04d6020c04391ed17a2025c60681e903ce02b40628c6717ce0114641817502d22e52022c06b04d6021c04180ad018a2f9c63380970b7a01142e384650bae4b740068bd10526026460685b503ca0ec41cf83d70e0a128c8a692b505223274870827b1566294452340c5818a01ac135808317c6026496e82930e1e1f6c04b85bd008a171c04384650bae003421f842908f24ad463640c5813201ac135808325ba0a4c38787db0e1a1e540228bd1087e078c0f2910918ee14d40bf83270492092c12c825504a22f7c2bf8097181a07a40f181d903ca079c236847504f202a4052899b134a04cc09881350ab21ed45b9817516d502b604b85bd008a171c035826b010e11942eb808325ba003421f809917fa30045eb8c230fb631dc95a80ac809f11d4216404582722fc40228139009e046c5df8bbb16da4b74149806b0132025c60685b503d2078c0f285c703ce480c5e484a317822ea423a81670e1a1c3c29a87950fb605fc63b8327259a092405089a1136a031409a8347096e20b208dc045009e2efc5dd8b6d02724b74149806b02b2026404b8c0d0b6a07a40f181d903ca171c0f39203179247b42518bc1175211d455e8a8902ce2714515870505420d1c2aa914d032a02c4501871904f204cc1cb404f808a04e40359203009d031614980990f89013e04b8c0d1522170c2da81e903b207942e383b1073e47b425189bf05a226ac0db81b521c2028c1458645018a04642888bc9009e275c4d489d3095e158c34b869913be0ed4379851f17461b7a027c9bf181a031408c81e903b2079402789b313ce0d1c10586970d3227344f789f106160a7c3799190809f0eb40f481d903ca0e9c04a89af04161a5c34c89a713720ed416a830b053e1bcc36f89ad10b20d048df404585b20f5c022853503c60794035817f064e079c04b81e902ea04e496e8293013230340278bbb16ee2f245d4813124721c0c96687470e3e09c413a8bb90426083c1708215188a047a027c1e7012e07a40ba8ba1012e2f241eb80450a6a47b416c81e303ca01ac0bf832702724b741498099181a0324062813117fa013c96640c583d2079c4cf89fb13ed013e16c811b23da09c44d580c9027202648ad809703c607941eb80450a6a01ac0be85b50b8e129c00681e703d205d496e8099181a0ec406286090262483c027884113c90b660f3809703d205d409c8ba716fa025c60681e903ce2f248f68bd702622852168c1e513da2764049809114850a4e8e3806b03c60794036817c82cf0264887816684d7464c0354167885a2f02022c06b240601ac0f181e5141e0114062c09717922ffc2828c0a808b30348e0806b01322a442e185b503c607940228c8317ca318c01b8c230fb610b42d9854d21c2144400680c4808b01142828bf6808b079c04b81e902ea30348e0806b013201146338b8f23f62d5c1748c6d204a31d42a680c4808b079c04b81e902ea29bc8e091ed02ce0c9c022416781321c3c3ed80eb00d607a40f1854d02ce09ac21692cd014a271a0b3cc0d24ae059a135c70f0fb62c34216404580d615340224169a4ae03244ce82551869059e0f481e503ce27f44d18a11011e2f0209cc9e300d504de01491d0823b11d48cd406b80d632fa062c097074e16f4062914a821f175c36b40c58bae1b5c380406b812e043c2e5806b0bae0e9c2de86d7073e0cd453a406b80d6043c04b811d0052079c04b81e902ea0eb41d382d7018a01948bf806307ca01b410a80970baa175c04c8c0d188e04e43bb81370f3e321a09cca0d181104de04c8c0d0ee21ddc3fe879f191e48d4645411d8762025c2ea83ad04820ec42e380970bae17548c283a70b7a1b5c2e183ad0d5a30340f281e7188e32cc65c8caf174219c41108a0b147a2bb4575813702721eb2062c09700561802035c3b1073e0e9c19a804500d60a3404b810f0baa170c1d686ad15220bc434d91c7013207a40f185c70a0a4a440b4928b018a04740b390e115c901ae8e3810f012e17541d683b10472171c2eb91850b9614146498169013230340f481e71666) (q (ReplayFast.packedGroup 6 0x183c1348257247e0b3c13c8911059a15440ce8447061215cc4528753032d0c2600585cd07aa381213cc06108da002c2e6800d0b9e15ac2b8857908760f540898279033a17ba13ccdab089a3c320d6c0610c1e24f430b826911f90676307825f089648fa0c3c90901ea2292030c19d09d201845138186833b01840c38a2700c211b400585cd0b9e044c0ce85770af2137c3209072830f1ff423685cd0b9e15bc2b885730ace24c4454883704f223f432080951be5018603085730d7105a61678ee280c305a4134846d00c205a447e82551c4d05a60308169076617342e781870ade159c32081ad04f3173c1a786bb06f615ea0d6c3b30b9e061c2b386c2830f0ecc2368061030e17340f585cf08be24d40d682b304ca0e641d18239160e18e449885f50cfa24bc14683bb122640bc13b908e835b11b4030893502d20ecc49e88fd035a095444480f10905098615987ba835b11b403081870016044c0d6892f0b6e0c7c0ab805b10ce12fc0218169076624f41a5855111fa095412780d901a72d2c398406180c20ecc23685b90b5a00342e780d30d9a085c32f856f04f242e48458e2704aa112491f40d38b9a173c25c406182d20ecc0c381eb0576034c130831f00c2460411c896f00b6176c2f989950a360b3c184887b0686154434f8831228e2b8456a897d122209ce318826884c305a41d980d3030e0aec0f5889d060e03bc13091810472010c2ed85f3132a147c0a2875110721a7a130c16901a60ecc44e80ef060e002c236810b030e07ac189832112a2265428f8efb05d247848ea869c81a7061c15d8169076616e40f580d30bb608e48c2839b07460c7c130848307fa09540ac832d04ca0cd448042618b9a173c07780f5112a15bc36740d3830e0aec236800b03d6034c11c831f021607761678f2881a71bc40c382bb02d20d0c23685510be617d4130896d01a60d8c423884910961d343ee871903ba25ec2b786cd130e18c407a890f04aa065a0eec719068607742dc8551096e1ffc139844f032a1db429b89870ace262a139c09110f24634021805b11360c1c92340d382d20d0c0c382150b7215442d285150a3a261c44d82510ade0c7c4c5897b2302010c02d887906c60244424884b0e2e1f7438c80d301b24b4c0ca80790542057c1cf42618686154440086731096146c28f85170e32223c4b4831f0ade46044b2805b10da0b3c5704169830e11b42a888a902d209cc45e82610bb617cc2fa88bb115e146c3394261830e05a4139833f0ade098415d85b90b9a173c8c286cf89be190219fc8bd057611b445485b70aa207ac45a833f0d9e22ec42383090a2e1d3433985db047208ec18f804310fe03cc0a2427388da22a40058571022609ca130c2bb08da22a42a8800b03d60e8c11c85db0be617d445d88af0a3619cc45e85710daa0982339c30921de20020b4c5cd0b9e0ecc0b484b9960e18e20b4c46d11520ecc45e83451172061c2a881eb0d9a15bc458816909720e641d283a30472176c41081eb0ce61fd4322828d114d1b3600582618226085a0b4c46d11520ecc45e83451172061c2a8800b04c2042c089831f0ace22c425c88bd03d6173c36186bb0d9a0dec0b4884884c311b410b88a882d305a406288a5055a095445382611bc9061e1d981868c5f0d7431782b704cd19d625c867a876715c42b584da84e71b4410bc2cf1e55061e23681870ffa15bc2b38961076624f445488e30696077410b8219043a1e64236893d0de215440f585cf0d761b341bd8849109a190c8df827312260a34322865b0cea24e23ccc46d11520e741d2857b866a05642bd43b392c21ff42b3856f0b9e061c2a885cd0f32085c10c821d03da1eb43208911114a241448586f1068a07741d9837b0fd20e9419a81590d9a212c4268719237e0654139809111f60abc43147e9868a1bc42dc855106f62664322899b121a196c32c88fb120e09d4139857f095e10948df87e90901266e32283450cea20865a58820933307ac346828d121a23ec25c827714fd25863fe88598ace20de2e786c28f330b3c3cc482d895e109424047fd8a7e136a22fc00b0b9a117c1ea47f183d60aac14647bb869e09923ccc8f711461e642418159065a095447388df069e0cd41ce82648f6715bc3d6457b88da24c449e83310886137c47e41878f66061c2bd856f0ace0b3c23685510b9e24f4454834b0d9a212c38c819504aa23f426f834f0d8515ee0f58fa1160e15042bd41878f6611b40f582cf1152061c6f447b388da1ecc00581eb02263bea3d9c1eb09d23bea3d6c34f09bd1e6647b83fd11451d5647b861311e5047e01e811e8ea71d6411e47358e6a095c6f584471bdd1cd66ea84471bb11c963008dc28e0f0cb46f9463592fe233c48d916b013a0284072886e88db11b431a86b98ada136a331c5cd00160f544ab86630866389a31ac2db0c6a11b400585cf021a0c6c16b834d0a7e1b0a34bc15b072e1c640c9466392c2185c4ab463588da002c1ac857905b61e6416b4625916a0eec45846018c02097c12a8fa88c03373412b8dc480c301848c045ef888e369a2e3c909012a25d22e1c08f012224122dec3550b6b2f1c8af44ed9146217445c800b0b9a07ac1f2804b0bc2019c2fe8d410f3607f445544df8b9a173c1348639056e099224dc57f095e1fc2236c4e905b5119618e82d68867) (ReplayFast.packedGroup 6 0x219c49c82a512960a3405b86650bb61a4c354494b90ce24cc0f5800d1226030c0fe80a519c102de0f583ab07364364146809d0c8a02da485c00b00c6134c03449098aa20c8418b8323058620e245ec5cd0d0617f245ac893009a259a42cc887008e2192426d03b04423f6a423c0a51cf520e64458577008e134c43448318ace07f402680471232134c43246e3876e211c426855103d60c5c19183ab073620c441c89290dc60a32426c31d0646002c2df85b1062e0e8c1cd86930d521bac92188430a22436409681c32231211e0f58d470b7e16c42a8839b04e207f442386930d52210c3754847862e20c44a948438b9e1a0c334483992a607ac1d1839b1a8e0b040fe82e912c624a43cc833521b2070c09648318aa207ac4188d7b1a8e20de10e8d3690630edc075855103d60c5c1d5839b0dc60a346c18831123a251c0fe8d4690631bbc2a88061062e0c8c1d1864d0c8e221c48a892306da13542f8868710ca246436b851d124e0d142d346e38b9e1a0c332455180c2002c0f58321063a0c5c19183ab0736238c41b85510a4a1aa437188ed106216c441c81b7051a1bac47088f90c9a360a418c3210aa21494191831700c2046c44188e50b2e04b446081191f211b8e29285510642173441886a58b7e131426385fd0d51154641b83210646002c1d183ab0d4a154441884c9098e130c03182650fe91546352832100c2002c1918843108e01a4269811b0dc61a9403088430646002c190884700d2134c08d88ed0d46220c18b88e503d600342e7850d0b2e162c460843d11e204647be842511d6154435d484790861a9441b832100c21a4c42388498a02046a423c8f911da173c26a88f30cca191c6c14843864223b43528837063a238c030800b001a173c18b832307560e6c03183b702221a4c42488430b2e046c266843911d6136447884251ae5210e430800b00c623b444188e5001a04b446080c10232028c66d483786420c8c441831d11c60c5c1d183ab073620dc4108843108e134c26886931091212e16088e6909323cc43088ed03d600342e788f90cca191c14688e10186029476148479106208447681df11ca23a428e804910c2135426788f311d61bd416088e7066a056424d854d11e1210e1908323110620dc41088ed0b62149418e88e3062e17340f583ab07361aa441c828d0dd6238447c864d108617f447484d50d3d210e47088ed001a134c43080c3014a3b1241cc5db0b62220c0ef88e50b9e0e8c1cd864524861a0c334851111e6397486c812d0dea134c0e18861066a0aa465b88e70c86034241bc52510721aa41908323062e20c44768061023615f444188e50b9e0eac1cd85970b2a04b446088f902320dac41b88e90be223cc33286471f1d20de46080430b9a07ac00683e5009217f44308837083920e61918317064214944188061023615f4021888311ca07ac00683ab07361a8c28586930b2e107c47c88c111d20db408c804910c2039c41bc09d018e0704146876b0c8a215c8a4483180c2164c08d482189921314400c8610fff012447447f591d623cc43085cd0b9e237c31e80930c2a334a3f4c5ef128625342f08d330fbb07b413288fe8f670ba46a4479983d61e6468e475983d61d646be87999a220874689475983d61d6479f876d84423d423acc21b0e63087c80c46d58096223a368cee5043e3bb2367c43f0b9a173c12681ed0126185c3208ddc8d9b252c49b82c112b51ae610e8d308d3b1a7469c469f8092218234ec2cf1a1919ce10e8d3b07d634f232fc21d19f517de69788431a5917be023804d10d916962ca86ba867b238c49788a9126a013419e457b91c207b447d457985d23b6a2bbc8e5009a250a2bac0f301de22d22b5c0bd21b1159e44181fd110d0cf6444833d125915461d18575099614bc08d832106460eac1cd90e50dae1b8c316850b0b26165c332841f051a018c0638b428a6f0aec03081eb0a4e0c7c08d8683047113a60f58b9689771bd415387aa89730ba448a448394ae081a02bc52109ee015a236c2ad05150f262e783c90d75117e03083e3089f164c245811a8877162c26d413b84aa007409d43fd83d6010c0248047125e238c2fb823a81a712ec2b080d301a903d607a80f310fd061e0c388fc8767173426584cd0bf1053e005814f02190d3e0f58ee51dd233e477683f5043e23a2184c41b04f20d3c6968d2f07d60c221a7c1eb04f2087c7e883f5061325b42ef896a84f323cc47a85dd11d106b6159918080c301847f683090b9e1ff42b885cd0ade09e40d6864100c2406c13c81ad0b9e00343fe865f0ade018412d89050896403a184c0611bc109e63fe857110b106b63fe85710f65065e777825b1b4101860d6819700c2183c236800b0b9a00342e785750ad615c4498843b07aa09a447e825f0e6906b60cb846d035a2c1c49841ad88da06b40cbc061032e09e4184819d1bed0cfe3ac819284f3065c236800b001a173c18490670cbe10ec2b682788613065c236800b0aee15bc13cc113144d065e583806104ae0b3c307846d0016173400685cf04d248fc13c89110c2224340cb830907aa0d3c2269085067e3c521a7c46d001600342e78e1b1b620cfe21d856d02250c26307923f001a173c32f8309089a386a184c60f04d215cc45285cf001a197c2dc8e1b0b86218c15e81b1230a2c74842419780c2)))) (q (q (ReplayFast.packedGroup 6 0x258e53883be92c313ac949495592963dfc283909c929714142848f7292134a7c08647d18fa2043245ac5cb0a96021c12cc25909b521f6293810c9093029402846a5870e1a9241bc3f3034215b435f40cd95aa023c066482f8dc2182433347e982b6064a3eec4bd0096178451647cd863e08da2c0c58106da20ba3d9c565069606523c5c049060214740a14789880a0f8a2bcc5791dfa3b223c3c639258618f2399c4e709b51cbe21a84370b9600241ea471b8baa447c90991e28dd312fc28e8049060e03bc8ee44e38a2a0eec27146e3855217748a245e98bd21a3c95a91848bd317a431491848dbf140435546d58c02370c7c9825b1f3116860ed84b5014614ce2c3871a86470c8c299815487f316843e683f88d4f0de40eb46a58b36074a351cc81232d19ee2b784cb023518fe26792ca89831a4c9084421898210822f8c63f0be2416412f8dec8c7f400c6eb825b1fc517c612b82551c1917be293811a8acf10fc30b83bb0c7e0f3c7004551869a14be1bb80c48a57007412f844b0ce2186a285c67d25490c862e59214862f13248c641cd8032007c66440cb8ba63052023c0470b26011c0308321062e0c8c065888b0a1615dc0e6450b8a5e0c76262811a839b0c7418b80cb12560c8c44580470aa2018400585cd06420e8c1d58069076e14ac08d84c9098e17f43f440cb808e154403085cd06420c8c292811b0992131426386a5121617f405b81eb1a8e0ba42848798816f17bc36a885a808f018405b80470a4a046a023c047039a154428580cb03d60c5c19185670f320ba46a3450b839a02dc030800b06420c8c034852f1092439212ed043043a4322065c1cd008e02dc2a88061001607ac190831d062e0c8c1d5839b111624ac4a381df0196351c03180690a5e439408d85f1129a19ec14689150c96410a065c323062e222c0ef8947063a24ac0e68047016e1544030800b03d60c8417d83a307560e6c12e806300d214bc872811b0be2253433d828d122a032c10e850b0c96328c7f5467b8b9e1ba433245f1928e0bec1d183ab230a1a3c32286e915de254c86c80b90dde2324132837311fe1b7c1a0829f185d09760e680470aa220dc6bd41cd816e002c1908323075609740e685f1096701a4074422587fa348a0e6c0b7062e0c741908551008e1a9c0e680610236176c2e782fb07460eac1cd8225054f16543324227854e0a7c486422580c207ac146841f019607f449182a7096608941138787104619ec30786d704ce3302112c1fd122609942bd40cb9256253448a82a7019620ac3c587dd044d07362ed80470aa2002c0f58321062e0c8c17d83ab073607344a38d4700d217c44a682a7096608943c388230cf2032c322828d1229073612e80b700c21a9c08d86a3008e002c190831706460eac0e680690be2142c0724649923a260432489848acf165c09641cd83d6039c3d98d13039a04b212ec047001607ac190832300c6351c05b80610d4e046c006825d0b2e03021fec1eb0f6509762a8831721b2097418b855121b2107c191832101ae002c03180b700c21a9c08d85db008e0c7417d83a307560ff42f88567122a02946784567854a252c0fe83b7123203ac28e81450e9e1e24132857b044d0ff620f85cf0cd20ff449181fd1299107e4a381fd12390ff61fe89150c96360a1fec1fd1b06191c2ca892881af159c4454047816e15440308321062e0c8c021852502360ff4023888b1126216c025888f01ae17c444c86e321b2159c20f46e383d600342e783ab0736030c060828d0b36199220fc1eb0b9e436433488590c96029473f4047816e0184292811b07fa010c2a881eb0b9e0c5c19180470bde21a443880d70be221dc2ca85970a16199443e812d10be4364323811910b207f47a943fd875602dc02180e70dc60eac05b804301ce02741fe855100160034190831706460e8c1cd8733083e22d4484804d0aee25ac16091850d1e1cbc4aa8aef0c8a25c419a80b906da1b7c0ac884f2275242604e800b001a0e8c1d5839b11162264160868f0e5e4584322889f0b2e0cd41b686df11020564427c8570ed645aa399c3ab016e010c07383fd0aa201840f5800d062e0c8c17d83a307361ccc445889311321cbc44f86ef06da165c0638881051a076c322867d0dae099c44e8885068a0a7c8c84733875602dc02180e707fa1544190831703be013428585f10aee1ccc08c859711991cce397897106da1bbc2be800d0e66165c0634733813a018400581eb001a0bec1d183ab07360a3405c867d22761b5c13381c112de240c3b18345053e1eaa397c1eb001a0eac1cd859b018e196c14643fd808602dc2a88061063a0c8c1d5888907fa0134433892f01ce14bc08d841f0dc617c449c46e38cde142e0f5800d0b9e0eac1cd85950b2e199414680c6883f14bc06bc6a90a16107a05bc551063a0c8c05b890911120ff4026886709a624ba05bc3230642242c2a8800b0b9a00342e7831d0dc624cc05b892f01ae135426789390bfa10e41e889310bc235746b683bb084a24d426c893681af0c8c18e832112161b8c44480b7125e14744998317125612b42a881eb05f60eac1cd886712960a9486c828d013a191406b872f0e661cdc427874d1052050c86b82e712721b7c32d893e816f0c8c18e832112161b8c18b892b0b7e12b42a881eb0b9e0eac1cd84d309a2) (ReplayFast.packedGroup 6 0x21ce4a6895d058224e2437c00b0b9a0f54437886d15ba21ca4b7c5cf02e22e6a43dc5cf0b9a10fc31c800b03d60f442fe806710f625ac4a1896f123218440fe90391a8608847ec487b8b9e173421f863903d617dc43d899110ee248c4a6804b03fa29fa4c8c5e10c22254684f83ed1aed21ee0f5899110f6254449385e1009607f46a04b6d8b8621ba54ac2150016019c2e685fd0b9e2ea430b8a9516da21ba30bc61717312ea60f58de51bba086c66945c38b86025443149118b862ea44868911055218441a580d2975307ac1508617068e38946f98de501a609dc49349b5936a21ba5d3c863009222125d2c1eb0572016c11b429b81b20aa414d89228ce7011c2e68ae0888717342e78903052622bc221896e883717340f585cf009617dc1fa867309c6106c2f48d651aee35046b6825f089a13ba5d0c1eb05620a325cec0930c2a05925cdc16f0d852e66486861112212e3e26a8b8e972f177c8a2484385560acc42184c511792e564a28957058224c25c8c6830b9a17ec2fc82ad098a210a19fc6830b7e17342e786ab1cba17ec19f84c5055a19a25c7c5cf09920abc05c8668970f003435986b103012e164a38959058224ca240c5e3207d0abe0f585cf09920abc334413d8e2e1f9c32180d50902112c09e4b8385ca4b9a5bfc82d0aaa485a5bec48f001a173c06184d50cd11596247800d050a037c061433f8d0617340f585fb0bf2105411b423d847a159419f4a1f855a0a32052ca1f118a029442f4a1f8152028c43245f3808e07ac2f98a1e96ef0874738484783d600342e788c9118a07f45bb84d3098a132c42f88d10872211a5bbc8d7204a17340f588cd0bfa178459f8e7c96e7002c26a84d100cd2dc600680bf0992031a5b6c04b09c52dae2ac8555116125d62ae856112e92d862e685cf0986131c31c42af855e0a2a5afc1eb001a0a3414782af01811e6600581eb17051db60f5879916be086c3b6483b90760b348df4b5f83d61e6479f821f1e892d5e2e685ff09a22c5a5a5c1eb165e09d413d884c965f07ac597821f044239925a2c00d01be02fa59fc27504f640ea597c1eb1cda086c73e4b25a00e0b3c78e4b2188ba0f42588c3190f392c3602386aa95ef13543324af580c24a6a579c10705b52bb60f58aeb86ee26b419a4a8983d62a22573c1eb090e12241474ae18bfa1ab256ec3bb0bed2b6e10d8e7e95ab05dc88b46178c2a185c4c84a29842e406a367c6cf1235264e0f588f312d6243451489388c931924597864d0c96264a569c2771d1d1636341858c8d9f238448988fb10ca1b3c4934ac39d7a36642268e988b1b01840f5882f075e0a2c2c68abf891e046a55ec29f14212ae60258862936b25f448289b511612abe37a86f3131d17de0f583f50bee088410d902a8bef07ac2fb8d5c954700342e784a923de0a52548c38506ee1af22fbc6730bed16462c8837902f20752545c595167d163e361858f0d7926f60ed81e113792a261ba82f2947b02dc3cc46d182ee45da32fc65f147a1b42543c0a11d6d2a162b4858b023529fe1fa86731a8128560268a151aba087469d454793c6151c08d4a7587da4862176c2ed05d60312538c027232d15b62b6929a94df18342a4843494db362412d8e6e82a70c6c0a9496392c62a1252bc03507da11cc3e2440384ea2e6401c913c875b100c1d64a51828e28b23fbc0c10fee030a527c27b244649a455c4a45802e47da521c7210f72026c1e181852491114612f844b08a128f610d82211ded28ee11081dc827f03cc18384e1027e0502518c213047128b60048064945702e463c446586b211920d9ca27036528a60f683f4944f011c624493581de03c449a4a1f857608e21faca150bee0fd41f69000942b34b47fa821f1fa1197e682865f19f1138e6648cd1043a4adc66544b7896e156c2714a118dde45ba504c5150a3a2822507c2cd0f6917a62db884d1a8916de10d821d1af106ce2f483a507561ab42db81b30dad282e0f683b71bb6087c6e84a03946237824fec073049127ee6f789f79c2e095c6ec47b3809a05123a9c7530f6527d61618ad293e3148c2928c7293df14041d784cd023527b6229811a883735341dc8d2b204a07ac6a8823b083608741f588e893d7175410449e7875648442e58321057617fa4f2c0850391278e26d89df89fe2766273811a819b0a8406649d7898a134c06049d3803e2afa329c03d0ca502b601f80ac875b17541f183ad0baa1fb24e7c14702592736351902706a2069205ec4c90179271e001800105d20cb487541cd804a07324e2c287232a03124dfc41d01ce26e6267863c85f3020403e8ac2846301ec3e487d9254e004417c40b5846202d24dac2a10aca0332105c34d041526ce2c684c3023526be2ff8b450bf51fb62c9829088271754014916d0fda09b4290856f0b260eb408d40b5841e104c0148b1d00ce133c8bf80b5254126b61cc83a505151fbe03c87ee935713d408d49a98a96114c22b808709d6139408d85970d97060c0be835118bd02f605e86ca934f0c44179884987320b5a102c849040926963708609075e321434292789347009c0a3899e9343467c0fb499f80d2018c2698416933b051c01384db0222043428183570ada0b5c18c81b68fc31f84088499b82fa1a9c0c049998a6a499a4c5c3a507560b5a4b8c21d252925a63e487bf07b6)) (q (ReplayFast.packedGroup 6 0x17340af92810d861b1464880c30f0e1b5a0afc00b0216165c03085230236132c26881330b9a07ac00685cf07320e941d181d5126a030c8c0878716ae09a42e1865713f6057c1a98bb914162f0a0afc6d504d2170c005810b0e0e256c458815f12ad05be0b885b504ce049c03085cf07aa05bc0d1929d245d05be13381270b6a05c42cb80610a46046c2688bef0266132c0958159038a070c5e5816f12de1b5c55785cf001a10e400585cd0c7a1e1c132866907560acc15481e516ae126c35c883910b220c45a5902487ab0184005929f02222f2c0d241718b6a099c09385cf00c2165c291811b0996134400585cd0b221ac431c83d502e2136494f43d584d2173c0068061026610e400585cd0b86042c26c83d5112a065c6d58da71b5e111c482459197de165c03085230236132c2688133025617342e7869b0cca164435a8b950c7a2b741ce83a519292e5603081330b9e165c291811b09a219942c8835d04ca0e745e4854d03a90aa65ca8b85084a1b3214ec29d055221925f7c04704ce2fb6284921097d7011c2604add84d2165c03085230236132c2688133001a173c33282f10b22030c32489730b862e641af81a292e709a40f58d991bea2b749568de6926b148c08d81b7082a08e2448c465008e13041d445b58b2e0184291811b099613442e685cf112218e431e83590b6922464488267024e173c03081330b2e148c08d84d1126a19941c382db00c2002c2e7890917c6136492986c2926b00340308133126a030c4c582f0926b165c0ea839907360b5a448c59700c2148c08d84cb09a217342e7898b112218e431e835904c922462cb80610a46046c26881330b9e099c0e181c503d6262c145866924a60ea4313c5090dd50cae48788df18d62432142c269110a220c448862710b5099e13383a507560b5c2cb80610a46046c265826702660e740eb8bc90b9a13442e7863d050a074c1d2832b0c8e1b5c1d4489581ea24d4454465783d6197c0cb88de8c8f1a4c375432b801600342cb80610a46046c265826702660e740eb8bc90b9a13442e7863d050a030c4c481d307560e94256832b008606dc55b80eb252645c436b85c3136a0e0e30b8e268657165c030852302361344265826702660e740eb8bc90b9a173c31e81d3074a0cac44a83828c4f024c39a8ba8870700342a681808657148c13383ab02aa01840998597073a075c142800d0186262408d8b5709a22abc00584cb179217342e7863d03a6056409581eb02f205bc24d85c30c4e197c5d489fb15ba0cac34d86b314162ee2195c5cf001a018409985970a46046c265843909a214445c483ff0e6a25fc4b9864712f1099e2cb80610a46046c26584d10266173400685cf06561444204840703a2030c3fb838305e2056433286570d660cc40b7863904ce170c3a986171c511d4e458875312f9126e24d88ec97d322743a9887e8caf4a4c2a681eb047604ac00681810cae2f2c0628be78d4e2bcc19246a781fe05420e8c5970b9e0742195c59700c2148c08d8133001a173c16882f1018607460e882d30d4e49fa178c1eb07060a32095c59700c207ac006812b185a0dfc0c482f705e204cc291811b05a2134c14680c285e30cac09581eb05ee1a645cc837f05e20c5400583110216165c0308bb3074613d408d871325252c864768af109351c4e030800b0b9a1c4c59086d697cb12341f14be380160cd41a8834d02152f7e6bd83ed21452f6e2e681eb230208ec15d85f897b3010c026804911c6219c15c918097af251c48a864d12a52f5637082f2978f173c5e3866681e322ac47f8943129221a425f80f10abe01240664bd190fe2214047885a83c307840ef885a97970d7c4b74bc9801a0ad415580c2978f173c31782b7026a1af2142c00d0b9e0a149364bc584fa09ec8124bc391c61be4514493581ea24d44444bc1977e1ffe05b88610ffe220a51dc1eb009a0fd451d8888977f17342ff83b71276238c497892d0bc635441968d24977717342ff800b00d2220c474827910c201246bd48958dae25ba41ac899110a184c44e4575808e0bec47a88a311ee09e437c883481eb03d42ba8894977323f445488e3127224f4433808f0c262ea25dacccb248233225d9c3a30736173c35e86bb02f20cd22c8c5cf0d7a0de42c8421f8bd216dc7ed821f202916460f5800d0b9e1af435d81790b224a040618bb1874a0a325d6c5cf0c6e1af435d837902f2326256ecddf1bea095c71245c395ba170c4824197832e3692570c1ad15c12e6e4598871012225ca3e2c4750f892e662e7817102de1b125b6c00b098a01942e685cf0c7a07ac11d8821016e1ae46998cd1033a35da410c4c50016132403388211105287e4c185df13010c26184827921950c260f585e9061240524c4c1eb0706287a4b5c96b131e17844b6496b8bbe178c4b546b983d635b435c8d3e8b6f07ac69a85b71a8925de31e86d69043130c41087f4893723d4430888311d623c428f849a8e0f07ac11d85cd0b9e18f42e1870712ee197c4c489fb914a23f407788849313173c00684390daa256c4fd8615084a26024bbc8f30c2a237a383cdcd17521c1c47345c395ba170c452490191fe240416088fc92b725dc4ad89890c2a1c1a56ecadd011e2db256ec85d012622c20cbc19704aa095c6d74a7f976631ba4c8c869058221aa24dc1e10935) (q (ReplayFast.packedGroup 6 0x131c02b811a82df01241d292810b2e0e740ea81d307560234126815f025601842e7816f04ce149408d85650c8e2a620b7c00b021617342e7863b02de002c085889517da058600580650b9a07ac5ed85ff01b3197c5dd408d8092057c2cb808d04d216f406c839d056e07545e480570287002c08580610236130c5b0814302e103ee0f58cf719fa197c19688e6811b027c024815f00160194095859700c2173447f890310c62e9c180851d097e03ec04680d111be0a9416d80eb1212477429085c30236133413385fd05bd0236452800b03d6042c4fd88fd19ee331467d8cf919fa2e041a18071011a0b9416085a7073d03ee005806502c2237c06880fa82c3183c4318903097e14741808ba700c2002c152816105b603ac48491dd028a14842e1874f0236190c26684bd1219058600580fb821603ea06cc09f0092057c005806503d6173c13485bd04ca1eec08583a30da608dc35e84c1177e02dc400409f8092057c005806503c204ac2cb81eb1116223c42d887f013e2214134860f0b7a222417e834301b209943dd83a30da6223411b889d06c2220c3788363054a4a2206cc29705660aac15b888301ae1f7444c409f911e216c25f887f001601940f0808f013e034444180b705fe0362068c1eb0632262c11b409f90b621fc04782a1111e12fc005806503c2042c4448161016e220c04f918107360e8c02381d52502226c04e888d0de6035438b80d0813f0e9494082c1111901260af800b00ca04ac2cb806103d6056404f80470a4a046c448810b0092222c42d887f11120bf41a18179049a0a840478161016e220c2f9823704760ab444c83a50bb6221c37a83690322188444a8713106905e6005815f013e2244085852502f10126005815f013e22440858525025601240bccbeb0752050e023800b00ca173435680fb0c5e06b42fe40fb8016019448188fd174e0eda077c525161901262cb80610a4a046c2568047001601940f08049125e24ac454886717b20c0404780d996f20362024c04702b2002c03280fb009222bc047886c8093165c0308525023609342e184c3099a0d04183800b021612b40f082a90a3a03bc024808f05261a7445988b905ca1a4c8be88be81df0d040ac885d10ee21c407786f5132205e443a85590afe45640c940fb86820c1c005810b00ca07ac0a182a902c20134024886110ba08dc077829701f5058666482cf1989050e1a0830703d6250c457886d01de0a8407dcbab1b460b940c8409f82b2057c0058065025607ac0a1816101f62f6c11d82bb07460c642ed8265021609cc04f896d111e250c457886d125e023c07781ff1b45027e095815f02b2050c0b080fb001601945ed831903d608ec2ed82bb07460994139809f113621e445d81c512760a84374409f8256057c005806502b2050c0b080fb17b60bec18c81eb0476176c15d83a304ca09cc154810b0a36027c1878bd111120b044468179112e160444f8b8717d10c3e0f5804910ba219c07781ff204a368c12a8ee48553222c43488ab125603bc298409f8526146c37981e1013e216c43f84bf01b10a4e0f590251a520954665409f85d2027a139c00b021601940f588ff121e240c4fd8885174e33ec0ffc2e90d4103ee005806503c223d447288e91106218445186f3061e012425f80d911be03ec13440d983d60d1c150808f01b22e0c66540fb8c1e18bc31888f711d615841a58363012203ea0b0c14302be002c03285cd0b9e085405b85ff03ca05840e285e3115e21b4048808f052609cc48141c590f222ec048808f12f609cc48741a7929e178c4a1416182be002c03285cd042a17fc05b81e5028619bc0958d511a6609540b08869115623fc0488273128905860af800b00ca173410a85ff016e07ac6a0812b1afa0ba40ff81fd0d361b8451e85b70a1e070c6b289cb19d5050e0af800b00ca04ac2cb81a70b9a07ac2fc81c504ce183c14280b712d607946a08d511a66086412a849b055212f40a18823113620cc0b042a983d635040958943120635f40fe8bad0dc2108448c41438a3a12f4154882910d21d441748142893707ac6a0812b129a24346be81fd175a1b844918421870e1fc2154c51d097a20a439b87510842050c13a8124850b07ac00580650b9a17e411d88e511d2220c430827911e601248d58d4110520ba43a8878a84cf07ac00580650b9a17e411d826904ce23a444188df10c209e44518049011e3342133c2690b9a17e40058065016e07944b58d511aee096c47f8d3304b601cc00e89f483cb07ac5da41c583d6002c03285cd0bf208ec2e7872d07a205c413482850b86071405b84e2838b23a434f87f482e307ac00580650b9a17e411d85cf0c7218f436982651316042c5dd865f112a05be389826a82bf04ac2cb8061001617340f5800d0b9e04cc291811b09a2132c133812717de2abc0b8816f02be05640c081c50c7218f43c386b304c219a434d8649036e2d5c24d85b70bd21cc442641c584ce057c0e181c502de173c03081330b2e148c08d84cb09a209a42e181e50cd225cc313864883cb05bc2cb80610a46046c26582690b86099c0af81c3038a056400585b5024e042c0b884d117de2abc09981eb0b9e0a3c145866517220ab45c381b70cae126c5dc8a0b13f5057e0b781710b2e0184291811b09a22fbc2da8267024e173c00681330996) (ReplayFast.packedGroup 6 0x12400680bf00c2002c2e78067081204cc20a84390cd21ab404f88c110c223b447388a30146056c376409f8b9e19a40068049017e049c35886eb0d32211c43986cd013e04f40c8c0a5178a247209ec5cf0cd2003421c813d143e2e6c6ca413d8c961bb40ae88a6813f173c334800d017e027a093c5cf0cd2012400680bf0c92027e0c880a51d85015e2df84ad04d2173c2e6863906ba099415983ab052e01243c3800d01b602fc1268061001607ac3968057178e049c0998649027a027c0db841504c606440528eb716ee39fa0c8c1eb143e097480a409f80c204cc1f2800d017e07ac095840d16ae027c11f8191014a107c821419195b633ba09ec6491182218447688e111f223ac47985890b8a02a409e8854825707ac10f4127801a02fc00585cd00ce17f435680bb193625ac0718bc5123221940258d7a81c72cbc67540bb8b9a17f4005806703d602ec4b585e9202902ee2e685fd001a02fc460886111c209e4543409f9a6a40347fc8ddf1ce2032430f40578092003435986b10305012605d804900ae027c2a685cf001601842cb8bb7173e28ac0ea8c9109b2049c334839907361924284929f12120b540d740bb801601842cb804900ae132405d409f8092165c030809f0992046c068c52109b502ee08d85270175027e04f80570092165c030800d01c625bc1d4899b070e04ac08d8b8f01a104ae02b809f01c600342cb896f09ee266a071c5cf001a10f4024859700c2002c2e680e3099e046c13591530a460f4a071c05701c60b4c024859700c204ac26a84f7023504ae04f80e3170e2f2c02485cf00c2173409540e38b9e165c03086c501c6046c02484d50b9a133c2e7835300c204ae06d897681c7012402b85cf0d8a0de45a7859700c2002c2df80bb81ca038c15c81b6813f015c2cb85cf03aa32441bc86c480af165c04f80bb070e015a06dc35d227d02ee02480bb013e148c2cb800b0b9a149c2928521017204ac03085cf0cda1a6c0c881b701b617e4324879907460c645d9814d235a06be44a8f3081b701240058597013e018429185cd0b7e0a4429080db162a454a06dc191013e012405d85cf017219b42df80db0d1a17340d786bd0f5a19020d7c5cf009202ec04f85210322036c05c866d0b7e1a34293800b0b2e01840db868f046a1f8416d83d5112a1494095869b03d61b4c06281cb1e5e15e45eb4191809202ec05c809f0a46165c00585cd0b7e0a44292812b036205be34d85cf0cda0f8c2e681eb0bf219240b7409f809202e405d812b0b2e018400585cd0236134c26784d501be03745f28b7d07a2027c32480f10b9a07ac2fc869b02df08ec184409f8092165c030811b09a602e45be8be501ba037c5c4850903d601242cb80610236134c2e684d5070e191c2fc823b02561a94949854d013e2f9c1d1913f02b207ac26985cd09aa17e411d800b099e0f445c3844302de25ac5ef85f682df23d428d857482bf17342fc896b12a217da0a9c1eb0b9a17e411d8153106a1be402681e482a707ac2e685f904762ea413c8e1e813f0034062813517960602024c12b0b2e01842e681eb001a173c0af8049024e149c08d84ad013e06440d7809d17ca144434d86e1070e1a94949816f038a030c2618153063e469411d823922e203ac02182b3170e26d431e85c30705054e0a981590a4e002c2e685cf00ce055435383ab07462e1c13286410d9e170c22184ed0ea62a544888860838b002c17889890756019c0aa416f801a131c0b741af8092049c0e84191813e165c03080490a4e046c093815f0b9a00342fc8b57098e1a0c4c480c303a1027e2cb80490a4e049c0af800b0b9e06bc0c8809f08ca07140e98a9f07321b1426c90ff02250716024812702be149c0c8800b0646019c02385cf0d5a08cc09a927e813f0ea404f41918b2e0e1c0c886930a21027e2cb85cf0d4a2a7c35e40498092027c579809f00920d5c0309293034506462cb80610236117c5f28b890a1e075a05bc96b1af5027e0e29293009207145cc8387013e0d7c0af812b0b2e018413586d717d6183c005806503220a144b580b6832307ac34486870322031205bc00b00ca17342fc8285016e35ea0f0c00b00ca17340f585f909ae08ec410896b16d90716024809f02f30d7c87f40d18a122e2204fc04902be25bc046896f0b9e027c26c86bb0d860e1c5f1409f80c2067a046c00b00ca01840f585cf0222068439c83a507461af411b84c117810126030800b0b9e012404f843105b6242404684d90d8502362cb80610016012404f82db1212148408d815f00ca0344046812b0b9a11941ac92530bfe0b5c307839b03aa05e414280b712d6355c0f282551a6505e600684c70cfe05be5d080c2813f057c095800b021605bc04f8179112a06b600580650b9a07ac07885f902c2064611d832481e317340f580470a4a03c20bcc09f02de002c085815f00ca04ac2cb80610b9a07ac290811b09e20f4422e8267008e03c692286ac813f002c085815f0b2e01842e6809f0a42046c26683d109e1027e04f808d049a04ac0af80f10602002c085816f00ca01840f585cf02f20e641cd8379070e08dc35e86d70c5a170c501833c82f32254005810b011a0934024859700c200340ea81790236131c26680c30b862e8433f819682f3165c02b416f8092165c030800d073a07540b782b10186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xade1d183a50b9a17e451881e502dd0ad629184d302350ace2e7858b202d05be0f5816f05532f1459f906a82df0b0448b40db801a012406380570b9a173c06d816f05520acc324863d06f61acc3238335074a0e8c1a6835105562d0c2fc8a3103ca3ae41428bc5198215ec80942ab801a031c15542b3801a031c57a8bb70557027c2e18d9a855305bc06d804900ae16bc2ca815106a60cd41cd86df0c92018434d81a3054b00340638bb7013e170c6ce416f81b601840b7859502a219241a9829b8c5a1b5a0b7c0db04f20124030800b0b9a05bc08d852301f505be26784cb099a19241bd8647066a0ecc0b783a5074628c213cc00d0391036e00681c904f2036c0068049018e018400585cd1d86027c267829b02a203ea14dc00d018e3b0c04f8353066a0e740724285922624cc05488c684f3036c0068049018e015c03085cd0b9e10e4142829b0dae18f41528bb704f10a9603081a28537003402480c701b6173c21c8285066a0e6c3ce837b0b9a0c9c02b80610c821aec26c81a30b9a09cc4b9812d0a12170c5d29211176e17f40f290ca850b0c9c02b8049001617342e78399074a0e8c1a9834d06a219044b985c301ca2edc07085bf050a044c139812d00b617f45e186ad12d64322139c00b02262adc13942858b7e015c2e685cf0c82002c1e8806109b213c435d8be30982016c5ab81e5218642c40ce901481b7015c024829b074a0d4c1a880db05090a6e2918327001a01240638057066a0e6c1ce879d05360a9415480db099645541e2867b0c5a140427f921122ea105c58b8ec300be027a154c04900ae01840d18284854b01840058a188537148c00680c700c2068414284cb22e63b0c04f80e700ba04b4139c89504e50a1600680c7168609e604f85c31b3109ce0f58ef91e0a3b5c71d803905d23152132c8c9128e02a448a412b978a04ac47680a9118109860f58ef504bb3c4c13b8efe849b09dc741421f9cf209dc74241ffa52606820f2c96b04f1075673382771cc9074e491886512360a7433a89f3053507460f5800d04e22f1405f81cb9d1e09dc74041c5918a248c43289291232246c48f85890dea14541fc41af80820b620c8c6491d8503b601289d481c7030424f8abe81b307ac00680c1051e04ac0c88b2f01c6337c10e8ce081a7173c35d8ad50d790296460886111c223dc47588f311c602841a2861101a5015e024806103d600342e7826900ae18c431b8151014a03640d7811b16c203043348a9101d906be06c805704d218dc06d86310287002c29380650a4a02da06cc2b5227e050c897835501b1029602b82690c6e036c00580a5035e18fc3608142835f029402b82690c6e036c0a8804900c2002c2e6800d0b9e071426180fb085e1aec361837b0dd61fc405f81ae814b09a402b86370b9e09848b480a50d8507160f5800d00920304147805704d218dc06d86310b9a17f451381b081b7148c06d41b182de02ea0d7c4c3095213e408d416f8016019c58b800d017e06440b888e111e6192c47640fb85221182052c26900ae18dc0a880fb02de44bc1ce86eb0d32191c024835b227e003415580bf22ee0acc31886d10a9e06d423380bb0016019c58b800d017e2e1443980a50c9623840b8c96b01c505be13480570c6e173c35d86d10d7905462e7858b0b4903ee06c80fb00ae09a431b80db0016050c0b880670f3618c4024806103d6003408d845d16c2030414781510f760e7464c817d0d6e19cc0b741518016173c36186bd09b2044c0ab81510736189a0b8c26900ae18dc31885cd03d6173c18f82610566163c35e826504720e6432385f8828709a402b863700c2173c15a84cf0f76050a07dc05704d218dc06c80db00c2002c2e780fb00ca01a426782610287163c08d40fb80ae09a431b80db0c62173431f80b7008e2b8206dc0610b9e132c0da85a5023502de2e681eb0bf208ec5dd87ff016d036613480570c62002c2e681eb0b7e148429285270a46044c2fc889501b64b2c11d80d881b7002c3cc8065074644fa02bc2690092018400685cf00ae18bc15b84df0f7644bc1cc83a306aa163c35e80fb01b613545db811b018e196427a86ea81f7196c3f840db8b9e1af4361858f0092003405f817b00c2002c0f584d90226130406d82f30dd619fc33e811b1462149c2918a351781036e005811300c213d4284811b156e13443438065112a2f6c3ff80fa80af09a402485cd001a173c31c878701b602fc02b85930b2a19a409ec6491d86027e05288d110e2028448e405784d2173c2e6863906ba09941d580db00c2002c02b811b04d61494293852302e202463f081a480af09a42e785cd0c720d74132898b05660eac14b839d00921e1c00680db017e183c1268061095a16fc02b8c990346027c0938091027a050c42f886510ee219c0ed8365178a1bd40d7414380920294307806102860d9405088a71226248c48e8343060a04cc31085e11231050e0248061118e2344099814305821e6c46441af860a0ce48a18676827b232c43580a1122d024613485cf0b9a18e41ae806103460e7464c80db0f0e04f40d78d891cce0cb4456886b0122255a0d7c2b3075601842e681eb19e22cbc10d8b570bfa210c73f84c10266192209ec1eb1cb2337410d8e56824f230443088e111d623cc47188e71146028419c815b0ac602441d0409f8b7e) (ReplayFast.packedGroup 6 0x164c030813300ae01240d1872d01cd064606d805b00ae01842e681eb0b9e2ef4146863d02df0e6436b8a908257018402d81330b9a17fc00580f501fa036c1e8859300ae01240f585cf073a0e940d181a50e5a039c1478bbd0c7a079436b80d30b3204ac5f28b6d01fe057c54a886f08362594049890282bf002c47488df11de218447588f70126159a095c593023613e425040fd8b26132408d80e90a42149c1d2809081eb036c02d859300c204cc02b804903d60e6c1d583a3008e0a340d1872d191a039e2e685ff00c200342e780bf094e131c0f0863d03ca02ec07386d71d722f1436740db80c2016c09984c3001617343f6800d03921182047c5210a4e002c08682db112a149403085cd03d606dc2ff865f0852239202dc0570092018400585cd03d600342e7805b051e2d7c060839907360ddc1c28a9105ae0acc36286d7056a017408d829104a2149c3f081c90a9a06848a9808e81ab197c1a781e503ba238a047c0610236149c44a812d0a4a1a6c15a81eb0af223244a38953128625244a281db0b0e1bbc25b405d89aa26e202dc0570092003406380db02b2016c02e80f511f6231448e891510ca076c1b58587096a0a840df87690ec61c5c06a808f114e03f4073891306820bf45f987aa81fb2454462812d110e02a408c82551c8d03d602d8049001a031c02f40e786ae327a02ec05b01b6003402480c700ba05ec159805f00c20ad40058915122e0b0448982db13160d5c16b83191cbe03f402381b711c244040b840e1849a3a6202ec00d0092031c06d805b02b20cc402e82fb008e03d40708c9f00be003402480c7025a02a402b88fb118a247448a80e7124a221c2c386f30232188c1298e46815307ac73280a90972390a07ac00d0092031c02d8e7300ba011c02d80db001a0124063805700be23ec462891d122a039c492857b0682161c379831f0c46221a070c00d0092031c02b89131266231c49588fd127602a40ed836b0b0e0a64379836f0ed21d8c3d087ab0692094c49e827f0d66193449f405d80b6036c0ac800d0092031c02b879d026a0ae415e805f00b902a60f581d51ce1017e0f581cb1d85017647d88c5123a245448988e11246076c1b5858705fa0d0425d8763037d016e0248265013e036c00680c70016016c19382c102f60a144c58357193e0b5c18c8a3501c1016e0248265013e036c00680c700ae016c462891d122e0dac19880a901ce017c02e82fb05fa1e74142405f91f60d0402f8b110509039e02b88fb052e0a7c151813511c2248c20e8235220102a6024891d122e027c629806108f611e40548151056a0f8c84d40a98092027c00680c70d662edc324405f91f6027c00680c700c2002c2e685cf06920d04493828524a6262c64f8a35137d017602488c50b0e076c0308a111252165454586b30d6e1a4c15a89271242249448c86f10aae12c428d87b480b70124132809f01b6314c02b806103d62f141b480f500b62344461829900ba23040fe82ff204a316c81a8fdb08ea11dc129903114220f8c46e85950569017602b80491186027c15c813505f6011c18f831911b2220414286f303be147c1a087af10662d1a02dcbc50092099404f80db001a031c02b85cd03d602a4483805d130204ac09a804702be016c073823b09a617e202dc0471306017c02d823512ce04b444985dd02323e020afc5cd03d623b42fd81fd143e40ea095cbc5013e07ac15c898b11da0a140fe81ed1fb5017602485cd03d6135420e82bd0d1e04d402382350bfe23b402e81fd025a224c08c8f5281eb04ac46540db801a012406380f501b62edc04f412b8152256206dc0db001a0124063805700c23b0c095815f11f6231448e89150b0e0b04489816f204a396c174815b0dba229c096835721f505be1b581db067607ac1968e591cae2f740df82e3049e48720afc1eb1d1e0cb413b8e588257245c56981eb1d0103d606d800d0092031c02b80f502560644761815f02de241c48e894704860b04812893303fa0c64476419181b603d4095800d0092031c02b8ec302be05bc483891d11a2251c12182c11cb624cc0ad82d706ae22ca0b7caaf02de235c4c7890d129a248c0ed858706d60c0c19d829904860e5c812876b05d207020b7c64b11f62314492891506760a8c0ed858706d60c0c16083970c46244c3b5888705b606fc07e815b114d057e4ae89170c962562095c00d0092031c02384c1032103d606d82b3009201842e6809f056a09cc07a80470a4a130435683890bfa0ae406240f584e6018406d82b30092027c15a800d018e015c2e685cf02560ae407a86d705a618f207ac04900ae036c03082b3013e0ad4139812b057217342fc81eb04720c64142823b00b60e6c1f1800d0016173c31d86c30d7a14d45b3815f02de133c26c84390346446443980f5145219c45928a211e4505be03089aa82bf018415a83e3056d04ae2e685f907c6099404f800d018e01842e781e502de0a1464f82db1316482c4df812b0412494c48c88e11982057a139c06101b60acc024809f056a0f8c02b85cd0b9e0e641d283a304e60d6431d86bd0c8e17e451881e5056d0b4e26780e4856f43245e288fb123a11ec2f8427387460e9403080db0566012404f82b504ca003406385cd0b9e0a1415b8525098203c435686bd0c921b142fe84d906be016c09682c104e5)) (q (ReplayFast.packedGroup 6 0x17c08840b7801607ac034920d18f5017e2908063047e016c02b804900c2002c0f5800d0b9e1e6c08580b70392136406682f305ee0e8c08a85030236035406c866900be436426780c081b3015c11f879b01aa016c0248061001a13543ff80e321b2027c678405f80ae08fc06a84ad00c603ac02d805f0b9a17fc1708645009201842e7863d03c2079433489930dae0abc13886c3013a0cd40ac80d911d2237c3aa88eb0866054a06cc1eb044e19e440f876301ce036449988c70b0e06ea073c3f520021e147eb40d983da0cac44240d58992130c26381e0819b00340e4805b00ae01842e685cf0d321404380811b06be1b5c33f8665187e18f205bc5cd0411018e11f805b00c2002c2e681eb025201a4031852109e20f4426c817513de0bdc281811b099e133405b4063801604a4034805b00be173411f85ff05c207ac1e9806311c6220c47783b701e60d3c77d8f1d0f6e3c52031c12900c207ac32f889525260fcc0d080d307462f5202fc1eb08be13e427d82f680bb002c2e683d300d217fc0f588950cbe0d3c47188e9118223e457888ef11460ed40ee83f71412076c2c485c50abe2e8a02dc05700c2002c2e681eb0b9e016c11f80a9195603341cd83ab06260c5402e805f02a2034c35d81b70236042c12885130a4622542ff865f0d1e15d202fc05d019a0eac1cd805b062a0c4c02f81eb051a0124006806322b902ee8f482b280c7018400581330965017e06683a300c21b5c02e83ab03d60e6c146805b1956012402f862d00c604cc2c981430235018e00680bf0279017e02480cd075607ac1cd828d001a02fc02d8313062a002c031805d074632ac11f805700c217342e7863d0d1e17fc0998523013e046c2c582b3066a05645908cf100be216202ec0cd075607ac1cd828d00b60c5418983a3047e015c02480610b9a173c4858b5716e202ec36b805d01aa18f4263809f01b2017c47040d58c5a132c26181b081770124066839b00b60e8c655800d0b9e034c05d40cd80b632ac0f580cd073a486c0c440cd80b6173c06680c506ea1b1406a80a900c2002c56f40db823609ac29387e081ab033403085cf00b603141ba86bd0dae1b1415980a900ae03542a6883681ab04a411f800b0b9a07ac26c889501b606d431683d30bf208e43cc80d481b704a403081eb112a036c08d84f709ea0bda06dc5cd0b9e017407340cd80b607ac1cc921b22cd02a60f585cf13160c444d3820b05ae1a641ac86bc80b7018402d813303d60334054898b03220a3472f88488153015c02d80db0152033407e800b00c217342c9804903d600342e7810b0226149c08d84d90b66131c31e814f0d861b1436b83851761053e0f5837717620cd2095c8c711fa22a449b815d0e4903f664485c30016018409985cd07a2164c2e782db01ce1ea444a85270236280c2638ae70c7a389c4988735030d039e2e18db0819b02a4030805b0266036c2c980570092039c02180cd02361484293814f025a0b6c44a8db1001617341e880fd04c204ac2e3816f07760254481416f88522512095c625115d03f647d88a7012a246a066c5cd0b9e12b426484c716e2170c31e897301fa23ec453892310ca246c2b180cd0c2a03ac51482db122503f60f58bc51b1609dc6c640e9998206740e940e78152036c02d859300c204cc02b804901ce03a4047811b0992131c15f408f8a4e04b404740e98b26018409985cd01d2131c930811b0a4a17fa074c061026617342c985cf0c7a17f407880e903ca13242e18e2081d3018408d80e90a4e099a073c0a901b6016c2c980610266015c024800b0b9a07ac00683170476170c05f80e70f9a08dc02383190bf2042c263811b154607a427c88951b65039e024800d00b6036c054805700c204cc2e685cf073a0e941d582bb17b618f426086d70177473435e40a981b6018402d813300ae01242e681eb001a173c05d80a9062e08ec07380bf01fa2f6c8c084c10be60e741d2897701a503f62c98061026617341d18047034617e439684c7094d039e0f582ad046e0e6c14640a98176036c02d805700c2002c2e681eb0b9e039c263863d01fa08cc054816f051902a605d800b00c2016c09985cf0b9a015c06d80e70992019418f84c701fa17e426085bf1cba010c1e88049001a02fc095917103a20f5c05481c483a300340e48294825701842878147052a1cb40cf40a98992003405f85cd0b9e131c31e81eb025625cc05481cb03a23fac13a8fda83a3097c12a90708397230c0508862815325cc0548e8d15860954482412b8992074207ec0bb0016018402d81330b9e173402b80db01ce1324032831f098e18f42df84ad008601240f586ad04720e9415681a3034a2d14396814701fe0a541eb80fd025607440cec919124a1774491412b92e6067409588fb10ca024c48d412b825641d20cec97301523abc0ce8ebc825707ac13a904281fb07ac75c82a9122a246448f89250a2a0c0c3e740e78b2604cc08d85210a4a149c03282b91912039c51883a301eb0c640a681a481cf17e411a868d0fc247ac32040bb80b6164c0308133001602ec03381b7099217ba05dc05b0b26018409985cd01ea02ec29286ad0236131c2fe40bb8016018402d80f501fa036c09980570092173400685cf0bfe04ac0c880bf01ce0d5c1af86cf0c8248dc0f280bb178a3ae2073c0db00b6) (ReplayFast.packedGroup 6 0xc6c03085870b12261447c8953113e04cc08c8e5f0eb1023e005804b013e018418d81b7009202a4096805b008e1abc17d839b05b603ac4c5864500ae17340f585cf014a0284051809d0516199c336841d0266131c3f687ff1cbe046c8c28521011e034c316929f02b21cb431a84a308020a4c06b822511ca250c4a483bb1429028e02d8645009602a416d80eb05f6011c18d80a50142002c04f8061036e012409683a30736015c2e780a302b20cd406c927d023606342898523016e23e44a9889f02321db205bc1db06e617140e088530e9a02dc08c8577028902de4418885111a0a7c19d8a10814b012c18d80490152016c17d82db0c8a015c46188c111ba2324440829f06da077c508834906760d1c46d88cb11421ad408384da814702840df916b06d6254a050c7670ed61d3442b85c5132e254c44f81190a3e050204fc98b05b6016c322804900c207ac2e7857d0b26162c2ca815105660334048866d24a611942a88c9f06ee0a2c3168be3011b02740ac805d813e233c4bf884f0b89012e02d864500ae012403081eb0b9e012c099805d0b6215f42c5859502a20acc06680910cda1b5c1bb82b10a1618b40628335051606cc17d8159013a027c0468930813f028404f81bf0ed21dac3f3885722922614416898c8143234446a8555105a109429d87e4813f076c1c8837306d626144cb898d12a612bc5bf83150a3e227a046c8cf120a25fc47581db06820dcc55e405d8096148c030813300b6191402b80490b9a07ac00685cf02360ad425684cb13ae134416884390c7a199433486e7135a436436b82f32422017402f88cf120a25144bd897912fa23ac0ed836b0682184c2d1405f8b9a185c51482091c4e42e4224908a80bb231c47e8867127224cc49880a31739012e02d806100be01741d283ab0096027c34086d702a2023204fc04b00ba0eac1d2805f00b601842e78091011b023408d40918b260a9a046c04900c2002c2d785210a4e0244047404b80ba0eac1ce805f00b6191402b80490b9a12b42d885bf117a02dc342856501aa117c35681e5055e04b435782bf02ae09c4104808d013e02844978867009635f2050c3411af62ae4481409f91c60d0446f408d9326039c47288e311d2230447a8861137a0bf41b586e280bb017c02d864500ae01842e685cf00ba149c22f808d07320cdc1d180cd023612b445e82630d5e02dc0ab8209014a027c05084c90cd209c407388e51096238a073c1e5155e039a050c1e5016e22f4293845f00ae012403085cd03d600342e780e30516199c33484c30c7a028426d818301fe170c0938901025607b46ed40a180ae012426c86b102be1b3c0b8886f10f60284467409f80ba02341d1852700b60e6403080cd023602dc0ab805f117a098c06a811500ae01240f5800d0b9e135426684c701c60a2c336809f01e6136435886cf01fa2cbc67840fd91ca23a446088f511da23dc43083690a361bcc4ba85a081e7136c07f82aa814b173402d805d0a4e0234066805f00c2046c45e82630d5e0e8c1cc80b702ae082400681c901aa045419b80570092002c2e78353026a0d4408984d90d76029432c80f2814b02dc45e845f00c2173400685cf132618ec23180fd01c6170c5768a95053a029207ec1e5155e02dc45e84ad0c8a173c26482af0cd2027413880fd01cf039c17f830d129d03f647288e9118223d447888ed0a36076c1b58b6b0a65039e4c981eb044e19e441580fd228a039c09482e5207d04a647f81ed1255039e11180e681fb07ac5c58c38816f002c0338b7301ba0aba046c05d0a4e016c03085cf016e031437380fd0236164c04640fd80b61b9c2e780d906ee03c633380db898e19b205bc05f00ba02dc02d852708be0124030800b0b9a00342e7839b05f6011c0a581490a06046c06d84f10e2613641e886c30d960cd206dc00d0392016c32280570092018426d929303420cd406c86b101b603c4079c4d5099a196c15540f1801617341e985ff095a07ac2e78aaf03ca264c31d84631786197c11381870cf229fc33186d510560cec19491be81b717342ff84c7098613245b081e51772170c0ee8dda81b3016c02b80610b9a173c35e86d70cfe1994261863c816f016c293845f016e0e6c02386af0a22054405d92d5087502ee024800d0b1602ea05bc05b0b9e035406285930b2a0236159806386ee19b202ec05f00b6012400585cf025a02dc02e87e10a4203542c9859505660334297866c80bb017c05b8049025a017406280cd01aa13cc02e805f016e031402480cd025a0354047835106be173429285ff001601a42df806307a6015c0f585cf252602345df8ad10c8246145e1865f0eda28ec098888e81ab016c030845f0236144445e86e1189903360a88353056502f61af80d2816f011c192406380b6018400585cd0a4213c422f83d109b205d44f785110b2a054415983c924b1017602f805b00c2002c2e685cf07321b9c031805d0a4213c41e884d905361aea031c00b00d2173c33280f1162e079433380bd0d361ffc6be405d80b61b9c1cd839900be018402e869b189a149434180cb02361b5c0a8405d80b61b9c1cd839900921914030921103fe017202fc05b0c8a0124030800b0b9e08fc02f839907361b9c1be83750d7a199c33682b30d8a131c06d825102520174949920080bf002c03180b7100e))) (q (q (ReplayFast.packedGroup 6 0x134938404994da095412b8d96808f095412f8e8a801b11ec23a90b68017015c030800b0b9a173c02d804b001a03ac16d808d008e01242ca86e100ba046c1d582b90576017c33481330986121c2e1863d07a2280c47e89310e6a389a024c047011a012c02d80490b9e02a4336859301a5011e046804b00b60124156804700ba02a403180d280bb0234025805b009201842ca86e70dc20242023c04b055a023400680eb00b60124030808f0342011c02e85950dce024604f811a80bb012c1568061001a03ac04781a1008e03bc0ac808d00b6191402485cf0152034c3af8135016e15f42c981510122027436b862d00b9011e046804b00b61b840548135008e0c4c357408f811a012c02d83a3019a028c370805e811b149c00680eb05b6148444a80612526067a006c04b00b601840f5800d011e028c04680a10a4a025427e86af0dae062418989f104710286050808f0096016c02480d301510286046808f0096016c2e785930122143433685f3104e1aba046c00d011e028c025805b0c8a012403081eb0b9e03bc05080a901a615f42c9858b02a2024433686d705760ddc145867d0c5a08e4046833481470e6405e40a18a46149c047804b00b6018400581eb0b9e025436b89f104760284952879900ca15ac33340a183d6012c02d8061012a1b5c4f8823b0a42003415d80f5047102562938521011e003402580610b9e1aec35e81770ebe2c445a8408f801a012c02d804900c2002c2ca86e70dc2023c1d583a3063e0c6404f811b0a4204440ff408f80b61b840258595001a002c02f85210a4e1f84799405f80c207ac2e7811b067e023c342823b074a0ab4334813309161e6428881470349003602f800d0d6e0344050400d80be012c02d804900c6034c0518377001a0c4c06c84e8801b012402b805b0096017c05280bb00c6034c291800b0b9a16fc14880d50a4a018400681c922a60252051c04900be0034051839b01ad028e02d85cf0cda028c24c804900ae012c02f80a50176018c0698523001617342df829101aa14940309153012a2a241ba80d989fa459a04ac12d0d360252051c05b0092015c025805f014a02ec03180d30a46002c2e685bf0522035429280a301c9035e1d191cc81ab148c29285bf00c2002c0f5806517b608ec18989f1025a1a6c234809481a7018400685cf0236030407880b783d602da060c48f15ee038a05dc0a500be012c02d804900c207ac00685cf0a4e0c7c0508c4f01c6018c29b8667016f0ddc23640638b9e164c066806301750296025805f1622002c052810b016e0286025805b00ae012403085950dce1b84050811a816f0034005804b063e2e94030804900b6029407180b70182136402d804900c200342e786bb02fa0d4c8ab8aed0dae0dc462640c1801a0184024805b00160294025831f174a038c05b85cf1512136435d817d06a60cd457686d7073a0dc451840b780160434089831b0f390296290887c80bf002c02f80a90a4e0294290810c814b017c05485230566015c13c80a48153173c36282b30096016c024806103d6046c06c8399074a0e8c04f858d0471029600585cd00c216fc27a84f701f602560f582f702de025421488fe812b07ac17b82db0af224ac45580951405017e02582b300c2012402b805b0dce1b84050811b0a4a173429180a50a4e002c290810d01460b6c27481ad025a0f4c006817b0b9e072426d86b10c76454c0b7861700be3b8446388a902b624b2052c2b300c2012402b805b00961b9c37080a1023614842748527025a002c086800d0cb2196c0638e3f08520992051c3ab05720aec0b040a180c217340f585cf095a16fc04f83a507561a142b282ad0572130419f8669047604cc261848b00861e6431e85c30a221b5c0a380e91b0e065c0e5409f8b7e13a403081eb001a173c047831f025a028c22f8510811f07ac19f82388097016c02b804900c2002c2e7804b05b6262c05480eb013e023c16b879d07320cdc1ab83590d861af437084c10142149c081811b014a045405b88d31182236446488db0a2e157417f80d7159a177c46b40b7895a00340bd86450b9a173c05b80d70c76030446f88e711461d540ad8fca81830dac0ed80d305fe03540608227172e2432060c1db053e1bfc3d583970c861d8c3d387190182177c33c40c1917203044ae40d78cb2196c26682a481ab076c06988bb121e261c4af8995053e157434b40d38de21bcc4ca40c182b607ac0de81b9065e167404e82430fd20a2c45340b783b623fc4a788e5128222ac4a4829f0de60c341b2855f0d2d0296005804900960b6c054808f0b9e0b5c1ac879d0d86016c05085270732027c4c5806103d6003405180d4814313643f0408f8096027c16d80eb0152262c02d804900c2002c0f5800d0b9e0e6c17d804706361abc09681b7011e028c72f80a1014a23940d3888b0aee35f2052c1db00ae0dac05288e911be23d4441851b0de604640a08751016e0e5c1a4833b11ee1acc47340b785460a64479865b11c102960f5876d0232226c44782e90901028618d812d1182028446440a38266148c15a811b0182134455540a18636220472f88cd0eda01341fe408f8016012c04f8061063606dc02480a9025a016c02386af05f60b6c0758645011e167c05088c111ba2324440858506da1b6c468885302661d343d988cc8143) (ReplayFast.packedGroup 6 0x4472105c2712599081e87b8a4083ff0be496641f784aa100a0f5c081049504463058435090e044208cc489023107a604284a5043d079629e873283c7139c0d9811a83c32b1c0c041df8052465a0eec02922fd06e629089d881af06e4279848513be035c26d41b9a45213fc27981b913be035c39741838b5a16c42d785930305076e014840f01ba01920eac4c90f1104c67be8d7302623c920e9c029080a07141e78b071495074612b84028397095c1cf41c187fe07041e641c587fe4ae40e0c4c3245106fe92d8a8b247906f6207811a837706e42738a6f063a0f420dac061036906e622b89ec836f002c8b141b58a0a2a2a0d9c58b0b2610d20d8c271188106b6399811a8357117420780291625069e27387fc834b140c08d41a1a51a43f486f413d8fb604f20cec03900f62dea0cbc0172409064601b803119c5063600d801d002633e20c4c5f50d21035e2a180d6830f116c22a811a8307046c234858b08690186248806114dd05ee0bd801d002634b20bdcdd5002e33320bbc07900fa395a024c21b2529011e0248d8d008e399a030c49100c22c520bac24704b6095c6ea406187c613fc03041718102005c406416f84aa01cc3bc871113c105ae12b879082c300dc05440d181a246c4048410b8f920f72029c053146600946f0405380a628ca054c07b0e19014e029816b02c23842029c16d013a378408581711bd20b8410882150b9a05bc00781770b960fac0298cd5004e36c450687710eee43a43df817480a7389c2e9809d07d6378408581711bd20b841088215232a010c12082fb02f602443e1871d0ede1ee402980d1031606ac2ad80a882f72f3c5e982e701221f0c38e876f0ff6014402980d123b2179c150883b072905de003876f013a378408581711bd20b8434a416f813a378408581711bd20b84108821500da001c3b7816e82e30ba47178dbf0a1e38441f5804102e201b4599417180820fac2e581710f921efc386817592d20f6c0c584271c3505c610e877702df0b0c0fb410b821605b6708816b8a0a38ba085c09d0216386c1f58df701022ccc0b0c03f1b7e1424717410b82d63844085803b02c105ae45a8dcf0b96141c2498dbf169a366a085c8b51b9e0fac085816193ca366a085c077166502ce01d807b0f8901a60a38a5100d20ae4059823907360c640b6810a82bf0b0c103415d807611ec8db87ee82af155429c4153810e0722081c27d154a453c081415189ee268a0a5c00b229505162828e2281db1b841d784f50df619fc09c409d82a22a3458580c914f22a4c4d8802502961124076883f013a1efc3ec8145077e0f6463b409d8eee1e5423f917b013903b6224808101da2b2c10a8795041e09c404e415182a2010441f803d02ad05460648a79152626c4012814b089201d4387924d029f1f6c26e84db0a6a10aa0a2c0c914f2052c03a8a931362009438640ed81021124567847e81932c2c064807d029d03260648153152617342e58145151a052c0768b030926474441f802700822a040a4c2cf14c903b6549825501da26c20a2c14b029205145478151160600ec283883e82a322d4526832d1526095406481531362009404292b114ce2a020a2c5cb006e00fc0a24149952609540648153136200942e680070e0a29943b790e708fe08541078271048a0cb41678a4d1502009c8da40c9952626c401281490192021c0a58a4d02a22a3412a832d000e1c143b790e702b711fc8bd824482a3095463f40c982922a4c4d8802521ee056c5818149152626c401280c9151a086c09540c993622a4c01281490e061ca40ad8b030b96054441f81e308d6052c064847f22f602ba0a8c15b160605443e087cb152626c401285cb07da258a0adc14902a21f043e58a931362172c2498085107e0fb44ed8ae282a3052c0a88071029d05462e581511606124c41f815b151a010454989b1004a1c3a0adc15116062c2c0428779152626c4012815b02a60524963814e82b72c2c54989b1004a4ac40a58a8104aa444a0a8c151007600dc41f81578a0e2a3a0a9cd7b0ba635fa0a8ca93136200943878077029f22d4526414b94c6389a0a4c5cb005e00d40a2cb03092620fa0a1c25513f90506012813f8e0a1c3c3eb813d8f824a1a09dc25f1969031e04180c682671064107412d85d2028a095c07904ea2ac2094c47904f644da093c4eb0bb1048e2e5925a8233125c08d411380fa01cc6e44111892a046a081c077006e4aca07ec103007a03f2081c1031c8a00cc66d4103807200dc081410d863e325a083c21310a221041ce82f481e309ec0784103805e344a07ec0370062338207dc35f18c903d687a870521ce2972079c21d004243dc50640f1806e1702077c32d02d503a612a8a9c81cf00746c740e5864e14d41d840e3a4721cfc86e40e181c6038473b40e39b9609d413d902c81b31f4408940d78a7a046a06ac01704362682069c28105da2712068c221002e07da066c073027502f60178c5c817701e4559404d803e013205bc079149d02a628c813e814b00e491540978b62025a051c079225502861a5823c813f020458c409d80ea4aaa035c01f00d5025603c9222812300d48ff408f8102091a046c49d07c5018e2b489b280c314a433d405f8b362e2202ec0190ff1016e040913880af0cb4164404d80e628fa025d0e9006a48643be87430246)) (q (ReplayFast.packedGroup 6 0xa7482882a98c1a09320dcc4530ade11642a482a903710aae4f58da48553165491042a780820a52150ca75235e090a102c0250082086c3b283ed040907de0fb90f4853b026402081e9004a0a5658a84dd15ca4934235843f14dd07de1658a4283d301c403e80771b190746853905d04ae41744ea8ea6830f08740954183803a32b20b4c16909fe13cc0c3416584362914610409982ca026432281fb036e27940e4816903d241747538039019a38420b4cb150a92183428284ff02d105960b28098814b087405281d100a5059613c89e5039201b40b285070a0a035c0c181b503ee3a24723821d0b7507de57e906e836b009400e8dea830709dc0da8255052a060c75d41b580a6095c14a8144830700e4066416584f2072403689e503f607a40b28e8520ae37b400e8afc82cb05947508d9104aa0a520b2c12702ca382a093c039003a045a04cc60d013215240db8279049a2c540938061030614140b4c1bf0ae21b0c0da86ba824f27947538b1509ba176c0938b2b1bda411c00e8b30824f17c4708801d13a9026604c812705ba01842828ec520ee02947164127813208740fd815913ca049c0b48ea920be07dc7094169962a27942a4860d07621c0428086e115d609ac243866c82cb087402981d11bd9049e7528e0f014a416a064c3cb09ce0442052c01d04aa029204cc1652142152413c80991d422c5401c8e0b20ae09d4064860f071a049c3ca90e31e35059603085052195018e014800e80a343a450d40439f820a847e78f9d0552018c7d680810a0a05a47e0824f0a0a010c7df80510c121b8451b8165005203ee044917e80a3014479e803f1f9a02040b88ee301f61ddc0fc4171a28214d4881416581020a9c68740b38dfa3132028c24f1f95010e021808100a202cc01a8171054e3ce2059cf37101e3ee2028c01701023eec14e8fc3006a1ddc404822107de1c0c23f90c50166179438f847302ca01420b4c0b51a4e005c12789eb1f96095c155803502d243d2155c0171e6e2c948e942a98a123f3a07dcfbf1e7a03ec77142a79f963f1c4078d26854b279c8c3418b850248c20c4c08d167a06248e1400583161ef43eb8473251a001440942a388e62b92150cfcf1f6e3e741508fc10a1214147df8fc7054600fc79e42a39f7e0fac7d68081004a2cca150cf9d1f8206dc0128fcb1f5a020414bc29702790a7e2f6882e853b3eec3cf8f3a853314fc925426380f600bc09f419f8236101c11a40fb80421e7a031c0631f41022e3be90e90dc21824020838b04e2296c33640639f9e0a640458fc101f63e741278fc70a1208740318ee314b23cf2031c4eb2282151429f84f5037a4ae403189a51f963f342958dce81f7022c7e78261053208ec1278fc11f3a14241318fc71f7e03ec2738fc109b20a74087c3b10e02052c1a9810e81f7087426d853f053a1b8407d82db107a067c7718169140d03ee26d802b041203642e580fb0ada1af214ec21d1f96349c7e683ef08e6206a14dc03324b90a660458fcf1f820a64282824f0baa08247d68ee3010200841678fbf0c02010487a4299849e17540a58f931f363e642828f9702c611cc3ea8b1f1b850a5e12b87790e2229748944295843a09dc88d878f0f1a1df43b784ab2575077e132806d24c5002e00581de8527002c5354291801629c2147c00b13990a3600586a28517002c8bc4137801604da142c00b23a109fe00591b484f3002c53d427380164ad2137c00b04dd09960058c0e849b002c90742398016465a084c00b0211003e005800e835b002c2e8416384ee11cc0d6414188922aea085c21d02bd022e0a08fc11f3a09840b1808b021617620afc70d21f21e0c0af410b8c1e2a82045cfc11f9e05047ce826102c6022c12686e1004a172c11c821d0216111c13280410fe64aa43bd846b0c6509967d280810b76142479b410b843a3eec02083eb02161ddc3c1815f12e108e67d38fc31f72020411c408b9f82058c04586e109ea14240768267105e09c41318fc704ca4aea133c5cb0c52131c09c86ba81173f047e38fcd043a3efc02083eb08e6042c0458777220d09963c187c90c9e3efa131c03d00823cda0b1c00b22961744302824d1f663ebc7d88fb502c63e8a126c02504c6111c126821d04ca095c412861b07d619c47de42659f4a3eac0208473255109367d38fc5049a3ee2131c0251f863f247dd8fa908e609dc020808b0f2d071604085d30dc219f4285837108d609c45d7878f0faa07ac072842c8283176c7e08f9d04c2071404e8fc11f6e3efc0208fad0102050211cc04102810716005914b038a08e42238fad04ae3f342778fbe838b002c8b1914b038909862828fce838b3ecc7dd8fc915923ea401281c484733e8c7da8faf04ee11cc04f81ad0f1d0716020847304ee1c0c0d6c8150ca101a611c806880ab015427581c509e613fc54281ac80d3273c2cb806884b7002c8a84251805210141d383e282c70104338847304ee058a0e0c1c102cd093e0059164823b111c08e424d84ae13ba125c3e5019508e6528920d05720c4c11c424780461bda121c3ed18c10906275899c847f13748d9423d94ea46c4024423780721c2a11ac1d907c508ce86f84730ca9089e08d844f08120f8a0dec411037908960398255003a44920c7c18f00c9088e0398255003a4a0a0ecc4f303b1087e1748041225a) (q (ReplayFast.packedGroup 6 0x3a8452c81f79c96142475441878122014403f8159030e07dc282826d036e141c2358ec1027e111c12b803d0dba44120fbce35059e27fc0db8ea2830f3a140db85071d162ce43298e46812301440388e9f00a201c42828eb280a3024402882a682cb008400b8d0a825b358c081c5071a350246081805100ee00e4038870f0f9604b40fb8a1b00721c0c102821b0e1e1f2c0b281870116024485a4205807232f401c87030efa35b445b8d1b0a1235d20fbc07700721c0c3be871f0e1e1f2c03889eb03ee086c10285bb197a3d9c284908683ef00e403b8071197a35ca096c051025a0b7c01c807703ed0b7e03b80390e061df459482df1aa222dc2838d1485bf01dc01c87030efa359445b8d1905b314246b5412d80ee00e408189eb025a2ca416ac1b720e604fc828412d80e2426c2838071025904c66c0813f1ac1047e6a5813f1aa5040e08f810300a201dc01c8cbd00ee00e409881f78436057a098c07700721c0c3be8131116e03cc680850719e904c66b285051af9047e081805100ee00e403881310e0607dc16c811f0436022c0c3c039030d04c603b80390e061c343be8777023e086c5068f191e3e141c45b8ed0823f35b40798d028207014403b803900e2040c65e807700721c0c3be871f164e1f2c2ed811f02962a5c1028d72823f01dc01c87030efa1c7c59387cb1ae6086c0b2820502562cec12690828207176c0288077007201c408f81310382040c0a58505013a04fc84941038382141c0db850500ee00e416a813f1ee2040c84842d580ee0b7c08190d0826301dc01c81310c1209bc1268b250536356409f8d66826301dc16a850905ae34640b28f76823f01dc01c87090e8e426c28385051efe06a41748131023d07060db824d0baa141430481c109ca1c6c4ef868b246e489a16fcd1f02ca3e1a16acd6b02ca42b2156c60901b71b8406d882e853b3d942828f70837b009c14e405180e206f402841d18a12417a028c2d503a20b7c15682f104ea0cb40f580510f1d0bc60e882e380423c1a156c02100ee00e417182db055a09d44e342ad855a141478042e380720b8c13a832d03d61e3c3be92bb0a0e3c6a171c5071e010b7e0e88021004a0b540ac807105be0b8c0108275138e3b62171ceff1d961754081814b1e090b7e16185091e2d0b6e76d85051d9d040e23c810283a30b5403b803900e2074465e807700721c0c3be82db05be141485188b701e63b3a16fc07700721c0c3be82df116e03cc76d42df85ae3e1216dcb29007201dc28482ada0de03cc78441d1807201dc65e82ad05b606dc28281d085b70b5c59382db1f1e1824137824d1ef63dc459c8f8a85b700e403b870521ce2ab47b142ad807201dc38290e7164e056428382c30a120ab40db90a885b342d40798f2685ab0b6416a40698532009c0fd84f704ca00ac03481a51922131426885b1252e19aa16cc15900e2086216ac07105aa008479242d5a1821424096d067025a3df20dec159043100ae0fd82d50056140c0de42d5804e0f5c0fd8265139e054403482e114f90b4e1f28b3285870224031422789e6089a160c4490d91089e27f8226856303b40a542ad827a27048234219811209920f7c4790431023e3c1879523be07bc04742a7802e007466a402b80560a760348264848b182412641f7808201dc4e84187a0ca061c85841838072425410e812b20a904460fb8006813349744b883fa812701fc03b8ac480e3279404c807101260724057c0871952007c00d8f95055e3b72049c071013207240438e570392021c04c8a9b04ea01b459a8f350a123e7a038c071002202bc2a480990c1a136c2908093055e139c0dc818d14de078c0d98111098a13240d5818f0a1206fa049c32d056e2f8415a82e90a1236d400f8f4080e3024c020809900e2152416180af012602640388099054e39a47fe82750a122cd47a040af81323fb2049c09900e215241698093055e136c16080d709ca139c0dc832d1cd6060c08892cf2009024e04c809305aa141415a409385820cb404c854905a601c4963870d0e060ac43e087950e522ab414e82ad04ea091426d84dd078610fc04980af14dd0b5e1748b4c856302646ea82b11fe10b0604c82c11fc50b0e16184da85ab30cc7f842d3807200f473585071c850b0604c85051fdd02664f2815301320b4c1608dce85a702647d642c3837226ec537423793aa11ec12b821984ee00e403c89d5057e2dd4095870315fa08dc129836b103a086439492d70c42291a160c01d195a398a15fc079007209d439542bd80f24b3a15dc32707610ade734801f1b110ad67fe801f1bc502be23580ae8563026473480611ff228943ca8aad1fc10ab673580611ce10a766eb80611bbd01c603880771b1106360c68cc9002a36820c1cdd700363baa093c0211dfd02664f2829d013201040f482ad024e060c1588d9501e60abc6c342b19d1e07a400e870d0eee290475c418383d23a5c7418d8f1482007487b4127855a0a7404c8041024e0ac413a81831c424aec3bf90e7065a44ca158c1e900820ac46f88549228203cc6d242b1803a28943bb906d043a44841588278824f07a415a8127065a381c5f082e90a1236e215ac041036a0ace085904a8563175c839412784ea049a157c54922810ab614e860d055a093474d42ad85520a747028099055a09d402080cc855b) (ReplayFast.packedGroup 6 0x4ae0128e048143011c00b8021002202842ea812b075a0824680412b8042007420989eb1b510286023801d004a37ec2828e06808f01c4050812b008e3ac40208e8f010208640af40478256028402380711d1e3ac402080810e0617540a581631d8504ae0ab812b0142011c038802b0086060c0f7808105fd07be2a685052282141c5a941839d3e3a84040830082af011c05082f08257028403881f704a23a1a050c04700e200ac050818302ae07bc01c8cad0256087470a41ef8baa01e411b92a70f2a2704126814b0c0a42da0c1c0a10c32051603890668143011c03882050142060c13a8079007232b43868783257605120c1c27500f200e438687830f2a4aec0c189c1213e07bc2eb814b21410ace1048f18814301c40e080a113aa07bc12b82b28143175403c80a10326052c12b894b1006426215fc9eb1e390ace2ea814b049e42920f7c03900f21c343ca89c103dd024e0499096840b011c038802b0086061c0fb807b007208140af821d0a0a41ba102d05701e615348a08f0083ef011c0efc1c120b9061e03881868143070484e404781423a6c02382b300e200ac0508eb11b3603ae020814901024b1438680070fb61f043bb872101d9011e05082050142011c07585051d8d03ae01e81f6808f0acc038802b01423ac402381df01d60204387870d000e057c3ed87c10eee1c8410e80ed1b29077e04081df05be03cc2828eba83bf3a840798e34808f0acc038802b01423ac404082bf1d4e06dc02389f516aa086c161844901d6026c0ef8cec858714146ce42bf856601c40508eb101020afc0db804713f20b7a15fcd91029238d2128ce851b1a3a2403a821d0b760942159c0a11d1d09be74282518a0e391a0cec07513f1055e13a807908ea2cd40ce82e50072016c15f81572371073e7908a7704e63c8a0c9c1b7212d061e82a80a38a0a41a2050c0a3007202840e7807b01e601c4015804304a2412c0c3819284a301c40c980a10072073c03d80710056010c0c382cf007243d40db825f2099073e05082cf007201c40e78079195a1c346fe8777225207e44fb80530125073e1678193144a073c3bb904912e241820e7d049144a1ddc2ed82cf2252097c8318a830125028605080a384ea01e401c92cd058e028a0d5cf650a1241fa050c0710142064e6f58def032637c410e807b0072057a0c9c07b007204fc0db8df2814301bc01c80710056419c04d80710056419c01c806f01420acc037803900e2061c02140a1832606dc826409b800e1c8438788110896097c30e80a10135064e038802b0086419c0378039030f11244e140ed84aa1124500912901362ba45718553059a064c28a876109c1038678585071d99024e30281ac8123449c04f408b82963e02034cf0f1e360944682405187da005c599402b860601fc015801704360244020815e8057024402083d700a201c4015809300d2000c0088025003a022c6c98e9b09d6450410481710bae366407084f502720b441e78b65134903868a0854509d6082414c8b690a220f1c2df8a4a811701a4012809300a227ac74d4069812600ac048804100a201c40348eb100fe0a8c38687030f0603b407084eb0412175c1798ec315ca2ccc045846b07ca1fac4d292b881db010403f82a3030e0bcc76180ed0295061e03f813f07721c343c18305116e3ad2076c9bb01d901a64f58eb100fe3a6c020813f00d1024e02881ab00a200ac048804100e2024c0c3807f05461c34381878305f60bcc0e7808b0433087475c41cf9ca2296475b40e186123922049c05101220104181807f054601a409f865d0fbe3a6c2ea814b1d1901a60db8ebe80570244028815900e2024c137802504320b0c678829909ee06942d8815903f600ac0de8069039e4a5c262840f1d063a64070832d08e62c8a161cce904823a5210cc9eb043109be049809100a201c413782c300fe01040fd870305460b4c3f58cf3011633ba169c2d303790b0e03880510122024c137804119d23aac132821d00da057a137c2c300fe27ac0ac826f04330864672426f8082086413742c38a123aca137c2a3027e33bc1378cec8357008471e409380a201c404880410586024c03f8509008238fc0798eba808b00a42eb81ab034e011427281a4812738dc755809301e50b0e048805102b201c4181807f060e00940108cd9058638ca183c04105460c1c2848ec30c12093474e430780820a8c09f85091d8609bc760409180a201c404883071d610c2645b8e96860f01fc00b80fc860b01fc724813f1c9d0c0e03880511d610bee71888b71c71061e71b8e4d14b23aaa07ec21b0066057a048c051012200746618021004a014407e82df0532141c11380551c923a6459b8e8281fb00746c8409180a201c40fd809119d2339c03f80fd0fd6141c2dd8cda81fb33a403f8ce9038206dc2838ce519da03f409f409180a201c4048818706060994283806d05f50c0e74f8ea100fe0c0610e85bb03ed061e14c802700a201c475382650a0e102c13681b700da089c23584ff09e6141408d84c9098e0c2c10a8187064206fc29a842d0fb6194c72941878b763932048c0510122061c1788ea700fe0bfe28382fb8a0a0bce75d821d0b76394a178c1c11d4d061e0288187040b3a4c2828e9c830f01440c3820485bf141471f4205840a141471f85071d76296472a42059c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x153494982c909ba0c9c0f040e38ee6439c3b8877d04060b1c0f540e180fe0cb45ac8056812701c40499067012608740c385ba812708742dd80710126020470d40cb8086028e2a69293013204b2049c07301d1023603982068093024c01580710a9a4a4c26e852100920a444b0808d0132028c07080810196086c00b82a10b763dba065c9610522357c040804105224a4c26e8159004a03ac07185bb24ee2ccc15182151afe0f940658d8281c7153494980990522331a070cd5705424142051c54d252602642908299009a0a4482e8d69002e086c04085bb1ef1026611c81050519023614c804d213635cc1509084809b13fc0cf404981264a4c26e854d0056020c0388111009217540e08063029604b4026808101320104046802105461c343bb81f9036e433a046c0810146086c00b808d0b763b5a051ccf51a12028617480a0813301c40268081164a0afc6b480e31ef1023613b8473035d013684d80411e4a35cc10d848305d23df2024c111012600ac038804d00920104040929309ba15340418159047204b4008808d01320b3c151870d0e06001c3bb87430e7607e407c80a301ab061417492730b6502660208ecd1b4e16ec59a809b1666085412e824b1e21023602080810bb60234167824702922b94151800724ee493487a83e907ce11c439d809d01f2052c5e685a8811b03ac6d84049822201c40158093009a020494984dd01aa012404c808d059e3dbc0718d590a0a3582046c80501c233fc01e821b0119026608a8507035501260408093252613740ac802500920b3c14d8103013200f407b8d190a0a348a07bc50705b10126012808101264a4c26e80f705b600f43869277036e1ddc6838217009103de012850701ed035694984dd0a9a05640f78239025a004406a8f0b1bf63d9401e814881ab020406a82cf020636ec01e80988207095422491a081ab36a40a08ece809b4a4c26e854d009a03540208103059e06546ad821b090604b41748f66832b08f46b941039e1a0a8468140d582c60b3c081895505d203546b185051ae9058e78c85051e4d013694984dd0a9a08e4096801103de058c02085db009a01040c1c1491c3501367868dab1da201cc12a804d1006073a0b1ce091e323dcc03982cf007a058a088c09325261534015808300e2044402081830baa018c0a590671aae086c0968f6105d2087c24184731e09060e088807120ce060c0c3c0751bed060e0da804105a904b61468573051d04460ef8187025a06d4088412d8056024c0168238822300ac0f790471bda01d409640fd8102057a046cf0b1dfe0204386878322463c4c78b849d011a052c2f583ae81ef03f468040a39ed63db40e28f70814311cc13b8b5c81330204387870921ea493438687c10e7e094c22284410eee318407b80f90a3a06543ad80988127024c010801d014227ac6d840a18126005c0128d5f0056024c012801d004201c402185db036a369c06e8db9166e294c0a58e028127028403880430126028c088807f0261044603880a300fe01042ea814b054641d2051d06700fa04c2049c0a10baa052c03881c10086024c82e80a3215601fc13b8c1d1ad1028e038804300fe02842ea820903822c748b6843f09ba2c9415f8e1104aa445439e90f08127175482a82b3140a024a050c111014601c4021804100e2028403f870d0f2a06dc0c1862b20a1060e03f813120990286824804100fa1c343ca80a08223028c03880430306044206ec29909ee03740d24183808201fc09881b7030505ae0528df48223028c03881110085037613280dd082a2942088c111160a0104028870d1a9e1e5431581b71add044658280410e1a1e5408880a18142386a088c0070e4237bc0db906302d6113412f8027022105ae6f7906314923c0a098c0410e1a1e943ca811702be20640fe81ed00ad028e0fb850509e613fc0db850702d601c402180a300fe04c46b0803304361c343c190532246423c921811b0532065c14d8257042d04c6098821b006601fc386813f0eee41cc23f8e288263348401e807f026107de0b580710086028c03f80fd1ad105ae015816b03df2d04136840b091a08d428281670a7e15c40c982a50641064e35d8a8b0d8505ae83e802b00e2010c051807f02d609b4235848d0a0e06dc282816709ba064c58790d28327060c01e8f628307029409f8df282d701c4021807f025a06dc2f888190e2204f4853412d9bda029482f803d0a123d62052c70f0fb6112421592852499028e0388043025a0294051907a814b01c4021816b01470294051807d0e1a06dc3ca862b217105ae6b19055043601f4196816b0325058e87a825f032504b60388043005604b483d90490a0e058c01e8f66825b01c4021802b025a058c01e895482c701f43868795155a18ac0c98b41036e42da096c07103f6415428381b71eb6418c2828def04d2118c17482f704be113457d4103806600f409640a5806600f408140938baa024a050c2551031023e03d806f1bf900ae04780470042007401280710056010c6c789611b0d023e02380710056010c05081630306008400e81ef12c2008400e8dab1b5a029404741ef92c236920c1c163008e01c40158043004200744b08da90a0a36ca050c047004201c405081630baa060c04789eb1e49023e13a8231011d060e010801d0555058e0238157803a) (ReplayFast.packedGroup 6 0x124008842301ee141c27984ff023610241f184c9098628b4033910d025e08a408480ff0086000474e80251ce900061f1846b07ae000414e905301e24242000c0251e9600941f1846b000600040d481210e8a4534058827104260bd43938fef065a2aa41de8aa681ff4a4c2a6813501fe05fa084c1d7185a0e640f340f7809203dc8178007056903de01282b48033424c02480191b09039e01280231dcd005615b802501cd004e0098cd700363432009c013002a36ca054c01d1c0d012602480071ce6141402480070152141c7a540a9809202a4003807b02124082054c049000e02a42828e748153012407b80070a0a141c0858f4b000e01ec01c82e90b762cd405491f9042a09d43c1812f1fce3f845b787151a55042e0248507000e3d2c024842302160b5c021410b8092001c03d814b25261374088901d0282035207bc1c10092001c7fd81b700f6012401c8507000e042c024814b084601ec01c82d70086044407b4117827a3c5a088c07b00721f8a085c7e31e8d042613e8b34820701d403d80811b1903e60628283026503b612a91d880931414076804901f23b1a07ed25f01be059a07cc50701f2093c07e8f908203172c0df40fd82c2434c811809f20f103e628380fd01f24ada07ec5071f22181403d80370e1e1f6c3e080fd250e424a07ece29014a423207cc5d90c1e3e4403d803701f2098407b909281f300dc5a682e1042609c404c907881ef4a4c26e8c5900a5012e14c822680930124076403d836e0f842798507007a018c7204049836e0f840e085070092012c7218d111e8e3d0403d802f0fc5012e02481b707c2070428380f701023e24580809f00961c3207bc049036e0f840e0850707ae3d741378f5704c63452024c1b707c203e402480f70102070428280fd027e3ff207ec50501f206dc80e40f981ee06dc1f081c101f20204580809f0e1a487c01b8ce4813f095c3bb879503ea45ec04f40f98a0a06dc86940f7836e0f840e080f71fd206447338fe100f604fa07bc0f7038206dc1f0850501f201ec74840f983221c1409f811f0e463a0c2288dea81ef06dc83940ed8a0a4112075c06102d103a627281ba81c713940f140c989ca032205ec01f0179018e03186a881c306d451c40df89ca277a06ac60f00a503460e6817a81970bf450740c3803e290a060c5bf0181026e03c8ab4813301f408b40938032295a026c4f3009902361cf82570117095402940698a8e15044f14049806e2b0201ec11b0a820124004803c80c71aac928822f0421012e9168d168093066c57f403d801e481c4cd4033871a3d1a015c48d2451001e01580070042007401280491bfe36b452982088057001c008802b047201c402180070042007401280331b6200f470284eb133a36fa01ec01d002e00cc690850919ad00ce00e8df705d222dc3bf878121ce1e8c40c81f100ad001e0038063009241b2003c063009200ac03880070066012c01e929312c20a4426e9081054235b2025c033008201240388063000e3c7c0a48e14807b024c019c0070092018c03890950a0a42d2003c063009200ac0388081006601040468043000e15349498961052202640208703007a3da40288d1c807b0ba40258d7a800f01c40198041011a010c03180490056028c02080810e1a001c3bb87a50e76153494984dd05463ca404182cf03f203e40c28181064e0b2404e82e9011500ce0318049005601a404d80c3006600f42a692930522026468e40c38056026c03480c30a9a026494940c380d2026c01580830102018c02481fb0a9a4a4c14c82910a4208ec85182390a0a13fc0ec81090202041417b86a9023616cc0c08325038e0c9c19880c501be082c061409b80c601240388043011a00f404d8f82811b0204046870d0f2a20640f6815e80d301a403180490137141c851406980c60124034803d1f0501a60248063005601c406580430106032c040870d000e1c3c3bb87210f721f6c07080d11b5a026c076809d00d103463848747000e1cec94984dd059e03e406a80d081c3086c2dd80d19eea14147c240cb81020cb438687950492023416781ed0b763b4a046c0810e1a1e9408b805703fa057a031c0710196419c015808d0146018c049c07100860be4098408d8196024c075406380c6032c0a240638196018c0498049005601c406880e1053213dc0d2808d0066141c0fd8e091ac629040a38291004e06f43bb81db12120f943df8b1b20f50236038809301960344283808d1c110386038816281a33dcc2828f7e819700ac03880e90082034407180ca81a3024c06880e9008208740708db681d303a428380d120b903a6068809301d103460318093043a00ac038808101a2010401980f701fa141c02090ae81fb01c4015821d0126018c04080d1008200cc28480f781ee14146918edb052237045ad804281ef36ec7678d1904aa0a441cf80f3865a010a071c07f0215038603a815e81a3087407e4063812601c407080eb01c60874506877121d20b3c079806d12aa1424068864f1aea018c84340eb80e23df2071c04112a9038604980e101c60104074850703a103a67b185051eb1038e070821d141a1ddc3a082cf012600ac03880f300fe01d4021854d2526137407c8185051a36da070c21d141a1dd43d1877321ce1ddc3a082cf005601c404080f301c2038c02182010106)) (q (ReplayFast.packedGroup 6 0x7400b8cce81bf05bc224926e81af00fc00e8a6081a700940b782c0813f02043cf809e80ab007402a40c588e62c7a05ec2870106062c57c80c5026a02f2067c331026a0bb437e40c781060a4c6fa813b033a3c1202ec083030201748cc40bb851202ea05fc609053e4ada05ec199030102ee0e191f281631c4431540ab80fa44c440c4093851202ac0e18092815f009c08690ed045a482c0a68529133d02ae109874b06fe024a050c0d3041d024e04180c7017e0c5c10740678eee11fa032d1c30512020c4208107057247d202cc001200d011e0238fd0809b0fac1ee40418a960962019c2710249003e007901e80371f2c3b2400f9fda003c026801b006639cc05d805900ca007c13d804102ba160c1198327088e1b649608ddc80cb02ec058405984f601040ae8a1b04660c9c3e386d90d8a49ac02c404d8a12006c0078033022a01942118e75009a035c021404d84f600ec040847302b2057488181a121be08cc1b384450099019604084731cd200ec13d815d2206068486f823306ce0cb42aa804d8f8e14e44e44041884614d42a680f3025100ce007801b008200cc0328081084601341518011008e007c11c82771b6a271c021403380ce3fec019801f1bc100ce04082a3007e36d4224928d0fa61f6c3dc871117ea3d1462081b704e200ca026c04d01423f42033c067010202aa024c0d516590106024800f0036024c05784230146010c2848fdf056a0102057c0a308461424021808108e60cb415a8de308924a3495e87d304e21ee46208bf52031024e0248093001d02ae06882a28127020428480931a71012600d8ffa802b00d4572400fa01e0124007801b015602f400f81c9015e00545098db4817b004414240ab8092003c4f280ab0176054c0bb807101962ccc72b8e6507d602640d88e6c815701244f280bb001e054c0bb80cb017a2cca024c00f0036033c024801b00220a1400f80ab002a370c06bc32d02b9033e06780d6808301045a440cf93ca033c28480cb1ce9036611f929281af1424808400f80363fcc06b8f4101b2003c04380851f2a284c73440d9807e375403989e513a239a206bc01b0a123ff2067c07900e63622065c03b13a102f61f68cde8157004413f401b8036407a04dc4d90a22165c0be401b9fda02ac04d8a69003502ee01d803f1c85006e04081711de202c400d8de081630204151409b8136403a055c5092045026e04d80a588b2175c303838f162a038c00485b101d1026e034860d0a922c544f281b909ce06cc0df92210d321b9494c821280d301c47ee4067806a00fc688406580822872031c1a3222101864d48119086d017e01a83ef166501768f5805f0d7d00be00b802f148a297a02ac055013d01663028ff680ab1f6458f404d9e9a001c7a04047804a007c6e840018a0e1414000403d810201d46fc400f8022003a000c001208a001c8114037803e0292015c54d252600dc0c04001800203f40154001800200f4015849d07260622015c02b21a900f601580010d8e4352015cf9100b2000401e84f3005601a47e7403d8c8a0164023803d000206dc279822b0086020c2a69293009a018c2b985710302064c09a85cb045e26ba023c05920f20184866929309ba13cc000854d0c8a424c023860f0c0a015495b829100a601cc02e8d84808f000411c801125261374322803d008e404485d867104ae205c2268e1c80c3191401e804280b3018402c8f9080c30b74000405980b20704127907900c201f486990cd1b0a203c8114061800210140d3823480b3424c83c807d00b2181495b80d5204628bc8604059a182011e8118b0121a5004e03780791b89000600980d7000214148604037820a15cc3d440138026000428280612181004e00980090392141401b8001217d00de0098009039200dc28280011d6500de0098037001207240008505202100de01b80130022011a01bc0130012072401b85050002141c7bf4037802614140048001006e072481b4037802604542828009002200040e484f309fe00dc02192930a9a266c082805520d2026c85d4037806e004403b81a925920fc45a687030f8211ac23e846f05c20b9c394874307c608441099087194e329409083e5042a016413883c115c643e46ba80ab0ab6146406780ca80970cb415e4013802600f62a4860d0a0a2c5427f819304d603ac24284348027000401e8505202214140008049002500f600085051d66003c282806d00020f5c0448955252613742a684f3000200dc01e8055009637647f989d32015015630284f10ae2064a025c049006e1c3402a804b210627a485b404b806e015413d8064807b4a4c26e8001009600f40338ff31a620174804403d8532153427f81b7020200f2033c507020e09c401b80490e061c7c03390831c3235c405e90b080cf00dc0328605256e0354066904920c202f46a74065806e012402a80bb019a27da02ad0491bde274c831404b89fe13cc14c811b0a0e10241f184c9221a01940338109045203fa024ca731bfa00747f940239e86001c7a74013808e40da001c0e70005000628280490002008c008850700260a644b084eb2282036448484f325a20e8c0aa40238a0e0124008842300aa10140e984e5031e075406f401982ca0632000c0490002006401280231de500667fe80211e2d000e0938fe080030064132804b0532) (q (ReplayFast.packedGroup 6 0x3a3c0408cf1006a3b1c06c854d2526017c74d84e7021d00be0028619000a00ec02b808d00f235cc017805104ae421412790b8811b015c83340879c0a424c15d822280b711ec23a90bc80af054c00a401b80de295200ac2a7002a398c00a800500ae3a3c17c801b065a4b1c3828eb119e2202c873862b04463afc02d81b71d71016e1f78221218a436c82085e480af005400280570036016c9638cf10f82028202dc07d19e200d43828e9b21ce18ac0528ebe80af0054747401b806a33c200ac005012e010c03b8015007632f40288d72802b00544db87950c5600ec0258077003611d402b908b036e021a02bc03b009626dc3ca862b003611d402d853500ee1e948a0808d059e015a00dd0bd210a096c85c401580764b2400a90671aae11d400d401580ee419c8288d5708ea43148368245002a41d204bc099012e001404f803b18461f0469380a18486137458a409f9f6e019401d809b80f21c148738fcd012a029430040999f5a025e00280970132026c03b803b00a1026e4db87950c5600ec02587770136019484581b704f2422407680d481370cb41118e2a813326dc3ca80770eee0cb466a825502b5025e002803b00ee355c028800520a2025c0329074812f01dc23d90c5055241b202bc05704e2026202bc057041a43e2048c5cb0411023603b8f2f1e4a342c23a90c5108a052a043d089218a357a02fceb105463b0a02ec08116c500160009007000200147534055816204f2024c33101f1001602e8001005a01540028e09009237ec02f8079052e3832002c02d0002015402e80052135019e1968224800b001483e405580023844000802d00ba019c021805500d7175c5964055803a426c85389611e3a2c9402a8149014e0242033c07902b20cb404481dd1ad229143ca81431c2101760008ea70002401c000802d00ba017c3068079215e06b4708854902a609543ae91a680bb0004016805d03ba021c7df8e11065a0abc592822480cb052c2a480c9162901763068001005a49d402e405f804a00746fd405d80f2428c6b48e1104422914033402d8002417200cc0011ef10016069816f029d000e00b805d001e279400c8043000a00b401f805f00fe000c03280e100d5019602e817120e9000e03f802d007e0174032800300d70a8c0b5904e80cb01fc02e824f05c61c1439182a31e0a41c48798df480bf27940029066805b14247b04005802e279400c804300ba003c17c832d000a00b401f8065044601ac024832d007e088c095805e80d70cb411181711c55019601689e5007e0cb41118e1a805b0cb4284805d005a019404d806b0c1e2cb40298255028608940468f6f0f1a0b2c01380938892030a035c09b0126025c03588188137009400e8db8812f3e1c7b58dbd08e6037a035c7950fb21c4409e8f6d018a36e2032c32d049e4504049853515ae3e242258dbe805b27947be4005802e279400c8043065a0be402e800f005a001401f822300ca01ac3cf80990eee09c410782a3042a2834797406b804a00846d34065865a00fc111824f00be00846d8405f865a00fc111809f05463892002c02d0a120174032805f0c1e2cb47b7809d1f1a00142248dbe80bf142402f40658a12093c02fc09310321e343b78f8903f23b62016c50913ca3df401f81831e49006600b850900ba003c4f292930a9a08e426e8011003200b44b08291017a017c032803f012e1f2c0c3870e80cb3d7c6db8f5700c711cc035405f9efa37bc82480ad20c100b6032805f00ba14247b0803f00c600b204bd0df07ba35541f6904e80c708e40088063018e41c2031c1870545017e4f29066803308e400880830a9a005c284805d001e27940318961052202f401583270662025c050809b0032020404f8e1f00be334a050c60f165a0064029409b8032386a04bc2390022005c02e800f13ca3df4040809704aa095c04980531659025e8d3839f05d60854050409384aa095c6de408d94464a0a031c01700ba003c0318065005a01744f282390022002c00c8e1b0102027c712801519a5018e00b805d001e018c032c24f0059018e284805d13ca018c76b8ed51da211cc02a8d9e80c7018c016c239010600b429680cf0055018e284800b1b7e288c0a4405d8512470c304814b105e1b8405f8b9315de13d4133403d84ae02aa00cc07301ad005e00090af01ce108c00b82892386052c10a8019188200f403280432046025c02290788033005c811907901ce108c049804300fe00640a591c3042a0116196808c802f039c007805d007a41e40738423002e010c0228063004a02a2031c063036e433486a8e2f0176424a031c32d002e018c10a80a30136434471490c70176423204dc00104ae18ac4ff89dd0e220b3c09e809b02a23dc2051c32d084631043a4827105c207fc0f5803f0f261c443d18057059e026c06e8f908137045c796404581ce108c00b8043065a4354717847301ae08945c68f91059e112c12080451e590176007842300ba010c03f90d5002a361204bc01d1c5d018e1cf81cb04aa38a202ec0012526028c04b401982960a2406885d5108200641d2898b0532018a00bc0012526153404182390522028c02e85210a22026c19885ad15b1005623980170029025e29085110b26025a05dc449000901968e18289010608e403280bb2305039e4f290c081b30fb401a80d881c7) (ReplayFast.packedGroup 5 0x840068ffa80530014006800f002b00547fd8035039a00a415a402f807640247f28c230f960132010c005001a003c304902304b606b43708065201e288429a8020804b153406783b080431ccc0914015801a01e40378dd280271b841eb80af00290036006801d004a004c702401b82961824370882f172618a438040158b563132009c013001a0054010801d1b624ac44b08088802700340ab82af004200746d8400d802a0034017801b0a9a0ec406783ab002500a6370814b02a615243ae8749016500360068029000a006c0a9929309ba00f401785090082183c59680531d62034c74740418082040c02480d3052e365a024ce8d00c63632020ce871b26393402e80d6807b054c74c8d8f1d2a11cc03a8e9d0a12392401f8ae48037003401480051d36006c0218ec70a1200f43078b2d1612394c01f806a807b00f403f8e8f00aa3afa01ece871d5a30f4726402f801a3b1a00dc0050052003474d81c900da09e42a4801b1d8e1d743d8808b234d006e00d85091d21006e72d8e4703d200fc14a401386660122006c013001a001401d8029003601ec65e401b8c1e001401d802f210a01ac59640138036004c006860f000a00ec145803d00d5006e0098005007600a48288549010d004e006801b0c0e01b402080128037006c00686070c1e001401d806b0359006e0028029002a00ec00d92b100da4a9c3ca905100b6095404a908e803700ec02d806f0076006c0a4804a8037032c827400d800a006c02f8057005e00ec035814b001901ae04e83eb1665003601d800d15c9017e00d800500ae00bc01d870f0fb6047495389e920cd015e00d8005006a00f603c807702a63eb201ac03b0529006e014908b000a00a400d808f00761c3c3ed908500ae381200dc029002a001400d803500264a9c3bb8795007a0854107827102ea414200dc03b0036012c958806d00b6097c07a905080973bfc789804b02a63b7a00dc03b059e006c02dce031bd6012c0a98dc6805f01e403d802e80af11d458f403d83ea448412b8dea805300f400280290206366c7478ec701ae394c12a82ee805300f400a802900d6015c13f8eb080af00f47588e8f1cc63afc157865d13fd00f60028619007a001403280572182386c833850901ae3df201ec0050076005401e80a502e6386c83381491e4900f60028015016a00a401e827f1c36419c85990b900b642f412f80b6807b001401d803d0086419c02590bc807b00ec01e809b1f5900f601d805f20ea00f4867405f80ee032a02bc079005d004e0f48012802b0a9c00a4035916a0a2a017c06f1bdd00560178057002a001401a8eb080a31c042b88122806b)))) (q (q (ReplayFast.packedGroup 4 0x13940304009800e0044304814b048a1b842eb801b0a02153426c850909ea005c09c8009091e0ab400780b90fed008e0398e08803f1efc3ec801e804301d401b401f803e11244cc8a00802f13d409c848f05a226941e74015801200aa001c0030009004e00b8004801f16e4060400d9ce60004803800500d2003c00680052046096c304814b0a1213d400d85350a9a04e4510804301b63f547a181a9006500367f68001001a00460079006801b01e40008005001a00447e98ff1200600e40388fff186604fa008c00520460034008900f001a3fec80d84470b0500460a58549003500360009007204609cc301807900761b84158850909ea11ac13383df0cce1f1c13890e7001a2b94023807116ba0ba4011400d944203940f54005800a0034739400580420014006800f0026005401a8029039a48cc0088025056900460098035000a003400a8029002203ea014c00f036e052c01480430a9a006c8114029801e06dc0a5803b00ee4b2438487db0eae00a4284801b0a6a013c7a180ef1fc900a601d8077201e04fc80e401b8dc2014426d4015800a003400780210029004e002800d001e00840148035005e07348118013004a1534141801a80270014006800f006a0084014802f201e408c28481cd08ea285c88580131e9100be30c802e806b) (ReplayFast.packedGroup 3 0xe02007c009000a00b4000800f164a38441048293003a008c0418fbe801f0024002802d001e0034000800b01c61984008400b80160012008c019199d003e0008113001e004200cc07304aa07cc3bb921f1ad1002e000800b026e010c0338e108013006c038801b0012000400390068013006c006803f000e403c6f0802100123fea006c00d000e3d22006c00d0031008e03e8044801300040049022801b000c00d40098012003200dc0231eaa009401f801a804b40a47ee8de904aa01cc00e90f5058a088a011c5092089006e0009032802f020412a814301261e32006c007001900460408022801f0794042854b09b6)) (q (ReplayFast.packedGroup 2 0xc43ca8017002a35a200bc0011e16007c78c40158002009c83e8001002e426a008c00b005a0024002800102da089403383271f7e003e00a8238801700b4004800d0002003c10a820f04e200440058e11019a00c46b440118026085410882eb000a083c14091c300020b2c59282930122444404181790b92) (q (ReplayFast.packedGroup 1 0x14240004003801200060018059001200b40058001064e0cb400289e5001e010a000c011059e0b2c004800b005a00340008e11000a279400082230286) (ReplayFast.packedGroup 0 0xc00090230a120022001c0030a12001c82280018026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32854 : (runProg 6 (evenMask 217) (s32854,get4 s32854 0) p32854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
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
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h57 h67 h70 h73 h82 h85 h89 h105 h107 h115 h122 h125
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u25 Z2902 25) 49) 57)
  have u59 := (R u57 (R u49 (R u25 Z2908 25) 49) 57)
  have u61 := (R u57 (R u49 (R u25 Z2911 25) 49) 57)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s32854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7533 u82 82),(R u1 Z3 1)⟩,⟨Z953,Z4928,Z953,Z953⟩,⟨Z1846,Z6202,Z1846,Z1846⟩,⟨(R Z2679 u115 115),(R Z6996 u70 70),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u1 Z213 1),Z4054,Z7742,(R u1 Z213 1)⟩,⟨Z1180,Z5197,Z1180,Z1180⟩,⟨Z2001,(R Z6564 u59 59),Z2001,Z2001⟩,⟨Z2870,(R (R Z7104 u58 58) u122 122),Z2870,Z2870⟩⟩,⟨⟨Z500,Z4326,Z500,Z500⟩,⟨(R u32 Z1419 32),Z5454,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u107 (R u105 Z2227 105) 107),Z6755,(R u107 (R u105 Z2227 105) 107),(R u107 (R u105 Z2227 105) 107)⟩,⟨Z3318,(R Z7229 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R Z669 u73 73),Z4634,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1605 96),Z5963,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R Z6876 u59 59),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,Z7384,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R (R Z7562 u59 59) u82 82),(R u1 Z43 1)⟩,⟨Z1005,Z5059,Z1005,Z1005⟩,⟨Z1870,(R (R Z6338 u58 58) u122 122),Z1870,Z1870⟩,⟨Z2764,(R (R (R Z7024 u58 58) u70 70) u122 122),Z2764,Z2764⟩⟩,⟨⟨Z308,Z4122,Z7783,Z308⟩,⟨(R u32 Z1215 32),Z5247,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2024,(R (R Z6618 u58 58) u122 122),Z2024,Z2024⟩,⟨(R Z3078 u58 58),Z7139,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R (R Z534 u9 9) u43 43),Z4402,(R (R Z534 u9 9) u43 43),(R (R Z534 u9 9) u43 43)⟩,⟨(R u96 Z1457 96),Z5524,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R Z6776 u58 58) u122 122),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3372,Z7267,Z3372,Z3372⟩⟩,⟨⟨Z720,Z4743,Z720,Z720⟩,⟨(R u96 Z1647 96),(R (R Z6018 u58 58) u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),(R (R Z6903 u70 70) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3540,(R (R Z7420 u58 58) u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R (R Z7624 u58 58) u122 122),(R u1 Z104 1)⟩,⟨(R Z1041 u82 82),Z5093,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1925,(R Z6384 u82 82),Z1925,Z1925⟩,⟨Z2785,Z7053,Z2785,Z2785⟩⟩,⟨⟨(R Z348 u67 67),Z4190,(R (R (R Z7815 u58 58) u59 59) u122 122),(R Z348 u67 67)⟩,⟨(R u25 Z1255 25),Z5281,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2050 48),(R (R (R Z6704 u58 58) u59 59) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u125 Z3155 125),(R Z7165 u59 59),(R u125 Z3155 125),(R u125 Z3155 125)⟩⟩,⟨⟨Z588,Z4470,Z588,Z588⟩,⟨(R u32 Z1530 32),Z5745,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2328 105),Z6812,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3418,(R Z7310 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z749,Z4773,Z749,Z749⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6070 u70 70),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z6930 u59 59) u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3641,(R (R Z7465 u58 58) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z187,Z3986,(R Z7661 u85 85),Z187⟩,⟨Z1119,Z5141,Z1119,Z1119⟩,⟨(R Z1972 u70 70),(R Z6456 u85 85),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2828,Z7078,Z2828,Z2828⟩⟩,⟨⟨(R Z400 u70 70),Z4258,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨(R (R Z2159 u41 41) u58 58),Z6735,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u125 Z3248 125),Z7197,(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨Z633,Z4546,Z633,Z633⟩,⟨(R u32 Z1573 32),Z5849,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R Z6846 u59 59),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3458,(R (R (R Z7340 u58 58) u85 85) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4812,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u107 Z1796 107),Z6118,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2647,(R (R (R (R Z6956 u58 58) u70 70) u82 82) u122 122),Z2647,Z2647⟩,⟨Z3679,(R (R Z7502 u82 82) u85 85),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R Z7540 u82 82),(R u65 Z20 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z4945,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1851,(R (R Z6222 u58 58) u122 122),Z1851,Z1851⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z7001 u70 70),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4070,(R (R Z7756 u58 58) u122 122),(R (R Z244 u70 70) u85 85)⟩,⟨Z1193,Z5214,Z1193,Z1193⟩,⟨Z2007,Z6580,Z2007,Z2007⟩,⟨Z2882,(R Z7112 u85 85),Z2882,Z2882⟩⟩,⟨⟨Z505,Z4342,Z505,Z505⟩,⟨(R u32 Z1426 32),Z5464,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 (R u105 Z2231 105) 107),Z6760,(R u107 (R u105 Z2231 105) 107),(R u107 (R u105 Z2231 105) 107)⟩,⟨Z3323,(R (R Z7236 u59 59) u85 85),Z3323,Z3323⟩⟩,⟨⟨Z677,Z4694,Z677,Z677⟩,⟨Z1624,(R Z5976 u82 82),Z1624,Z1624⟩,⟨(R u48 Z2411 48),(R (R Z6887 u70 70) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3512,(R (R Z7389 u58 58) u122 122),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R (R (R Z7575 u58 58) u85 85) u122 122),(R u65 Z65 65)⟩,⟨Z1021,Z5064,Z1021,Z1021⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6354 u82 82) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2771,(R (R Z7029 u59 59) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z320,Z4138,(R Z7789 u59 59),Z320⟩,⟨(R u32 Z1221 32),Z5259,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,(R Z6624 u59 59),Z2028,Z2028⟩,⟨(R Z3099 u122 122),(R Z7143 u59 59),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u107 Z548 107),Z4418,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u25 Z1478 25),Z5563,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R u112 Z2279 112),(R Z6793 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3384,(R (R Z7280 u58 58) u122 122),Z3384,Z3384⟩⟩,⟨⟨Z735,Z4753,Z735,Z735⟩,⟨(R u96 Z1651 96),(R Z6034 u70 70),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2468 48),(R Z6908 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3613,(R Z7429 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3877,(R Z7644 u85 85),Z159⟩,⟨(R (R Z1067 u17 17) u53 53),Z5100,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1931,(R (R (R Z6392 u58 58) u82 82) u122 122),Z1931,Z1931⟩,⟨Z2796,Z7058,Z2796,Z2796⟩⟩,⟨⟨Z354,Z4206,(R (R Z7837 u58 58) u122 122),Z354⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5293,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2065 112),(R (R Z6717 u70 70) u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3180 u58 58) u61 61),Z7175,(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z594,Z4486,Z594,Z594⟩,⟨(R u32 Z1534 32),Z5764,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 (R u105 Z2338 105) 125),(R Z6816 u59 59),(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3430,(R (R (R Z7317 u58 58) u82 82) u122 122),Z3430,Z3430⟩⟩,⟨⟨Z765,Z4780,Z765,Z765⟩,⟨Z1751,(R Z6084 u70 70),Z1751,Z1751⟩,⟨(R u112 Z2487 112),(R Z6937 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3649,Z7479,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4002,(R (R Z7665 u59 59) u85 85),(R Z191 u67 67)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z5146,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R Z1976 u70 70),(R Z6472 u85 85),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2836 u115 115),(R Z7085 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z405 u70 70),Z4274,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u25 Z1374 25),Z5409,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u105 Z2169 105),Z6740,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3254,(R Z7205 u82 82),Z3254,Z3254⟩⟩,⟨⟨(R Z640 u9 9),Z4562,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1577 32),Z5871,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R (R Z6853 u58 58) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3464,Z7356,Z3464,Z3464⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4854,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1820,Z6146,Z1820,Z1820⟩,⟨Z2665,(R (R (R Z6968 u58 58) u70 70) u122 122),Z2665,Z2665⟩,⟨Z3688,(R (R Z7507 u82 82) u85 85),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,(R (R Z7544 u59 59) u82 82),Z35⟩,⟨(R (R Z986 u67 67) u115 115),Z4961,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1859,(R Z6294 u82 82),Z1859,Z1859⟩,⟨Z2748,(R (R (R Z7006 u58 58) u70 70) u122 122),Z2748,Z2748⟩⟩,⟨⟨Z262,Z4086,(R Z7764 u59 59),Z262⟩,⟨(R Z1198 u85 85),Z5223,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2015,Z6588,Z2015,Z2015⟩,⟨Z2892,(R (R Z7116 u59 59) u85 85),Z2892,Z2892⟩⟩,⟨⟨(R Z509 u73 73),Z4362,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1440 96),Z5477,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u107 Z2240 107),(R Z6765 u82 82),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3328,Z7252,Z3328,Z3328⟩⟩,⟨⟨Z692,Z4714,Z692,Z692⟩,⟨(R u32 Z1631 32),Z5994,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2431 112),(R Z6892 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3521,(R (R (R Z7395 u58 58) u59 59) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,Z7601,(R u1 Z90 1)⟩,⟨Z1025,Z5070,Z1025,Z1025⟩,⟨Z1905,(R Z6366 u82 82),Z1905,Z1905⟩,⟨Z2776,Z7037,Z2776,Z2776⟩⟩,⟨⟨Z326,Z4154,Z7804,Z326⟩,⟨(R u96 Z1236 96),Z5264,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6676,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u125 Z3134 125),(R (R Z7149 u58 58) u122 122),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z567,Z4434,Z567,Z567⟩,⟨(R u125 Z1502 125),Z5603,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2286 112),(R Z6798 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3393,(R Z7288 u59 59),Z3393,Z3393⟩⟩,⟨⟨Z739,Z4757,Z739,Z739⟩,⟨(R u96 Z1655 96),(R Z6042 u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z6914 u58 58) u70 70) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3617,Z7447,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z164,Z3881,(R (R (R Z7649 u58 58) u85 85) u122 122),Z164⟩,⟨Z1098,Z5107,Z1098,Z1098⟩,⟨Z1950,Z6414,Z1950,Z1950⟩,⟨(R (R Z2810 u51 51) u53 53),Z7064,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z374,Z4222,(R Z7844 u59 59),Z374⟩,⟨Z1321,Z5306,Z1321,Z1321⟩,⟨(R u112 Z2073 112),(R Z6725 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u125 Z3192 125),Z7180,(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z613,Z4506,Z613,Z613⟩,⟨(R u96 Z1548 96),Z5792,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,(R Z6823 u85 85),Z2348,Z2348⟩,⟨Z3437,Z7326,Z3437,Z3437⟩⟩,⟨⟨Z772,Z4800,Z772,Z772⟩,⟨(R Z1761 u97 97),(R (R (R Z6090 u58 58) u70 70) u122 122),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R Z6946 u70 70) u82 82),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩,⟨Z3658,(R Z7491 u82 82),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4018,(R Z7678 u85 85),(R u1 Z199 1)⟩,⟨Z1148,Z5160,Z1148,Z1148⟩,⟨Z1988,(R (R (R Z6482 u58 58) u85 85) u122 122),Z1988,Z1988⟩,⟨Z2841,(R Z7091 u82 82),Z2841,Z2841⟩⟩,⟨⟨Z472,Z4294,Z472,Z472⟩,⟨(R Z1407 u89 89),Z5416,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2188 u122 122),(R (R Z6745 u58 58) u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7212 u58 58) u82 82) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z648,Z4586,Z648,Z648⟩,⟨(R u32 Z1581 32),Z5895,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),Z6859,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3489,(R Z7360 u59 59),Z3489,Z3489⟩⟩,⟨⟨Z900,Z4875,Z900,Z900⟩,⟨Z1831,(R (R Z6158 u58 58) u122 122),Z1831,Z1831⟩,⟨Z2671,(R (R Z6976 u70 70) u85 85),Z2671,Z2671⟩,⟨Z3735,(R Z7522 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7555 u59 59) u82 82),(R u1 Z39 1)⟩,⟨Z991,Z5047,Z991,Z991⟩,⟨Z1866,Z6318,Z1866,Z1866⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7012 u70 70),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z270,Z4106,Z7772,Z270⟩,⟨(R u32 Z1203 32),Z5230,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2019,Z6606,Z2019,Z2019⟩,⟨(R u107 Z3044 107),Z7133,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z518,Z4382,Z518,Z518⟩,⟨(R u96 Z1450 96),Z5487,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z6770,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,Z7257,Z3337,Z3337⟩⟩,⟨⟨Z703,Z4733,Z703,Z703⟩,⟨(R u96 Z1643 96),Z6005,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R Z6897 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3528,(R Z7406 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,Z7618,(R u1 Z100 1)⟩,⟨(R Z1037 u82 82),Z5077,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1920 u97 97),(R Z6377 u82 82),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2781,Z7047,Z2781,Z2781⟩⟩,⟨⟨Z334,Z4174,(R (R Z7809 u58 58) u122 122),Z334⟩,⟨(R u96 Z1244 96),Z5269,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R (R Z6690 u58 58) u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u125 Z3151 125),(R (R Z7160 u58 58) u122 122),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z574,Z4454,Z574,Z574⟩,⟨(R u32 Z1520 32),Z5720,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2318 u41 41) u61 61),(R (R Z6804 u59 59) u82 82),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3399,Z7301,Z3399,Z3399⟩⟩,⟨⟨Z745,Z4765,Z745,Z745⟩,⟨Z1712,(R Z6050 u70 70),Z1712,Z1712⟩,⟨(R u112 Z2478 112),(R Z6922 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3632,Z7455,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z183,Z3886,(R Z7655 u85 85),Z183⟩,⟨Z1103,Z5133,Z1103,Z1103⟩,⟨Z1956,Z6432,Z1956,Z1956⟩,⟨Z2821,Z7069,Z2821,Z2821⟩⟩,⟨⟨Z379,Z4242,Z379,Z379⟩,⟨(R (R Z1356 u89 89) u122 122),Z5345,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u107 (R u105 Z2110 105) 107),Z6731,(R u107 (R u105 Z2110 105) 107),(R u107 (R u105 Z2110 105) 107)⟩,⟨Z3211,(R (R Z7185 u58 58) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4522,Z618,Z618⟩,⟨(R u96 Z1558 96),Z5832,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),Z6839,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3452,(R Z7334 u85 85),Z3452,Z3452⟩⟩,⟨⟨Z777,Z4805,Z777,Z777⟩,⟨Z1772,Z6106,Z1772,Z1772⟩,⟨(R (R Z2574 u82 82) u122 122),(R (R Z6951 u70 70) u82 82),(R (R Z2574 u82 82) u122 122),(R (R Z2574 u82 82) u122 122)⟩,⟨Z3668,(R Z7496 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4038,(R (R (R (R Z7685 u58 58) u59 59) u85 85) u122 122),(R u1 Z206 1)⟩,⟨Z1162,Z5184,Z1162,Z1162⟩,⟨Z1993,Z6552,Z1993,Z1993⟩,⟨Z2865,Z7098,Z2865,Z2865⟩⟩,⟨⟨(R Z484 u9 9),Z4310,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1412 u89 89),Z5430,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u107 Z2223 107),(R Z6750 u82 82),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7223,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z660,Z4606,Z660,Z660⟩,⟨(R u96 Z1601 96),(R Z5955 u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),Z6870,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3496,(R (R Z7367 u58 58) u122 122),Z3496,Z3496⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4910,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1840,Z6174,Z1840,Z1840⟩,⟨(R Z2675 u115 115),(R (R (R Z6980 u59 59) u70 70) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3759,(R Z7527 u82 82),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R Z7534 u82 82),(R u1 Z4 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4929,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1847,Z6210,Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z6997 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4058,Z7744,(R u65 Z231 65)⟩,⟨Z1181,Z5203,Z1181,Z1181⟩,⟨Z2002,Z6570,Z2002,Z2002⟩,⟨Z2872,(R Z7108 u85 85),Z2872,Z2872⟩⟩,⟨⟨Z501,Z4330,Z501,Z501⟩,⟨(R u32 Z1420 32),Z5455,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u107 (R u105 Z2228 105) 107),Z6756,(R u107 (R u105 Z2228 105) 107),(R u107 (R u105 Z2228 105) 107)⟩,⟨Z3319,(R Z7230 u85 85),Z3319,Z3319⟩⟩,⟨⟨(R Z670 u73 73),Z4638,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1606 96),Z5966,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R (R Z6878 u58 58) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,(R (R Z7385 u58 58) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R (R (R (R Z7564 u58 58) u59 59) u82 82) u122 122),(R u1 Z44 1)⟩,⟨Z1011,Z5061,Z1011,Z1011⟩,⟨Z1871,(R (R Z6340 u58 58) u122 122),Z1871,Z1871⟩,⟨Z2768,(R (R Z7025 u59 59) u70 70),Z2768,Z2768⟩⟩,⟨⟨Z309,Z4126,(R (R Z7784 u58 58) u122 122),Z309⟩,⟨(R u32 Z1216 32),Z5249,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R (R Z6620 u58 58) u122 122),Z2025,Z2025⟩,⟨Z3087,Z7140,Z3087,Z3087⟩⟩,⟨⟨(R (R Z536 u9 9) u43 43),Z4406,(R (R Z536 u9 9) u43 43),(R (R Z536 u9 9) u43 43)⟩,⟨(R u96 Z1458 96),Z5534,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6777 u59 59),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3375,Z7268,Z3375,Z3375⟩⟩,⟨⟨(R Z721 u70 70),Z4746,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1648 96),(R (R Z6020 u58 58) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2462 48),(R Z6904 u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3559,(R Z7424 u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7627 u58 58) u122 122),Z141⟩,⟨Z1044,Z5094,Z1044,Z1044⟩,⟨Z1927,(R Z6386 u82 82),Z1927,Z1927⟩,⟨Z2786,(R Z7054 u82 82),Z2786,Z2786⟩⟩,⟨⟨(R Z349 u67 67),Z4194,Z7833,(R Z349 u67 67)⟩,⟨(R u57 (R u25 Z1258 25) 57),Z5287,(R u57 (R u25 Z1258 25) 57),(R u57 (R u25 Z1258 25) 57)⟩,⟨(R u112 Z2058 112),(R Z6713 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R (R Z7167 u58 58) u122 122),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z590,Z4474,Z590,Z590⟩,⟨(R u32 Z1531 32),Z5746,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2332 105),Z6813,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3424,(R Z7312 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z761,Z4775,Z761,Z761⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6078 u70 70),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z6932 u70 70) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3642,Z7474,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3990,(R Z7662 u85 85),(R Z188 u67 67)⟩,⟨Z1121,Z5143,Z1121,Z1121⟩,⟨(R Z1973 u70 70),(R Z6458 u85 85),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2833,(R (R Z7079 u58 58) u122 122),Z2833,Z2833⟩⟩,⟨⟨(R Z401 u70 70),Z4262,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u25 Z1362 25),Z5393,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R Z2162 u58 58),(R Z6736 u85 85),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u125 Z3249 125),(R (R Z7199 u58 58) u122 122),(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z634,Z4550,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5863,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z6848,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3460,(R (R Z7341 u59 59) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4814,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6122 u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2648,(R (R (R Z6957 u59 59) u70 70) u82 82),Z2648,Z2648⟩,⟨Z3680,(R (R Z7503 u82 82) u85 85),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R Z7541 u82 82),(R u65 Z22 65)⟩,⟨Z967,Z4948,Z967,Z967⟩,⟨Z1854,(R Z6226 u59 59),Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R Z7003 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z257,Z4074,(R (R Z7760 u58 58) u122 122),Z257⟩,⟨(R Z1195 u85 85),Z5217,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2009,Z6582,Z2009,Z2009⟩,⟨Z2885,(R Z7113 u85 85),Z2885,Z2885⟩⟩,⟨⟨(R Z506 u73 73),Z4350,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1430 32),Z5468,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2232 107),(R (R Z6761 u58 58) u122 122),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3325,Z7248,Z3325,Z3325⟩⟩,⟨⟨Z678,Z4698,Z678,Z678⟩,⟨(R u32 Z1627 32),Z5977,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 (R u107 Z2428 107) 112),(R Z6888 u70 70),(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3515,(R Z7390 u59 59),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,Z7591,(R u65 Z70 65)⟩,⟨Z1022,Z5065,Z1022,Z1022⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6356 u82 82) u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2773,(R (R (R Z7031 u58 58) u70 70) u122 122),Z2773,Z2773⟩⟩,⟨⟨Z321,Z4142,(R (R Z7791 u58 58) u122 122),Z321⟩,⟨(R u96 Z1229 96),Z5260,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2029,Z6656,Z2029,Z2029⟩,⟨(R Z3101 u122 122),Z7146,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u107 Z557 107),Z4422,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1480,Z5577,Z1480,Z1480⟩,⟨(R u112 Z2280 112),(R (R Z6794 u82 82) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3385,(R (R Z7284 u58 58) u122 122),Z3385,Z3385⟩⟩,⟨⟨Z736,Z4754,Z736,Z736⟩,⟨(R u96 Z1652 96),(R Z6035 u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R Z6909 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3614,(R Z7430 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z160,Z3878,(R Z7646 u85 85),Z160⟩,⟨(R (R Z1068 u17 17) u53 53),Z5101,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1934,(R Z6402 u85 85),Z1934,Z1934⟩,⟨Z2797,Z7059,Z2797,Z2797⟩⟩,⟨⟨Z356,Z4210,(R Z7838 u59 59),Z356⟩,⟨Z1307,Z5303,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R Z6718 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z7176 u85 85),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z599,Z4494,Z599,Z599⟩,⟨(R u32 Z1535 32),Z5765,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2339 105),(R Z6819 u85 85),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3433,(R (R Z7318 u59 59) u82 82),Z3433,Z3433⟩⟩,⟨⟨Z767,Z4782,Z767,Z767⟩,⟨Z1755,(R Z6086 u70 70),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z6938 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3651,(R (R Z7480 u58 58) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4006,(R Z7674 u85 85),(R Z192 u67 67)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5147,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1977,(R Z6476 u85 85),Z1977,Z1977⟩,⟨(R Z2838 u115 115),(R Z7086 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z459,Z4278,Z459,Z459⟩,⟨Z1395,Z5412,Z1395,Z1395⟩,⟨(R u105 Z2171 105),Z6742,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3262,(R Z7206 u82 82),Z3262,Z3262⟩⟩,⟨⟨(R Z644 u9 9),Z4574,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1578 32),Z5875,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z6854 u59 59),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3465,Z7357,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4860,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z6148,Z1821,Z1821⟩,⟨Z2666,(R (R Z6972 u70 70) u85 85),Z2666,Z2666⟩,⟨Z3708,(R (R Z7508 u82 82) u85 85),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3818,(R Z7552 u82 82),(R u1 Z36 1)⟩,⟨(R (R Z988 u67 67) u115 115),Z4962,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1860,(R Z6302 u85 85),Z1860,Z1860⟩,⟨Z2749,(R (R Z7007 u59 59) u70 70),Z2749,Z2749⟩⟩,⟨⟨Z263,Z4090,(R (R (R Z7766 u58 58) u59 59) u122 122),Z263⟩,⟨Z1199,Z5224,Z1199,Z1199⟩,⟨Z2016,(R (R Z6590 u58 58) u122 122),Z2016,Z2016⟩,⟨(R u107 Z3031 107),Z7128,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z510 u73 73),Z4370,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1444 96),Z5480,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z6766,Z2242,Z2242⟩,⟨Z3331,Z7253,Z3331,Z3331⟩⟩,⟨⟨Z694,Z4718,Z694,Z694⟩,⟨(R u32 Z1632 32),Z5996,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R Z6893 u70 70),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3522,(R (R Z7399 u82 82) u85 85),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R (R Z7602 u58 58) u122 122),(R u1 Z91 1)⟩,⟨Z1034,Z5071,Z1034,Z1034⟩,⟨Z1911,(R Z6368 u82 82),Z1911,Z1911⟩,⟨Z2777,Z7043,Z2777,Z2777⟩⟩,⟨⟨Z328,Z4158,(R (R Z7805 u58 58) u122 122),Z328⟩,⟨(R u96 Z1238 96),Z5265,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R (R Z6678 u58 58) u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u125 Z3135 125),(R Z7150 u59 59),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z568,Z4438,Z568,Z568⟩,⟨(R u125 Z1508 125),Z5649,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2287 112),(R Z6800 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,(R (R (R Z7290 u58 58) u59 59) u122 122),Z3394,Z3394⟩⟩,⟨⟨Z740,Z4759,Z740,Z740⟩,⟨(R u96 Z1656 96),(R (R Z6045 u70 70) u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R (R Z6915 u59 59) u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3618,Z7448,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z165,Z3883,(R (R Z7650 u59 59) u85 85),Z165⟩,⟨Z1100,Z5110,Z1100,Z1100⟩,⟨Z1951,Z6425,Z1951,Z1951⟩,⟨(R Z2811 u53 53),(R (R Z7065 u58 58) u122 122),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z375,Z4226,(R (R (R Z7846 u58 58) u59 59) u122 122),Z375⟩,⟨Z1324,Z5308,Z1324,Z1324⟩,⟨(R u112 Z2074 112),(R Z6726 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u125 Z3193 125),Z7182,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z614,Z4510,Z614,Z614⟩,⟨(R u96 Z1549 96),Z5813,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R Z6824 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3439,Z7328,Z3439,Z3439⟩⟩,⟨⟨Z773,Z4801,Z773,Z773⟩,⟨(R Z1762 u97 97),(R (R (R Z6091 u58 58) u70 70) u122 122),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2549 113),(R (R (R Z6947 u70 70) u82 82) u85 85),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3661,(R Z7492 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4022,(R (R (R Z7679 u58 58) u85 85) u122 122),(R u1 Z200 1)⟩,⟨Z1159,Z5167,Z1159,Z1159⟩,⟨Z1989,(R (R (R Z6484 u58 58) u85 85) u122 122),Z1989,Z1989⟩,⟨Z2861,(R (R (R Z7092 u58 58) u82 82) u122 122),Z2861,Z2861⟩⟩,⟨⟨Z475,Z4298,Z475,Z475⟩,⟨(R Z1408 u89 89),Z5422,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u107 (R u105 Z2217 105) 107),(R Z6746 u59 59),(R u107 (R u105 Z2217 105) 107),(R u107 (R u105 Z2217 105) 107)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7213 u59 59) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z652,Z4590,Z652,Z652⟩,⟨(R u32 Z1582 32),Z5919,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R (R Z6860 u58 58) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3491,Z7362,Z3491,Z3491⟩⟩,⟨⟨(R Z904 u17 17),Z4900,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1833,(R (R Z6159 u58 58) u122 122),Z1833,Z1833⟩,⟨Z2672,(R (R Z6977 u70 70) u85 85),Z2672,Z2672⟩,⟨Z3741,(R Z7523 u82 82),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3824,(R (R (R Z7558 u58 58) u82 82) u122 122),(R u1 Z40 1)⟩,⟨Z992,Z5053,Z992,Z992⟩,⟨Z1867,Z6326,Z1867,Z1867⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7013 u58 58) u70 70) u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z272,Z4110,(R (R Z7773 u58 58) u122 122),Z272⟩,⟨(R u32 Z1209 32),Z5231,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z6608,Z2021,Z2021⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7134 u58 58) u122 122),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z520,Z4386,Z520,Z520⟩,⟨(R u96 Z1451 96),Z5504,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z6771,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,Z7259,Z3339,Z3339⟩⟩,⟨⟨Z704,Z4734,Z704,Z704⟩,⟨(R u96 Z1644 96),Z6006,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z6898 u58 58) u70 70) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3531,(R Z7407 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,Z7619,(R u1 Z101 1)⟩,⟨(R Z1038 u82 82),Z5083,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1922 u97 97),(R Z6378 u82 82),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2782,Z7049,Z2782,Z2782⟩⟩,⟨⟨Z335,Z4178,(R Z7810 u59 59),Z335⟩,⟨(R u96 Z1245 96),Z5272,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R (R Z6692 u58 58) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7161 u59 59),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z580,Z4458,Z580,Z580⟩,⟨(R u32 Z1521 32),Z5727,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2319 u61 61),Z6808,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3412,Z7302,Z3412,Z3412⟩⟩,⟨⟨Z746,Z4767,Z746,Z746⟩,⟨Z1723,(R (R Z6054 u70 70) u85 85),Z1723,Z1723⟩,⟨(R u112 Z2479 112),(R Z6923 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3633,Z7456,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z184,Z3974,(R Z7656 u85 85),Z184⟩,⟨Z1105,Z5138,Z1105,Z1105⟩,⟨Z1958,Z6433,Z1958,Z1958⟩,⟨Z2822,(R Z7070 u85 85),Z2822,Z2822⟩⟩,⟨⟨Z385,Z4246,Z385,Z385⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z5368,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6732,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R (R Z3233 u59 59) u61 61),(R Z7186 u59 59),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z621,Z4534,Z621,Z621⟩,⟨(R u96 Z1559 96),Z5833,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),Z6840,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3454,(R Z7335 u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4808,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6110,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2628,(R (R Z6953 u70 70) u82 82),Z2628,Z2628⟩,⟨Z3670,(R Z7497 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4042,Z7733,(R u1 Z207 1)⟩,⟨Z1164,Z5185,Z1164,Z1164⟩,⟨Z1996,Z6556,Z1996,Z1996⟩,⟨Z2866,Z7099,Z2866,Z2866⟩⟩,⟨⟨Z496,Z4314,Z496,Z496⟩,⟨Z1413,Z5445,Z1413,Z1413⟩,⟨(R u107 Z2224 107),Z6751,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7224 u58 58) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z665 u73 73),Z4610,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1602 96),(R Z5956 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2399,(R (R Z6871 u58 58) u122 122),Z2399,Z2399⟩,⟨Z3498,(R Z7368 u59 59),Z3498,Z3498⟩⟩,⟨⟨Z936,Z4912,Z936,Z936⟩,⟨Z1843,(R Z6178 u82 82),Z1843,Z1843⟩,⟨(R Z2676 u115 115),(R Z6992 u70 70),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3760,(R (R (R Z7528 u58 58) u82 82) u122 122),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7535 u82 82),(R u1 Z8 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4932,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1848,Z6212,Z1848,Z1848⟩,⟨(R u125 (R u113 Z2712 113) 125),(R (R (R Z6998 u58 58) u70 70) u122 122),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨(R u65 Z233 65),Z4062,(R (R Z7745 u58 58) u122 122),(R u65 Z233 65)⟩,⟨Z1184,Z5211,Z1184,Z1184⟩,⟨Z2004,Z6572,Z2004,Z2004⟩,⟨Z2876,(R Z7109 u85 85),Z2876,Z2876⟩⟩,⟨⟨Z503,Z4334,Z503,Z503⟩,⟨(R u32 Z1424 32),Z5459,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 (R u105 Z2229 105) 107),Z6758,(R u107 (R u105 Z2229 105) 107),(R u107 (R u105 Z2229 105) 107)⟩,⟨Z3321,(R Z7234 u85 85),Z3321,Z3321⟩⟩,⟨⟨Z671,Z4646,Z671,Z671⟩,⟨(R u96 Z1607 96),Z5970,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z6881 u58 58) u59 59) u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3506,(R Z7386 u59 59),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R Z7568 u85 85),(R u1 Z45 1)⟩,⟨Z1014,Z5062,Z1014,Z1014⟩,⟨Z1873,(R Z6350 u82 82),Z1873,Z1873⟩,⟨Z2769,(R Z7027 u70 70),Z2769,Z2769⟩⟩,⟨⟨Z310,Z4130,Z7787,Z310⟩,⟨(R u32 Z1218 32),Z5253,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2026,(R Z6621 u59 59),Z2026,Z2026⟩,⟨Z3088,Z7141,Z3088,Z3088⟩⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z4410,(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,⟨Z1463,Z5537,Z1463,Z1463⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6787,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3378,(R (R Z7269 u58 58) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R Z723 u70 70),Z4751,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1649 96),(R Z6024 u59 59),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),(R (R Z6905 u70 70) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3560,(R Z7425 u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z146,Z3875,(R (R (R Z7630 u58 58) u59 59) u122 122),Z146⟩,⟨(R Z1063 u17 17),Z5097,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1929,(R Z6388 u82 82),Z1929,Z1929⟩,⟨Z2787,Z7055,Z2787,Z2787⟩⟩,⟨⟨(R Z351 u67 67),Z4198,(R (R Z7834 u58 58) u122 122),(R Z351 u67 67)⟩,⟨(R u57 (R u25 Z1261 25) 57),Z5288,(R u57 (R u25 Z1261 25) 57),(R u57 (R u25 Z1261 25) 57)⟩,⟨(R u112 Z2061 112),(R Z6714 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z7168 u59 59),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z591,Z4478,Z591,Z591⟩,⟨(R u32 Z1532 32),Z5757,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u125 (R u105 Z2333 105) 125),Z6814,(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3425,(R Z7314 u82 82),Z3425,Z3425⟩⟩,⟨⟨Z762,Z4776,Z762,Z762⟩,⟨Z1749,(R Z6080 u70 70),Z1749,Z1749⟩,⟨(R u112 Z2484 112),(R (R Z6934 u70 70) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3644,Z7475,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3994,(R Z7663 u85 85),(R Z189 u67 67)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5144,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R Z1974 u70 70),(R Z6460 u85 85),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2834 u115 115),(R Z7082 u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z403 u70 70),Z4266,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u25 Z1371 25),Z5394,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u105 Z2164 105),Z6738,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u125 Z3250 125),(R Z7202 u82 82),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z638,Z4554,Z638,Z638⟩,⟨(R u32 Z1575 32),Z5865,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z6850,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3462,Z7353,Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4817,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z6134,Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6966 u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3682,(R (R Z7504 u82 82) u85 85),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R Z7542 u82 82),(R u65 Z29 65)⟩,⟨(R Z984 u115 115),Z4955,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1856,(R (R Z6282 u58 58) u122 122),Z1856,Z1856⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7004 u70 70),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z258,Z4078,(R Z7761 u59 59),Z258⟩,⟨(R Z1196 u85 85),Z5218,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2010,Z6584,Z2010,Z2010⟩,⟨Z2890,(R Z7114 u85 85),Z2890,Z2890⟩⟩,⟨⟨(R Z507 u73 73),Z4354,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1431 32),Z5473,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u107 Z2234 107),(R Z6762 u59 59),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3326,Z7249,Z3326,Z3326⟩⟩,⟨⟨Z679,Z4706,Z679,Z679⟩,⟨(R u32 Z1628 32),Z5978,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R (R Z6889 u70 70) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3517,(R (R Z7392 u58 58) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3854,Z7593,(R (R Z87 u70 70) u82 82)⟩,⟨Z1023,Z5068,Z1023,Z1023⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6362 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2774,(R (R Z7032 u59 59) u70 70),Z2774,Z2774⟩⟩,⟨⟨Z322,Z4146,(R Z7792 u59 59),Z322⟩,⟨(R u96 Z1232 96),Z5261,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z6660,Z2030,Z2030⟩,⟨(R Z3104 u122 122),Z7147,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4426,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u25 Z1483 25),Z5581,(R u25 Z1483 25),(R u25 Z1483 25)⟩,⟨(R u112 Z2281 112),(R Z6796 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3388,(R Z7285 u59 59),Z3388,Z3388⟩⟩,⟨⟨Z737,Z4755,Z737,Z737⟩,⟨(R u96 Z1653 96),(R Z6038 u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),(R Z6911 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3615,(R (R (R Z7431 u58 58) u85 85) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,Z3879,(R Z7647 u85 85),Z161⟩,⟨Z1095,Z5104,Z1095,Z1095⟩,⟨Z1943,(R Z6404 u85 85),Z1943,Z1943⟩,⟨Z2807,Z7060,Z2807,Z2807⟩⟩,⟨⟨Z357,Z4214,(R (R (R Z7840 u58 58) u59 59) u122 122),Z357⟩,⟨(R u25 Z1312 25),Z5304,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2070 112),(R Z6721 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3182 u61 61),Z7178,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z605,Z4498,Z605,Z605⟩,⟨(R u96 Z1546 96),Z5779,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u125 (R u105 Z2340 105) 125),(R Z6820 u85 85),(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,⟨Z3434,Z7322,Z3434,Z3434⟩⟩,⟨⟨Z768,Z4790,Z768,Z768⟩,⟨(R Z1759 u97 97),(R Z6087 u70 70),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2510 113),(R Z6941 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3654,(R (R Z7483 u58 58) u122 122),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z194,Z4010,(R (R (R Z7675 u58 58) u85 85) u122 122),Z194⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z5152,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z1981,(R Z6478 u85 85),Z1981,Z1981⟩,⟨(R Z2839 u115 115),(R Z7089 u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z470,Z4282,Z470,Z470⟩,⟨Z1404,Z5413,Z1404,Z1404⟩,⟨Z2177,Z6743,Z2177,Z2177⟩,⟨Z3264,(R Z7209 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z646,Z4578,Z646,Z646⟩,⟨(R u32 Z1579 32),(R Z5879 u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),Z6857,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3467,Z7358,Z3467,Z3467⟩⟩,⟨⟨Z894,Z4868,Z894,Z894⟩,⟨Z1822,Z6150,Z1822,Z1822⟩,⟨Z2667,(R (R Z6973 u70 70) u85 85),Z2667,Z2667⟩,⟨Z3710,(R (R (R (R Z7509 u58 58) u82 82) u85 85) u122 122),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,(R Z7553 u82 82),(R u1 Z37 1)⟩,⟨Z989,Z4993,Z989,Z989⟩,⟨Z1863,Z6310,Z1863,Z1863⟩,⟨Z2750,(R Z7010 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z267,Z4094,Z7770,Z267⟩,⟨(R Z1200 u85 85),Z5225,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2017,(R (R Z6592 u58 58) u122 122),Z2017,Z2017⟩,⟨Z3032,Z7129,Z3032,Z3032⟩⟩,⟨⟨Z512,Z4374,Z512,Z512⟩,⟨(R u96 Z1445 96),Z5484,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),(R Z6767 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3333,(R (R Z7254 u58 58) u122 122),Z3333,Z3333⟩⟩,⟨⟨Z695,Z4722,Z695,Z695⟩,⟨(R u32 Z1633 32),Z5998,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R Z6895 u70 70),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3524,(R Z7401 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,Z7608,(R u1 Z92 1)⟩,⟨Z1035,Z5072,Z1035,Z1035⟩,⟨(R Z1918 u97 97),(R Z6370 u82 82),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2778,Z7044,Z2778,Z2778⟩⟩,⟨⟨Z329,Z4162,(R Z7806 u59 59),Z329⟩,⟨(R u96 Z1241 96),Z5266,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R (R Z6680 u58 58) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u125 Z3141 125),Z7158,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z569,Z4442,Z569,Z569⟩,⟨(R (R Z1513 u85 85) u89 89),Z5658,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2295,(R Z6802 u82 82),Z2295,Z2295⟩,⟨Z3395,(R Z7293 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z741,Z4760,Z741,Z741⟩,⟨(R u96 Z1657 96),(R (R Z6046 u70 70) u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),(R (R Z6918 u70 70) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3619,Z7449,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z179,Z3884,(R Z7652 u85 85),Z179⟩,⟨Z1101,Z5116,Z1101,Z1101⟩,⟨Z1953,Z6426,Z1953,Z1953⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7066 u59 59),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z4234,(R (R (R Z7849 u58 58) u59 59) u122 122),Z377⟩,⟨(R (R Z1354 u82 82) u89 89),Z5309,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2076 112),(R (R (R Z6728 u58 58) u70 70) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3204,Z7183,Z3204,Z3204⟩⟩,⟨⟨Z616,Z4514,Z616,Z616⟩,⟨(R u96 Z1556 96),Z5816,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),(R Z6825 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,(R (R Z7329 u58 58) u122 122),Z3445,Z3445⟩⟩,⟨⟨Z774,Z4802,Z774,Z774⟩,⟨(R Z1763 u97 97),(R (R (R Z6092 u58 58) u70 70) u122 122),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2551 113),(R (R Z6949 u70 70) u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3663,(R Z7493 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4030,(R (R (R Z7682 u58 58) u85 85) u122 122),(R u1 Z201 1)⟩,⟨Z1160,Z5173,Z1160,Z1160⟩,⟨Z1990,(R (R Z6486 u59 59) u85 85),Z1990,Z1990⟩,⟨Z2862,(R (R Z7093 u59 59) u82 82),Z2862,Z2862⟩⟩,⟨⟨Z478,Z4302,Z478,Z478⟩,⟨(R Z1409 u89 89),Z5423,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u107 (R u105 Z2218 105) 107),Z6748,(R u107 (R u105 Z2218 105) 107),(R u107 (R u105 Z2218 105) 107)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7217,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z653,Z4594,Z653,Z653⟩,⟨(R u96 Z1599 96),(R (R Z5943 u58 58) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z6861 u59 59),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3493,Z7364,Z3493,Z3493⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4904,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1834,(R (R Z6160 u58 58) u122 122),Z1834,Z1834⟩,⟨Z2673,(R (R Z6978 u70 70) u85 85),Z2673,Z2673⟩,⟨Z3756,(R Z7525 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3825,(R (R Z7559 u59 59) u82 82),(R u1 Z41 1)⟩,⟨Z993,Z5057,Z993,Z993⟩,⟨Z1868,Z6330,Z1868,Z1868⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7014 u59 59) u70 70),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z300,Z4114,(R Z7774 u59 59),Z300⟩,⟨(R u32 Z1210 32),Z5233,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2022,Z6614,Z2022,Z2022⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7135 u59 59),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z529,Z4390,Z529,Z529⟩,⟨(R u96 Z1452 96),Z5505,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z6773,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3351,(R (R Z7262 u58 58) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z716,Z4736,Z716,Z716⟩,⟨(R u96 Z1645 96),Z6012,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),(R (R Z6899 u59 59) u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3533,(R (R (R Z7408 u58 58) u82 82) u122 122),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R (R Z7620 u58 58) u122 122),(R u1 Z102 1)⟩,⟨(R Z1039 u82 82),Z5084,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1923 u97 97),(R Z6380 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2783,(R (R Z7050 u58 58) u122 122),Z2783,Z2783⟩⟩,⟨⟨Z336,Z4182,(R (R Z7812 u58 58) u122 122),Z336⟩,⟨(R u96 Z1247 96),Z5277,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R Z6696 u59 59),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7163,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z581,Z4462,Z581,Z581⟩,⟨(R u32 Z1522 32),Z5743,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2326 105),Z6809,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3415,(R (R Z7304 u58 58) u122 122),Z3415,Z3415⟩⟩,⟨⟨Z747,Z4768,Z747,Z747⟩,⟨Z1725,(R (R Z6056 u70 70) u85 85),Z1725,Z1725⟩,⟨(R u112 Z2480 112),(R Z6927 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3635,Z7457,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z185,Z3978,(R (R (R Z7657 u58 58) u85 85) u122 122),Z185⟩,⟨Z1107,Z5139,Z1107,Z1107⟩,⟨Z1962,(R (R Z6440 u58 58) u122 122),Z1962,Z1962⟩,⟨Z2823,Z7073,Z2823,Z2823⟩⟩,⟨⟨Z386,Z4250,Z386,Z386⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z5374,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨(R (R Z3234 u59 59) u61 61),(R Z7188 u82 82),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z622,Z4538,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5836,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z6842,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3455,(R Z7338 u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4809,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1789 u33 33) u43 43) u51 51),Z6111,(R (R (R Z1789 u33 33) u43 43) u51 51),(R (R (R Z1789 u33 33) u43 43) u51 51)⟩,⟨Z2645,(R (R Z6954 u70 70) u82 82),Z2645,Z2645⟩,⟨Z3675,(R (R (R Z7498 u58 58) u82 82) u122 122),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R (R Z7738 u58 58) u122 122),(R u1 Z211 1)⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨Z1997,(R (R Z6558 u58 58) u122 122),Z1997,Z1997⟩,⟨Z2867,Z7101,Z2867,Z2867⟩⟩,⟨⟨Z497,Z4318,Z497,Z497⟩,⟨(R u32 Z1414 32),Z5450,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u107 Z2225 107),(R Z6752 u85 85),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7225 u59 59),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z666 u73 73),Z4614,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1603 96),Z5958,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,(R Z6872 u59 59),Z2401,Z2401⟩,⟨Z3500,(R (R Z7374 u58 58) u122 122),Z3500,Z3500⟩⟩,⟨⟨Z941,Z4916,Z941,Z941⟩,⟨Z1844,(R Z6186 u85 85),Z1844,Z1844⟩,⟨(R Z2677 u115 115),(R Z6993 u70 70),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3761,(R (R Z7529 u59 59) u82 82),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3794,(R (R (R Z7536 u58 58) u82 82) u122 122),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z960 u17 17) u51 51),Z4939,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1850,Z6218,Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R (R Z6999 u59 59) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4066,(R Z7746 u59 59),(R u65 Z238 65)⟩,⟨Z1191,Z5213,Z1191,Z1191⟩,⟨Z2006,Z6578,Z2006,Z2006⟩,⟨Z2878,(R Z7110 u85 85),Z2878,Z2878⟩⟩,⟨⟨Z504,Z4338,Z504,Z504⟩,⟨(R u32 Z1425 32),Z5460,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 (R u105 Z2230 105) 107),Z6759,(R u107 (R u105 Z2230 105) 107),(R u107 (R u105 Z2230 105) 107)⟩,⟨Z3322,(R (R (R Z7235 u58 58) u85 85) u122 122),Z3322,Z3322⟩⟩,⟨⟨Z676,Z4662,Z676,Z676⟩,⟨(R u96 Z1608 96),(R Z5974 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R Z6884 u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3510,Z7388,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7569 u85 85),(R u65 Z63 65)⟩,⟨Z1015,Z5063,Z1015,Z1015⟩,⟨Z1875,(R Z6352 u82 82),Z1875,Z1875⟩,⟨Z2770,(R (R (R Z7028 u58 58) u70 70) u122 122),Z2770,Z2770⟩⟩,⟨⟨Z319,Z4134,(R (R Z7788 u58 58) u122 122),Z319⟩,⟨(R u32 Z1219 32),Z5258,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2027,(R Z6623 u59 59),Z2027,Z2027⟩,⟨Z3098,(R (R Z7142 u58 58) u122 122),Z3098,Z3098⟩⟩,⟨⟨(R u107 Z545 107),Z4414,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,Z5543,Z1466,Z1466⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z6790 u58 58) u122 122),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3380,(R Z7270 u59 59),Z3380,Z3380⟩⟩,⟨⟨Z724,Z4752,Z724,Z724⟩,⟨(R u96 Z1650 96),(R Z6030 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),(R Z6907 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3589,(R Z7428 u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3876,(R Z7643 u85 85),Z158⟩,⟨(R (R Z1065 u17 17) u53 53),Z5098,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1930,(R (R (R Z6390 u58 58) u82 82) u122 122),Z1930,Z1930⟩,⟨Z2795,(R Z7056 u85 85),Z2795,Z2795⟩⟩,⟨⟨(R Z352 u67 67),Z4202,(R Z7835 u59 59),(R Z352 u67 67)⟩,⟨(R u57 (R u25 Z1267 25) 57),Z5290,(R u57 (R u25 Z1267 25) 57),(R u57 (R u25 Z1267 25) 57)⟩,⟨(R u112 Z2064 112),(R Z6715 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3158,(R (R (R Z7170 u58 58) u59 59) u122 122),Z3158,Z3158⟩⟩,⟨⟨Z593,Z4482,Z593,Z593⟩,⟨(R u32 Z1533 32),Z5759,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2334 105),(R (R Z6815 u58 58) u122 122),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3427,(R Z7315 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z764,Z4779,Z764,Z764⟩,⟨Z1750,(R Z6081 u70 70),Z1750,Z1750⟩,⟨(R u112 Z2485 112),(R Z6936 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3645,(R (R Z7476 u58 58) u122 122),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3998,(R (R (R Z7664 u58 58) u85 85) u122 122),(R Z190 u67 67)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5145,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z1975 u70 70),(R Z6462 u85 85),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2835 u115 115),(R (R Z7083 u82 82) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z404,Z4270,Z404,Z404⟩,⟨(R u25 Z1372 25),Z5408,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R u105 Z2167 105),Z6739,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u125 Z3252 125),(R (R Z7203 u82 82) u85 85),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨(R Z639 u9 9),Z4558,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1576 32),Z5870,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z6851,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3463,Z7354,Z3463,Z3463⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4840,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1819,Z6138,Z1819,Z1819⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6967 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3684,(R (R Z7506 u82 82) u85 85),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3813,(R (R (R Z7543 u58 58) u82 82) u122 122),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R (R Z985 u67 67) u115 115),Z4957,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1857,(R (R Z6284 u58 58) u122 122),Z1857,Z1857⟩,⟨Z2734,(R Z7005 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z261,Z4082,(R (R Z7763 u58 58) u122 122),Z261⟩,⟨(R Z1197 u85 85),Z5220,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2013,Z6586,Z2013,Z2013⟩,⟨Z2891,(R (R (R Z7115 u58 58) u85 85) u122 122),Z2891,Z2891⟩⟩,⟨⟨(R Z508 u73 73),Z4358,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1432 32),Z5476,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u107 Z2235 107),Z6764,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3327,Z7251,Z3327,Z3327⟩⟩,⟨⟨Z680,Z4710,Z680,Z680⟩,⟨(R u32 Z1629 32),(R Z5982 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),(R Z6891 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3519,(R Z7393 u59 59),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R (R Z7594 u58 58) u122 122),(R u1 Z89 1)⟩,⟨Z1024,Z5069,Z1024,Z1024⟩,⟨Z1899,(R Z6364 u82 82),Z1899,Z1899⟩,⟨Z2775,(R (R (R (R Z7034 u58 58) u59 59) u70 70) u122 122),Z2775,Z2775⟩⟩,⟨⟨Z323,Z4150,(R (R (R Z7794 u58 58) u59 59) u122 122),Z323⟩,⟨(R u96 Z1235 96),Z5263,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R (R Z6662 u58 58) u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u125 Z3133 125),Z7148,(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z565,Z4430,Z565,Z565⟩,⟨(R Z1490 u61 61),Z5585,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u112 Z2285 112),(R Z6797 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3392,(R (R Z7287 u58 58) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z738,Z4756,Z738,Z738⟩,⟨(R u96 Z1654 96),(R Z6040 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R Z6912 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3616,Z7444,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z162,Z3880,(R Z7648 u85 85),Z162⟩,⟨Z1096,Z5106,Z1096,Z1096⟩,⟨Z1948,Z6412,Z1948,Z1948⟩,⟨(R (R Z2808 u51 51) u53 53),Z7063,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z359,Z4218,(R (R Z7843 u58 58) u122 122),Z359⟩,⟨(R u25 Z1315 25),Z5305,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u112 Z2071 112),(R Z6722 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3184 u58 58),Z7179,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z606,Z4502,Z606,Z606⟩,⟨(R u96 Z1547 96),Z5785,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u125 Z2341 125),(R Z6821 u85 85),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3436,Z7324,Z3436,Z3436⟩⟩,⟨⟨Z771,Z4799,Z771,Z771⟩,⟨(R Z1760 u97 97),(R (R (R Z6089 u58 58) u70 70) u122 122),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2517 113),(R (R (R Z6943 u58 58) u70 70) u122 122),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3656,(R (R (R Z7486 u58 58) u59 59) u122 122),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4014,(R (R Z7676 u59 59) u85 85),(R u1 Z195 1)⟩,⟨(R (R Z1147 u70 70) u82 82),Z5157,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1987,(R (R (R Z6481 u58 58) u85 85) u122 122),Z1987,Z1987⟩,⟨Z2840,(R Z7090 u82 82),Z2840,Z2840⟩⟩,⟨⟨Z471,Z4286,Z471,Z471⟩,⟨Z1406,Z5414,Z1406,Z1406⟩,⟨Z2180,Z6744,Z2180,Z2180⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7210 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z647,Z4582,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5883,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z6858,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3488,(R (R Z7359 u58 58) u122 122),Z3488,Z3488⟩⟩,⟨⟨Z895,Z4873,Z895,Z895⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨Z2670,(R (R Z6974 u70 70) u85 85),Z2670,Z2670⟩,⟨Z3715,(R (R (R Z7510 u59 59) u82 82) u85 85),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3821,(R (R (R Z7554 u58 58) u82 82) u122 122),(R u1 Z38 1)⟩,⟨Z990,Z5007,Z990,Z990⟩,⟨Z1865,Z6314,Z1865,Z1865⟩,⟨Z2754,(R Z7011 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z269,Z4102,Z7771,Z269⟩,⟨Z1201,Z5227,Z1201,Z1201⟩,⟨Z2018,(R Z6596 u59 59),Z2018,Z2018⟩,⟨(R u107 Z3035 107),Z7131,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z517,Z4378,Z517,Z517⟩,⟨(R u96 Z1446 96),Z5486,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z6769,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,(R Z7255 u59 59),Z3335,Z3335⟩⟩,⟨⟨Z697,Z4726,Z697,Z697⟩,⟨(R u32 Z1642 32),Z6000,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R Z6896 u70 70),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3525,(R Z7402 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3862,(R Z7610 u59 59),(R u1 Z99 1)⟩,⟨(R Z1036 u82 82),Z5075,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1919 u97 97),(R Z6372 u82 82),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2780,Z7045,Z2780,Z2780⟩⟩,⟨⟨Z330,Z4170,Z7808,Z330⟩,⟨(R u96 Z1242 96),Z5267,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),(R Z6684 u59 59),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u125 Z3147 125),Z7159,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z573,Z4450,Z573,Z573⟩,⟨Z1519,Z5712,Z1519,Z1519⟩,⟨Z2310,(R (R (R Z6803 u58 58) u82 82) u122 122),Z2310,Z2310⟩,⟨Z3397,Z7298,Z3397,Z3397⟩⟩,⟨⟨Z742,Z4763,Z742,Z742⟩,⟨(R u96 Z1658 96),(R (R Z6048 u70 70) u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),(R (R Z6920 u70 70) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3620,(R (R Z7450 u58 58) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z181,Z3885,(R Z7654 u85 85),Z181⟩,⟨Z1102,Z5127,Z1102,Z1102⟩,⟨Z1955,Z6428,Z1955,Z1955⟩,⟨Z2817,(R Z7068 u82 82),Z2817,Z2817⟩⟩,⟨⟨Z378,Z4238,Z378,Z378⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z5323,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z2079,(R (R Z6729 u59 59) u70 70),Z2079,Z2079⟩,⟨(R Z3210 u122 122),Z7184,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z617,Z4518,Z617,Z617⟩,⟨(R u96 Z1557 96),Z5828,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z6826 u58 58) u85 85) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R Z7333 u85 85),Z3446,Z3446⟩⟩,⟨⟨Z775,Z4804,Z775,Z775⟩,⟨Z1765,Z6102,Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R (R Z6950 u70 70) u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3665,(R Z7495 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4034,(R (R Z7683 u59 59) u85 85),(R u1 Z205 1)⟩,⟨Z1161,Z5183,Z1161,Z1161⟩,⟨Z1992,Z6540,Z1992,Z1992⟩,⟨Z2864,Z7097,Z2864,Z2864⟩⟩,⟨⟨(R Z483 u9 9),Z4306,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1410 u89 89),Z5427,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u107 (R u105 Z2219 105) 107),Z6749,(R u107 (R u105 Z2219 105) 107),(R u107 (R u105 Z2219 105) 107)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7221,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z654,Z4602,Z654,Z654⟩,⟨(R u96 Z1600 96),(R Z5954 u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z6869,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3495,Z7366,Z3495,Z3495⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4906,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1837,(R Z6162 u59 59),Z1837,Z1837⟩,⟨Z2674,(R (R (R (R Z6979 u58 58) u70 70) u85 85) u122 122),Z2674,Z2674⟩,⟨Z3758,(R Z7526 u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3826,(R (R (R Z7561 u58 58) u82 82) u122 122),(R u1 Z42 1)⟩,⟨Z999,Z5058,Z999,Z999⟩,⟨Z1869,Z6334,Z1869,Z1869⟩,⟨Z2763,(R Z7022 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z305,Z4118,Z7782,Z305⟩,⟨(R u32 Z1212 32),Z5242,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2023,Z6616,Z2023,Z2023⟩,⟨(R Z3077 u59 59),Z7137,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z533 u9 9),Z4394,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1456 96),Z5508,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6774,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3352,Z7266,Z3352,Z3352⟩⟩,⟨⟨(R Z719 u70 70),Z4742,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1646 96),Z6016,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R Z6901 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3534,(R (R Z7409 u59 59) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R Z7621 u59 59),(R u1 Z103 1)⟩,⟨Z1040,Z5091,Z1040,Z1040⟩,⟨Z1924,(R Z6381 u82 82),Z1924,Z1924⟩,⟨Z2784,(R Z7051 u59 59),Z2784,Z2784⟩⟩,⟨⟨(R Z347 u67 67),Z4186,(R Z7813 u59 59),(R Z347 u67 67)⟩,⟨Z1250,Z5280,Z1250,Z1250⟩,⟨(R u48 Z2048 48),(R (R (R Z6702 u58 58) u59 59) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R (R Z7164 u58 58) u122 122),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z586,Z4466,Z586,Z586⟩,⟨(R u32 Z1523 32),Z5744,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u125 (R u105 Z2327 105) 125),Z6810,(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3417,(R Z7307 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z748,Z4769,Z748,Z748⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6066 u70 70),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R (R Z6929 u58 58) u70 70) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3639,(R (R Z7458 u58 58) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z186,Z3982,(R (R Z7658 u59 59) u85 85),Z186⟩,⟨Z1114,Z5140,Z1114,Z1114⟩,⟨Z1967,(R Z6444 u59 59),Z1967,Z1967⟩,⟨Z2827,Z7074,Z2827,Z2827⟩⟩,⟨⟨Z389,Z4254,Z389,Z389⟩,⟨(R (R Z1359 u82 82) u122 122),Z5377,(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨Z2154,(R Z6734 u82 82),Z2154,Z2154⟩,⟨(R Z3236 u59 59),Z7192,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z628,Z4542,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5837,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),(R (R Z6845 u58 58) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3456,(R Z7339 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4810,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1791 u33 33) u43 43) u51 51),(R Z6114 u82 82),(R (R (R Z1791 u33 33) u43 43) u51 51),(R (R (R Z1791 u33 33) u43 43) u51 51)⟩,⟨Z2646,(R (R Z6955 u70 70) u82 82),Z2646,Z2646⟩,⟨Z3677,(R (R Z7499 u59 59) u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4050,(R Z7739 u59 59),(R u1 Z212 1)⟩,⟨Z1172,Z5189,Z1172,Z1172⟩,⟨Z1999,(R (R Z6560 u58 58) u122 122),Z1999,Z1999⟩,⟨Z2869,Z7103,Z2869,Z2869⟩⟩,⟨⟨Z498,Z4322,Z498,Z498⟩,⟨(R u32 Z1418 32),Z5453,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u107 (R u105 Z2226 105) 107),Z6754,(R u107 (R u105 Z2226 105) 107),(R u107 (R u105 Z2226 105) 107)⟩,⟨Z3317,(R Z7228 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R Z667 u73 73),Z4618,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1604 96),Z5962,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R (R Z6875 u58 58) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,(R Z7375 u59 59),Z3501,Z3501⟩⟩,⟨⟨Z944,Z4926,Z944,Z944⟩,⟨Z1845,Z6198,Z1845,Z1845⟩,⟨(R Z2678 u115 115),(R Z6995 u70 70),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3762,(R Z7531 u82 82),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32854 ok32854)
