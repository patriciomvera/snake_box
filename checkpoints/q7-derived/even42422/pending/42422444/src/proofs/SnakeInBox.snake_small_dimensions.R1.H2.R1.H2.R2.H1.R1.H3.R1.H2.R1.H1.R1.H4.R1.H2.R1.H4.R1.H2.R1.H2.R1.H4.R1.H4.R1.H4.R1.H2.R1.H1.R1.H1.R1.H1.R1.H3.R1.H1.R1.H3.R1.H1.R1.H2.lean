import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23833 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 129751768203276) (lf 1204363) (lf 1204363)) (node (lf 1107989974287310998) (lf 91269800181786) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 128658297077922) (lf 3309941)) (node (node (lf 14161207443) (lf 127552879132686) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 9002902910864219226148) (lf 12819292335) (lf 12819292335)) (lf 1675405039931916340) (lf 837759151492251678)) (node (node (lf 86441664369572614550765582) (lf 1062939679260966932) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8634058123378647646346) (lf 13556596786) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16980549821) (lf 1135023665269669972)) (node (node (lf 1062952877965025444) (lf 127550731649044) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 65426780905495) (lf 1062964968028782642) (lf 65426780905495) (lf 65426780905495)) (lf 3391797) (lf 15570108449))) (node (node (node (lf 11275534480) (lf 891789699415851020) (lf 11275534480) (lf 11275534480)) (node (lf 12416622761) (lf 134150754304026) (lf 12416622761) (lf 12416622761)) (lf 132506789159081) (lf 3375485)) (node (node (lf 47830836387863) (lf 8707745986390446866446) (lf 47830836387863) (lf 47830836387863)) (node (lf 1630403) (lf 1125990074984284196) (lf 1630403) (lf 1630403)) (lf 140204444672215) (lf 954857689941966892)) (node (node (lf 3557105701) (lf 1125991174495322132) (lf 3557105701) (lf 3557105701)) (node (lf 15906480269) (lf 137452107808836) (lf 15906480269) (lf 15906480269)) (lf 3285391) (lf 6715317487938654404632)) (node (node (lf 3288719377) (lf 738672805616582678) (lf 3288719377) (lf 3288719377)) (node (lf 8120901657) (lf 9002956971651933814852) (lf 8120901657) (lf 8120901657)) (lf 3260743) (lf 738667307118788620))) (node (node (node (lf 5167620109) (lf 78072707710990) (lf 5167620109) (lf 5167620109)) (node (lf 137451705696443) (lf 107763145932836) (lf 137451705696443) (lf 137451705696443)) (lf 16846250187) (lf 954870333050617872)) (node (node (lf 1253401) (lf 738672804676943892) (lf 1253401) (lf 1253401)) (node (lf 1468220762757857351) (lf 945847186716246054) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136905641238713) (lf 837769597188259894)) (node (node (lf 1384489) (lf 127550328553492) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 127557442535506) (lf 5436448785) (lf 5436448785)) (lf 3408153) (lf 9371927859933582409756)) (node (node (lf 1482805) (lf 10067230742) (lf 1482805) (lf 1482805)) (node (lf 138003407855819) (lf 1062958371093446726) (lf 138003407855819) (lf 138003407855819)) (lf 3424597) (lf 7748308127873434304524))) (node (node (node (lf 1216014783430770703) (lf 7231862345302922264590) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12684992669) (lf 90167335862308) (lf 12684992669) (lf 12684992669)) (lf 69826572574827) (lf 819744752848519196)) (node (node (lf 8043618172539944263826) (lf 10334978068) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 128106595147973) (lf 9076689888258703278118) (lf 128106595147973) (lf 128106595147973)) (lf 1144052860663316666) (lf 1144016570873266234)) (node (node (lf 11879653541) (lf 1044943972181000212) (lf 11879653541) (lf 11879653541)) (node (lf 64327135158341) (lf 16778215534) (lf 64327135158341) (lf 64327135158341)) (lf 3522847) (lf 9298140900131284402234)) (node (node (lf 31339772796967) (lf 9002956946363166375958) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604059) (lf 1126029657402884204) (lf 8523604059) (lf 8523604059)) (lf 3260771) (lf 91268860657676)))) (node (node (node (node (lf 1597587) (lf 137448349712396) (lf 1597587) (lf 1597587)) (node (lf 3825655861) (lf 7453232287984164061210) (lf 3825655861) (lf 3825655861)) (lf 16577781959) (lf 3309943)) (node (node (lf 29139004497941) (lf 135249460641806) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325167) (lf 8560199067492894195748) (lf 17114325167) (lf 17114325167)) (lf 138555110105300) (lf 963877533244899358)) (node (node (lf 855771350710796430) (lf 1125990074983677972) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 42336231399437) (lf 901170) (lf 42336231399437) (lf 42336231399437)) (lf 115457138711704186634616894) (lf 1135024766928781398)) (node (node (lf 1433647) (lf 1126029657402867732) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 129749754937394) (lf 118211661586583) (lf 118211661586583)) (lf 3506491) (lf 16778215457))) (node (node (node (lf 109962438312080) (lf 1107962482066833420) (lf 109962438312080) (lf 109962438312080)) (node (lf 16711622825) (lf 7453367395972985421850) (lf 16711622825) (lf 16711622825)) (lf 1080992019110232232) (lf 3506557)) (node (node (lf 1252047977422454807) (lf 8707754993589701623822) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 46734412161093) (lf 107763280150566) (lf 46734412161093) (lf 46734412161093)) (lf 1144050661371723990) (lf 918829992434565166)) (node (node (lf 98967322140834) (lf 13556596756) (lf 98967322140834) (lf 98967322140834)) (node (lf 43435743043599) (lf 129755660517446) (lf 43435743043599) (lf 43435743043599)) (lf 3547567) (lf 7600770210677578252312)) (node (node (lf 11879702673) (lf 91269531746326) (lf 11879702673) (lf 11879702673)) (node (lf 67626072694859) (lf 9076843027138708570180) (lf 67626072694859) (lf 67626072694859)) (lf 3244363) (lf 882782497342128140))) (node (node (node (lf 112711552835723) (lf 82472901722126) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094124061) (lf 127554355527716) (lf 4094124061) (lf 4094124061)) (lf 68727060930605) (lf 837759151089598488)) (node (node (lf 12349284502) (lf 882787994900283412) (lf 12349284502) (lf 12349284502)) (node (lf 118211393167559) (lf 1125991174495420454) (lf 118211393167559) (lf 118211393167559)) (lf 136905574121656) (lf 981884785264377910)) (node (node (lf 57727649128487) (lf 137447141163028) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 135254024044626) (lf 50033618231379) (lf 50033618231379)) (lf 3522841) (lf 7379517371482252951582)) (node (node (lf 29140480991253) (lf 882787994900512790) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794261) (lf 1107994367904038982) (lf 1794261) (lf 1794261)) (lf 3359067) (lf 6051225687487578062860))) (node (node (node (lf 113810124972175) (lf 747675606824828942) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341807) (lf 7305793448880598712356) (lf 4228341807) (lf 4228341807)) (lf 13503521126143666798638) (lf 918823944650850332)) (node (node (lf 15944730714125) (lf 1044919782924828692) (lf 15944730714125) (lf 15944730714125)) (node (lf 127556839325892) (lf 9076707902657212792870) (lf 127556839325892) (lf 127556839325892)) (lf 68727732084845) (lf 954875282128011340)) (node (node (lf 8560118009301034123428) (lf 945866977925742612) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12544308436063486509076) (lf 891820483057057842) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3309863) (lf 270356)) (node (node (lf 65424633258023) (lf 9224434968838395494422) (lf 65424633258023) (lf 65424633258023)) (lf 6376054815) (lf 3211625) (lf 7748380185467472363532)))) (node (node (node (node (lf 565261) (lf 945832893065084940) (lf 565261) (lf 565261)) (node (lf 3825639449) (lf 10335174682) (lf 3825639449) (lf 3825639449)) (lf 1908841) (lf 3449251)) (node (node (lf 46732801155093) (lf 909805195020877838) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 9224281854147646013476) (lf 1564861) (lf 1564861)) (lf 2023543) (lf 810740302842593320)) (node (node (lf 104464276177038) (lf 891803990382395412) (lf 104464276177038) (lf 104464276177038)) (node (lf 130305886871749) (lf 108864805060676) (lf 130305886871749) (lf 130305886871749)) (lf 17114808510) (lf 1135039058432458864)) (node (node (lf 97318524477583) (lf 1108019656671526932) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211594469526) (lf 9002902928456405270596) (lf 118211594469526) (lf 118211594469526)) (lf 3506497) (lf 639588114242846732))) (node (node (node (lf 10403045515) (lf 747675606019375118) (lf 10403045515) (lf 10403045515)) (node (lf 67624059232307) (lf 91270471270436) (lf 67624059232307) (lf 67624059232307)) (lf 7449976939) (lf 3506559)) (node (node (lf 100615582834835) (lf 9076707889463073259534) (lf 100615582834835) (lf 100615582834835)) (node (lf 1459212463857270853) (lf 127554489745446) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2039929) (lf 900818892459933748)) (node (node (lf 161631296618535) (lf 901140) (lf 161631296618535) (lf 161631296618535)) (node (lf 61028197523471) (lf 137452242026566) (lf 61028197523471) (lf 61028197523471)) (lf 3440913) (lf 7379517368183718068248)) (node (node (lf 16174686381) (lf 9076545764274534137878) (lf 16174686381) (lf 16174686381)) (node (lf 12765696389844703002698) (lf 8560199086184591867974) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457357) (lf 1044912086343385100))) (node (node (node (lf 918828891648401546) (lf 9076473702282449567758) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094009373) (lf 135250937036836) (lf 4094009373) (lf 4094009373)) (lf 13429734148749316948012) (lf 954852741401444376)) (node (node (lf 50031738724379) (lf 1044917583901540372) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035941177416278210) (lf 9002893904764476096550) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 68727731871803) (lf 918841538850160698)) (node (node (lf 101716168335525) (lf 1044942872669356052) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211795902611) (lf 135255500439656) (lf 118211795902611) (lf 118211795902611)) (lf 3326235) (lf 8043618172535514284062)) (node (node (lf 93091568025198314593222676) (lf 9002893895968383074326) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1745101) (lf 1062960570116702282) (lf 1745101) (lf 1745101)) (lf 3375457) (lf 6125057699778824273932))) (node (node (node (lf 927837190414786698) (lf 9002758783581515202574) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8523341879) (lf 882795694300626980) (lf 8523341879) (lf 8523341879)) (lf 16175169712) (lf 963877533110681628)) (node (node (lf 103914386186381) (lf 747687700647411732) (lf 103914386186381) (lf 103914386186381)) (node (lf 1486237360290627659) (lf 9076743931454231822374) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 14020102025498824900668) (lf 1117004868713644108)) (node (node (lf 59926403915789) (lf 1098989367538040852) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416773) (lf 1107993268392067122) (lf 16443416773) (lf 16443416773)) (lf 3457321) (lf 882795695575695396)) (node (node (lf 93696104730989123407757334) (lf 7231862351899992031258) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1056857) (lf 3244397) (lf 9076545758776975998988)))) (node (node (node (node (lf 11342651537) (lf 7748515293456293724172) (lf 11342651537) (lf 11342651537)) (node (lf 12416639157) (lf 115459056353306) (lf 12416639157) (lf 12416639157)) (lf 1621361843598065704) (lf 3244411)) (node (node (lf 5704687637) (lf 1125977980355887118) (lf 5704687637) (lf 5704687637)) (node (lf 1548465) (lf 1062939679395774500) (lf 1548465) (lf 1548465)) (lf 1684415537923154006) (lf 1135014319756378152)) (node (node (lf 270353) (lf 1062940778772611092) (lf 270353) (lf 270353)) (node (lf 130305886871693) (lf 129755526299716) (lf 130305886871693) (lf 130305886871693)) (lf 1056889) (lf 5829855753602429288464)) (node (node (lf 104465417232526) (lf 7231817313704694988822) (lf 104465417232526) (lf 104465417232526)) (node (lf 5973401673) (lf 9076707919149887209540) (lf 5973401673) (lf 5973401673)) (lf 3293509) (lf 7231763265011608305676))) (node (node (node (lf 1155085) (lf 891790796242714638) (lf 1155085) (lf 1155085)) (node (lf 11585104751533025091610) (lf 7748380198661611896868) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 7449960523) (lf 878294295977984016)) (node (node (lf 819742003801809042) (lf 1107963581578461198) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 116561655931074) (lf 135251071254566) (lf 116561655931074) (lf 116561655931074)) (lf 113643749955257345633878072) (lf 981883685752750132)) (node (node (lf 819750800968704162) (lf 107756703334420) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 13893157006) (lf 13556891722) (lf 13893157006) (lf 13893157006)) (lf 3277079) (lf 6715326497336932417564)) (node (node (lf 32439284441139) (lf 111060741341206) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698569883) (lf 9224281872839343685702) (lf 14698569883) (lf 14698569883)) (lf 3277139) (lf 1107962482066096140))) (node (node (node (lf 43432789811215) (lf 7305604285601620901902) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107373) (lf 909817289648783396) (lf 12685107373) (lf 12685107373)) (lf 1135039063399416012) (lf 1135014318682636312)) (node (node (lf 1270064576834289691) (lf 1107967979624251412) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 48933166964805) (lf 8560181054193896308774) (lf 48933166964805) (lf 48933166964805)) (lf 13946306040904549089338) (lf 963877535123947578)) (node (node (lf 128104984289447) (lf 1107993268392067092) (lf 128104984289447) (lf 128104984289447)) (node (lf 981901281160872082) (lf 135255768875116) (lf 981901281160872082) (lf 981901281160872082)) (lf 3473693) (lf 7600869301964008489006)) (node (node (lf 134153036562613) (lf 8707754997987748134934) (lf 134153036562613) (lf 134153036562613)) (node (lf 1679517) (lf 1108000964973805650) (lf 1679517) (lf 1679517)) (lf 3539297) (lf 7305649320498383061004))) (node (node (node (lf 9731956877) (lf 107761669537806) (lf 9731956877) (lf 9731956877)) (node (lf 12819325111) (lf 7453376408669798318116) (lf 12819325111) (lf 12819325111)) (lf 68727597867093) (lf 1135014318951071772)) (node (node (lf 1302559) (lf 891802890870751252) (lf 1302559) (lf 1302559)) (node (lf 113813212455051) (lf 9224434977634488516646) (lf 113813212455051) (lf 113813212455051)) (lf 139105067180221) (lf 963883583041880142)) (node (node (lf 130304812884133) (lf 1062964968028782612) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232641470535) (lf 1126008766681628722) (lf 52232641470535) (lf 52232641470535)) (lf 3195187) (lf 13154394180)) (node (node (lf 135802505322663) (lf 8707601877799440515098) (lf 135802505322663) (lf 135802505322663)) (lf 1892547) (lf 3309935) (lf 108861046964236))))) (node (node (node (node (node (lf 1335435) (lf 9396142092) (lf 1335435) (lf 1335435)) (node (lf 1107986675685179542) (lf 747682203894595610) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16577798375) (lf 3211639)) (node (node (lf 14161240211) (lf 129751902421006) (lf 14161240211) (lf 14161240211)) (node (lf 12819292319) (lf 9076689887159191650340) (lf 12819292319) (lf 12819292319)) (lf 1675407238955171892) (lf 878304192522305566)) (node (node (lf 87421577519247) (lf 90167335747604) (lf 87421577519247) (lf 87421577519247)) (node (lf 8634058124478159274122) (lf 14093533234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1139548161054703804) (lf 1135023667417153620)) (node (node (lf 1062946280693858444) (lf 1108013059601661972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 127550731649074) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424565) (lf 15838576673))) (node (node (node (lf 13423018128) (lf 9076689873965052117004) (lf 13423018128) (lf 13423018128)) (node (lf 12416622745) (lf 135250265948186) (lf 12416622745) (lf 12416622745)) (lf 136904835670185) (lf 3391869)) (node (node (lf 47832447000599) (lf 882783599672721422) (lf 47832447000599) (lf 47832447000599)) (node (lf 1663171) (lf 9224471005331995918372) (lf 1663171) (lf 1663171)) (lf 140204444672183) (lf 981879287706239020)) (node (node (lf 99517413531813) (lf 409620) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 111063962566726) (lf 1695823) (lf 1695823)) (lf 3350935) (lf 6420178589958019465240)) (node (node (lf 3288670225) (lf 7231862349700968775702) (lf 3288670225) (lf 3288670225)) (node (lf 1794139) (lf 9076743947946906239044) (lf 1794139) (lf 1794139)) (lf 3293511) (lf 747674506507747340))) (node (node (node (lf 42334217805837) (lf 1098956382188765198) (lf 42334217805837) (lf 42334217805837)) (node (lf 137451571470490) (lf 108862657576996) (lf 137451571470490) (lf 137451571470490)) (lf 137454793089226) (lf 963877532305375248)) (node (node (lf 84628054252200188107210772) (lf 747680004065902612) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 179225630408775) (lf 1062940778772709414) (lf 179225630408775) (lf 179225630408775)) (lf 136905708437736) (lf 900827140072210486)) (node (node (lf 26940786663461) (lf 129749620244500) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416017) (lf 129756465823826) (lf 5436416017) (lf 5436416017)) (lf 3424537) (lf 6715398556030482104350)) (node (node (lf 64325255864371) (lf 134150485868566) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 9076861042636729712710) (lf 120410684874907) (lf 120410684874907)) (lf 3359063) (lf 8707538819708075819020))) (node (node (node (lf 96216999387275) (lf 9002749776382260445198) (lf 96216999387275) (lf 96216999387275)) (node (lf 16980091053) (lf 1098968476816916516) (lf 16980091053) (lf 16980091053)) (lf 69826438324303) (lf 837759151358033948)) (node (node (lf 8043618172539944263818) (lf 84665750994964) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13490512069) (lf 9224263840848648126502) (lf 13490512069) (lf 13490512069)) (lf 1135045110511911098) (lf 954873085252239432)) (node (node (lf 12416524453) (lf 1062958370958917652) (lf 12416524453) (lf 12416524453)) (node (lf 46734814781461) (lf 135256305746036) (lf 46734814781461) (lf 46734814781461)) (lf 3211559) (lf 9371927876426256826426)) (node (node (lf 31339772796951) (lf 1044917584304865302) (lf 31339772796951) (lf 31339772796951)) (lf 6376087583) (lf 3309923) (lf 747674507313201164)))) (node (node (node (node (lf 106663500726410) (lf 882782497342373900) (lf 106663500726410) (lf 106663500726410)) (node (lf 3825655849) (lf 7748380193164053757978) (lf 3825655849) (lf 3825655849)) (lf 16577781927) (lf 3342711)) (node (node (lf 46731190542357) (lf 137448483930126) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325151) (lf 8707773020082839044132) (lf 17114325151) (lf 17114325151)) (lf 138555110105268) (lf 981874339568369694)) (node (node (lf 87421510402190) (lf 11140382740) (lf 87421510402190) (lf 87421510402190)) (node (lf 59928551710733) (lf 16375513138) (lf 59928551710733) (lf 59928551710733)) (lf 140204578889919) (lf 1144031966183538774)) (node (node (lf 26941189316623) (lf 134148204118036) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804116164759) (lf 135247849963570) (lf 135804116164759) (lf 135804116164759)) (lf 3350935) (lf 107756703334433))) (node (node (node (lf 9597722763) (lf 675618010907705358) (lf 9597722763) (lf 9597722763)) (node (lf 16711622809) (lf 7748515301152875118618) (lf 16711622809) (lf 16711622809)) (lf 1117020816129196200) (lf 3539325)) (node (node (lf 1252047979033067543) (lf 9002902898769591320590) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 5167980613) (lf 108862791794726) (lf 5167980613) (lf 5167980613)) (lf 1144050661371723958) (lf 963877534318641198)) (node (node (lf 98967590576290) (lf 14093533204) (lf 98967590576290) (lf 98967590576290)) (node (lf 61029271330891) (lf 13288456262) (lf 61029271330891) (lf 61029271330891)) (lf 3211535) (lf 9297870665461944008728)) (node (node (lf 16174686383) (lf 7231871356900223533078) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 1098986069003452484) (lf 50033349713947) (lf 50033349713947)) (lf 3260747) (lf 891789696731086860))) (node (node (node (lf 112711552868493) (lf 7231799294908138962958) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107771) (lf 129753378816036) (lf 8389107771) (lf 8389107771)) (lf 62129722466349) (lf 878304192119652376)) (node (node (lf 1269787) (lf 891795194289242132) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 7305793449980110340134) (lf 127007486189767) (lf 127007486189767)) (lf 2056315) (lf 1135014320695902262)) (node (node (lf 57728185999399) (lf 891820483057057812) (lf 57728185999399) (lf 57728185999399)) (node (lf 185823237144659) (lf 137453047332946) (lf 185823237144659) (lf 185823237144659)) (lf 3244315) (lf 7600878300367170224158)) (node (node (lf 64324987412517) (lf 7305793441184017317910) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794253) (lf 1126008766681956422) (lf 1794253) (lf 1794253)) (lf 3391835) (lf 84671790792716))) (node (node (node (lf 113811198697611) (lf 7231871352502177021966) (lf 113811198697611) (lf 113811198697611)) (node (lf 4228341791) (lf 7748515306650433257508) (lf 4228341791) (lf 4228341791)) (lf 13503584176538449985582) (lf 927831143905607708)) (node (node (lf 10478020867438799962132) (lf 1062934181702746132) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1663051) (lf 9224281855247157641254) (lf 1663051) (lf 1663051)) (lf 14020102025499227619436) (lf 963882483530252364)) (node (node (lf 1417261) (lf 1044946171204288532) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 909834881834975282) (lf 14295916741) (lf 14295916741)) (lf 3326247) (lf 10066599958)) (node (node (lf 65424633258007) (lf 9224480004834669281302) (lf 65424633258007) (lf 65424633258007)) (lf 8523604047) (lf 3309929) (lf 8560036924712169029644)))) (node (node (node (node (lf 303125) (lf 1062926485121548300) (lf 303125) (lf 303125)) (node (lf 3825541145) (lf 107762474844186) (lf 3825541145) (lf 3825541145)) (lf 1621361844068098120) (lf 3506553)) (node (node (lf 3557007381) (lf 1062927584633176078) (lf 3557007381) (lf 3557007381)) (node (lf 1564857) (lf 9002956954059747770404) (lf 1564857) (lf 1564857)) (lf 69827109511255) (lf 900827139132686376)) (node (node (lf 270367) (lf 909818389160312852) (lf 270367) (lf 270367)) (node (lf 112713566560397) (lf 111063828348996) (lf 112713566560397) (lf 112713566560397)) (lf 17114775742) (lf 1135043456478969976)) (node (node (lf 105015105872015) (lf 1126034055449444372) (lf 105015105872015) (lf 105015105872015)) (node (lf 135254360342678) (lf 9076689904751377694788) (lf 135254360342678) (lf 135254360342678)) (lf 3522881) (lf 6051171644292049518604))) (node (node (node (lf 13624270987) (lf 9529622542) (lf 13624270987) (lf 13624270987)) (node (lf 34638576115739) (lf 747687701452734500) (lf 34638576115739) (lf 34638576115739)) (lf 8255283307) (lf 878285499884830736)) (node (node (lf 118207768879251) (lf 945833994456023054) (lf 118207768879251) (lf 118207768879251)) (node (lf 117111747322053) (lf 129753513033766) (lf 117111747322053) (lf 117111747322053)) (lf 66528440393833) (lf 918833290969448500)) (node (node (lf 161631833489447) (lf 16375513108) (lf 161631833489447) (lf 161631833489447)) (node (lf 113813078204559) (lf 115462277578826) (lf 113813078204559) (lf 113813078204559)) (lf 3522833) (lf 7600878297068635340824)) (node (node (lf 11879653521) (lf 10066739222) (lf 11879653521) (lf 11879653521)) (node (lf 12765696389844702937114) (lf 8707773038774536716358) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162451) (lf 1062926485121302540))) (node (node (node (lf 918828892453707914) (lf 84671925010446) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8389107757) (lf 137449960325156) (lf 8389107757) (lf 8389107757)) (lf 13429788191944845393964) (lf 963877532842246168)) (node (node (lf 50031738740763) (lf 1062931982679457812) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035945575462789314) (lf 9076680881059448520742) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 69827243499579) (lf 927848738104918074)) (node (node (lf 11342766245) (lf 1062957271447273492) (lf 11342766245) (lf 11342766245)) (node (lf 120410819158163) (lf 137454523727976) (lf 120410819158163) (lf 120410819158163)) (lf 3375389) (lf 9297996769550045495326)) (node (node (lf 134702591025317) (lf 9076680872263355498518) (lf 134702591025317) (lf 134702591025317)) (node (lf 2072789) (lf 9224434997425697816650) (lf 2072789) (lf 2072789)) (lf 3408225) (lf 90169349013516))) (node (node (node (lf 927837191354310794) (lf 9076545759876487626766) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228243487) (lf 9002893903664964468772) (lf 4228243487) (lf 4228243487)) (lf 16175136944) (lf 981874339434151964)) (node (node (lf 10537361549) (lf 11006148628) (lf 10537361549) (lf 10537361549)) (node (lf 1486246156383649867) (lf 9224317884044176670758) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 139105067245805) (lf 1135019267223158860)) (node (node (lf 97318390243469) (lf 1107996566926999572) (lf 97318390243469) (lf 97318390243469)) (node (lf 134154714497220) (lf 909835981346619442) (lf 134154714497220) (lf 134154714497220)) (lf 3506473) (lf 1125990075454144548)) (node (node (lf 101717107859607) (lf 7305649328194964455450) (lf 101717107859607) (lf 101717107859607)) (lf 12987084340326780502048) (lf 3211631) (lf 9224119711366920847372)))) (node (node (node (node (lf 13490135185) (lf 8560172032700990390284) (lf 13490135185) (lf 13490135185)) (node (lf 12416639145) (lf 127553684439066) (lf 12416639145) (lf 12416639145)) (lf 136905372803303) (lf 3277179)) (node (node (lf 10182981059645553180693) (lf 7305793436785970806798) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1515697) (lf 9003074047650059616292) (lf 1515697) (lf 1515697)) (lf 1684415537923153974) (lf 810742501865848876)) (node (node (lf 1351843) (lf 91266847391764) (lf 1351843) (lf 1351843)) (node (lf 15906480325) (lf 13154238532) (lf 15906480325) (lf 15906480325)) (lf 1056881) (lf 6420151563962208682000)) (node (node (lf 104465350049934) (lf 9076491721079005593622) (lf 104465350049934) (lf 104465350049934)) (node (lf 5973401625) (lf 9224281871739832057924) (lf 5973401625) (lf 5973401625)) (lf 3162439) (lf 8559928838321111941132))) (node (node (node (lf 24740957921293) (lf 909805195020632078) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393243) (lf 9002758795676143108132) (lf 138001394393243) (lf 138001394393243)) (lf 8255266891) (lf 878301992559493136)) (node (node (lf 963857191877664914) (lf 1125977980356378638) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 116561924366530) (lf 137450094542886) (lf 116561924366530) (lf 116561924366530)) (lf 136905775554793) (lf 1080962877555081268)) (node (node (lf 1035923583082487970) (lf 108856349179924) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 113813011087502) (lf 134153975529546) (lf 113813011087502) (lf 113813011087502)) (lf 3293463) (lf 9371657643955939688476)) (node (node (lf 168228903354419) (lf 115458787917846) (lf 168228903354419) (lf 168228903354419)) (node (lf 16846119115) (lf 9002956972751445442630) (lf 16846119115) (lf 16846119115)) (lf 3293523) (lf 1125976880844013580))) (node (node (node (lf 43433863553039) (lf 6125057700878335901710) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058221) (lf 945846087204618276) (lf 12685058221) (lf 12685058221)) (lf 1135039063399415980) (lf 756694358065217564)) (node (node (lf 87421711769747) (lf 1125982378402168852) (lf 87421711769747) (lf 87421711769747)) (node (lf 57729259987013) (lf 8707755006783841157158) (lf 57729259987013) (lf 57729259987013)) (lf 140204578791611) (lf 981886984287633466)) (node (node (lf 12416524455) (lf 1126007667169984532) (lf 12416524455) (lf 12416524455)) (node (lf 981902380672499858) (lf 137454792163436) (lf 981902380672499858) (lf 981902380672499858)) (lf 3490077) (lf 8855364992568851546158)) (node (node (lf 134152768102564) (lf 891795196973989910) (lf 134152768102564) (lf 134152768102564)) (node (lf 2072733) (lf 1062977062791118952) (lf 2072733) (lf 2072733)) (lf 3162467) (lf 8707601870102859120652))) (node (node (node (lf 97316511015053) (lf 108861181181966) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819325103) (lf 7748524313849688014884) (lf 12819325103) (lf 12819325103)) (lf 66528305913909) (lf 1144003926019784732)) (node (node (lf 17044242358287) (lf 909817289648668692) (lf 17044242358287) (lf 17044242358287)) (node (lf 129207314800843) (lf 1107976775717994534) (lf 129207314800843) (lf 129207314800843)) (lf 16980598973) (lf 1135020366734786638)) (node (node (lf 130303739076749) (lf 115456103563284) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426781003847) (lf 945866977925742642) (lf 65426781003847) (lf 65426781003847)) (lf 3277107) (lf 13288128545)) (node (node (lf 135802505322647) (lf 738675008666370074) (lf 135802505322647) (lf 135802505322647)) (lf 1892515) (lf 3482023) (lf 111060070252556))))) (node (node (node (node (node (lf 1597579) (lf 134149814779916) (lf 1597579) (lf 1597579)) (node (lf 1107989974220062870) (lf 7231871359099246788634) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15638257863) (lf 3252619)) (node (node (lf 115459056910483) (lf 9530359822) (lf 115459056910483) (lf 115459056910483)) (node (lf 17114325175) (lf 9224263839749136498724) (lf 17114325175) (lf 17114325175)) (lf 136905641074869) (lf 918823944785068062)) (node (node (lf 105014032031887) (lf 1098968476816801812) (lf 105014032031887) (lf 105014032031887)) (node (lf 1679437) (lf 15570108466) (lf 1679437) (lf 1679437)) (lf 2089087) (lf 981902377450422358)) (node (node (lf 1062952877965025420) (lf 1126027458379579412) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 103367511432038939215052822) (lf 1108013059601662002) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3359031) (lf 901153))) (node (node (node (lf 13423149200) (lf 9224263826554996965388) (lf 13423149200) (lf 13423149200)) (node (lf 16711622837) (lf 137449289236506) (lf 16711622837) (lf 16711622837)) (lf 1117024664621465800) (lf 3416479)) (node (node (lf 47832447049751) (lf 9076680867865308987406) (lf 47832447049751) (lf 47832447049751)) (node (lf 1728707) (lf 9224480012531250675748) (lf 1728707) (lf 1728707)) (lf 136905775308983) (lf 1080958479508570156)) (node (node (lf 810742502202319010) (lf 13153894420) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535523106831) (lf 115462009143366) (lf 44535523106831) (lf 44535523106831)) (lf 3449251) (lf 6862900447727854010392)) (node (node (lf 11879702701) (lf 7305649325995941199894) (lf 11879702701) (lf 11879702701)) (node (lf 67626341195859) (lf 9224317900536851087428) (lf 67626341195859) (lf 67626341195859)) (lf 3342663) (lf 9395404812))) (node (node (node (lf 95117487743115) (lf 1125977980355641358) (lf 95117487743115) (lf 95117487743115)) (node (lf 137451705688218) (lf 111061680865316) (lf 137451705688218) (lf 137451705688218)) (lf 1941613) (lf 981874338628845584)) (node (node (lf 10330573028833030774806) (lf 10066509844) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 179226167279687) (lf 91266847490086) (lf 179226167279687) (lf 179226167279687)) (lf 136905708437688) (lf 918834390481076278)) (node (node (lf 31338833174565) (lf 7382384660) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965201) (lf 14093762642) (lf 7583965201) (lf 7583965201)) (lf 3473689) (lf 6862972508620426952734)) (node (node (lf 33538661834789) (lf 135249997512726) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407855771) (lf 9224434995226674561094) (lf 138003407855771) (lf 138003407855771)) (lf 3490135) (lf 675616917301673996))) (node (node (node (lf 113809185431691) (lf 9224110705267177717774) (lf 113809185431691) (lf 113809185431691)) (node (lf 9298010295745849426076) (lf 1107975676205875236) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13503584177088541573198) (lf 878304192388087836)) (node (node (lf 8043618171440365453450) (lf 909811792090447892) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638012103) (lf 7748542329347709157414) (lf 15638012103) (lf 15638012103)) (lf 1144052309766652090) (lf 963880284506996808)) (node (node (lf 128105521160357) (lf 108859033698324) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327135158293) (lf 137455329034356) (lf 64327135158293) (lf 64327135158293)) (lf 3227943) (lf 9395511308)) (node (node (lf 34638307680295) (lf 1062931982814380054) (lf 34638307680295) (lf 34638307680295)) (lf 6376054863) (lf 3342691) (lf 7231871351402665394188)))) (node (node (node (node (lf 172045) (lf 891789696731332620) (lf 172045) (lf 172045)) (node (lf 3825655833) (lf 9076545766473557393434) (lf 3825655833) (lf 3825655833)) (lf 15503777959) (lf 3408249)) (node (node (lf 3556974613) (lf 882783596854001678) (lf 3556974613) (lf 3556974613)) (node (lf 1056817) (lf 909817292064899108) (lf 1056817) (lf 1056817)) (lf 136355885252788) (lf 1134996726899245086)) (node (node (lf 104464276209814) (lf 91262820859924) (lf 104464276209814) (lf 104464276209814)) (node (lf 12249124497688531386380) (lf 16509747250) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 17114808566) (lf 1135026963804553306)) (node (node (lf 61026049777679) (lf 135247849963540) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 137447141654578) (lf 135804116066455) (lf 135804116066455)) (lf 3440961) (lf 107760797122610))) (node (node (node (lf 10403029131) (lf 693632409685622798) (lf 10403029131) (lf 10403029131)) (node (lf 1531963) (lf 9224254827052323602458) (lf 1531963) (lf 1531963)) (lf 1117024664621220008) (lf 3359103)) (node (node (lf 1252047979033116695) (lf 9076689875064563744782) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 5704851525) (lf 111061815083046) (lf 5704851525) (lf 5704851525)) (lf 1117028512710705334) (lf 1135014320159031342)) (node (node (lf 1368103) (lf 15570108436) (lf 1368103) (lf 1368103)) (node (lf 61028197556239) (lf 134153707094086) (lf 61028197556239) (lf 61028197556239)) (lf 3244303) (lf 9371657641756916432920)) (node (node (lf 11879686313) (lf 7305658333195195957270) (lf 11879686313) (lf 11879686313)) (node (lf 67626072694811) (lf 1107993268392411204) (lf 67626072694811) (lf 67626072694811)) (lf 3293515) (lf 909804095509004300))) (node (node (node (lf 774704907479523466) (lf 7305586271203111387150) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094074909) (lf 11006754852) (lf 4094074909) (lf 4094074909)) (lf 68726792233005) (lf 900827138058944536)) (node (node (lf 32437673631771) (lf 909809593067159572) (lf 32437673631771) (lf 32437673631771)) (node (lf 127008023109831) (lf 7748515307749944885286) (lf 127008023109831) (lf 127008023109831)) (lf 69827377979483) (lf 900827140340645946)) (node (node (lf 10920940896786848227364) (lf 909834881834975252) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 185823505580115) (lf 129757942218856) (lf 185823505580115) (lf 185823505580115)) (lf 3277083) (lf 9297978755151535980574)) (node (node (lf 64324987412501) (lf 7748515298953851863062) (lf 64324987412501) (lf 64324987412501)) (node (lf 2072795) (lf 9224471024023693590598) (lf 2072795) (lf 2072795)) (lf 3490139) (lf 7453178237092054122508))) (node (node (node (lf 113811198828687) (lf 7748380186566983991310) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341883) (lf 8560172045895129923620) (lf 8523341883) (lf 8523341883)) (lf 62129856946281) (lf 954852741669879836)) (node (node (lf 10478020867438799962124) (lf 84669777526804) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 50033081294923) (lf 945847188595556390) (lf 50033081294923) (lf 50033081294923)) (lf 14020102025499227619388) (lf 981896879892283468)) (node (node (lf 26941055082509) (lf 1062960569982205972) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416787) (lf 945863679390810162) (lf 16443416787) (lf 16443416787)) (lf 3408169) (lf 10335035418)) (node (node (lf 65425170161687) (lf 90170288537626) (lf 65425170161687) (lf 65425170161687)) (lf 6375989279) (lf 3342697) (lf 747674511339733004)))) (node (node (node (node (lf 565269) (lf 76973196328972) (lf 565269) (lf 565269)) (node (lf 8120639529) (lf 108861986488346) (lf 8120639529) (lf 8120639529)) (lf 1621361844068098088) (lf 3187075)) (node (node (lf 5704491029) (lf 78072707956750) (lf 5704491029) (lf 5704491029)) (node (lf 1564849) (lf 9224317882944665042980) (lf 1564849) (lf 1564849)) (lf 66528440148023) (lf 981877088682983464)) (node (node (lf 270365) (lf 945847186716147732) (lf 270365) (lf 270365)) (node (lf 15906480331) (lf 115461874925636) (lf 15906480331) (lf 15906480331)) (lf 1056895) (lf 1144052854756982908)) (node (node (lf 104465417232550) (lf 1126035154961088532) (lf 104465417232550) (lf 104465417232550)) (node (lf 135254360244374) (lf 9224263857341322543172) (lf 135254360244374) (lf 135254360244374)) (lf 3547567) (lf 78074720927756))) (node (node (node (lf 13624369291) (lf 78068681179150) (lf 13624369291) (lf 13624369291)) (node (lf 67624193450035) (lf 7231871364596804927524) (lf 67624193450035) (lf 67624193450035)) (lf 7315742795) (lf 878287698908119056)) (node (node (lf 118208171532435) (lf 9076743918260092289038) (lf 118208171532435) (lf 118208171532435)) (node (lf 954875284611965122) (lf 11140972582) (lf 954875284611965122) (lf 954875284611965122)) (lf 66528440295481) (lf 954862087988478004)) (node (node (lf 161631833538599) (lf 16509747220) (lf 161631833538599) (lf 161631833538599)) (node (lf 13893189830) (lf 127556905664586) (lf 13893189830) (lf 13893189830)) (lf 3227925) (lf 9297978751853001097240)) (node (node (lf 16174686377) (lf 107762206408726) (lf 16174686377) (lf 16174686377)) (node (lf 14698569931) (lf 909835983762571334) (lf 14698569931) (lf 14698569931)) (lf 3195219) (lf 76973196083212))) (node (node (node (lf 1171471) (lf 693632411296284686) (lf 1171471) (lf 1171471)) (node (lf 8389107741) (lf 882795691481907236) (lf 8389107741) (lf 8389107741)) (lf 132507057627309) (lf 981874339165716504)) (node (node (lf 1270064574955225115) (lf 82470754238484) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1035945575865442498) (lf 9224254833649393369126) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13946306041455445753914) (lf 954865386523361338)) (node (node (lf 128104447402149) (lf 107759522054164) (lf 128104447402149) (lf 128104447402149)) (node (lf 981902380739748034) (lf 15838593132) (lf 981902380739748034) (lf 981902380739748034)) (lf 3391773) (lf 9371783745845017919518)) (node (node (lf 134702859460773) (lf 7453376400973216923670) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745053) (lf 1107996566927294538) (lf 1745053) (lf 1745053)) (lf 3440993) (lf 738667308058443788))) (node (node (node (lf 1187857) (lf 9224119712466432475150) (lf 1187857) (lf 1187857)) (node (lf 8523341871) (lf 9076680879959936892964) (lf 8523341871) (lf 8523341871)) (lf 132506990739632) (lf 1116982328255512604)) (node (node (lf 12684861595) (lf 90163309215764) (lf 12684861595) (lf 12684861595)) (node (lf 1486246157188956235) (lf 1062940778907402278) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 16980599029) (lf 1135019269370642508)) (node (node (lf 130304007577765) (lf 1126010965704917012) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 945864778902454322) (lf 1761367) (lf 1761367)) (lf 3359023) (lf 11140382753)) (node (node (lf 135802102669479) (lf 7453223280784909303834) (lf 135802102669479) (lf 135802102669479)) (lf 2900074) (lf 3244399) (lf 9395650572)))) (node (node (node (node (lf 13490266257) (lf 8707745985290935238668) (lf 13490266257) (lf 13490266257)) (node (lf 12416639129) (lf 129752707727386) (lf 12416639129) (lf 12416639129)) (lf 136905372803273) (lf 3309947)) (node (node (lf 1237015) (lf 7748515294555805351950) (lf 1237015) (lf 1237015)) (node (lf 104466222612656) (lf 9224434976534976888868) (lf 104466222612656) (lf 104466222612656)) (lf 1684412239320891446) (lf 837764099630121004)) (node (node (lf 1368227) (lf 1098969576328445972) (lf 1368227) (lf 1368227)) (node (lf 13758931085) (lf 134153572876356) (lf 13758931085) (lf 13758931085)) (lf 3219847) (lf 7600743184681767469072)) (node (node (lf 3288719405) (lf 6125057705276382412822) (lf 3288719405) (lf 3288719405)) (node (lf 5973385289) (lf 8560235113882099269700) (lf 5973385289) (lf 5973385289)) (lf 3211591) (lf 675616911396077580))) (node (node (node (lf 42333143965709) (lf 1044913185855012878) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001528610971) (lf 9224119724561060380708) (lf 138001528610971) (lf 138001528610971)) (lf 16846266603) (lf 837759150552727568)) (node (node (lf 963870386419859607) (lf 9224480000436622770190) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1630279) (lf 882796790993535014) (lf 1630279) (lf 1630279)) (lf 136905775554745) (lf 1116991674574110772)) (node (node (lf 1035927981128999074) (lf 111055640870932) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5436465229) (lf 135253487173706) (lf 5436465229) (lf 5436465229)) (lf 3326231) (lf 9297996768450533867548)) (node (node (lf 168229171789875) (lf 127553416003606) (lf 168229171789875) (lf 168229171789875)) (node (lf 14698504347) (lf 9076743949046417866822) (lf 14698504347) (lf 14698504347)) (lf 3342675) (lf 82472767504396))) (node (node (node (lf 43433863667727) (lf 90169483231246) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058205) (lf 1044925280483164196) (lf 12685058205) (lf 12685058205)) (lf 1135037413930401964) (lf 774708756574732316)) (node (node (lf 6862900449933387776138) (lf 738675003700232212) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 57729796874311) (lf 891803993067012134) (lf 57729796874311) (lf 57729796874311)) (lf 1144052860663447770) (lf 1135009371618508858)) (node (node (lf 128105521160359) (lf 909835981346619412) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 16375513198) (lf 1744981) (lf 1744981)) (lf 3359007) (lf 9371783759039157452854)) (node (node (lf 134153036538020) (lf 9076707893861119770646) (lf 134153036538020) (lf 134153036538020)) (node (lf 1135026967093543068) (lf 1099008059236008044) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3195235) (lf 9002749775282748817420))) (node (node (node (lf 96766755192972) (lf 111060204470286) (lf 96766755192972) (lf 96766755192972)) (node (lf 12819325087) (lf 8707755005684329529380) (lf 12819325087) (lf 12819325087)) (lf 1675407239156768852) (lf 878294296917508126)) (node (node (lf 86441664369572614550798358) (lf 945846087204503572) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8043708269824413548682) (lf 13153894450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16980549869) (lf 963886881576763476)) (node (node (lf 130304812884109) (lf 1126015363751493652) (lf 130304812884109) (lf 130304812884109)) (node (lf 47834326425623) (lf 111058056986674) (lf 47834326425623) (lf 47834326425623)) (lf 3309875) (lf 13556596769)) (node (node (lf 135801968320663) (lf 9002749782979330211866) (lf 135801968320663) (lf 135801968320663)) (lf 1925315) (lf 3178869) (lf 115458116829196))))) (node (node (node (node (node (lf 1335443) (lf 135249326424076) (lf 1335443) (lf 1335443)) (node (lf 1515577) (lf 7305658335394219212826) (lf 1515577) (lf 1515577)) (lf 15638257831) (lf 3277175)) (node (node (lf 1946361877) (lf 134149948997646) (lf 1946361877) (lf 1946361877)) (node (lf 12819226783) (lf 7748542328248197529636) (lf 12819226783) (lf 12819226783)) (lf 139104664330421) (lf 927848736225869854)) (node (node (lf 105014031999119) (lf 1107975676205760532) (lf 105014031999119) (lf 105014031999119)) (node (lf 59928551710789) (lf 15838576690) (lf 59928551710789) (lf 59928551710789)) (lf 69827243729007) (lf 1135024764781297750)) (node (node (lf 1062952877763625100) (lf 129749754937364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804116164807) (lf 1126027458379579442) (lf 135804116164807) (lf 135804116164807)) (lf 3506487) (lf 16509747233))) (node (node (node (lf 13423149208) (lf 9076707888363561631756) (lf 13423149208) (lf 13423149208)) (node (lf 12416524441) (lf 882790193923768346) (lf 12416524441) (lf 12416524441)) (lf 1117024664621465768) (lf 3441021)) (node (node (lf 1252030385236410391) (lf 9224254820455253835790) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1613893) (lf 11140481062) (lf 1613893) (lf 1613893)) (lf 140204310323415) (lf 1135001675037114412)) (node (node (lf 94569275629730) (lf 13288128532) (lf 94569275629730) (lf 94569275629730)) (node (lf 61028197556295) (lf 127556637229126) (lf 61028197556295) (lf 61028197556295)) (lf 3482023) (lf 7379409281792660979736)) (node (node (lf 11879702697) (lf 738672809643114518) (lf 11879702697) (lf 11879702697)) (node (lf 52232909905947) (lf 1044942873072304196) (lf 52232909905947) (lf 52232909905947)) (lf 3195211) (lf 76969169551372))) (node (node (node (lf 112709673787531) (lf 6124994650483552600078) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094124085) (lf 115459727441956) (lf 4094124085) (lf 4094124085)) (lf 68727060930637) (lf 734172511369134104)) (node (node (lf 10330573028833030774804) (lf 82466727706644) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 179226167328839) (lf 1107976775717503014) (lf 179226167328839) (lf 179226167328839)) (lf 136905708339384) (lf 963877534855512118)) (node (node (lf 57727112241189) (lf 135247849472020) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 134154512400466) (lf 1728595) (lf 1728595)) (lf 3490073) (lf 6863008537417445982238)) (node (node (lf 64325524299827) (lf 137449020801046) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407790235) (lf 1098987168515080262) (lf 138003407790235) (lf 138003407790235)) (lf 3539287) (lf 9076473701182937939980))) (node (node (node (lf 96217938927759) (lf 91268994875406) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564735) (lf 1125990074983792676) (lf 1564735) (lf 1564735)) (lf 13503584177088541573166) (lf 900827138327379996)) (node (node (lf 8043618172539877081226) (lf 945840589646282772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15638012101) (lf 909818391576526886) (lf 15638012101) (lf 15638012101)) (lf 2072701) (lf 1135017070347386952)) (node (node (lf 15637749925) (lf 1126008766681628692) (lf 15637749925) (lf 15637749925)) (node (lf 64327135043605) (lf 137455463252086) (lf 64327135043605) (lf 64327135043605)) (lf 3260711) (lf 9529729038)) (node (node (lf 30239992635415) (lf 9076861016248450646038) (lf 30239992635415) (lf 30239992635415)) (lf 8523604055) (lf 3178857) (lf 7305658327697637818380)))) (node (node (node (node (lf 303117) (lf 909804095509250060) (lf 303117) (lf 303117)) (node (lf 3825639465) (lf 9224119719063502241818) (lf 3825639465) (lf 3825639465)) (lf 1108013067185733798) (lf 3424633)) (node (node (lf 5704458261) (lf 891790796242960398) (lf 5704458261) (lf 5704458261)) (node (lf 96718788214909369626001440) (lf 9002920925262728740900) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 138554908508340) (lf 878297596123529256)) (node (node (lf 104464276209806) (lf 882796790993436692) (lf 104464276209806) (lf 104464276209806)) (node (lf 13758980293) (lf 16778215474) (lf 13758980293) (lf 13758980293)) (lf 140204511772862) (lf 1144034163059310682)) (node (node (lf 11142328850567662002190) (lf 137447141654548) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 135254360342726) (lf 7453376426261984362564) (lf 135254360342726) (lf 135254360342726)) (lf 3473729) (lf 1044942874347372612))) (node (node (node (lf 13624254603) (lf 738668406630416398) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487963) (lf 9076689881661633511450) (lf 33539064487963) (lf 33539064487963)) (lf 1925227) (lf 3383707)) (node (node (lf 87421443301523) (lf 9224263827654508593166) (lf 87421443301523) (lf 87421443301523)) (node (lf 5704884293) (lf 115459861659686) (lf 5704884293) (lf 5704884293)) (lf 1144050110474928310) (lf 837768497676632116)) (node (node (lf 30239724216359) (lf 15838576660) (lf 30239724216359) (lf 30239724216359)) (node (lf 61029271330887) (lf 135253218738246) (lf 61029271330887) (lf 61029271330887)) (lf 3293455) (lf 7600842268271616311320)) (node (node (lf 11879686289) (lf 7748380190965030502422) (lf 11879686289) (lf 11879686289)) (node (lf 67626072629275) (lf 1126007667170328644) (lf 67626072629275) (lf 67626072629275)) (lf 3342667) (lf 945832893064839180))) (node (node (node (lf 918820095555379338) (lf 675618016813301774) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8389107765) (lf 134151425392676) (lf 8389107765) (lf 8389107765)) (lf 13429788193594314408012) (lf 918823944382414872)) (node (node (lf 50029859676187) (lf 945838390622994452) (lf 50029859676187) (lf 50029859676187)) (node (lf 963883583378350274) (lf 882796793812254758) (lf 963883583378350274) (lf 963883583378350274)) (lf 69827377979451) (lf 918836589504331834)) (node (node (lf 97318121824421) (lf 945863679390810132) (lf 97318121824421) (lf 97318121824421)) (node (lf 185823505596499) (lf 15570157672) (lf 185823505596499) (lf 185823505596499)) (lf 3293467) (lf 7896044219945569435678)) (node (node (lf 64324987297813) (lf 882787997719232534) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794205) (lf 9224480031222948347974) (lf 1794205) (lf 1794205)) (lf 3318163) (lf 9224065668171392303116))) (node (node (node (lf 927828394321764490) (lf 747675610851360782) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228309023) (lf 8707745998485074772004) (lf 4228309023) (lf 4228309023)) (lf 16175169768) (lf 963859940924637212)) (node (node (lf 10478020867438799912972) (lf 1125984577425457172) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12175328519692063703115) (lf 9002956955159259398182) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 14020102025499227553852) (lf 1080976071694614604)) (node (node (lf 59926672416805) (lf 111058056986644) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470319301) (lf 107759522054194) (lf 134704470319301) (lf 134704470319301)) (lf 3424553) (lf 11006148641)) (node (node (lf 65424633159703) (lf 738675004639838234) (lf 65424633159703) (lf 65424633159703)) (lf 8523603999) (lf 3178861) (lf 9002758782482003574796)))) (node (node (node (node (lf 565285) (lf 1098955282677383180) (lf 565285) (lf 565285)) (node (lf 8120639513) (lf 111061009776666) (lf 8120639513) (lf 8120639513)) (lf 1621357445551554600) (lf 3219847)) (node (node (lf 46732801187861) (lf 1107963581577969678) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548473) (lf 1044925280886259748) (lf 1548473) (lf 1548473)) (lf 69826975031351) (lf 1134999476013858856)) (node (node (lf 270361) (lf 1044926379994693652) (lf 270361) (lf 270361)) (node (lf 13758980237) (lf 127556503011396) (lf 13758980237) (lf 13758980237)) (lf 1056893) (lf 1144052856904466556)) (node (node (lf 96768768655502) (lf 84672461881366) (lf 96768768655502) (lf 96768768655502)) (node (lf 5973401685) (lf 7748542345840383574084) (lf 5973401685) (lf 5973401685)) (lf 3178821) (lf 639588116256112652))) (node (node (node (lf 909811796654784651) (lf 882783596853755918) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 67623924949019) (lf 7305658340891777351716) (lf 67623924949019) (lf 67623924949019)) (lf 8255299691) (lf 878288798419763216)) (node (node (lf 118209782145171) (lf 9224317870850037137422) (lf 118209782145171) (lf 118209782145171)) (node (lf 112163609419970) (lf 134151559610406) (lf 112163609419970) (lf 112163609419970)) (lf 113643749955258445950812216) (lf 954870335466537012)) (node (node (lf 127005875364007) (lf 16778215444) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893189774) (lf 129755928952906) (lf 13893189774) (lf 13893189774)) (lf 3211543) (lf 9371765728147973521432)) (node (node (lf 16174686353) (lf 108861718052886) (lf 16174686353) (lf 16174686353)) (node (lf 16846119123) (lf 9076707920249398837318) (lf 16846119123) (lf 16846119123)) (lf 3227987) (lf 1098955282677137420))) (node (node (node (lf 25840603766799) (lf 7231817309306648477710) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107381) (lf 891802890870865956) (lf 12685107381) (lf 12685107381)) (lf 139104127393965) (lf 1134996726496591896)) (node (node (lf 1270064576834273307) (lf 1098960780235292692) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1646665) (lf 7748524314949199642662) (lf 1646665) (lf 1646665)) (lf 13946297033705294348346) (lf 963872585778118714)) (node (node (lf 11879653543) (lf 1098986069003108372) (lf 11879653543) (lf 11879653543)) (node (lf 963886882651390098) (lf 134156257230956) (lf 963886882651390098) (lf 963886882651390098)) (lf 3440925) (lf 9371927861033094037534)) (node (node (lf 103366442524836) (lf 8560181045397803286550) (lf 103366442524836) (lf 103366442524836)) (node (lf 2072781) (lf 9224480033421971603530) (lf 2072781) (lf 2072781)) (lf 3514795) (lf 7231862344203410636812))) (node (node (node (lf 10035389090458612408332) (lf 9529868302) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8523341855) (lf 9224254832549881741348) (lf 8523341855) (lf 8523341855)) (lf 2007157) (lf 1134996726765027356)) (node (node (lf 103364630364300) (lf 882795691481792532) (lf 103364630364300) (lf 103364630364300)) (node (lf 1486246157188972619) (lf 9003074048749571244070) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16980599021) (lf 1144026466477916236)) (node (node (lf 103915460010125) (lf 1044950569250865172) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106587207) (lf 108859033698354) (lf 48934106587207) (lf 48934106587207)) (lf 3162419) (lf 13153894433)) (node (node (lf 105015642742935) (lf 7748371185964799000602) (lf 105015642742935) (lf 105015642742935)) (lf 1925351) (lf 3285391) (lf 107761535320076)))) (node (node (node (node (lf 13490266265) (lf 9076680866765797359628) (lf 13490266265) (lf 13490266265)) (node (lf 16711622839) (lf 10335666202) (lf 16711622839) (lf 16711622839)) (lf 136905372803241) (lf 3342715)) (node (node (lf 30238650343447) (lf 8560172033800502018062) (lf 30238650343447) (lf 30238650343447)) (node (lf 1614019) (lf 1107975676206366756) (lf 1614019) (lf 1614019)) (lf 1684415537855774774) (lf 918828892922937388)) (node (node (lf 1351717) (lf 1107976775717404692) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 135253084520516) (lf 130305886822541) (lf 130305886822541)) (lf 3252619) (lf 5829873772398985314328)) (node (node (lf 3288719401) (lf 90170020102166) (lf 3288719401) (lf 3288719401)) (node (lf 5973286937) (lf 945863681269973060) (lf 5973286937) (lf 5973286937)) (lf 3227975) (lf 693631310173995020))) (node (node (node (lf 3020136461) (lf 1062927584632930318) (lf 3020136461) (lf 3020136461)) (node (lf 104466222637210) (lf 11006263332) (lf 104466222637210) (lf 104466222637210)) (lf 15906726091) (lf 918823943845543952)) (node (node (lf 963870386419851410) (lf 693636807732150292) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 47834058006599) (lf 891803990382493734) (lf 47834058006599) (lf 47834058006599)) (lf 136905775456441) (lf 1135006073083625524)) (node (node (lf 1035927981531652258) (lf 115454224252948) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465225) (lf 137452510462026) (lf 5436465225) (lf 5436465225)) (lf 3375385) (lf 9371783744745506291740)) (node (node (lf 168229171806259) (lf 129752439291926) (lf 168229171806259) (lf 168229171806259)) (node (lf 16846119067) (lf 9076843028238220197958) (lf 16846119067) (lf 16846119067)) (lf 3391829) (lf 7231799293808627335180))) (node (node (node (lf 1216014782356914191) (lf 738668407570071566) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16980091061) (lf 1062939679261081636) (lf 16980091061) (lf 16980091061)) (lf 1135039063399170220) (lf 810737553593761820)) (node (node (lf 8043492070650799079562) (lf 747682203089190932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57730333745223) (lf 9002902911963730853926) (lf 57730333745223) (lf 57730333745223)) (lf 1144052860663447738) (lf 1135014320964337722)) (node (node (lf 15637749927) (lf 945864778902454292) (lf 15637749927) (lf 15637749927)) (node (lf 48933972369477) (lf 16509747310) (lf 48933972369477) (lf 48933972369477)) (lf 3490079) (lf 7527172402059630149686)) (node (node (lf 1499191) (lf 8707809041183276679190) (lf 1499191) (lf 1499191)) (node (lf 6376087631) (lf 1108015258624966764) (lf 6376087631) (lf 6376087631)) (lf 3228003) (lf 9224110704167666089996))) (node (node (node (lf 10403111059) (lf 115458251046926) (lf 10403111059) (lf 10403111059)) (node (lf 17114325179) (lf 891802893555384356) (lf 17114325179) (lf 17114325179)) (lf 1675407239156768820) (lf 783715955963707422)) (node (node (lf 86441664369572614550798350) (lf 1044925280483049492) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8634004080183119200394) (lf 13288128562) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104664527037) (lf 981901277938794580)) (node (node (lf 846773498580074636) (lf 1062977062656868372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426781003799) (lf 1107996566926999602) (lf 65426781003799) (lf 65426781003799)) (lf 3326259) (lf 14093533217)) (node (node (lf 855785096552431766) (lf 9224110711864247484442) (lf 855785096552431766) (lf 855785096552431766)) (lf 1925283) (lf 3277173) (lf 127552744914956))))))
set_option maxRecDepth 524288 in
private def p23833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162c29e454f8b9e153a29dc5cf0a7516c62fd85b08b8318442e045cb8c4a172a2e4c62f0b9117a62fb85fe8a9b17dc2a645e78c0a17c22f1c6170bd1176630a85fc8bab18542f343f58bc60fd21f9c5d907e5174e2ea83f28ba3174c1f945918ba20fca147c591051d163e2c7828e8763145c1f084cd0761330e14f8bf481fb044c07e40ff822603fa080c1130201327621b8cc2856f0a7c15b42ff85460bfa15dc29f05750d5e152835686ab0a941aa42b5853e0ad2169c2a105a50b3e15082ce85a30a841684359854a0d621adc2a506b50c0e15183028273047409c413b823a04ea17ec2a305f90c061518300827b047409e413f823a04fa093c11b024d2fae0408bea824b046c092412b823604aa2c6c29f193915be147858d0c2215ba307c4e709c5164e14783f30c1e164a67bca59002624f267aca5b197b004c49f461987560bda2f0c2d70585177e0f485628b2b0a3c2ca85928bbb051c664457b805601e402840e780fe040c073456387ea17742f086170bee158c2bd8133024206ea2ddc3f5181e178c2ef85cf0c0a16ec30c8cbd069d33ce21d8433166d330e2188b5a97cf00c466145f586f633ca0cdc3f517ce17d20cbc197052a066a60bc307182d331621b8cc48aeb18bc2ba4bf3886e0cc45f94cf38752313a678c37d17e518761d58c068b5b136430e85ac99df2fe417b4ced97de15e2675c2db056133a611b8c128a5f173c2974ce787020b1a672c3ad069d338e259849c8c0f17dc303461b8bee186a602c439180933862188c1c99bf0e8c1a74cdd858e11a42e6ccdb0b3d0ec61d885090b9a175c3184cdb8c0a17d266cc4370a0e335266bc43b075e0bda66ac4d90a3f147c30c4cd3875a30da668c4370a0e18142fa846a999f168c1634c6589b231941a74ccd80fe040c05f4ccb86f630de61b834e999330cc0994cc783ce303a662c50708d5330e08180729983169c23585f38c2e17ca65fcc57026917962f283f4997b125c26c4cbb86ea0b1a65cc3af08762ffa5f8c3f517e20b0a65bc1af00f932d660185f8996706bc0c24cab84aa13ba10ec21d019132a61f98ca90201085610a814c97d3020c64a4763880610023abccab0e8213c23aac2a105c60ada075c25509e203ac3a0c6290ab7175c2ad473f85c6009a39dc7550e821cfc069873a8eab1d5c3aa80cf0ec51586150808117d114a629485608eaf0344066875699630a8417182b899330b8c0114571806232622a2c5450bf615c22aac1170aa932be03f8c948a8718442a14531822e031c03b85430c2214c22c2c62f0b09321e64380ec8c27085c25b80c70c26151e2eb8546995b00cc0054cab84aa03ba654c5d10abb18bc2ae4555818e15540774ca78af2180e30b8602994b08dc6074ca382a604a2650c34b185e06ea64fc045001504a608d8128993b0b9c15b45338a5214ca64dcbf107e9155e08a85568a8307442c085408bb7176c1fa4c1587ea305417945558aaa18942a04c9980fe002a64bc03500150126024800a8c47189431145278a4e15c40a645998b9e16622a4c5290a913256016800a992711dc0ec4c6798ce18322cbc3f50b2e18542ed40e78062039a648cc330269323e0f3851c8e47020c2dfc03100150b5615082d480b70fcc2df836880b3016c02c872281c706940c240e181c600040704c8b853e322a646c1eb03de1f8a645c3c907960aea397c72900ae1cba644c46d08d130ae14f82b88c1f14a42ec4537985614da292c5250c1d321e1f985550c4a174a2dfc5d30c4a16fa316c62f0c59321630b8536952b2a541d58a908b0318942c04c8381b216dc2a5c6050a95320611b87f498ff0d1c0424c7d887a11722c1c423099106b60d6825b024605fa2abc0ef03a2155c308858298f710f42004c7986520b0a625cc4b0a6d31de21a892e98eb1034200452b8a56185c2d34c73853e1002638c5a90b6d31be06c84d70a9e18762e7861c98db14b42cf4c4d86fa31341624c6b80c21594296c6050a5931a62048b5e98cf18942aa452181b2153429085ab05ed31962db8c638c0a18622e1c62f0b8517be30a85ee98c330cc0984c5f8bba0fd262ec4090959316e2b385398bee14e22d1c5cf0b4531661918c068ad72fe416145238a4615aa62bc56b058e148c2d24c55871202fa624c3291891147628e8134984b07a46128c1e98a716741634c5186f6313e1638c4d869e16762ce8c4b8c2e16d2624c435180d16a630285a8988f0d8461c4c4585460c4c15d4c4381d2035a620c375069d30fe0de8c3d985e0d3261dc5cf0b7530de61b83f498730fd41a68c378bc216e62fb85b8986b0b842124c3387ea158c30b85dc98630d3c0df8c2f8b76173c2be4c2d831a04d2615c6170af130a60a38132984f07a4607c3f5181e06fa28ec5630a3a15e40df4c25826a308e5f28578984306ec2bc851d0ac604ca60fc1e9037d30762f083f49833306460dcc0f07e930660e581bc982f10d45ff4c1597ce16a2609c1cd18230fd40de8c0f8bc230362fb857a981701e4015807098130c145ff4c0797fa0bda602c3f5064e178c17b8c038b9e16b2600c30705e92ffe17a8bfd8a3e16a25fdc1df02692fe65f785a697ef18542cb4bf58056002a5f9c3f5058e2fc62ee8bef8c2e167228fc51f17db177c1fa4beb87fa2fa61c4835a97cf18142ef4be58c2e158a5f1c327058d) (q (ReplayFast.packedGroup 6 0x89c05c4e7b82b604e273cc40d027d39c61d48e708177007c05d4e7786f6340273ac3c106b539ce19682f69ce30bdc638cc71069d39be17b852b00c139762048e5c9cdb06ac23945eb85b6105c16185a30bd539ae20682d09cd30fdc239845a8a7b02b4163853d0b49399e18e87549ccb0f0418044a5894a3662731c08107160d5a2c1c2290b053986021844d1cbf03b43a084ee9cbb0e3416a4e5b863e0ada122c3cb04870f441ac41dd84860a4412241db83ba0a5c0ed4e59860a395e19182fe8c0330ec3004c118866304272ac57f037934be19182c288a3105c69784509ca70c4c2c64e51828204a2727c333060539361b28c388e73317c2f18d688e431ce405087209c9701e40114e4986fe185a620c079009d10660a084188b2f0c1c2cb42ef97da16a460e85b918820bba723c2f718830c8c62082d498b30dd462c82d49c8b0c9c1794e4383ce06ea0cdc19b19113906274851f8a3e135a71fc3ab069938f660681ba9c7730cc6164c658a0e31923a7c03507860c02392c74f0e8e028c3924e39805e002a71bc43518292fc61948bf09c6b0ca41794e33860a0bca718c4351ae138be2f18c5e9c5b0dec30b475783d61d5a715c18d18c138a612a8c87807a321a6bfc153004d114e6bf84529c4f17642ed4e25828e04c2711c0311c43047400545978b2e0ac26e5c1411b95387e0cd8cc49c3b349c1634e1b85b62fc224cc4b30931386607d80609c2f168c1614e1586c2185a709c18d0261384603c804c9c1f188c2e84c37875230da24dc4b30a0e126c3038c1c9c1b306c0dd4e0b8872305217cc2f90015118623083f4987b30f40dd4e0998be178c20c456b864e10e45f842f38ad60bca703c43d0bfd38160d584709c070a1c0874e0188da35fc2284dff878a020c1ac4dfd896610526d3c4051b4d379e2028de69bf700543d34df9957a00544864df7864e0bca6fac37b058d37ce00a88c29be305546da813d025208646f7c281040137b6082819300e537ae1bf834a9bd311b4209849308c9379e0b38da71b9a049a6f2c1e90265378e1ba835d06ad378615d835d0905377e1e2808306b534be0b58d2e824b04946eec299053607626edc2a50bfd37660f581be97d30a945f44723854a1c8a6ebc25b034a0a726eac0151229374e0b381269ba307a40dd447f896611fa6e7c361123937360d884709b9707040944dc9983a303462f8be51b8f07a46dfc133028236fa6e2cbed07ea16a42d18d949b87059c0944dc18c0e159a688c37b1a2136fe6b981289b6b101c6da4a05940a005446f483190d600544184dbd86520bca6ddc16b024d228e4518015108136e61d58c009137226c00a88389ab30dfc6ac4db786f60b126dac155027536ce1918db186ea0b3a6d7c3ab17da0fd42d48c3b1a0936b66d48aca9b5705940e9c1d3025136a600a89109b4f059c17284288c272fb41fa85a90c2536961938ce69b470e8c1ad837517c53686009895e8c27168c3094d9f876e0d626cec4df050a144a6cdc15f004d366610f84c49b2f02044684d958652184a6c9c0171b23004c4a74d8f802625da6c6c0070409344e1aa83751a25081615d83cb06b1080e10282930405184e30982c29b17034c0304d8983d6303a6c3c36b057536161b58d149b070c1415d4d81802624526bfc5ef0bb535f600384009af70f4c2714d7986de0aea6bac4071ae935de1948cce9aeb05740f9813c81e303c406e4d73838206ea6b8c327182935be17b8d6d98e20d326b5c505093d35a623684169acf101c0af813a82b3056409d4d63802e358a6b2c365069534061d58d009ac7004c4a54d6183d634ea6afc2e7185535761ae834c9ab70b941694d5983de02b26abc013121d355620282e105a1354e64d8be29aa30c9c1604d4f85c60b4a6a6c01511e116260f781348abf157c2c44d11993634446a5cc2b06ba185a6a4cc9b0589351e1838c149a8b30ac6a1c3d1056d350621484251a7f08a42624d3d8bf628da69dc1cb037534e616b8d3786ba30aa69ac3a305e934ce1a68d31860a0d7415d4d2f8282049a696c4b30901185e30b83f49a570adc15d82d706ba34a61628d278b3a0d2a692c16b1a47054c0934d2182a604ea68fc3ab17fd345e11d8d169a3b074c0a881289a370c8c60a4091837602441a54d19839a06ea68bc23d05391836306862309d9345618e82ba9a2730ac688c2d70589343e1ae8d0d83821232685ca551a13005447a4a7386c20d9447b490594e60d8c4824d0794d2005447c4d058bee0bdc1ba832305a9340e1d582d105a60c8c1ba8d0185ee31c42fb4cff8026260267ec365039a328267dc2d706460b4267cc4f509c532ae016829f00152fe6259875798be180c24e472f83d606fc11685f08c5f005456546258542046c657461798760d2a30acbf905e5184e179861185ae0c1415b460598e20bd22ffc11b0801023e04c808f0a6f06ec29b80aa8bfb0c2c17945fb802624422fbc3ab069d17c624f834f0a0a0e8c27245d7822a1d5a2abc24d0aad173e28c861281d70454075405980b21cba2e2c517195512e628c84b881db045407640ef822a03ba284c5150a1112de28c84b680ef046403b40c7822e031a061c1170185031608b80c489db145c27644f18a2e13c2275c51709d513be28b84ee8b17175c2e2455f8bae157a2bfc58b0afd15462c585508a7b) (ReplayFast.packedGroup 6 0x3f0e06580831f613f0600b88f28c0b0eac3028fbc9f7f0ca46a34fbd86c238fa7ddcd2f18151e7e00a80110f3d3ee62d18f3e9f6f005400887ac9f27005c7c94fb5802a23827d9c0111bf51ebe00a87ae9f5b03047d64fb1919e01fc4734faf8f5e02043ce4cbb864632ea7d6c2d7004d3eae00689389f53003c00987a69f4b003c7d247d79f3e1f5a7d3c0130f493e7e0078f9e9f4b004c3d44f45802e3d127d1c3611d2917260c48d2089df1724277459d9e7e167474a4fa18fa600445204f9f801a23da693c37d06c2349c79f4f9d80223e6e00689248f7f1efc008800d11911efe3df80150f393e667cc8011001a254a7ccc81d002a1eca7cbc7d3001a23ca7cac3ad046e39062198e409f27004400a87a09f130d8c7c44f9188622d3a7c7c07f11bd3e360e487b69f17072c0e489328b9318842e483b29f130d844994c239e12308c7b24f8781b2153c2be4f85802e296a29ec38103d614f27bccf7914a93e0e11281d89a13005c6844d4d802e35327c0c015127d36466c88a6a9eff0f1c1814f7d802e3de27bdc1c9125d363e0418d8e9ef3004c49c4e57860a395c1614f77886632927b5cf4901f63daa307c60f09053dc67b88b189eeb004c4d14f73802629027b8c43116353d960a38f649edf01e40104f6d813a02127b5cc6d00bd3da61d6843318713d9e460807f11b93d960f3813298ff027463f4f63815202b410680c6953b16942de8f1291a723ac03f88d293f72c1c2188b08934f269c03f89fa95332a64218843715392a6654c843315413d8621889189ebf07f409e4c11846e30427aec1c91c19187e2bf861e9eb7004c4ae4f59802625a27abc0791c963ba677480249eab03240104f5388622d0a7a8c4691dc238927a7c3ad086e30e27a6cb291e9710c45954f4780023d1a7a4c37d058d314e1be8c531d293d1e03c8c0b00de0436143810c9e8b00544604f43875639327a0c3650c2d3cfe1be82c4894b005c2524ee79dce2182252c013106d013602683d900a106ae751815f027604f425281aa9e7b0b5c1ba8ef29e770dd46ad4f3985ca009a79bc25b03013cd611284c89aa710e46a94edb89d210cc76d4f3386ea12b2617cc2f06953cc61e780529e5f144c26f427984f20a72796c4b30ead3cae0f58e0c9e5310c41838d709cfb07cc73e813c9e4f056c09e4f2586ae3c8e1e4835a859310c41fa41ab859206ac164847108593c861448510835706ac2164f1f8a0a12aa78ec3ab05e9312e62580aa9e3708a42644f1987920f441804f178396374278ac08110553c4e1638f118646337c1814f0f831204c2786c2451cc93c0678081ba9e1732140554f098396390a783c38d05a53c1621d888a9e070ea421d8c389e03077c2564eff837e13640ef8505095d30c611b83ad18613bf60e58efa8c0318042404efb846e0eb461f4ef987960c0a77bc88b0866220a30ac4390c29066e218819a834704640d14e6f887239ba39cc4310e71351e21a8d46825f082c0974df7805e35925bec15316f9175e12a85d68b9f045c2e7421b843637da761c11b1d8539861298e6081d7145c0754ed388063b4a765c43f1d9509ce1f28272842f0e8410b4eaf80663aba75fc02f1d7d39962208e649d4710147514ef58516143a779c40d05a53bc611580c89ddf36dc776c37b1a4d3bae1d1837506b53ba611380c89dcf00544174c758542047463a4ee586221d5265fc331031a32fa771c38105893b8666d85649dbf102c0fe813e8b0b088c0ec453f82f6049a1cdc29b0532075a097c2750736028c24b812f018a07c42c2853e9dbb0e4c04e80c480ef0d0c03b83f28b1f107c23945278c5213c20d1c1a30426149c2c74edb8bb617642414ed9805e0c0270fc4371c3d118623084689daf141c24f4ed5887e00bc18c83009da712ec2134c7198e20bd22a4c1e91c1914ce1d48bfe88a710cc22940778a9214cc03b4ed188821002306c60d097101de06380e900ed35961898e8e9aa30dec6b245ad887208dc1d78cd70a0e16b2539c08102be101c09e821d004d18561938c2b05760b5c18286151aa124161e58cf88b7f29cc48243fb87f60fe42df4ecf822e044c1be80a89d9b152c06a4d4985b63522765c311060139be196818d1cdd3b2612d81d69d8f03ec0534ec5887a13cc2714ec383061a7a760c489044a123a75fc31305f93af61b1834c9d7710c42ed455f880631ca11cc26b0472157c07f4eb9880a0b8421445e18bc20ada75bc22d187d3ad621b8c609d6710c47004c65886e3192758c37d03ce33f2757c33300dd3ab625d848a88a713a42294eab84aa13b2754c4bb08553a9e110821902793a960bd812a9d470b941684187996e00820c1c1830532061a6fbc219025112de21c8df687d70a84151833484e70fb41f5868905161c2a080c05704e6040210bc217096d3a861d6834c9d3f05e40ba829c9d3b05cc0bb829c9d3700cc19982fe85730a8416482b707a20ae274cc40b08013a5e0fb813e9d2b0df41a54e9382a6101c6da8e918252348c09e82810432375a5becb7d044604a25bec07d004122464488b7796ee0cb41988b7296ef2df41948b76912b0a2c0874891912a223c19388909d1f0aec1e483009d1b13a42414d6f875235ba745c163024d3a261a686011a593a1e0b181289d0b097c7344e8382a63a06093825b025139fe0aa81269cfb))) (q (ReplayFast.packedGroup 6 0x1c2048009080210f45ecc2ef201d26360d78f3685df005c177498383d22f6247ac1e703d62bc2478c1cb1c1923be495808311c122f670687570be30d74686451f80fe23ba233c4e70a3d0bbe00a82ef11e5113e1bf81eb183a303c29c85b91ab2034c1a742ef802a248c00a8467126210c42f882ef17da16a46dc8c5f17ca3074606844f080a0fdc45e81e91ba230b449689290382380441948bd85de103448545e78b6a16f45f2857f0266372c6e8444f802a23c423384310be20bbc5f685a91b72336c2f38405081210341fb8001123e25cc4c1846d11ea3da461c83a306060c041918333060a066c232844f031a141427384dd117923d61778409080a260c2188c5f0bc62fb42f382af055a1146218845091e3263417745f1802a0bbc204840d07ee119c7fe89031ece23d4478890708620dfc0f58c27183a08b42dc86070be23b5c484498d881226327fec46705de10342048ffd18be2f947eb8fff06fe39241ae8361124622fc0f58757123a3834686c4b11a193ffe48f8fff1245417e60e86071dad0bbe00a82ef11e541762208302a0b700547e4890a85df3f241779056a0b326a403f8a00a0af00544855055937201fc50b504d86fe30bc6ec4d1b868e3f42228c46d08a130464f6807f133d0bbe233903105de346c8258ff10012001c8268401088200542188c5f17ca20cc7098141025207044918c11126d4136000833305aa0dd477c8441002a10c460e85b919ca24da68dd0311a36412e00a8930a00f12ec2464d1b8862005445f892285df346c1778ff1802a3f5a68dcd1b1bcf00544914d1ba062346c6dac435117d346e68d8431002a25ba68dc015117e24f2177c46705de00544b78431002a2fb42d48db912510bbe21a830705dd29ce172815f027638142144467802a119c49548d182ce0b944688f3891ff3f0c4fb48ed875e0bd2474c4bb091a0f4c24548e3862e0ef417e48d19de210aa233c467002a23442068405122e365c4a088ff1fe22602468c0150102119c22288d1002a020c2338a7311ba238c47488ed1b6a10c446f4a73888a346c80380151bce29ca7f8c431117d29ce00380091da223d44848ff114e623c2803c01508ce250447f89810862412a7e4ce831a42054c691813d025206941408ea70539346e00a808108ce111468d88d19f92379c4684d1b802a119c2228d1b11ea379c4a04d1b802a11148268de7200e23ec1838d1b1d45413600a900708ce23fc825c8bf2096245a6dacdb502aa3a4274dc1551d353a360e68e8c9ca3394409950499d4e375a7f8c1e71eed3fbe14281fe986712b47f784a894e70b94539446788ce00547fe4467802a119c49548df91be22fe6198ffe8b9300443f44467802a22fc479904912622fb466d85db0baa001c004840d1da211b47f8904d128e252428385c908cd4136206904aa093020446289230bca148c7ff890a917f005481888bf081a41244a2904b82a63a6a824cbed19b6176c2ea840d010211b47f88153025204f409d8ea71bdd22fe04080830bca148c8248307209622fc4718fff11bd412e60a8bff06460e8c1d7904b0bb617bc2ea904d08da114422782d709ce0b441fb840920a7138c828c4dd209f09fc289504d8bca148c46a891b1ffe2512825c5e50a4625244908fff11b541262f28523119a24f47ff8912a08f07540955045828212c420a4fff83ce38346e581329feb123c2448225098d01b62208ffe803f007c76f806d1c053a6e0948ff5027938060958e9b02d60c147005043846e309a81fc4e7207d410611b8a52a07f07042474ff1870e3fc281ec8cb0102257a036ce5d003e01b476f420981ae08240de503b83e63c9a81cc32308d140de5a08081137940d6557808113513c1e4e08081168902f64bd808111a9007e0fe838d1e0e04f400f80bca06700544935031802a23ca817c18d00c140b600887a4a05707bc4a3502985a6160c2565027839a3832812c0151255408e2188c8899f733ec6b44f5188623d42810c4390bc9407e1b3892a9f9b10d47e6501d876e0db41aa501b870e0b5280cc3c71da9405e7c381bea02b10e41968c06a02710e45aa501188720fd2807c015125d40361e38300a0170eb461c500983ce2b6a7f8c2d31fe20b52803c435125140160008ef8a00700443d54fff87763ffa0d5c1ab1ab540061d58c1685df0eac1774fff862e0c027fec43112613fee07d8c829ff312cc1bf87569907320c1a64ff798663fca7fac1df038238327f9c1e718593fc616b832308261194258850509513fbe14285109fdb07ac76b4ef99d360ccc77c4605886a1812600c3ab086a30024e4c9c901022db27f5c01711911f5e00a87d69fd306dc0da80248c0b0c1c3024f6d81963db27f3c21f099131fe0658c7e9fcb004c4644fe3936601fc5084fe1927e02044634f5188da3d427efca6b0102268a4f8c9a300fe27c27eec08300fe27327edc8c5010224aa7ecc8c90102253a461c8c3010224526cbcd9712ed3f5e462807f11c13e3e7c788c29fab10d42f24fd3936a020458a4999945602044cc4fd1819602127e7c37d0bed237e48a808311bd3f362188b389f9702b406981be841308242ab48e991d2020c4bb48e592d2020c4724fc99182020447e4fc783ce23c27e2c2db1e7d3f0e04188fc91d725e404188ea9f632d0c0418a1c917f3f0c7d88081117d) (q (ReplayFast.packedGroup 6 0x114418c892e8563420c00b88f30bde0004158892d05b6114449842b18bde24cc1b09083000224bc49682db00220ac41a683a31daa1e92158c5b50b662fbc5fb82b1058517be00480070ec624d2228c4311d760fd42ea85ef0b46395c228472f886224ba304c90b080e131a18cc3190f49082600a8923002a005c06b908506fa082484481c70ad215f4304842f1be23f1439785a0841342141048009000e42145418015002e3a6484481c70ad215f47bf89130872246a541c01501ae1104842837d15063c2c7e281c70b4215f4304872f8b721cbc49a4f0b9506421400a8017038e15a42be8df1813a24b44798dbf1be2242a063c0c71e152a0e84280d70882005400b80110012001c3b18e992112071c2b4857d15060b6c6938f611eff36fc4794f618882247448d87a306323d82541d085000e002406b81c70afa15a42208e99002e2a0a4b6c43112d93a6e220900c9cb311047bf4ca7964640045944c2f86fa07ac15681c7189a3cfc2be85a11bb214e406980ac977f057c09e42b19cb20ac2541c009000e1d8c5588dbf149127ce5418e93177d26167e48a428b77123c24481c1096206ec653849c86330c642a0c4f308b2147e22e84b5836211ca06bc0d7185e12d400a851e837327cc1a585b50b7a2f942bf81b91ba112d661784b5002a252225ac0150b760df46178017121212d41fb842f1a92261445f8e9b124112d66178017121216ec1be8009000e071c2b4857d0c1236fc490907905b63f14693859d0b420d7c29c8e99132a07ac24e8dd9015606ec25a82470a82031a83cce93130916ee83c85bb185f30bc06b8ff09ca30fd42d1837b058a0ab430b4c2f802a41e44938c2f126136fe0f38dbe985f10dc84441b9838206e472849f386f630bc60f49a593e601fc4d24af783f2064c09f40a78226045c0534a3b82f6348a3f7c7ef14763a9457b4f2183d62cba255c3f7027e3c84255509785ae3cfa63fc42b036a11c2632c37b069516ee00a896681af035c00a8936841310bc84441c78b4630ec79f82ad1d29035e6f38015038e425c00880d708ee005c11b83ad183a303c2a68c0d0411155e1bd8c6481af425c63f8557025a08dc1d6801112660d842dd80d68aaf155c82b509786c6402a2abc557086e412a84aca5116b23a94403446788ce423a849c35d207d424655588bf1485423e25d8488a01340244ec503f981a186c81f81bc9be3101c6f8508d814a339281fd03f09ad422e21d907ca1130df430b8c5f17de0ab479f508782ce14fa842c015210741e4493508187562cfa83fcb31086e2caa627c37d07520c9c627507d875641f461c4cd3886e334a680c37b064e34022fac3270be941e61a3907895230dfc8284a8d952210dc546507d855e2ffa798c43908762e32682ced5063205ec79845af875616f42d78d04a0f70054462507983e2379a839c4391611417e21d89c689b3187c26c41f1802a07c27e8c4f320bd23be2458e87098d07c60f89073013a3f4447750779d4a14fc610c1c10282308283ac439168941ce0f88fdaa0e3271403f8a22a0df075c1128488a0db0a2c2895067887636ba82fcf19091d05a60d98168a0b707ac1bf8ca0a0a310dc82f48bd9c9207ac1bf88bc83e300540f88fc0a00b10e46d7451f8a3e236a0f8c01503e1283627990511d8907c682d840d141a07c4177890b125e40144988935106607a4833500587ee4012835c4f3091d41a607d818d0e85416e00a905aa0cb07a4616505ba0b62834832842f200a07c41778935106624bc0f4893120cf30b42b38c0d002237440e08ea50f49419600a905b20ca07a45069067087e40142f289311066148c616506785de24ba832c01503e224d2830c9bd00fe286a506ca0d20c2418e00a8928a0c3005482ac43912613ffe4df807f14393cde1bf85e7069528366b688bf1419179e0f385e69adb00545f0890a941b00546b648d1941a01fc4d840b391a2356c0b380b31e7135b61fa8c0312523f5c1d58f1d055e30e25f0c40d1f9107c600a81f091ff2aec21b8ab483e307c40038409001210bc200461d966615ee21d8b4a83e307c404e8fd10c390c860bd83210af5237e07d80d88c3b18740f88409002e23fc7e488de97a72cfc21b8b3897a32f4421d843917c12f465e9843717a134361d58d6d1e39311e61d8ea0986f291445f8aac931308dc5ad4919923225d421c898e80a30074028461d8812001c004861d0801246621b843b12dd18760f88017081210bc30e8fff123210fc61b8989117e23ca4c4c989122530de2048c371f9223ea61bc42f081226261d48c36923324247e488bf1241187617789011f9222fc48c4587828214fa137c409186507c600a8fdb0c3a001c20480090801071e21b893081af08dc1d68efb1d42320c0e381c30b6e16f42a5857f01ae06fc13781f10b0e156c077461d802a0bbc7eb8d0d1e6e311c72e8323085e00542ab842f131210fc30e4ffd8a96035a623c42f138e155e11b83ad002a005c0088bed183a303c623854b181a078406b855703793cde68680151fae0bbc77e8e5d003e0c8c7fe8f369dfb00547e88fd6870b170c1c24c5986c23bf230ec61d12e930de62c8c369fff00240038c7a9e030dd40e08f009ffb10fc559401f881201fc00f4aeb87562baa7b4c1cd1df53cde00a842f1242244c1d68c069c03270421c90549a1b) (ReplayFast.packedGroup 6 0x13565558017089e290c233819f194d119e00a9002889f004423380d7089e0474151800a889f113c555449d85463b42233c02f0ff1113e008801714861fe40cf8b291e96424217cc40d200a1034150843d0bfe005c52642af887a31d2156c1e71225085627984dc841f046c00541d185ca10aa0cfc1e720ed029e0e880170022067c053837d1d26057c0e181df041e3f3c522420f8b6a321405680ab018200843e9807901f621720e8c0d7033e004400b82a3023a3a4c005802f0fa5067e0538411018f0054063890a82ab3534063c015002e0df40f381c70ad215f409a8133037e06ec0cf822f041e05342b9856d0a8e16040e88fa31a4e16d416c80c6814f02741a38155014e085400b80a71d26290a10ac4070726356a108c2a3080e047476841c3880e2efa053c155014e005c00a8927054210140d581c3146217fc21788bc838707ac1bf8c31080a0a8400b8011089e10bc0e182110bfe101452285f7200216d45258c850c3d084600b886f0ee617da0e1c42f080a0a8400b80cb013a19fc20041ab802a24d2053c155082206ac1b08017002a24d41bf81eb209a0d2c119822f0b6a16f46428be50c0615fc05580a703760844485849f093a16240998515033e15bc10a41ab82aa2cb400b81ab16c62adc1bf8a4f0bce17dc59d41ab802a02741018991149e247408d81eb01ae3cdc15782ad05423a8c17282f90ebd05560aa81c308ce06ac1d584d50806057c09d8e051da5135620184f309aa077c5df41ab88ce04740e18403002e18141508c7b03551816201898488cf070c0aa8403002e005423384bb104a18143f78307086a36e468685ab06ba30342dc90071e0217da3f7c40305421fba302c1e70c0a0eac0f384d509e6292c80988be904b20940f38910904b0eac26a84f312c6181618384351b7234342d5835d181a35cc80344d5a11e3ab41ae81c11879119e00b81c302aa119c26a82a108062adc30287ef9462381c55944d583ce005c008840309aa18147de85b50b7a32142bf81bb0382187c6e18a4a8c3f0a8421e85ff0fa6356c1728375015a02ac07d80c11c96217226ac01709aa40045ab44d5854210f42ff8a4e88cf005c008815508ce2b7c3f38a370c0a059c29f8ada88cf079c00b801102aa2cb43028fbd0b7a15fc0dd81c10ff22ca47528a428387070c00b840308ce3f245294467a11605520e1c46702aa005c00a81c30c3e13543f7877312411fbe2018f3b0bed1dce0f385b50b7a32145f2857f014e06fc0dd8233045e0704099820f0ee513561d584d48387055400880170c0a3ef42da85bd190a2f942bf908b038628f43f9908715f1070e0f380a7037e06ec119822f0382070c3b9c411026604d40a0819f025205343b9856e8c3f00544c98011075608dc21d861f055e3c742d5854d181a16e406c908d037d187e21d8df11df6343461881c1060e079c3f7446782aa005c233908b1cad119e1d5801508ce259c26ac43b09aa0d7430f446780222cb41b086051f7a16f42bf8467037e06ec11b81c118fa2f14752882488cf02740f3900915c6119c51b461f846e187a0aac15518b231bc1508403186e047463d8a72986f005c1508a45186e046c3b14c37885e30da637c15518b22c8a631c4311765316662c844105461d8c63a801701960274220867f98c6042c0cb811b149a28c442e80fb031a19fa631c0031df1316622082a30ec6046c573c017148521be00a897489ab12ec11b83ad08063a8477d85b70b7a0704631857f1d5a06fc27381df1e3e1352233c2371d423bec2de81c10afe3a940df81e700221f9a0aac46702aa12ae00a898e82ab119c4378b39023a08dc1d682a302aa0d741b08b5d1d3210bc30f4155854608dc2018ea10b7a15fc0df81df027a055452684ab18b22d72255c11d097612ac74c486f846e0eb44378ae703ce06fc2be8c3b1d7a25ba437c237075a21bc1ae836116ba423c30f843309fa2d52437c2371d4216f42bf81bf03ce2b74637886f19a70ccc7514c6f846e0eb47fd44679a0a0d8c49b8d0506c20d8c1ae83ad046e10dc23389710c3f401c84781c109ce06f430f84d688cf100c66983751ab63c2421b8237075a0d841ae80d7195a119c07d8c6f09ce423c5964cad823a22ae1518cac88cf10dc23388aa9e1308dc21b8cc706ba100c04e8cd306ea3c2425d9007095a12a410c8fee9e130d846ad8ade9ddf0ccc16a4e579d262a126f8c3ad046e3a842de857f037e02946414d059a0a0dd42018f4f1ab62cc2682c34b18760fd421b8d051d263222682c34b18760fd421b8c89193a2aec0f3801120ee2022644c01714a531f65718a851e122f32541c0331df108262798c7c81af005406b82091fad173664485cd058525b60008d0481af379c00a80d68c1311047e842b189e6116a06bc0d705621104494842f20f90ac6158896d20aa18224b6c2b112511cbe21c8d008c1341f449445ef92da25ba2d9c43920f90ac65418fc10b6617bc84182b101ae00242ff8491121624b468e89311ca21cbc2798bf706ba18242444bf785b63bba541d083056217bc1bd8933125a0d8416d8d288bdf3f042d98e93121516ce84182b106f6005c06b81e911e606e41ae8361126616ec2798dc90b4b1cbc49844518b42169460683198a46371a0dcc37b03710ac600b908301ae0ac447985ef125a0b6c00880011262)))) (q (q (ReplayFast.packedGroup 6 0x21c33986770c8e19d4330881d074213ac31385250a86085c24884951dba19ba043c4770c92195c38980870765195e23b808706bd192600380030caa195c12a84f10c52156c07680cb01a208fc324455587aa0f4408d84450de214663e7818287670454003800307fe14641d08a8b0de61c342aa84cb09c608fc06580df0766263437d455584821b741248554951709542aa498d80d20cda1d9c3df067a0eca40ec4cb09a20904331471187aa0f4438887cf8006046c027898d00a51c4638884b88f9b001c08d89f703b51c4608d837103b5112e1e8844b0d3e0f54020865c8de3112c1e986a707a21a7c1ff845d0d4b111c352839b873611c2225c11b0896076a327cb3706122c62306ca6f06122a2a25cc11b103a005c3ed444b889612146f883ff07a60f4422e800307aa014c7cc444b873612146f8847707fe0f4c1e8845d00060f54029811b1c0a094430686f30e26010c225871108ea1044327825703ae0a4c1038223047e195c06583a101da319c25c464f87920f4c38683d10de60db41ea83ff00063c640038cf901ca1b7447180d1060e1f32306c3d107a60f54702825107360db4242847707fe1174001805307923c64003811b089a112437686f10dde11d4208860d04ae33e407286cf117a134406881710f9d183608d81d70526081c111864f0742183426584d104821b3a1cdc11b0735381633b844d0cd137c61b88dcf85760f5c2444c6b81f631aa62dc1e7026a316c056486f886e38ea048c5790b6a02420adc437065a21bc17b415782ae056c14e4db989fa123a6cdc36f040935ce1528c7a993f0a8408d8dd302ce02cc64f8d6b85ca0092679c3a9180d2f466798bd1086a2cfa6adc441150535661948c4c9a4f315c0984d1f80660f24181421d8386366c058821c8a8b35ac272414d8416028c0618545029910a60938129056e30ac22a8429085a100c24282250989341621c8d1e859702041718389059e0b4c12282ca994f0a7c2964c97887a14b2647c40909510b2e16582b698fb3f342984c73864e335a637c311087e116203bc39f00ed316620184ae989b10ec7384c3d887e11722e6c4310b9917f621a85fc986f0cb4618c4390c3130be18882b6984304742038c72980310e47224bbf8812406a5cdc331058d2e5e61d8c031c8d11ae198846a834f04f40d3813e96fb10f46ce4af982ae064409d45038a060f344fb4af785760ba2579c123091d2bbe20e847295d710f42384ae58522075a2e5c2a3192d0ece17685d10b960eca568c3f708b12a5e1fe83d908b91926324864b00152a56130817e951306bc0bf46838d021a0c0054a8787560352539c161024d28f612e81d6945b1d94006876894533a740934a0b94161dba507cecd0b6d282e0098768941300343b249f786da0d6213cc21904f127d61e48ec493330d947b44991880a1002471c8e31227244c1d583ad1735244e5d283af172d238e5168a2b075228a245ec8bd13fe27dc1d489f4917b2a541d783ad150d22c64588af314160ebc57248b191620eb41d48a0891632bac507486f8b4e17cc6624827904e2b345688365121d209e4138dcf1229209e1b3836315dd20960db807c8fdf06ec2bc8bef1dc5087e10c821f09151e460ee824104fa037a3b9c25703ad1d7e11b8aba8cff047408d861f94621816009890a8bff046c0ed45e7802e2aa22ebc00f0fc1173e18982b68b672c6c0c68aa88b3b0d8480f459b831a2c222c0c5690afa36fa2b9c4090bfd15b601688e28a630be459b452d823a3a62059c4050165113e7ee8998874f0a6c5be435f8a2e175a192c40b15ed0be621a901283c700447cf41c7806a3a6a0aac0351cb1031e2028d5a814f01e40124077823201da030c2f906fa055419280c7014e0b6c7e28d49002a16746938c4d0b36167c2d0842f06be30bc1d383ab0baa14b429c8c0d00223f2c0f180610236035c0e3800b089e00ac74c88b0889f046c74c8826814f031c192815505f2029c1568b351f9e16dc2d48c0114762d32156c0110ffd071e1fc8fc8818f055417c837d002a031c16d8fc5189a071c2d083ab0afa14e41568fca864b055417c832505b631341d58345802e2912192c15505f20df4053801715123f3c2da8bef17c62a5a0aac2f906fa035c1518155023a0d1416d8fc5002a16746938c4d0b36167c2d0835f185e0e9c2ea852d0a7230340088fcb03c632b40308e390f210186767837d01f601840548f63064a173c2a184130a36174a1a2c155023a0a8c05380d700220054005802f0f61055617c837d02aa031c16d8fc5189a168429c8c0d00223f2c0f3811b01ae113a030c37d01f63dac03080a90342173c29883450825113e151800b005e1f82063c0c705f1055617c837d02aa0b6c7e28015189a168429c8c0d002e3f1c7e5415582aa0be62b6844f081a3f242b9844f0ada103400b8a452002419c52582f914a515ce22782a101ae15b408e800b081a005c008802f1f921f4a2b7c2a117e915b682b856d0a8e067c00a856f200224ba2b7d0630ada151c08d844f0542035c71c456d8ada00443fd85b3100515b600887e1089e0a8406b85470236002c019801103ce1e5407d8803031a30b46478569046e14ec404856d1ab21024403456d82360a847684547802e40c226ac0150f45119e0958c21024d113e22784d515ce119c0a9853f194d) (q (ReplayFast.packedGroup 6 0xd641ea8104821f2c2c01d83b7077207745b28a21046e1aba082c03b0cbe001c00183ff07a60f2422e86b9007a1abc072825e81fb2d5c01d800307fe03f478c83d107a60f541e48b3b08ba197c35c83a9007a138c5b240fd80761ad404a80ef9f122c7201ec3ff04b203a426e827f007902261ff81cf0112025c32883d1079211743248039040d03ae4a481cb132500f611f80cb007903a600380030f21025618d82ba810f06940ca404184b208fc14a817e807b00ec35986bf04aa132c11d8e610b8a1a6c31482070ab600e4076403b87fe046c04382410bfe1224112803d02de00ea01fc69701d6196a01dc03d0796146401f8095028a00ec2688673008208dc0748922808300f41e58087012a051401d84d10dfe1464339803f0006001c08280e5008209142ff8477143203bc222831b01d60d8c50940ef8072046c0b6403b828a146401e83cb0082041401f809501fa043c01c8003000e0394122811b0db6198c01d863d02d203bc18a816d874227b20b4c6db000e000c1ff83af075a03a40678683112a01a41818968828b00fc08d800f14a5043e001800701ca19ec38786e101a303442688a2481fb025428c803d0796041407e84cf099a1b6a07ec041012a094c28b803f0006001c28c803d0796041407282450482021c2ff8489044a11dc10b84ed0c4218ac3168a2501fa198c074893681fb122408e83ff023609b433f8789161e294c5a5816d02e203f42ca8b5b0ce6051422d803b0d2a191420f816881fb09b41f080d10a1219b40f483490b75025600180070a3200f41e5810501ca090433b86dd0e1a034404a871509a6289204ac241010e1c0401e83cb0e1a000c0038519020a039412286dd0cee034450c83490e0e17fc244822502361284572850e807f000c0038519007a0f2c08280e50082091412080870bfe122401f86770e021b74386825101a203b450c80950aa60e941a484d30aba1c1c38a84a10726143c77a809d04ce03f4346403f8a3200f41e58105010e043c01f86d50dfe03442688094821f001c28c803d0796041412286630ce6134404a8809062e42045a540958006001c28c803d079604140728a24807f0104129803d0796090404385ff0912089408d8095007e075c148810f09a2133c345870f04d6033428780ed0942128c2a987050d9215741f480a501f9043e08d8241010e17fc2448225012a00fc0eb82910082094c28c803d0796041436d8681099a0f8c06786e101da143c2a984910942128c2e186d70d820d240528397070503be50b83a9143100fe00180070a3200f41e5810501ca046c12080870bfe122411281d70522043c020825308ee085c0c780ef01da00fc2ad84450a4d03be08d8241010e17fc244822503ae0a4404a8519007a0f2c0828c810db6133428886e0812b010412985ff08ee3aac314855b012a03ba0c7c0031c21010601e83cb0a3217fc23b8241042e1a9c32e86a304aa063c02081050d3a034426880ed0e823aaa082c007000604120c7c241007a021c2ff8489044a0ffc08d816f8ee62412020c0070006010434e810584ae1e42020c6a30cba001c001811b045a034426880e5001e27fa01ec519042e00f432e8041042e090401e86a70a321a7c1ff845d0006014c3528800807b14941ff821704821174001851900a6021c1ee82bb007a19dc37986dd0086200403383bb08962022033c7f7060e1fea01fc11b07421f2201ec3ff042e090422e80030a32014c25c8669007a00fc400403d80ce149425c86cf0a3219a40e08087048217fc23b8003042e014c1ff845d07ba0e8c27882530a2e1224003811b08921bbc0b7803d02e218fc51f8a53036e209411b847513da12ec06e81050a1d05be3678809046a19a408a80070006046c33f87d30fea05bc11b83a101da03742ad8ef5051e128c0f086c480cf149425c86cf0a3219a40e08087048217fc23b8003042e014c1ff845d07ba0e8c27884cb076e0eec1df8eab0c4215d4033844907361bba033c3b3019a1a1444a8055100200f431f80670d5206741348b37168634140c744b987fe085c120845d00061464029808707ba0aec22686470776193c25c4647889a021c12085190006085c02983ff08ba0f7429282bb16b6191c2aa86628c8f200432783bd076608dc58344f184a60ffc26f864701f2195422684f10c52156c5ad86570aaa19ea32bc44d04a6133c331804301da204c7c381bc8cab046c36786f7099e2d6c404817114a5191e003800301ba191c33486cf0dee1a1426780cd1449191e22685550cf6198c2678b5a8aab010c400452584ae0904043811b20de17fa28cc241010e17fc2448225023628f2225c7f70fea0c1c11b87fb077a1f2a11ac2350fe90106020869e8767046c1d089f884bf034451042418236076c1e683d7010e0f6c12f8217023613f427a824103ad0e863e5817114390906001805307fe0c0415d800706b20a4c111824101ca0e8435186550dfe1bb4339808b00861eb43d983070f510e8615d88e30236005c45e403d807600f434f4217823617fc10b83d707b613f428c421784b6021c08d906e840f0ffc08d82070305021e1ff811b07a20f4c04380390896060c12d820788b206c40bf40878aaa0f243e683d507a60f441ff80031e32046c38885ff08ba116423b84851d92096c0d88293040e088c10c817f009e) (ReplayFast.packedGroup 6 0xc560098dbf14950c3658380d7163224bc15c835d051e0aa6204840d16b20aa45594303868e3db415c42ed88120a3e171828e857326fc0408b4301ae2c641b882b885a30c4c3aa42b9857226fc0408b43160e24bc7ff800116ae26645ad84411e310ae64df808116863ffc1ae8b3707560d3461d901116a90aa60098f3714950a3e16882b905a50a060098a4a84d7077c0f5813d043b102c5ac4047880e04ec14f82e70b1a08740128e2100c6011c11a4269828e0b9c5a64263863e1632130cce719da376212fcc8b1da904de2598e0881d304dc0744255881a04f2129ce6b05723bca088c1fd1dbe380c05f40df81be04440724251865238da127ce27090109361e08358833b0f9c0ce4241836a163a0b6c44102d908fe07181a50522066211ac1a900f908ae0098a5684530b8c6a24217822a383c2e24207836a108423941cf87da32a2088c27d022106de11584c4833b125c2844171964e2ca42368b2a821f0634445410584ae09ec14e40fd881a03b6748813a81d30a0482440d199163b2a04ac3f71a8102260f381e911b1019e4d689b106f626ba021c017163d00fe528803d802624d201dc01311b1001e2a783f48007010c1ff803b07a60f44003806708ba000c1ea80531e3200f401f811b0cd219747028a5f0fb618341b88088808700f401f811b00860252044ca9b039a2402021c03b0236010c1b881e2808700ec1e8800700ce000c1ea8053007a00fc08d80930f41001e01d83d3079200fc1ff811b09c6010c04480e9000e0ebc51f90410db5001e003803b079227dc1ff80031e320342074c00700760f2402189f707fe0f4c271803d007e046c5338909039a2a8a044c00700760f2402189f700060f54072803d007e046c4f789fd039a2372033c3ff000600ec78c83d507a60f441e4803d000e03f412c80e9088a081c26584dd0072013c13f823f0196037c033898d011219ac33b866905da0f7c12784ee8113019c01d83d307a200f412680ed0ab2156c2d886290b8a1bcc37d82ed067a0c32033c03b07aa0f4c1e4803d0e1a19cc1278e5e80870ffc001803b1e320f541e983c9007e001c08d80e509c6043c36d8171147e08dc4f6403b807e001c00183ff023600ec1eb83cd07b60aec180835900ce05f437f80430d42098c08284f70112060a082c0070006046c0ce404380760f5c08d803f0576001c1ed83cd06b2019c0be86e90cda000c0b5804300a606da033c00700760f341ac83ff00060f5c18082bb07b600fc08d84f5020a140404480e90306039445e86730dda1a8c36d804300ce0ecc6408b5a836f1f7401e803f02361e840e687d481a300f401f811b14b22a3c0e688fa807700ec247803d007e046c04aca3f149e0734479403d807e00ec00183ff0236025401e83d9079e0f5435982bb060229041838a44807b06dc01d803f023600f424786b5149e23cc1b281cf148e3634520403d836e00ec1e4803d01a1073e0db803f0076046c1ae8367091e293a0dbc03f0076001c00183ff02360f5c1e683d307b60aec18086b906b21ad40be84f50a02067645e80e901c905f62df8a6b15260d9c47e41718236299c82089fe807b00ec1ea865f07a20f2435f83ff02e2111401e845c82e300ec1ea865f07a21acc01f8003023603f434d8053089a010c3ed40fd8006046c0c1825901f9043e003800307fe046c07284e3117900fe087817d007e111401d800307fe046c1eb83cd07a6022435983010576060c34d817100cd043e33f817d007e111401d800702361afc08786b3048a0f4424786b5032a11e40a286bd063a30ac2c181830d221a6c0a381711abe1ffa0cac0131265043e01d817d0d7e00fc222811b088e113435d869b036211d40c0826104b203441e48c8b091e1ad40ca8f8905521ac420e86bd08f2043c5a34195963a13a40a283b7164105f60be816f039200ec7c5848f06e2063e00b892482fb063c0b781c9007e11141eb808902fa1e920c7c16f0392000c1ff818f07ae0f341808928831f05bc0e4803b00060ffc4948f19091e3e2a0bfc1cf0f4d05f6222817106163b0a044c00302360f6c029804f04c602220b7c013124505b61dd830081fb013c044c1af030100fe0b683c907aa0f4c1e883ff00063c641ae80950cfe00ec00380fd08b211740d880890392072c7c5892909160dc41b68925125605bc103803902fa0eac1d488e1126e039468b8229098200fc0a3892c82fb19cc1af870c82df001c00183ff04b205f467c80e50f4a24dc470830908763432044c3ff02da0f4c1e8809501fa11741e480031e320d744918b01039e2c2c1b68b031e062c3c271825907fe05b41e483d300063c645808095039e2c2c1b68b0306ba00ec7818b0f09c6137413f848b07a2117422c81b107aa19fc14e8229045613040448b05028e196a0b6c09501fa04147c58b0b039e248a082c03b1b7103f67bd8b06812b00ec08286b5000e025407e848f09fa13d41eb8501125e140c15d8b4306c62c6204ac03b020a1ad4003809506b208141db83b903ba1abc0b4836711c224dc11b892282d32bf459082371425025601d81050d6a051404a8b4306ca24ba0a2c59d162a0d9449241058076000c1ff83d107a60f541e486b30cbe034401e869b08ba014c2aa40d18d72197c35f800700060ffc35784e301ca034207ec00716ae03f45a38245021e))) (q (q (ReplayFast.packedGroup 6 0x1612084f305420a7c00282e900ae10f427183cb0899015e00284f320d61224120843d089a089402b81ad04b60f2c10a827f1d3e2a24012405784b605ec0eb4005a0d609042798489044a3b24835824104b613cc244822507b206c414e8267083a107c22a908f0822001414582a500120a8421e844508ee132c08f853f01ee015c26f8d9d07d60d0c1c7906d00e602fc4128ef100b2030c03b864b0dbe1b4c36686650da20e7c28b833d042d01de03b86410c7618cc31b8635014a022c462407780ee145c14683f10e061a6436586790cb2022c0a640778232027c31184eb0dce1ab434c86cb0cf21bd432c83990342082c12480770551027e050809f04961b9a061c27307d21a1a050c09f0d26068c326409f82320e6413a40598d121bac38486fd0df2190c37286d90ce2044c1f680cd073a0a0202bc24107b213cc145906b04b6122420f853f01ee08940d8829d083a423c2228477099609fc13e827904f60a9400482a10546089419a838f020a02fc4128ef1025e13ac31086270aba150c02b86890d561b1c321870b0ca60fbc04f810080af015c37186670d8619341cb80c280af0e64050884900b2015c10980c4825f1c5c35686990d961c24097865887b313cc21e833f867e11621a1c2891bad0a2e279848920d60894120843d068611640d48ec90012001474f83d904fe0a2c06e4343887a13cc0d88d17077e138a120c43d0412090448241a987960852082c00500e601bc0d48104867f423c1e58a0c80b3016438e871900ba1c6a120d06b09e6122412b82250482075a051c84b002a3c52050c0a1014a028c39487270e3e136439540a18e4213b41f480a106861cc439987350a2a0cfc10b44ed8e961d243a684d987ca0cfc28b8216848313cc244843d08b609040934401800610020fcc32719de2f8a0fac1f903ea0a72269c4d91bb113461968d8b0639133e22381cd03961e8225cc2d70e7100a62c682e71ba6370c0b3804b0052128e11180c8823700bc08d896d001512666a684979aae28d2240c2db1ad1047608e82a103e2002a23cc40d027510a60b382e7085111d61e1803506b20f5406f4463870207bc65f444d896a1162086c06f021a01c21b3c0011b350d0e39b80a50e5909de13b88d713a20d8c4f0427784ee233c1b389cc84ef0d941b088c884eb0d0c2e8426d8e7609b413b82750e89015e33e863900ae1a3a225c089118d112664d8ee2828b063442440ef828a03bc5a340c38116030a223c7dd1f1a205a213c3270b46300c210c4b7060a17821ffc37118890f8e0c6819a842b10f410a43e1886237a21eec29b098a0fdc04a81b508550f360198f0c8777389c69643a585920cc466742c7858e045c1e6877a85e70dac6584117822e0b1e1d28776822f28b408b8c2b0576311416b8305063e1df43c1843505e60c9c3c2411781360dac3bf409b822e0b1c3b5809b02260eec3bd80a9190a16d429c85a1074a1ddc1d9cf3f05ae34dc74a42c7858e046c50542c787761dec04d83a50eee0b1c03f8d2b0ed21db41d9877d06262822163c3a50eee0a7c005809b058e1db41d983dd0ef90b1e04d83bb0ef60e943bb829f0ae2172c3b382c70ef90f760178a2c858f0ca41634115822a044c54342c78232044c02f8c6d058d0f3e21d8cf28137026c1dd877b06f61e1c1be876b08163d7c3b4801302a61dba04dc3cf0eea0b5c1d2877705ce026c2a5876907761dec1be876b053e045408980130ede046c0068765195e1db406a83a3075a0eac3c4877d088200bc189830081371da41dd877b0b3e14d4161809b0aca282409881890646302c3b38e130f09026e3b48781074a1ddc08b81150282051c3b781290382026c006835d1a2a1d921e7c3a51a8a1dda1e6c769001a399c3b243bb874a08a43bb43b3822a044c1d58a0f0bed0e9600a87688743064c74b439b83d61fba1afc3310b990d5e5f38cbb19990d4e100829103b10d467cd87f6868310e4660831c865f168c6018d94808f057c023431d887239ca18ac0f906ea02fa186c0331c9d03c614e8d1701e10c0e1c38f24841b0f241ab40c3841a028c06142b9853a3a7c742812a80db00bc036427984ae09e2154c341190d0a0628b833d1c5109ae2028471084d09a66af83d10ea908e61508990843b00bc78640ad86ba0ae40568b57043a2d0c11c8ab304d22d34135840d08162ca45aa8b5906fa3a547168c530b6a118c301849884d708e4559831d125d09a674982479496004c4974239960e02b45ab821d1686035c58c82b906ba079c4978cfd06ea3ac459482a91a9d08760568b5705720d741a88b07125e073410e8b2904722acc0f38d190aee17640638b4d1a5a2d6420480151a9e2c6211cc21d165224bc1a88ef305c608e210ec92f015a2d5c583835306a20ae41ae8247156608747498280843b2d5c0e68009169a09a468c90270aee10bc2ec8d7d1a5a0872134c1df03d609ac5ac840b1e3612b2123d00f163224bc58381e71a3215e45f78c8517ca003409988010282091c16b82690586292c19188bf1d7e14c2123c3471f6202747ab80271106030476340ad815a2d0c1b7892f0473005458c40ad85720d744978303160e0c34594837d1d2a16d42de8c8517ca180c2bf831515660d7c629840b16aa2d64197833103d641347f680ad0376091c11c435f862a2acc18ecfc90501) (ReplayFast.packedGroup 6 0x1aae198838e8d53004c49446a7802614f449445bd8756003c2c68d5f060a0d74686834d086a16f44118263178516f62de857f0b6a2f946f281211ba11a9617284051a051a8e00989268d4310246d7469f802e2c6a0d6c1ad08c3004c49841ad875630dc0c6832d0872169c60181ad0be6118234ec4031d511a6e1b1892885171d541458cb08d33005c589428b86ba0a2a34bc4090b851a5621c8e2a80af3c5c02b469380020c3c73246918cea3e5a347c0d713e11a3600988c48d1701fc0054689801e203229ec06d0a791a1e204849c8d0b0fd4341cc3b0b460dec789468181ae18f233fc0d7083d05f61ae800502f919f61ae8d5e8cf71e4c006882e8a7b14f47cb416d862600bc0b6453d8cea11046fb818f8026063a130c26101a614f233cc33107c519de009892c8ceb003c7d34455801e1152339c3d1072a14c226ec24d1cea0f0422084dc8ce3003c3fe4501802e3e9226ec3d309c6140426e466f801e200a0adc18d02b519b621c8d108cd70c1425b4669856e199e0b58665860a3aca331c31f0a81198621c86448cb710e432d465f83d63d7232ec18d1989184e19384390c25196e19383f5180e168c6d1465985ae38ca32bc3271c3a0d7430a46559aee0fd2329c1eb11e10f760e4839a83230f74575415983220562328c37b1aa5007e15081fd003d18861c5862083a3168c673415f82be0742326c64d1871193e1d48f030c9b0d7460482ba8c970c9c1e7464987522e5a323c25709c114ce1c383b70a66361a322c32719e1190e16b8d4a8c8316e46ae903e850b07240dd400380060a12024c003009118fe0018c948b97000c2e5456f800615ba24ec0030939157e001855e8c7b000c5fa463b80062fa231cc0030e4518de0018caa8ae3000c2b84635800632ba319c0031985002e001800a835306a46988f028c4f3ae469f8c348b2f165c4f6442b8856143a2e1c003053e31ea2b2ccd10ac90e36313800480d701ac2e1420d85ae029a088c3890ac20204106406b981a34ea00fc0031cf2007c72e838d001601ac08843b398760eca316c31f1a5518ae0018c7a8c533ee4164462786ba38b2229c45309d20c146f0445188a206e469c8db68c470cc40c68d2683f707ec256406582ce3a8c64f8da71ad601944124239800608e2310c0811e46398a308c0030ec518366af83d10b1917fe2058fc880e7054c6918073027114961b78cb08a1f14941e58d7888570e1c132c36f0a1d06de0db842a8307060c13245e1800622aa1afc18d06bd17461db89f68b9b0cb46a3441f8006107a2e2c18d1d69170e21a8c1c8b7f0dbc6bc8c2b060a0b5c60045bb9dd2008a2d9c01704e116c60f481e713b9112e3e28821070220a2044c0892056112a2cfc2370b3b004c49b4597802623822c7c1e70b1d164600b89b48b1f315c0994577839224da2bac1c911c1157611b88528ab72c1c4c48a1c8ab3035c17781f1170115564958013148d154e75986110e7112a62548fe7095d147e28f8ad08a8708dc0de4285850a12742884515806a0f0c3a782fd17d6145229ac08118a914ce1aa82b31a8914c61db835489a7141c26945279bba096e12d81848a4b0dbc1aa451987ae3fd228bc30f1b0d1456199820a8a1f3fd41eb8d7884e7101417082728a130c3c6bc4503800610146b9405986da13f402c4501870e413a27cc36f000913d618d8d8689e30b241988e16819f1d4c39e80cf0ec1127e0f7849f0b1113be00687e889db1e7400788c0893f370424f44eb801a25620f1c1e3001a00444a741e38f5e206208cc11903c61e9226fc7a5002a1fda26cc14f02a20a72267c03301a111e609b8f3d17f111d61c08d4888d310ec2f2445580261eaa11ac3af19a9018e0108063046911361ba9050888f00d40418f0c884b0dec54e438f831a0e3a05cc4350b2d006600c80b88097012c65b441f854638e220ec4f908b5106e00687d287db0fb447c43f1800235921f7c015120d024604880aa87db00343ec43eb802624aa1f4c01312390f66009897c873f0a54100439d9d7638342ea81df027e04f40c4814119f6066a1cccc7d0bc90e3e6358ff2870b08dc72a425984b203821a9c4350c310d0e65a9022868300343f2433f87564052154c5f308d10a660098958825f079c097428d92a2003440d428b860a3432140c01312a109f6009895a84eb004c492427398fe1092138c5b310f1099e1ae800501dd092e8128b1484931f2c3fa82371011090614c8aee817f07f405f4225881a0a3a10bc2db19d6378c162421393ea0012105c08308e907e621c81f8836308641a941ad865a0d020d4c43b0a65068e1998d1e834310f4506419d887635ba08dc2a3023505fe138819c8137026c3bf4117822e1dea0a6c31f02f605320bace6d08f1053609382bb056e0f4c103845e825f07ac569411980261f5a082c013106504061b18e2c81ef12841ca40cd83fe12b2062c4f909bd030e267844702fe1f52033c06701862b841be8af081870dfc1c08ad6814b05bc51f40a19342027e00988c68117004c48f4057870a1642002c24109e6122402b81b1000a10f4239841b080101de144827b09bd015e279843d067e015a039c27b1bad015e279906b0912089402b84c680b307ac2dd405789e610f422c906b0482096c244822500ae0a7428581a880af09040ba84f3091241ac12d822503ad)) (q (ReplayFast.packedGroup 6 0xb8c72d8bd1044a1012061c013001e10ec06186ed05c618ec2cb80fb046e0ebc2908323065a39ac57d46ed83d61b9431d8596818710ec3dc852504d232c41ae87b701860eec3d846eb8dd61b543768a77002a2422376cfa10c76165c07d8237075e1b9429081eb065a2a7a375c0170026256c00b843b0a0218ec2cb80fb046e0ebc372852103d61ba61968bac8dcb03ec11b86e485330a6453a46e7801e207a372c3af202d1b865b786e10dc70e8c2b046e1831a0c7473785a701f22f945fd85348dbf41944e046dd865a40ba36dc43b16411b6621c843b16c11b5e079842a8d4f2e145c386a717051b5621c843b15411b4e81085e5087622ea368c435087627a2353c32d031a387a347c95717f2256223cc40d027e04ec0ef814108f1198e1d78cd7046e16ac606861b1dfd02ce08f9095100e07040de863b046e288a032c0b3054201940054657881240a21f6c3ed0985189e1888c3c8a830a9420042b1887a0ac2262c43b11d90e3e2058f5e839f047c1c741138226073a238c43d0a8110160f58e0d03922482139c4050c4e09cc238829b0989168621d84d3875e134a103c1eb1eed057e202815e82eb081c0ba4539913e0cb45d343ed898a36640ae82548773020c1dc40eb839203aa1dcc3b913ed03ce19b8d5481bf00b404180f30772037a1f1c3091a09023e047838f0a7a2912047c08f0a7215521a5c32d07c502361bf808c811f0e3c2aa808f069623e47b386bf12050d2e1c78555011e0d2c06b868f14d21afc538434b8696269430989a686970eac2de834b149a1b0419385a70b562fbc2dc82c31a720d321a5c41107da29fc53e84390cc63934540408f8aaa035c353838f011e23e447b890306fa195a047c1e7011a0df42d0408d811e32841a5808d18951a9e1c78a3e8c2b18541ae8c528b430e3c521453981ae08a41f5c38f148102462d08bef0a7202421c7c0230026003c00b89251b0a1e92011c02307d50cbe1db856080470e3c0b786a70046079c197814700264154664432f99fe079c19746cf86ba3ada326cc0508c10e3e353838f0c9a1b360098fd68c9b004c1d580d7124a415432646c985da2c32321c3ab0c9918a61be86430c51198e21e86628d8f01e47aa45638062017a2afc6ad00d50cbe21c856280d7257c0f8894e8047008c0c78013001e005c2af816f0d4e0e3c197806b16890cbe009800f0f4a0c9c19746c583ce158a011c18f0026003c2af86a7071e008c362859700fe1b1c3d246c580261afc498455f871e008c2af859700fe1b122afc38f0046157c04086c5831e09a400780130d8e1eaa2afc38f0d4e05bc2af86c50abe2c940f88b148abf157c06b86c90d9710e458d46c98d4a2c42363c2e71ead1b161348da088430c9c21046c381ae09d235ed0731a2106de2028f3905ca06da35dc01712a91aae6e68ed28d2b005c5b4409585ca0252345c29f0ae118de5ba856f1021163e3fe856f16490836007880e832305041064095870e367c1db89f707a6414c0c880948ad310e421a8bc08083084c02082b08a570dec1be89d2896f1ed43198954871f008c00b800f00260942131c63d0f79094649286330f49008e082853d0046004c354892d028e01de34a8930804719d429e80230b2e01dc041801700260e3c4a788e504d21634131895f060a09444bc438f80fe005c009838f124a09a43548927065223140f3837d1e92163c2d081211c790e3e49c893d04d21634131893b060a09444a1432f8026163413183051c6e24ba0d6c00f0ff502f66068ce080ef008c2cb8013001e063c31b87a480eb0a7c345405f853e002a01ec43d09e601da011c53d007a12dc0d68347010201d402f8017002602f401186bd106e1ac42b484f91af20dbc2d18c03107e0c1468984351a69008e00980170652008c6cb838f130102f600986bb119a1aac4b74075807a06b404084b70a7a01d400b8013017a0cbc41b88390a4a1ac2197c3471fb60e3c4c08c2312ca2554292898a817b23344ae896b129a308c292897080eb00f40d68347096e14f402fc013127a20d44a08fe1028e14ac4a24023828e02f40f380fb1eca15a42d1852f0a7631e402f8ec705ae01d40608022817b3f6405e84391c260cbc2b446bf87563012295c32d031a31ac70944b7807a14f40d6834701021b0c35f8017001e004c25b806b0a5620ca035c34712aa1ed405e8d5f04c6079c1b7898700d6262a295c38f1fb512de15e8f79112220d4463894505ce0adc0c683051c3214ac25b46bf8d8600f40d68081068e005c00986c50d8e1b241c786be8d93255413489648d8f2324134903c8d8b3de4134893a8d8700f40d680810a7a1b0c009883b119a25bc355893c8d87005c009895d04d22532360c32718611afe41c8269106d1af641588351eca20f235dc013107500f6009803d10651ac6421883d184620aa2a4c4390a9100f635381ad02de1ac435d803d06520af40098017054a002c29e812d124a0d9c49881970676076c7c5818d0eb100f6009803d0606249a35dc017002607a4152800b125a249461483670ace3e2c71e46b9924a0b2c49346b18026005c35881ac8d6b0e3c49846b18d6224921c7c32d071d1ace1ba8f248d6309142c646af84d2063a2dec4350c99157e134858d1abe16f4182835d0abe10bc68641ad835a0412356c26912bd06b62aa81ad0d4d) (ReplayFast.packedGroup 6 0x3834820823701d50b3621c8bd2848f032c0b48b2115fa1684589420b97c2082c63a843d0cf60bbc123420b8006033e2b7811880fb10dc5588ab909362ada001c07d0006082c067885300062214001887700fa000c1058081071239d44458437046e303c60e81df0a9a14d407c86e301b1082e03e85170006228c001887700060b3410586d1109201f4343888b0aba219a166c2cd0006082c42942cd800621dc001888500061b441668237086e0b544288c27108d0b5611b80cb0c76157443942cd80060b34445400385e6000a141c011102909be00887e2819f0f0c2b040038006033c088807d068e00540088fdb083e1ef2136c011100d042600a902c819f000c08889b48167309458f400380fa027410580b30006284c20483470542033c1778401087e005447540cf89ba284a001c09d041602cc204838702120b34368819701f60a0c001830281430a4c2884003813a082c2048387021212440ee807d01420d1c15082ef04de0b542008ef1087e0bec2ad875106aa1c941ea83d300061cec13683b1019d0a0e0cb81dd04e205a43a24109912a042414184ae816702cc085c1ab163d02ce04e86d100fa082c36280b302160bbc00a8011125e046c3d244dd8022107c3e54399917e2802085c2cd00fa0274105810b0da202cc101841f0f3e03ec00881dd049232343a3420b841601f2059c09d0406042c05942cd80fa0b2e1e08441093a1374000905d059a3c641aa40b3832e09c424886250ca501f6050887d00fa1b7c16580a1137101f61cc80b30d8a028403e8bd717aa2dfc21b88bf17c22ba21ccc6df00fa02842998b3c80fb1b1436f80a10dd60e640a68b01014207bc36f86e10ace30340dd81c100f91bb649481cd167501f636282cb1d0e01f40648c988dd70284375840d15591bae14786de897f04a474084bf03b10e660f786e10a460e62370cc2d16711b7e05086d7a0c62c4a368cbe10d8b0bcc35845458ff600344944515845a1512121c5150786090a35cc01312e91ad60e485428abb10dc2ae8cc68d4f004c7ed463b886e36222a8c0170cf5147620f811889d7005c13e44e183ce21ba197c2371b1106ce7db8b12825f248400a8ad481c3412c58d40a18aa2028407082cb05c616ec03ec2cb00fa0a6c0d980c90e7d03866c280a18142379c57e80a1868e0cbc08c80a1002a0044070812f0f7e3ebc1c48f24825f22fc28e40e188721ed2050c32f014204443df40a1865e04645f0849f068204bc05086a704e20f146ef813506ea159c62d8c0d01f2038224fc4eb103d038624f8c1f0a0a08b427083db01c10d061a0890e865f0cbc31d80150222231231dc32f0d622f8431d80151066238435a890a865f0284358863b0d4e0cbc4da46a7813a2f84101819704e2042c312887887df3d1435342998532005c1f746b18a8e19ea353cfe5134519ee13a8a408ca72dc45138b6f157a07bc8344625942604bc07d87428b1328d400787e48b0f10d458c40a18142154617580b2894b09f453b40b3870e102419b82d48143028405982cb10f202cc00a88328167028405982cb0aa2161c2c486250949162605080b3059615442c382bd0d7200343fb4587802a00443d28625124600542b2c8e1126a03cc49b455197c235b4554451d97c21e8a252c1690dc2284c58f8b2103d21472234ccc91b963832059c0a1057a0b2c2a38f730d710286050884905e602cc0508be110623c14234863b094a225c446889910aa07bc1d78c171992161c44944a59e0a11a431d81e7033e129445388571eee2282252c015105a21147bb883e88d322fc3cb8011111904963cc800d106d02ce05080b30a4a09a4112812508d218ec2cb8f05094a217c432886319d220ba252c0130d6220d2234c2690a4a19ec00986b11f51049643a887310b621a4438843b0ca503ce21d90428167028477384a5014303cc4d980f3014204945f089a9016605343688469138902ce31d80390aa227ac4e9899b08760ebc60e8c17181a02ca2a8d05f138e410c4cb4125814203cc09287be8a3b0ebc60f851d202e15f402e8c0319ad11a62f285230dbd03ce05080f30aca2f842c482f3161e2c3431d8469144e0ebc0ad8b6e88d318ec0f7843b08d23324508855102820ebc46f853f182e156a2c4c63b1592280c1d786ea8acb03cc05084ed024b149417187550b7601f40258161024913b67d98fab101503ce05080f309da0bac0cf856489db13b40f38589117e1b6c00888088b130b8c3aa85bb0096119a2b2cbd1117d13b621d88be81e70bcc05080f309da2f8456a44ed802a2f8449040f3814203cc5f08ad3002a247a079c1eb0dca03cc31d8be1140103ce079847981862aa2079c153074e10346908def0279030e00884d48143030c050899f0026236c00988d9002613b431d8597046e0ebc66c88d48187030c079847914c2299c532832d031a15942c4447981e63df40798013128e3cc40f782690bba1a9a079c0f30daa11e47fb8aa088f3079c37285970c763e5a079c6d90d89030e17580c31e6210143768a3314c2299c53280f3065a1b5c52e8e1f14c6062423c46ed8186004c4a480c3080a3ea431d8597075e0894375d015158910167be8d0a81870bac37580c30daa101455281eb0dae2a8c8138908880b3e5c3768a9f0c7640541d7859681871bac00980c3132a0bac00780130f76))))) (q (q (q (ReplayFast.packedGroup 6 0x229a003c1b70db61a9407d8237000e03641e785e5065a14e402e85231c4a2b3a0dbc0031b21060e0f386e481f740545d7401f81d6000c489801f081a03ea0bbc40d1b5d03ee36d8dae803f032c0018ba5113a2db421d823702ee007c4e680fb0a420cb45cf417780062e945d18b9f065a16b20bac33f163503ae0ba854701d5042e446901516dd03ae001810b039e03ac567833f10d503ae0e7840d01d636ba0bac003148e005c0afc0031629055e0018f848223005c0018a46821729c4535833f10c103ae21c8acf055e161a066cc27163d02865f08aa880f7005c00887d0807f10e455a4003822200fc204838705a601ec61980a102ca000c01f8409070e3bbc03d82a10802110c050810b0a4a0c840d940a1800600fc204838700f630cc16982a11dde10042218157018e028203dc03f08120a840018401060600041c3843d203a03ac0668e930a62057c1ea83d100f505960508583097d01ee094807b0a4e049a03dc129009e014c03d81771f0609aa0afc40905a6195c0b2842303fe142c647410b807e0e1c063803f08120a840018401085e2efc19183871dde0b4c17980cd1866110c050836d09fa055c1aa848f06420e8c0e0810b0f7e0bdc2d58c0d1c8613b2085c0030c72042c1798a0508120a84200842f070e2efc191810b154e198c55d40a1895202842644157897a0db427e8355091e0f2c0eb8ec90482117a066c03f0216000c20482a108020c0c0008387087a14c480e83d507a212a4620850b01d6055c2938f351d1603320abce87025207fc32b40eb800600fc1818001070e14c41ea83d1188203aa085c00308120a84200830300020e1c77782d3064a2be45f0817502160a5c0ab8c330886132427f836d06aa123c1e58ec908bd055e21e8531203a13ec1ea83d103b612a462084db0305042e0fa815704a903d607a80e481d70bcc08c4095802a2daa03ec6d51519016627481cd08fd00fe01f8059161900fe02c89b300b22c2402c807d01d607bc01f8095161e113406340eb80fa09a402c815e812b03ac0e782690216140c0638065012a0bbc52f410b80ca2952075c2690a062b0c1218abc80b301644e28059046a01f41d881e716be2cf421c80eb02160ee41228b6282172d9c1238a23163e0ebc0088017182e201c528819f16b103ae0e7806514a1016602c823503d201f41d8803f040627044dc843901d614344e38507036e0ee408589c2836f271c16a899681d7073c032899e80b308d403e83b1007e080c1ce81e9036e14340ee805916722cfc50b8507059901660db86d900b20194075859680b308e422180c706ea01620dbc50318fa09a40f48273056a33240a081b6856b140c5ec85d084e7073c45f8a40846b01f401f8235048e2b4c00887f100060b947ab42478a4a091a11ac03f046a26a2123c2e106d609cc15a423583d601f401f8203048e23fc1658235156d0b560ee82cd846e1d72165cab5048e2aec28381eb077228040ee82370a1a1d72123c50304d22acc554824385de0254792407d85e601f4105cde715f9057e01f8df88217409c462407d80fa41ec4da407d81c2000c31c810b007e090c03e8ab914462d9c21b824680fb042c01f824303d601f410582cb02be0b5450d8a21093628920afc003085e057a165c2cd167e0cbc50b407d80fa2aea121c2cb04862cf455c8b630872079c122d0271269090e1658243039e09141058a45117e31f40cf8fb6841710e445f820a848b0b2c589843905f9090e1658ab7155a07ac21c8235a04e242a0dac1b51cd1042e1ce82350486042c21c86d684870fdc001815f876a0c32085c03f048a00fc0af824302150c6e00a8b1e82bf042c0f58e0d03821ac40af8e8709e6131c24542fd83d638340e08aa91992073c0a08129148108d615082fd046a31f431582cc85fb000c0198333076a0db428c82fc846b00fc11a8245955a2cd42d88cc9028e22fc5224235807e08d41228ab914462d9c123c1e71949091601f823504871ac41cc8247002a1594485423582160a8431586b102bf07ac70681c1025622fc0b58ab115522acc1838eb2807f089401f823507da057a11ac03f0006057c6b381c3098212ba01fc03f081a000c11a803306662a0c777842b048639ac2178375021a0ed417e801d048a0f441eb813d1fea077c25c82ef175a273c18d8b6e89732f7c5ed8bf917b908d601f823516de00fc00180170972298211ac0030c7208d218dcba71e5a2eaa11ac03f138200fc11a831a897310340a98d21027a086c257c19304010c6e59c8a1f16c22d7c36c832e846b0c6c20682a116362d7c5a78b5d002e29347038c7d16aa08d4796431b855e2c6c5aa82ef0ba109ce18d82728763334c001403f873a00fa121c083048500fe01f83b0885710fc54143b197c2165a1cec63900050e260a084b885f70704651423585de1aca01fc2fb071200fc16689b9136627144e382370a0e08d21c4c2fb007e10341c482690b8610ac63e840d136626f446289bf138607341ce438985f600fc00189b5081a0a841c48e071e890e2615089bf05de004413142fb8196103400180330666145c0868fc900f2046216ac1eb1b12307411b8c0d16ca346449b403f844a00fa105c1eb0bca38342bf8f8b11e63464527403f97c2082c01f82471a120b3416a904114a6134c52242d58b3e3622075c1eb1b12) (q (ReplayFast.packedGroup 6 0x11c402082b31fd211ca075c37d0c29016652680eb01aa03ac21f8059148e04446538a5082230dec188811082bf34bc75f415b988a0d7475040eb949628fc4798f9701d60ffc52740eb862600bc21881cd19c217a40ad8a471cca294c27480eb0905056e72681130746294c2208ed882af08dc1d68c4280b328fc5188a4d0a7a042c30688f300b2097c20d405980b2291c4798a490a7a294c5258c1d0cf216e42f4885d0226293c2f08629182241041d690931d41044e1b28e8c80b323cc29e8a5300b210fc18881130e9e293c67489ec80b323cc524853d14a6292c60e85e900b2293c1b78c451f2d016602c84e9039a409c528848303ce0d74731899e829700d403a41498662197209bc3311be9045600080d082270c446bc4111985e0aec16b835d1dda0b12085ca53086e2932084c3f50b46166410b40f3921200343ef40eb86ba311206ac3111b0d026e6c182f4812f0bac04d400781aa2c0404b80eb05c630ac1ae80d5000e03cc8398fe31c921b2204bc0eb051e0b8c15b830501aa025c1fd8b09003e21da079c0d500062c0a075c0d501d6000c57e80d7160503ae06a82a115fa03cc04bc0d5000e284201bc0d5006e0b8c1298aa6806f035407580970212035c01b4109812e035400382a1006e042431f8be104dd04265f08a0281e718fc7d9409781d6025c06a80d71ef1025e00380970b2d03ae06a800315822db45f0815701ab08a4003809b142e000c06a81f11625015e1b2805681ab0a8431f81b2819f026c522809b0d51031e1a28b12813708a404d80c70542000c0f8863f0211031e0038fb50137033c04d80c706a20a8406a40c781d6033c0798119054218d40638a6d05ca3a8c7ab8336818f06dc14080c71d460dd41918c4d04f903ce07580cf0136042c08881b702320fd462f8be508120a8431a80f30c9229da085c09b019e03ac0db82a10222317c5f281190c6a03cc4d188f7021629d2088c43b0949042e0f4808c81e73d947f240eb819e026c15083eb06a2035631a89b5033e36d458c40cf800e284a04dc09b019e035400882a1000607c431f84d481ab001c04d8a04819f2aa404dc00701362f842cb800303e20a8431f8be11f2503361b18f0281372f8433d4097854218fc08c4057839a0eea01fc19b1b66185a003c229007e001c589403f802a24a4003c03f00ae001c839828a807f015c01f800680b7292c0e78b5a807f089401f83ab04d20b8c176828f18560a2c3aa835d08720be436c8305069a31a45a781cf0b6a16dc0f48a4d0c0616a402d82f116ba0c8c6d88ce2807f00fc145405780062c0c00382e305da0a3c1fb8003168a000c15b830500ae32e45a540578006094c21c8aaf056e0c140018c1d17fe3054606860707462d241918c1f03d20b3c1ba8514803f0cb47054007803e001c02b809701ae15bc14183e301ae15bc6fd4097803e000c04b8057000e026c2ac83210022204204dc003003e015c00382bd002218da04bc057003e342202bc01f15f9008e21c83430c31007e00f80070006008c0f8856f00ae10e4008880280af000c0f8856f075630e45ff836306121e92011c6cb00460194003801f17c201545548daf0812015a02dc0f309e6070447740578756000c45f83f5183a30e46038bff019a153c61d8c0d06460cf404d8779162e2c6c58f8233069e0cac6e88375072e174c0e082cf0226170409482d701aa050404b813706d1008e0038023000607c40674023803e03ac01186a508721b6c56781cf14e1008e0758003004636bc20484970756000c15e8c3917da0fd46038bff0a9630ec191833d022a0d3c1ba839707ca0b3c16b805b00ae042c53a8c27046e05f453b405b983a30343c78a6d1752004c78b805a82170e5c02b8a6f0ee229c453a83f30e72309c0a58149046608bc2ca4057872e317c5f285db0baa30746068013028e3d9420b851b00ae016a011c4390db62b3c0118a7081d710348028b1a803f001c0af800303e2000c15e80110b1d001e003801f01d641cc83e40eb800e2bf202ec439086a2e2201bcbe11579007e003800316da000c7c04007800e0a8400f805d006e102470386d90d4100de065800700ba0a8400180eb03e2002c01b801f00ca41f421c81c1075604445af8b5d02162d3a088c4390876070407984aa82170d8474440fb801a1fca079c0050d9e084a075c01f02ea21e2069c57f0631017600f805d081203ca02ec01f00ba001c06980eb2002220a075c0eb200203ec0f482f908d103ee19f8bde81e70be46d740eba0020cfc57a40d390f2161c06983ab08d2301c0f486e881a70cfc567401f800e057c02e80d308120a8400181f10016032c0758e07006e070400f88b7070a1b4a00fc0030af6032c07983f5183a14bc6018c0d003e06f40c684d081e72bb4458901481a7000c02e80070542057c0f8800b019603ec01b81c101a621b445a85491165034e0e0800320ea000c1fa8c1d1c1a14bc6018c0d01e606f418e80d30dba2aba01bcea5006d03ee075815e81e7260c57640eb81d6000c43f40eb80062d0c2e68b4480bb2f84003401f80062d12003c0070222422c00380eb1911001e00180eb1226007c08581b7000e29dc4308a35087608dc0c189a300ba29d42048e5d0b5e0c8c47b857f033a02640de405d82b629c2003c1b7000e1a8421d827c800f001c43588a501e6) (ReplayFast.packedGroup 6 0x7d42bf820103fa284a0cacb21138e2d4c16d839a816b00640ca80b5035b000c0d740b58032000c01980b5041a0f3205ac019000632b40d6816f016906b600181ef0106072c0e185e50afe004c49b854311c106560d680190006065402c8a80841b3994040867283fb0204001834703ea08040fe8a1484031ad411b8dd91fb507f650d8475132d07d649b865f138d070e64e8232835b060400b80190cf6011c1324181842e0062020c0d715f9006602081810032025c105401983ba00640208d5b03021a6207ac3bf1a2e03d20c0c2250081039e5b58b6f0872039a0bbc56918c62ed20aec3ab0b7902fe3658b12808302fc67a80bf008209f46d08009003205742058c97093a2d145a18b330592168c601801708422c520aec019168a2d240ae8b3320ea05dc0c08b4703963cac35341819686006400b8103162905de59982c90b463694353415d8882364c1f88670827f199415d40bf8082035c0048019017e2bfc57e815d192e04fc58686bd160105765848aff13f6057458086bf15fe27ec584815d160219847f1415d81ae2bf400484410a5a3444586413f81ae045457e40bf83de01040ae86a301ae002400c813f16362c4c1938439017e325c58f8e77142601fc1338c53136902fe06b8b1308720c9c58c80bf17da01fc2d483530b2d04fe00c818102ee002464b813f0026069e82a8928827f2fb41fa85a91876056459e8929027e35441168213167505de2cb817700fe38041be862d0ce9060663e8bed07ea16a461d817702b21aa20bbc0f10d9905760208259003207bc22083f10ce9056678e83ab1a6504fe2f28c190afe06f40e48973071a25c2081c371000903c61be83f50c2e168c0c04041808209f46c9804104fa18cc33840dd96fa04e2062c3270bf9010602080c5016a1a5402080c5016a18cc34440c5808202d47be8041018a037400c829f192e41cc2b1859707561afc6658b8a81cf2dbc6808b7081bb010405a8cad002e2dac319820c818b010405a8cad19ee03142cb80dd001e2034319869481bb0eac6028b08818b010405a80c50ac61a52062c041003232b467b8c7d16122c1c19382c919e2300c4d985fd01e21fd205ac05914ad010602081dd1ac618cc22a40439eb629e2020c01900b202d407380c50b2e010420585c307560372020c5970756040c0208c0516be2d3c5ae81cb1d120d9449840418032165c081800506ba010c319804082070eac02380dd980a1a7a062c0b50032031420585c301ce016406e80131fd6198435d40dd88162be409f8031020603c4005817701b904fe205823b1a2e07d479340c581ce02d402c8019018a158c133804380861b2c21c8b5f17ee2d3a021ce2d0085031600c85631ace064c0e1813f080e18ac06282011d4e099c1b98f8b0d6d03160ac8407087a35d41d08d17053a144c062413f89e610f42038159034e04fc09e819302ba345c79741a789e6087c68b8b7c81cf02d402c8cad0032039c20585c30d31039e05a8059195a2cf434c801901ce18cc0238041166a2cec25981cb034e180463241a786ca24a2073c5630d3102d602c8cad003231f407380b50b2e1aa41d58c0516aa305c5ff8b1b061618cc40140b598fa158c34c83f5187602d434f80bf8c8a164205ac40b03fa040c05f81a706ea337c05a40e7995a31f402c80e70b2e090459e8e2d035a18cc34d8b1284830eac6658c0516bd039e6568c7d00b200642b180e7048203c434f86450ca22712078c63d07f22be4018810320760e8407842418ac61402073c563048102d608180b501cd05de54a83db152d02f631384b518dd02de6288b1e816b39f468b401980321552027c0bd0d69006600c80d7009e0a0c15480b50b2e09bc0bb8b12816b0aa400c804f066639ac2068eef010a02dc05a8255003a3aba154c04f000e0a0c02783330ada0462141c225009d096606b867a835f24a400981ee809f013c0d786c3003106be027801901ae0164534409b80fe1a32034c1bd187e15f41ae8c030135013e034804f03de1aa4137864e83030d7484b8c2a80d316740f7405388aa07ba027c1ef00321b0c14181ef0032133c1f88c45009e10bc1ae80ad0b3a014c8058a1480a710bc029900b143d014e3148c3900260eb47eb404f988a0c4c267800107aa014c02783bd035e15b40c0806904b10a3e00780130f750a2e009898e850719d40f742819672060c59e427d80b229ea139cf31160109be36c8bd284d740e403740198032178400340198032091e3518a42848b004c4b34019995a091400c859700b218741ec801312d225ec5fe8c72848b0064656859700b209141d6864d0d51091659f86bf16c1090659e892902022c4a00cc0590062006402f8d92803332b402c80310482006402f8699002e003c00983ef096e313c4ad40198062040c0fe838f0032090e19a806e848332b402c803100be1a6400b800f00260a6425b85f512b508e61548c5e846b0df460e8cf10b723c420acc40702b108ce5aa843316c108be7c58e0c842f000c0f7417d810205f2101c693079907fe0018a4283df016452141dd80b2290c11486b083470a3c65883f70345076e1f78381053106de1d78c04836713343204183875a08dc2ab405980b21ac20a4d0651dc205220bac3751a510166526805902e905f61c5835a82eb184c522411183be0c52020c43d000a))) (q (ReplayFast.packedGroup 6 0xef45998c7d16760d940d19027182639347a08c1d049e077c0f4822d07460dd42f484b1167a120c25684e707ee138a057c1c7053e0e64057814d077a31f41698b2505e2190c31a8a1485a70e64057814d05a60ef463e83c3853e22fc6e2887f1092190c31a885285a70e640a68aff00ba0bba057c399029a00ac16983bd18fa0f0c03c805f1a8a22fc2f283f505ae148c2d182c306460c9c605806f13820624057813102823dba1e1c399029a31f418142d3873205341de8b03053e017416986430ae228421decd8507310ece29f822103b209740bd83a6876300545c7419197ca2fbc16181910261085e00a8216875b020431e43a7805638421d0c88d002a20d2024c2a50052374c2c6808100910e7621e8dda873300d41a1c923061f00343fa40bf962a2c4c05f8b11163e284c19b8e7685cb059c363838685c70054589429d963a24947a18a1284ab05042a94233802a2c42109c015162906ce0068806834f00343fd41a396762cfc76d8b3682972cc476d8b2881f3003440440eb853a3a7c53940d1909e0e0445c40bb853a3a745394099925600343fe403f888200ca01ac035000e01941c68ee505c6068c658835d0132003400187ff0ffa200c400821f05ca00fa04cc003126224b449585a5125e20cc0c6803e8127000c2e5835106d500d61c68355035e03ac0498099001a00d41a98213046500d6006838d06aa1ff401a820d043d00d600680350465026604c83530426099204cc099126e08342d24099886602ec497409381d60e3428b838d06aa03e43ff80eb035e1ff40498441041a200c400867900661e52049c38d01f21e940758809068630740a58c0d0b721f2c2a180991d4100d640480d1062200d415d87cb04920d741d68ea11df616dc0498ffc81f303ac1c683550a2e003449681af071a03e449b8441041a24c44978679106600ce019830f1d1d03e649580bb125e307445f861b118a052c4708237075a3e5466a84d7036624ca05dc92b022a03441888c2f006a0aec69588e106ba0dd41be8237075a3bec64188c5038203e405d812881d703ac0d3817d801a0952075c1af071a03ac0be87fb0686020432d880282fb003449484f5125e0c2c45f846917fe23140f483a302fa24d2075c1af071a0a7c1cc800d0ff61ff4401832701d637143de87950ae2190c3e54399853e24ac4948931064e03ac6e288330c86021a1cbc64f126d0e367ce84de86ab10a41aa438b875a19021c3c1671b86128c1a4438582ce0db63558dd286d73bf44da436999663d521aac1671ba60b9c7408cb3004908261e8820886a71a4c1b5824c869b2cb45b18451168d0a1e4418ef70226409c43f81e9078605f444441138866389c0894087869a2312038c3331d5e01c4143808686a301fc2e5409183ce0df404883b30b010d362b888e08697080c43c4349824e3a046598020868b000c588817d04060f0c5894343917e1ef219fc3a302f90cf658088bf13710cde589832716350cbe21c8d7085570ca460a82ab17e10cb618a8b108657107c00342bf857e351a192c2d709e10c8616d84351a9202e41a48c16863b270421889be86331fe40088b10862b2c5c43c8b190cf22c6a186c0d308490c0e45f829f164a2c8c321830286132ca4595887b06962c9a181ca150ae226da17ec4411ac90be61858e3085eb2ccc2288b3c85e70bcc21a843b17890bc617888bf136d0bce5d9843317710bc657f82ef90ee371458042e5900606343ca42e19366313c584401f96462cac00f887a85ab0c9c50f42d3936603c457f42cf8252049c0e0816b08a503d614b80f480f701ec2c4408d83d60232018c0311bd900de1758036859b0e9c05642cb80b229fa15ac019147106560ca80ac816b02d405641f1800607c200cc0190159084e0018212856710ec10142af800626da154c40d08162ef214ccb1b086e2c82141cf531689099e1d68a2284cb24bc219893684c32d642188b5e819f3e445a640ad819e016408280ad0d6109661b78d790cb230aa056c0cf015a004c82a8dc4815b02b435442558ff610e4401424198ee17ba056c551019e19d420f825f06260adc15d82d7002602b42788930816f02dc58a4233900210cc404421f900610c440042178b0e2c4a02ec05d1601084e6178311017a0f4c57b420d89ee02f2101c3290caa3bac6034201866225ba0fec3f71bed03662a68c0d01b107e61b78c4480d701ac06b894a837f07ac548411183f22eea06cc5b9046e0eb467281bf022203620e3c2eb000d047618881c6819f033c57f80cf044a1012067c1dd019e1a8c0008003023a089413a41f981ae2e42067c1dd03f2033c35141f98d461474168867483eb05bc02c41db801e01620cac6b1003201646c28674816b00640018247016a01640ca8f7d0026184c4a241958032065402c80b50106165c04081f5002e004c14c83ef03b625540fc832704c107d600c84f505d631f400983f5084e24c20cac19500320a9431e81cb800606be3fc800d124d06b600b86e6832b02d400c82a50c7a06543378058832b196c00c418180061a8a05ac0b5030206b400c4181803206041e08203035d06060c0801901aa3df400c8cad01aa060421f82a5032a10020d7ced50231065620382990102000c1a381af20fe065421b8f0716362d3c49882db07b906562bb8194835f020404183470bca) (q (ReplayFast.packedGroup 6 0x8c497807700ba01340118fd50afe370c1c281c11ba224d202ec00700ba008c02f895312fe258c16d856b130d017e011805d00be249449383211259017e011892b0046017401a804d054a24941a5892680bb008c4978007006a013402e8023124e008c49584350046190c45f829f010e0f0a02ecd85006b00d4026c9230047001c072804d00460534171404d804601741d8807700be013202ec07500ba02440118b33167a0bd40dc83631625024663e805d1b9203940118075009a0124048405d804601d402e8b7f012a2dec6888e2d06c62daa04ac023009a025402480e4812300545cc407580ee0e14026c0231646039463e802300ee2cd459c8b3708da19e443e8c5f067a00ac03c8113009a17cc083818904d501360af8e9d208e02ea011c0e5009a421c03a823301ca013403a80910046059c6e181c1002a038419b8b1f03d206ec2bc8bef17ca0b0c83282d7014e21e2048c38500ed01d6026805f00ed013603a804d046501d6026802301ca05340bb8d8506060c22026c02300ee03940268075022e04c4048801518fa2c6458d8337162a11b46788239136a0c5416484690312168c60181df06ae1b04509411780ea01dc072804d022e071c19d8091002a04b40cb8b1904e22c6c19b846d08de1d6a048c015162d01d601180e5029a361463e83c301ca008c6c2814d18fa0a7c089863d031201d45a78b410122058c8304075805601dc0af814d02c20244127807518be190c16a819082c32d0c5a283272046109c2fc4131887a13cc29f817b08b605842394117887a13cc1ce853f02f606d422d402381ca008c0d18077029a017e6e981671b86357c1738dcd02c9008e57f81a301ca05344fd82ef01ca01dc0a689fb0056017c5838b0516120c9c23685bf1606044c0c4802319ba0df47f14113866a302a026c113009a03940a682f31b0a2cc43278b248227013411940b79096020432d404d833e039403b815f009a090408981170262374c0b38e9d002a01dc43c8b21162a0ca46ac8243075202dc1ba89b5080612ec0fd413184ba084c00a83a9087601dc58b88790ef231241948d591632067417b837906ee14fc0bd835d0b4e16ac0a0846717de2f9481f81e503c231e4098823105ba062c2c94243865201dc2c085a318f2339c16b869d163d044e120804d033e097400a887908760d1c08982b2848301340cf80e51b0a05345e883c2809b01dc072815f005601e40268dd302ce3a7436381070485013603b80e5009a067c120825704bb005459042578876084c1d48015066e301a120c02b029a2f441208b4b0122190c4e3807514490906015805f029a090404883a90b7a3ffc0b18b54849f1b1c7ab89c1137e0e244de424196822d0c5a28c5f17da11a445f832703362fbc2d481df1376062466b83571431013603c802b02be085c0b381c71af20dbc1eb8af30099067e0cf8afe842f02e4363419f802a067a0e3c0b900f20ba42dd419f95fa039414f82731b0a2c0c0cf8635038e058c50841c78c9e2e320cfc2e1161d05d674f904701d50596242842c82c70c9c36085a70b562fbc2dc82c31a7238fa0afc16303a5039601a830e81bf129c82740af85ce059c6e9858d0096009203bc077015e037c491803505a203bc49240df81be02bc03b803505a2039458e80ef83e2107a072c07701be00d408d80af05a2000c0778015039a000c7b88b15049e409c7a084b1092a077c1ba8c5d163d037e0578077061e0b440d140af80ee03944918927006a046c49789310592168c057892b01be19fc49240af81ca01dc4918035023616940178347015e24dc1788f0c815f0394491893300ee00d408d892f0b4a02bc4708237184e331c7208935067e2312072c07702be00d408d80e502da059407783b3088200540e68f71162a393460985db074608b42ec860e82cb01dc0af8035023603940b6802f068e3c3400a814b9ee2044e45f8fd281cb01dc0af803502360594089816500ee057c01a811b038607f462285cf06ba0b5c0a5834d168e2cb40ba80e4829731141ae811b039a052c1fa85a301bd059603b815f006a046c0e18165002a17942bf834705462c8458e81cd204e304c2a181e703d205a422789b5163e0d142b8828682cb145c03b4113802a2c8458e8b1902262c520afcaff16120c3c03b811b160e0b242d1801501be2bf2072c1651865037e2e782d71916057a057c3510c72037a03bc077125202bc17140b9854a0eb203bc0af073201dc07780e5124a24cc4958007124e02e429f8167125a0b6c2b580e0817309044978e15057e02e2072c01501ca02bc36540e5802a0e640578077042e3a9429f81c7033e08840ec825d04ae2c544da8b1d1c9a0a741d1802d00fe039210bc0af042e005405780770bb617641cc81c7117e03bc58c8b1d136a2c540898c131c9a073414e8b21045a0e8c24184e70c6a0ff42714077838e02bc1cc8347054a000c1698925124e0d2c29f819f02823f6c31e807710650d2e120892f17da0c1c2d48dbd106618f4178c8bf1fb50b4e057834b05a6005436542d387320b4c0e380af033e0bc21a5c2d3038e02bc10b834a8767005458e434b917e0bc600a8003068e2c447e9834a85a70e6416983b31d490b4e63e81c7117e02bc1cc82a5068e18f400a8fd2838f02bc10541a3802a2bf2057c399029a02bc58086ed1252) (ReplayFast.packedGroup 6 0x35e405d81c510f222144418f2910f907160518003115e22b4447884d10b2081c45441c39b360e846cd81c50386005442b41c3838a366c05181c3002a229a0e1c02f0046070c43341c5805e008c43380a3108a20b40e1c237183a303417d81bc824b07ac29b40b782a605d469140a3800621ec0e18125110a02dc30980a2816f070c0568e93114600bc1fa85a301460c9c05b8e1b002a20f205bc8a51b4a02da051c0a310f904962ff80ac8147000c05183531135028e1a981c50146087409281c304220714051821d1cea0dd40e380110f35071e0178d4881470d4c04080a2838b070c0e280030782071c000833920b9071e04e8003072a39d20e2c441081615020e1c10710cd06ee5738b10837300b410741b5825204ac0bc84d883570d740028826819b033455541a581ae068e00a8fda833f34743048e9f024600f409c419d81ae2aa20c5c223044e04a20b0ce930031045e6a182048217005c4ad4101804614f203ec00d0fcd00ce1e98358805f00bc01980230a7a073c5228101005d00ce019802f0046042a019c02f006601f448c4033805e00cc01181171532004c13241178046097c348407d8046004c03e4033924a008c7b9402f8316070c08b8033015a062c0b082a3085e054c4fd802f001610042968e831a462f8409482611e9a067409c80e3034a07f40cc8f71051209ec06b84e507820a0a0cec1c10546002c21781df043206ec2be868305063994040819780963d52017c02f043e00342d240338316169400a8f7102c210bc019418b82c2045c0c58197093a102c05a419782c2045c0c5801901aa0a64085c0170215062e0b081170236054c7498e831a4604a40c58311099e02f415d81870323121c2c2418b82360e320baccb71ea9058608b817502c105f6006893082eb31f421c816702ea054c29f817d126105de10d81f71d3d05d60ca824682c331f408b81611646059e0018165881a058e7e4801882c306540a9853f0a8901ce13c807282bf111c08e8acc829703ec4904135a0ae2aa208bcab511fe10e42188aad1566415c55483110b1a0832049cd1d1d3e049c09581d509b101be0118691012604046e28039068e0a9c03c80131066094403781e71fb5024e0118555020e01e40808092820f073c03c4101820210e401181cf05d6001c1654071839e01c2080c439004610ec4c7843b0872004c55040f3846207140de40ef91a2158a072c00d0fc103863f080db801a242a033c3f518762b844d6806703d61d5c7fc8deb1c1a12c46878ade81a7106409440cf804629a40e78b94819b008c52181cf166102ee19c82fe814f1fac70d87e4812b0334493409380260e5a043c0230d2101e601181dc80ef005c038c02300b101be62f8cc917de2f940a08135014e062416b8fba80db073c0f74065839e008c0f74051851e03ca011c06d00ca01b40118399005e046c1518051085e27ec037807105060c347a64071885e1844130406f80da008c1518051085e18441cc811b13f600bc13081c31e9a08741e0808120ba0c7419181d10b0101460438dc900e206ac0438023073201bc03680511ca6033a028c08700ee008c1cc807900da046c20184bb06da0504474812300a2119c58888791636077c7998622810f01dc011839900de01b408d892315fe2c0c05d8afd06c638b41c28b0c80df01e40498dc900f201dc011839900da01bc0498095010d024e011839915fe21dc584859b066201c458684631c3e26cc5878081043901e60498dc900f2024c0388023073201b472980cf05461a045a440cf80460e640178b1516222c7c0f4830d06f6034c220860b16423b5c58d409380460e6403c806d12462bfc58180711ca62c340808afc810f22fc4e24051805e0c4c02885ce80f3008c1cc807700da36ac08d80b905c901c6036807700460e64037c11b070901b60118399023601c4037806d01de27ea037c5e50afe317c5f280791b8e01c403781aa80f3379c038c0230732046c038807902da3dc203cc11b038501c603b8023073201c41ff806f1b922c7a038c0bb15f901be03b80230732046c151812d00da15cc34382ed083e10bc5ec806f10f22bf45908b1b09c23074049803480df107c017833300f239740378071021a036c1d3406d804601dc1cc811b054601b44978931125a249c043892b0cf220cc31e83ff0123035c492408780460e6408d8077125e249c491893103f201d4048892510660b6c278406d80460e6408d806d019e021c0118399168202ec33f8b16810f008c1cc8b05068e22fc81b841e80db01b404380bb80ee0e641ff8022810f005404340958102107a043c0230732046c196406d810e008c1cc806d00ee008c1cc83ff054618f408d81c3012222fc60e836b0c6a005401aca131fa600d4590409180460e6408d807703860ffc151863d02be0d1c05c8217028202440a58c5f117e178c4db8481137d024601183990236070c45f8f06810f008c1cc811b160e2bfc584808710ee0d7c16b82db0b9e2bf2043c0230732046c03b8b0708da057c151863d07fe2bf406b8b03042e050424085eb0bda0c8c2918f0f181501d601783171cc9017e10a827f1d8901360af8174806b08dc1c54023804624a4003804d006a05ec6e9802300ee00d40268131029a09bc4928931124e0c9c70d892c80bb0b6c70d856b06522102026c0231252)))) (q (q (ReplayFast.packedGroup 6 0x1ea02fcac101ae2af2002c043087a04b402f8009010601fc04b852d00ca029c002808b09da032c29580dd04ee08fa06ec49f051a14ac0f5808d04f1032e4e68ba3174202945ce408b81ae078a03ec69514ad017e03e800580be001203ec09700ca01f40bc8ca303b23f241fd82cc80cb05ec29f8ea51cfe3a2c0a7806503b20a4423980dc80cb14fc0a7817b1cfe022a019caad019600cc02180a701be3754032849881bf035c00a8499210e074c02e89168067010c07780430196029c21e80df1d8a00cc6ff81ab159a05d408689a881bf010c065823b047a12640bd8e8b01d5032e02180df019500ce1b980830066138a077c3c503560e8c1218acc81bf003407b40cb808613543f240a7814e059c06580c3014e059c06580430681032e0539019000d029e053806c80bf025c68e8e9f077e017a053c07d012e05ec0218318812f0064152822a800b0824002408b88e60ac203ec07d1a46006203ec2a51a4608aa032cddf078a020c016817b1d4a01947458ddd01ea0762036c0431b59019621e85411d8a037c10a404380da0a7c03e822b023a0194556808b012e010c2fd408b853e01f4115811d00ca010c0038abe80db01f40ee406580fa04740e7800703dd010e03e82bd00da010c14f807d0456040c0328ab7000a0d7405381f70115029e14f807d045607e46c0810280cb040c14f807d04560474556804303f201945608af1046230346b089af0d16029a032c29f00fa08ac0218065158e071461d8d511219019614f807d0456047455680a702060a7c03e822b0086047455680650cc22bec0f5822080cb032c032836503ee03ba081c07d053e08ac15e821880cb032c7c7856280871a5c14f807d0456010c03281ee8087040c03e8059039e1a5c021843d00fa0a7c1158059039e0fa4125822d03ae0c7c2eb41f9853e01f4115811d03f218e408380a7155908ae64b80b483f3000c03e81ff00cb01942fd407d836a07e403e802304560c1408e814d155a008c119800d065e246a119c32f0fd901f6011807c84570aec21e83d308ba116430684b483f3047400341d1887a07420dac1b502060a4c14881d9194506d62e1843d1842053414f8c97012606d40e08ddd05723a2c0fc822d046230340de834283f310f40eb84571e5d075e15d83c91af501f6488862f1222053403e410d86fa08fa07bc011121d02961c0826a81470a54556401d87ee3f2200dc36f1af2006c00e802301462a9a00ec01d0036000c0288a330087004c052401d8036000c09681950456029200dcd79060a1424287801b06de000c6af8d9b1856020404182d701ee165c00e810d155a0654021410d86ea000c086857917de2f9416289d517623d9453c410d8a86070415f40f7860a008c0518aad140200761d784c5003a16aa052c90d032a24ea028c0230149006e028801b06de000c6bc80a3032a03da051ce931a3a3f2420583d7098e1222028c051003636140a5401b80a204346cd8d790102006c0cb80a31559065e0568d2302a634740cb40a380a2006c051800303ae24446c2807c80370dbc2988d9b0102000c00d839483af0dbc61582d71af20c14119410d86de1a4c126405180a2000c03240518006008c02880f7848a2a12028c0f700a21ae403c405183f2014207bc259064e0a2c03c40518046014200ec23704b9006e6cd8c2b0a120d9c6bc8e630c72000c29884f9076e0cd47a3810d07ae0afc00d801d1d8212241a480f70c8e075a165cbef00990afe1e883d7091d0aae008841f0fc1029e14a8866805f00bc0534035805e00d202bc02f00ad019e017806680bb00bc02e42a1805e11aa14ec02f17e109660178258853300bc3424295805e3712101c02f040508e60178238851f00bc7954069805e01a211ac02f04690a260178cca82b300bc0ac4287805e1122084c02f02110a0e017908884ff00bc321427b805e177213cc02f0d1d09ce01783ba84df00bc70d426b805e3cb2132c02f19e109860178c7084bf00bc663425d805e40fa12dc02f204d095e0178ff8849f00bc706424b805e3062121c02f187109060178756847f00bc30b4233805e38d2118c02f183908be0178bec844f00bc6094223805e1192069c35d18560b5c0e0847b01a503c601780f0844300bc478417582ea18d210fc02f1835087601785e4843700bc72441d38c7a05d60e98023054a05d414f81348433016451b4217805e177a109c02f045d08460178cc8841f00bc6304207805e32420e9c1d3054a0a7c12541d38542074c0f78207053e0a840e7801716222c843258b1a83a70a8c0e98a44840f0a940ba8206841b088c1108f6e840f0a7c24c41fb805e0aaa0e9c29f05461a620bac3f902c503de25080f700060e4a0a8c2cd015a054c6518d231f9208fc12d840b073e04e2098c02f1ca1012e0988887015a054c0b38fc91a46074c29f840b02ea00f4025887b10ee2214445887f111217d40c1887d06a2214a025c3b9009504c6056815319463a0c29f82cd192503760a8843d09b23a7c20e4073805e38bc6fe404d805e317a01ec0ad1d2613cc098804d02a6328c1668295007a01cc06e41f7805e38b20eac02f1a21074627b851e839b00bc2ed41c5805e0fd20e1c35d039a3b6a05dc02f106e20f402e883a8097070c01188671a3a020400080031a46054c7e48f5502ea0fdc205804b0a7e) (q (ReplayFast.packedGroup 6 0x2240f3809b01020772044c081056a00cc6c040818066008c0408ac08067025c019816516ea006400e812702520704044828f0551013e00e809d009d02c600e809d1946128c6bf4097803204b45818081955e17fc0404089824604f4074813a81032abc00e8ca303822d2403fc3810736049416b80c11afd01a60098078809f0e44256403583ce026a00ec04f00d2007403f8081006a025c5154035806a008c0278069003a02040d289c91fb23f7c0e781c901122e92027c04f006901c60098a5a809f01a400e80811606013c3668070809f01c40588101022a01a400e808112563c1c5a1804f169501c6011801d010201c4034827c816301c4034801d010202c401a802304f900d601a8069206902c60588069006a004c46140b180d2007403f8081023e165c7ac81cf00e2004c034801d010240f44be81b712f501c6003801d00d20204038802305a219c40ee4071803a01a401a8081118600dc55682d109dd01a6034822900e1022e1688fa880e301a406b8afd000e007406b807100fe04040b4802303ba08742bf81bd03922492038c035033901a6038808b006a02c455683ab00d2035c0658c05159d032e038808b006a01b4058c035011601c448580d71552045455980d71552000407282fd188a2ad455d835d188e0b22045c07902de02c403c81cf00e2032c494808b167d032e03c80d704ea01bc03440b180d2008c02c810100e2035c058892515fa022c59040b18202003c11885b9002624dc0ad87a480e3007403f8071004623840098c1080e300d482c4069806a015e123805580462aaa01ac01d006a01a402a8057035e020400c814d1651015602b805500d22caa02ac445003a02c402a8069006a0074040801917c2328c0a980dd10f608340758a2880ab01a401a801d01020064749805500e22f846518d231d0605ac0b980cb03b20dc415d83051d662c9a065c29303e6066473d4071888a02c400e4069803a020401a806901ba0454058406980e200d400e8081019601a459f8b4b010200641d589370b7a2d6c0a680f880d3032c00e8081003201a47e4840b16660a04580406981960ebc01a801d010200647e48ca30816070406f8b091e0e08dc03440df98e616ac606854316061cbc58640cb80e20074040801900fe285c5128fc90816286450f85f520e101c600e803501be020400c80b11f920fdc1f88d2302d6032c749807101de41c413f8b3c81df03d40774071806a0074040801901be02c47e483f707e20af47498b3316863c1c81b8295064e21fc038819a81eb03dc07a8b350e5e2d3a07bcb370e5e2d5207ac15d03ee2ce41ae813e81df01fc0408a17143219b450f40eb8326044a06fc081036a0062058c0810032054c6918e830692038c05881388197007404080bf8bfe006204fcbe116d100d610581a50069025e00a88e6806b00d45888057803a02040b24035857a007404080191d2601fc00080351fa6284c4928b171f92348c2058177017e2c6c58f805703062c740cf8b20806b0074040801900fe3f4c5098925163208c404b8169044e00d458e40979d262c5c11785a9046216e40008097163e0dec14485f707462c4c2208d231636199c18040978816127458d86c1162500760d2801d1369010e05380ca803b010c00e8007136d022610f85428063021419a80308087010c00e89b88087184c4e0403f8086006c042403b80362ada00ec09f007e007408a8097136600ec04489e713ca27a44ef80df13b203740c187c3001a234a06fc2250039022601d801d011203ac06f822513b503ae00c8e93003a08944eb40df803200744db8253071203f2044c01d0076037400c811501120a6c14b81851d15022600e803b01ba025c04487c703aa1f02065ce830195037600c81fd1f91022601c801d0076006408a80890197348c0a9836881133a0c00c403b8076008c4d4403b812e007404480591376075401d4089811226a204dc1c9049d022604b81dd0136004c044409b936608742bf801d03ba0a1411488ca807f007408a810106a6026c06580dd08820fc46518d230a4e00042208e8f007e065a06ec1011351033e3af8226812f025c04fc9b3003a020c2848353068e271c4e18fdb132e08dc1134097819e025c04f80cb1f9226a2067c097081626a2065c0191339027e04b811f0136000c1a39035032a26da04dc11f003226a204bc02303ba027c04b809b0109025e0808347010608742bf89971fb61ad44e3401d8196232400e89ab00463dd200ec0970196113c1a380190bfe032c04b844f068e00645f080cb13a6025c22783470032272c00e80970196113c00082988197025c7f840a79946054c10686c6812f26d468d81a28117087c35a40718312044a036c27f155901962a5854d0b6e16ac0ac403382a60062002c10700e200cc21e806500da0014151861101162adc04b804315a60dec1a381ab047d025e1b0801503ee247a045c43d000a041c0388033054618441e381a080e30014749809680cb01940028e93020e00cc22390190b92057a032c1070086025c032406d820e029a017c023147d00160838005057a029a002c005005e111c01980430996008c0e780590046151c067402f800a00bc083806c805f0014021807100660554191802f159a0d4413289aa805f01c400280332032010c0aa8323002200ba032c0332032) (ReplayFast.packedGroup 6 0x164152821d045e148c66d808900d621240a2814910de2fcc71282a1138a077c1ba89bd0a0a3162044c003136e076c033c0671372008c4d4805f006a1efc01a80d502a101a655680690039019e05480a500ce3f242058011055e000c04482db038e15ac14e844b00660342044c0a501523a4c157808913c502a605280231be6019e05289b50036270c01189a91d2626f47e48ca30816070403389c506ba09ca052c2af032a1a3405240a78036031a052c0791461027e0f3824f0242084202ec2a700ba080405d407b806601ea000c0011c45025e00082aa812700040dc40918002045a047c0010565023600083fa8117000406c40898002196a042c0010405020e0008108810300042b1407180020942035c00104c501a600083cc80cf0004102405f80021782028c0011c41013e00085ca8087000431e4041800215ba01fc001195900de000835a80170004005401d806e2ab400e812e806f248407d80358002107a019c00103a500c6083810e8053008c556401d803a00dc571401d80020a5443381d3029500260008632800f0cac000c035000200cc0ce8033068e001c00c400184520002003cbe10003001c00e8009000200cc1a38029006a2b6400c811f006227cc046896080630004004802900660d1c01a80bf15b1002601a80010066001c1a3801d013a002424880310032019a018c00700660074004825700022cb40208031003a002403580350002027401f8adb1a3a013c1ae82bb0086065a027c03500022b6c00e800700660bec82d4041800e00cc00e800904ae07ac1bf806b0002090411f824f09620d740e08041091a2f1a018c00900d601a401a80010066001c1a3801d15c62f2c00c8031178a01040e0828e80630004034801d013a01ac0198347006a2b8c00c80070012095c5e68d1d022a05340498031016d0026004800100d200cc1a3803515c600642ff8bce801300d40008033068e002456e80bf179100260048035000200cc1a380191a79002603580350002013c02f8051001217fc56d4009806a00040048c97000a281a02fc00100662f0c08a8005176e09fc517404f809e0004597404f800e01ac02081c1049e077c236805f006607342ea8347081603b4822804e80d700d4000803301ae0d1c565801900d617fc5c9406b800200cc0038347003a0dfc12b828f0482086c2f8811080d3017c01983470032047c0008007003a2cac0df8b2f0816261202fc001006a2aaa020c12b025205ac12a4035808200d4003801d03ce084201ac06b000200a403c814704522582000c00100d200d2000c07100660d1c00c800701ae00740008fc91946054c1fb840b0382029411a8bad0cc22e62028c033068e3db400e4035806601440ce803280530204019801d01e200a40408269006a017c69e40298102007404e802908520e1a040c0350066017c0ce4035806a01ae0208091006501a6003801d03ce01a409981c502820074019837d000e079c2d1853b058a3eb4055406997ca0132020c007003a079c011809b03b900d603c8007003a00d433e8269124e00740868032800f00cc00e800700822c1413480f115fd017e019834702c101060208032800f01ac019834701ae01a452a800700be027c00e803306fa0af406b806b0f161e340348a55068e001c02f8001009a07141328bef190a30ec79f834f05ae0b7416f83df1afe3f241f980c107ee102c29480ab015208d45bb80e716e207b407f4071803a03c4019406b806601440348a3f000e2a9c5f08afe80d3001c0198347023e0064553405181e20072003c03301ae007400380f115f9001e01983470046023c06b8051000e2de45b481a916e5001e00380518066008c06b8a3f15fe022c57e403380d6014403580230066000c0f7806b003a079c04d80330102006c03581cf003a01c4034810a810301c403581cf003a079c110825f046e264a038c06b003a079c01980830aea093a035c03300d601c40428089012e065404082d7016102060ca85ff003a0a1c0ca80a708ee096c0ef800d003a027465181531d06377409c81d90102201a053c195003a328c0e0839b16c6006c18d40a5803a0e041cd8fad0249025e044803300d601c405280970329010e00e809d00850296019806b00e2021400e80a7126a0e0405281c70195029e019806b00e2022420580a68197249400d8932814f3f240ca40979d2624b2044c90b010a00cc03580710112003400a8aa9155a36140e284270fd900ee01d8aa88113022400a8aa900360d4c0678ab68113020c5004085806601ac0388aa7003a06547e4840b12462c245868015001a0e0457e87f503fa354c58040818526029c0cc407180062bfc0018927002a000c00e8aab14862c4400d8b2d1f92102c790825a80d700cc001811f0c0a06543514069846e097a019c03300e201a4560802314b501a60358033010201c4065808903e201a41768acc80e300cc6c08cbd003a079c13d8071013602042af4071803a02746c7808480d700cc00e807111ea01ac04b8013122a09ec4bb409783ba00cc0118aae80d701c4040803300d6022404b81f1019729ec0118ad6812f00cc0348ad704d22b32044c01d013a0214019891500463f0a035c08100d6004c356894e80d70074019807111ea020415381f1013601aa038c033158224fc01180708103020467a892b003a))) (q (q (ReplayFast.packedGroup 6 0x4c49b892d1066051c007c5c5126100160018017164a003c00280190352033200bc003001e001400c8b25019a02545884005802e008c5558b2320662c440028003053e2c9413f8a15005a0142002c0030ff2005c5918b2520662c4414f8023155606a413f8b31142a00140008b290616007a00bc2eb001f00940078b231556005c001801902a6017c01a82cd009e3f247418d231946102c0e08b2515fe2c4450a80610462093c4db808b03be2cc409c81d9007a038a00bc0031556006402f8153006a04a40938e830382061c00b80e30272077c1278afe802f0c4405e81910575003e0078017002a2b2c00a8da8802f008c00781ba802b000c0b0400f801e02bc0298e531645002e0b180038016000c03381f5002e002c1aa8014802f002c0248015802a008c09a40158016018c001c003002a002c7498a43002e011c58840158006015a007c05f1645002e0058003001e005400d8aff02e22ca45958b27165a00840e685d5003a2aac31080b5165e12cc039841302820b5c3348126804b008c1234015801e000c152801500860c6200ac00f00062cac007800310f62c440058b290b9a2c8c01a8318801f002c00a8025001e18840108b06804b18840108b08801f00940158059002a006c1178cdb004600bc236800f052a0cc41d2822306ea141401b84a908160ed4556400f8056016400a80230bfe219c0078aa6802b002c01281c5180600ac02c8023005e0a94013801516be222455c8b59008600fc40380c516790056017802b00b200940058027004600545aa8ab3110600fc3098b36802b00bc0158059004a009c00a82a500762214021817d100500ee1178cdb039a17540e285a3003611b401d8055082601142598327167600fc443405585ae0adc1828d251d6501161f082c0807711b40e685d90baa071460180230076219c25980730826050416b82cf056e19ac03440278046002c0138ab3156a00c455c4027852a07342ec801b0016009c5b18b59167a0d4c5b38153059d009e0e285a30036002c0228b5506620b0c16b8153004e328c7418584808b0a540e685d90baa006c0188b5d167212cc1a98b6109d211fc069847c806308bc66d81cd0baa0cc427883a508da088c16b8493056e105418281411b763aca012c02b00b2008c00a800b054a2c6458d8aa9006221e4278815300a20b5c0938025008a32da018cb1b038a0a940118aa900861fdc0058b191806031401f8b12805700bc08f819508c20154302814700b6041c445803100560cc47a8405b8b8a041202ac0330ce900be00a8b17169e00bc02a867700b101560058b4d00462ac4004803f0ffe0be459a402f802a2c5c5a7888100162d34278829505ae2cd42e7892d001a1ffa00ac015005e015402d80351669016e15280431f7e2202017c2ad002b005416d80550022200c27880830f2a0c1c02f87fa802b00cc01a8015005d01560058b4d0022002c152805510262e240218893066209ba02ac021054e002c00a8f99017200d4017c05d04dd00ae011800b00b500760118003048d002e001800b003a015400584f5000606ea00ec00b09ea000c01580b50c420072005c00b032a00ae27a8a3b0719002e017800b09ea01d402c8023005200ac5548021017201aa015c02310ce07ec015407583ba008c08d8097068100be27a8afd001628fc0178b0102363eca017c4f515fa002c0178aa7147e01d41938b0880eb09bc7498b048017002c27a8f7c801701d427a8077023e065400581470b66083a03bc0670016008404e8347169e0b1c58b8079110101d608f819509ea179a035c023018500ae0118aa8803b01d403e400f80560a94021800b038a300c0078ab50fc22aa45598517018a2ab2007c02b00ce01ac001840f001e01640058021054a0e7400e8ab51552145c5568571036e2802015c2a50086002c061400f8016047c0ca811f001e01ec00487e0801718e4011805900d60a94005802b00fe006c03b407f842e06b203bc00f039e0924125880480d71884010406780ce01dc0354079831a0cc40e2821d045e081c10782390b4615fc66d81e903ca07840a1851b17360b0c15082d907ce0e0c2e3858b0b2a18c4079817e80d7019c031905680cf019c02c806300d601e4433807f014600d42eb407f80c601e4033849880f301ac010806700b2018c0e7807904e201fc0b48621016501fe0338079004205d408c407985ce0242035c06700661a42033c063054a008c033804306aa2aa2033c023015e2aa2031ce93032900860358075032a00840358075032a17fc035807500ce018c0ca8ca3038201fa031c06b00ea06541368063163d01d6001807500f21fe2031c01b054a3f24205806280f301ac03c802182a60a940288d23008a00840c580c880f301d40c0806b000602b43ec80091a0d018e0a98051194606c42518063027101d601c81ca80d7019c03a81e700d601e4001808480f3008c0ff406b80ce01ac03ac0790a2e11e430f905700f2046c03a801d1552242c559801b156e070c622407980f2000c55580030046290c03381e7010b026c493407980f202240198867010a2ab2044c0790fc2036c03cc067004601e408380890036029c04f84eb00f2079c04d808f006620ca04fc0670112006c28080788113079c109807880d7008c04f805880cf270400189b700ce06544d48107138e) (ReplayFast.packedGroup 4 0x328c74182cd009e07646e7835d03ee090c1338b66803f131c68e84c2803b075459e401b802e0014006800b03aa24d459e816d0365002e205800a801b005c002829f052a09fc117800d0096214c2d488830c6a1e540628884801b0a54078884880030064011801b000200340468a00801b0064011805f00d9000614f80150036005c0028043000200fc205801d034e005c002829f000200fc205801d0086007c00687ca803f005c002829f000200fc205801d0086007c35f8b5e803f0eac00b800508220dec39780650b7a09845aa8803060a0744584815716c10076470893112521cbc49a401b80160064011805f01022ab413f8a008033005c00781ee802f003c0ee8023053e2f8400b80930fc2008c06d401797c2008c50080e100460b440364015802a2c5c0078a4900462ac400b8881003210342058005169e2d4416581368033003c524802300162ac200bc00f1492008c558829f000200fc50d827f1669005600780150c1a2aa40118a4080270c9455a400f8006047c0078019010e1812007c003031e047c00c8605002e00140078013003621dc0378e5310f9004e0c7800f002e001414a80131ca624a200dc009031d003e0098003023e0064302818f054e00e40e78937125a051c00780711065005e001811f003218140e780410d5e)) (q (ReplayFast.packedGroup 3 0x14fc006838f167a2d441908b58801b001c0028001137226fc7df88488017008c0018001000e001409880110fc2201c0a9838f05061ef2003c00917c20024011800b000e1f82005c0110001002600781dc8007000c81280018006000404c80030002003c5238023155e2c547e4840b16922d147498b41044a00140a68009168600c443f40018002003c520802315523f242058b1f1636002c002804d0ca22fbc589813700be21e2005c001001e290401180a08003005400b80050032008c000800b10ce028c00b80050032002c011886701c2008c0a685cf00262aca005c00b0822005c0028019001a006c00e8035003e) (ReplayFast.packedGroup 1 0x2400580330046000c0008007000a04c4141800d10ce07ec04b8028801b00cc0038005000600047498153006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23833 : (runProg 6 (evenMask 217) (s23833,get4 s23833 0) p23833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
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
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h68 h74 h85 h89 h110 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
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
  have good : Claims4 f s23833 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6977 u21 21) u85 85),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1409 u89 89),(R (R Z7411 u21 21) u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R (R (R u113 Z2521 113) u114 114) u121 121),Z3848⟩,⟨⟨(R u65 Z447 65),(R (R Z7112 u21 21) u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1603 96),Z7536,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2970 u50 50) u57 57),Z4210⟩,⟨⟨Z749,(R Z7210 u74 74),Z749,Z749⟩,⟨Z1922,(R (R (R Z7635 u21 21) u85 85) u89 89),Z1922,Z1922⟩,(R u110 Z3203 110),Z4666⟩,⟨⟨(R Z1143 u85 85),(R (R Z7279 u74 74) u119 119),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2209,(R Z7713 u89 89),Z2209,Z2209⟩,Z3564,(R (R Z6469 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R Z7005 u119 119),(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1450 96),(R (R Z7431 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2673,Z3873⟩,⟨⟨Z519,Z7132,Z519,Z519⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7563 u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3031,Z4342⟩,⟨⟨(R u2 Z897 2),(R Z7226 u74 74),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u110 Z1970 110),(R (R Z7651 u21 21) u85 85),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3324,Z4909⟩,⟨⟨(R u32 Z1209 32),(R Z7309 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2261 48),Z7751,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3647,(R Z6903 u74 74)⟩⟩,⟨⟨⟨(R u2 Z265 2),(R (R Z7049 u74 74) u119 119),(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7502 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2724 113),Z4024⟩,⟨⟨Z565,(R Z7174 u74 74),Z565,Z565⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7581 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3093,Z4470⟩,⟨⟨Z989,(R (R Z7242 u74 74) u89 89),Z989,Z989⟩,⟨(R u48 Z2045 48),(R (R Z7667 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3433,Z5186⟩,⟨⟨Z1307,(R (R (R Z7339 u21 21) u85 85) u119 119),Z1307,Z1307⟩,⟨Z2338,(R Z7787 u119 119),Z2338,Z2338⟩,Z3710,Z6925⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z7085,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1559 96),(R (R Z7518 u89 89) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2789,Z4142⟩,⟨⟨Z667,(R (R (R Z7190 u21 21) u74 74) u85 85),Z667,Z667⟩,⟨Z1847,Z7603,Z1847,Z1847⟩,(R Z3154 u121 121),Z4550⟩,⟨⟨(R u68 Z1027 68),(R Z7259 u74 74),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z2144,(R (R (R Z7684 u21 21) u85 85) u119 119),Z2144,Z2144⟩,Z3467,Z5745⟩,⟨⟨Z1362,Z7380,Z1362,Z1362⟩,⟨(R u48 Z2404 48),(R Z7845 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3771,(R (R Z6959 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6981 u21 21) u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1414 32),Z7415,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2615 113),Z3856⟩,⟨⟨Z471,(R (R Z7116 u21 21) u85 85),Z471,Z471⟩,⟨(R u96 Z1607 96),Z7540,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2993 u114 114) u121 121),Z4232⟩,⟨⟨(R Z771 u80 80),(R Z7214 u74 74),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1931,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z1931,Z1931⟩,Z3234,Z4688⟩,⟨⟨Z1148,(R Z7286 u74 74),Z1148,Z1148⟩,⟨Z2230,(R (R Z7723 u89 89) u119 119),Z2230,Z2230⟩,Z3595,(R (R Z6489 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R Z7032 u119 119),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1457 96),Z7445,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2677 u114 114),Z3878⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z7140,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1723,(R (R Z7568 u21 21) u85 85),Z1723,Z1723⟩,(R Z3046 u121 121),Z4386⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R (R (R Z7230 u21 21) u74 74) u85 85),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1990,(R (R Z7655 u21 21) u85 85),Z1990,Z1990⟩,Z3339,Z4929⟩,⟨⟨(R u96 Z1235 96),(R (R Z7320 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2312,Z7757,Z2312,Z2312⟩,Z3665,(R Z6907 u74 74)⟩⟩,⟨⟨⟨Z283,(R (R Z7056 u21 21) u85 85),Z283,Z283⟩,⟨(R u32 Z1522 32),(R (R Z7506 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2749,Z4078⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z7178 u74 74),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1796,(R Z7587 u89 89),Z1796,Z1796⟩,(R (R Z3104 u108 108) u128 128),Z4494⟩,⟨⟨Z996,(R (R Z7247 u74 74) u89 89),Z996,Z996⟩,⟨Z2084,(R (R Z7671 u21 21) u85 85),Z2084,Z2084⟩,Z3439,Z5248⟩,⟨⟨Z1315,(R Z7343 u89 89),Z1315,Z1315⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z7792 u119 119),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3733,Z6932⟩⟩,⟨⟨⟨Z335,(R Z7096 u89 89),Z335,Z335⟩,⟨(R u32 Z1574 32),Z7522,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2810 u51 51),Z4154⟩,⟨⟨Z676,(R Z7196 u74 74),Z676,Z676⟩,⟨(R (R Z1865 u104 104) u108 108),Z7610,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3163,Z4594⟩,⟨⟨Z1037,(R Z7265 u74 74),Z1037,Z1037⟩,⟨(R Z2162 u46 46),(R Z7688 u89 89),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3505,(R (R (R Z6185 u21 21) u74 74) u85 85)⟩,⟨⟨Z1375,Z7391,Z1375,Z1375⟩,(R u48 Z2408 48),Z3794,Z6964⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z6985 u89 89),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1425 32),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2628,Z3861⟩,⟨⟨Z475,(R Z7120 u89 89),Z475,Z475⟩,⟨(R u96 Z1643 96),Z7545,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2999,Z4262⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7218 u74 74),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1956,(R (R Z7643 u21 21) u85 85),Z1956,Z1956⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),Z4714⟩,⟨⟨Z1180,(R Z7290 u74 74),Z1180,Z1180⟩,⟨(R (R Z2237 u108 108) u111 111),Z7738,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3618,(R Z6884 u74 74)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7040 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1473,(R (R Z7489 u21 21) u85 85),Z1473,Z1473⟩,(R u49 Z2682 49),Z3885⟩,⟨⟨Z541,Z7150,Z541,Z541⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7572 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3052,Z4430⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1996,(R (R Z7659 u21 21) u85 85),Z1996,Z1996⟩,Z3394,Z4992⟩,⟨⟨(R u96 Z1242 96),Z7330,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2316 u46 46),Z7770,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3675,(R Z6911 u74 74)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z7066,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1533 32),(R (R Z7510 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2757 u50 50),Z4094⟩,⟨⟨Z628,(R Z7182 u74 74),Z628,Z628⟩,⟨(R Z1814 u67 67),Z7594,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z3115,Z4520⟩,⟨⟨Z1017,(R Z7251 u74 74),Z1017,Z1017⟩,⟨Z2113,(R (R Z7676 u21 21) u85 85),Z2113,Z2113⟩,Z3449,Z5263⟩,⟨⟨Z1333,Z7359,Z1333,Z1333⟩,⟨(R u112 (R u110 Z2385 110) 112),(R Z7808 u119 119),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3758,Z6946⟩⟩,⟨⟨⟨(R Z349 u67 67),Z7104,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1579 32),(R Z7527 u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4168⟩,⟨⟨Z705,(R Z7202 u74 74),Z705,Z705⟩,⟨(R (R Z1893 u5 5) u33 33),Z7616,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R Z3184 u46 46),Z4610⟩,⟨⟨Z1114,(R Z7269 u74 74),Z1114,Z1114⟩,⟨(R u110 Z2179 110),(R Z7695 u89 89),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3512,Z6363⟩,⟨⟨Z1385,Z7401,Z1385,Z1385⟩,(R u48 Z2466 48),Z3813,Z6969⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z6994,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1440 96),(R (R Z7427 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2652 u50 50) u51 51),Z3869⟩,⟨⟨(R u2 Z479 2),(R Z7127 u89 89),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1649 96),(R Z7557 u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z3020 u51 51) u57 57),Z4308⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7222 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1960,(R (R Z7647 u21 21) u85 85),Z1960,Z1960⟩,(R u48 (R u32 Z3283 32) 48),Z4734⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z7297,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2247 48),Z7746,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3639,Z6891⟩⟩,⟨⟨⟨Z247,(R Z7044 u74 74),Z247,Z247⟩,⟨(R Z1490 u21 21),Z7494,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u49 Z2693 49),Z3988⟩,⟨⟨(R Z559 u67 67),(R Z7168 u119 119),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7576 u21 21) u85 85),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3078,Z4450⟩,⟨⟨(R Z983 u67 67),(R (R Z7238 u74 74) u89 89),(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z7663 u21 21) u85 85) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,Z3427,Z5061⟩,⟨⟨Z1255,(R (R Z7335 u21 21) u85 85),Z1255,Z1255⟩,⟨(R u110 Z2328 110),Z7775,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3703,(R Z6915 u74 74)⟩⟩,⟨⟨⟨Z309,Z7073,Z309,Z309⟩,⟨(R u96 Z1547 96),(R Z7514 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2781 u114 114),Z4116⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7186 u74 74),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1820,Z7599,Z1820,Z1820⟩,(R Z3131 u57 57),Z4532⟩,⟨⟨Z1022,(R Z7255 u74 74),Z1022,Z1022⟩,⟨(R Z2134 u121 121),(R (R Z7680 u21 21) u85 85),(R Z2134 u121 121),(R Z2134 u121 121)⟩,Z3455,Z5513⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z7365,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2389 110) 112),(R Z7828 u119 119),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3764,Z6950⟩⟩,⟨⟨⟨(R u68 Z380 68),(R (R Z7108 u21 21) u85 85),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1599 96),Z7531,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2958,Z4184⟩,⟨⟨Z724,(R Z7206 u74 74),Z724,Z724⟩,⟨Z1901,Z7626,Z1901,Z1901⟩,Z3193,Z4628⟩,⟨⟨Z1139,(R Z7273 u74 74),Z1139,Z1139⟩,⟨Z2200,(R Z7704 u89 89),Z2200,Z2200⟩,Z3555,(R (R Z6455 u21 21) u85 85)⟩,⟨⟨Z1404,Z7406,Z1404,Z1404⟩,(R u113 Z2513 113),Z3824,(R (R Z6973 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1410 u89 89),(R Z7412 u89 89),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 Z2603 113),Z3852⟩,⟨⟨(R u65 Z450 65),(R (R Z7113 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1604 96),Z7537,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2971 u50 50) u57 57),Z4212⟩,⟨⟨Z761,(R (R Z7211 u74 74) u119 119),Z761,Z761⟩,⟨Z1923,(R (R (R Z7636 u21 21) u85 85) u89 89),Z1923,Z1923⟩,(R Z3206 u128 128),Z4668⟩,⟨⟨(R Z1144 u85 85),(R Z7281 u74 74),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2212,(R (R Z7719 u89 89) u119 119),Z2212,Z2212⟩,Z3566,(R (R Z6473 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z7007,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1451 96),(R (R Z7432 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2674,Z3874⟩,⟨⟨Z522,(R Z7133 u119 119),Z522,Z522⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7565,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3032,Z4350⟩,⟨⟨Z920,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z920,Z920⟩,⟨Z1977,(R (R Z7652 u21 21) u85 85),Z1977,Z1977⟩,Z3328,Z4923⟩,⟨⟨(R u32 Z1218 32),Z7310,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2295,Z7752,Z2295,Z2295⟩,Z3649,(R Z6904 u74 74)⟩⟩,⟨⟨⟨Z267,(R Z7050 u74 74),Z267,Z267⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7503 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R Z2731 u85 85) u119 119),Z4028⟩,⟨⟨Z588,(R Z7175 u74 74),Z588,Z588⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7583 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z3099 u108 108) u128 128),Z4476⟩,⟨⟨Z990,(R (R Z7243 u74 74) u89 89),Z990,Z990⟩,⟨(R u48 Z2048 48),(R (R Z7668 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3434,Z5223⟩,⟨⟨Z1311,(R (R Z7340 u21 21) u85 85),Z1311,Z1311⟩,⟨Z2339,Z7789,Z2339,Z2339⟩,Z3716,Z6927⟩⟩,⟨⟨⟨Z329,Z7092,Z329,Z329⟩,⟨(R u96 Z1560 96),(R Z7519 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2801,Z4146⟩,⟨⟨Z668,(R (R Z7191 u74 74) u89 89),Z668,Z668⟩,⟨(R u68 Z1848 68),Z7604,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z3156 u121 121),Z4564⟩,⟨⟨(R u68 Z1029 68),(R Z7260 u74 74),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2145,(R (R Z7685 u21 21) u85 85),Z2145,Z2145⟩,Z3500,Z5746⟩,⟨⟨Z1363,(R Z7384 u119 119),Z1363,Z1363⟩,(R u48 Z2405 48),Z3773,(R Z6960 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6982 u89 89),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1418 32),Z7416,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2616 113),Z3857⟩,⟨⟨Z472,(R (R Z7117 u21 21) u85 85),Z472,Z472⟩,⟨(R u96 Z1608 96),Z7541,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2994 u114 114) u121 121),Z4234⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1934,(R (R (R Z7640 u21 21) u85 85) u89 89),Z1934,Z1934⟩,Z3250,Z4692⟩,⟨⟨Z1154,(R (R Z7287 u74 74) u119 119),Z1154,Z1154⟩,⟨Z2231,(R (R Z7728 u89 89) u119 119),Z2231,Z2231⟩,Z3613,(R Z6493 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7037 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1458 96),Z7446,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2678 u114 114),Z3879⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z7142,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u2 Z1725 2),(R (R Z7569 u21 21) u85 85),(R u2 Z1725 2),(R u2 Z1725 2)⟩,(R Z3047 u121 121),Z4400⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R (R (R Z7231 u21 21) u74 74) u85 85),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1991,(R (R (R Z7656 u21 21) u85 85) u119 119),Z1991,Z1991⟩,Z3384,Z4935⟩,⟨⟨(R u96 Z1236 96),Z7322,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2313,(R Z7763 u119 119),Z2313,Z2313⟩,Z3666,(R Z6908 u74 74)⟩⟩,⟨⟨⟨Z289,Z7058,Z289,Z289⟩,⟨(R u32 Z1523 32),(R (R Z7507 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2750,Z4080⟩,⟨⟨Z618,(R Z7179 u74 74),Z618,Z618⟩,⟨Z1797,Z7588,Z1797,Z1797⟩,Z3105,Z4508⟩,⟨⟨Z998,(R Z7248 u74 74),Z998,Z998⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7672 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3445,Z5250⟩,⟨⟨Z1316,Z7353,Z1316,Z1316⟩,⟨(R u112 (R u110 Z2376 110) 112),(R Z7793 u119 119),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3735,(R (R Z6934 u21 21) u85 85)⟩⟩,⟨⟨⟨Z342,Z7097,Z342,Z342⟩,⟨(R u32 Z1575 32),Z7524,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2813 u51 51),Z4158⟩,⟨⟨(R Z694 u46 46),(R Z7197 u74 74),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1871,Z7611,Z1871,Z1871⟩,(R Z3179 u46 46),Z4600⟩,⟨⟨Z1095,(R Z7266 u74 74),Z1095,Z1095⟩,⟨(R u110 Z2167 110),(R Z7689 u89 89),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3506,(R (R Z6245 u21 21) u85 85)⟩,⟨⟨Z1376,Z7397,Z1376,Z1376⟩,(R u48 Z2409 48),Z3799,Z6965⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z6987 u89 89),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1430 32),(R (R Z7424 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R (R Z2649 u50 50) u51 51),Z3863⟩,⟨⟨(R u2 Z476 2),(R Z7123 u89 89),(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1644 96),Z7549,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3005,Z4276⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7219 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1957,(R (R Z7644 u21 21) u85 85),Z1957,Z1957⟩,(R (R (R Z3262 u111 111) u119 119) u128 128),Z4722⟩,⟨⟨Z1191,(R Z7291 u74 74),Z1191,Z1191⟩,⟨(R (R Z2238 u108 108) u111 111),Z7739,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3619,Z6887⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1478,(R Z7490 u89 89),Z1478,Z1478⟩,(R u49 Z2686 49),Z3976⟩,⟨⟨Z542,(R Z7154 u119 119),Z542,Z542⟩,⟨Z1749,(R (R Z7573 u21 21) u85 85),Z1749,Z1749⟩,Z3054,Z4434⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2016,(R (R Z7660 u21 21) u85 85),Z2016,Z2016⟩,Z3399,Z4994⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2319 u46 46),Z7771,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3697,(R Z6912 u74 74)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z7070 u21 21) u85 85),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1534 32),(R (R Z7511 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2759 u50 50),Z4100⟩,⟨⟨Z634,(R Z7183 u74 74),Z634,Z634⟩,⟨(R Z1815 u67 67),Z7595,(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z3121,Z4524⟩,⟨⟨(R u68 Z1018 68),(R Z7252 u74 74),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2116,(R (R Z7677 u21 21) u85 85),Z2116,Z2116⟩,Z3451,Z5266⟩,⟨⟨Z1348,Z7360,Z1348,Z1348⟩,⟨(R u112 (R u110 Z2386 110) 112),Z7811,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3759,(R (R Z6947 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z352 u67 67),Z7105,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1580 32),Z7528,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128),Z4170⟩,⟨⟨(R u110 Z706 110),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7617,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3189,Z4614⟩,⟨⟨Z1133,(R Z7270 u74 74),Z1133,Z1133⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z7697 u89 89),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3514,Z6399⟩,⟨⟨Z1394,Z7402,Z1394,Z1394⟩,(R u48 (R Z2471 u46 46) 48),Z3820,Z6970⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z6995,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1444 96),(R (R Z7428 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2659,Z3870⟩,⟨⟨(R Z482 u9 9),Z7128,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1652 96),Z7558,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z3021 u51 51) u57 57),Z4318⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7223 u74 74) u119 119),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u110 Z1967 110),(R (R (R Z7648 u21 21) u85 85) u119 119),(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u48 (R u32 Z3284 32) 48),Z4737⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z7305,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2249 48),Z7747,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3642,Z6895⟩⟩,⟨⟨⟨Z261,(R Z7045 u74 74),Z261,Z261⟩,⟨Z1502,Z7498,Z1502,Z1502⟩,(R u49 Z2698 49),Z4004⟩,⟨⟨(R Z560 u67 67),(R Z7169 u119 119),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7577 u21 21) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3080,Z4454⟩,⟨⟨(R Z985 u67 67),(R (R Z7239 u74 74) u89 89),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z7664 u21 21) u85 85),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3428,Z5072⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7336 u21 21) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u110 Z2329 110),Z7779,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3704,(R Z6916 u74 74)⟩⟩,⟨⟨⟨Z310,Z7082,Z310,Z310⟩,⟨(R u96 Z1556 96),(R Z7515 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2782 u114 114),Z4126⟩,⟨⟨Z645,(R Z7187 u74 74),Z645,Z645⟩,⟨Z1821,Z7600,Z1821,Z1821⟩,Z3146,Z4534⟩,⟨⟨(R u68 Z1023 68),(R Z7256 u74 74),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z2135 u121 121),(R (R Z7681 u21 21) u85 85),(R Z2135 u121 121),(R Z2135 u121 121)⟩,Z3456,Z5562⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z7366 u119 119),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z7833 u119 119),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3765,Z6954⟩⟩,⟨⟨⟨Z382,(R (R Z7109 u21 21) u85 85),Z382,Z382⟩,⟨(R u96 Z1600 96),Z7532,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2962,Z4186⟩,⟨⟨Z735,(R Z7207 u74 74),Z735,Z735⟩,⟨Z1911,(R Z7628 u119 119),Z1911,Z1911⟩,(R u110 Z3194 110),Z4642⟩,⟨⟨Z1140,(R (R Z7274 u74 74) u119 119),Z1140,Z1140⟩,⟨Z2203,(R Z7705 u89 89),Z2203,Z2203⟩,Z3559,(R (R Z6457 u21 21) u85 85)⟩,⟨⟨Z1405,(R Z7407 u119 119),Z1405,Z1405⟩,(R u113 Z2514 113),Z3830,(R (R Z6974 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6979 u21 21) u85 85),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1412 u89 89),Z7413,(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u113 Z2604 113),Z3854⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R (R Z7114 u21 21) u85 85) u119 119),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1605 96),Z7538,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2988,Z4218⟩,⟨⟨Z764,(R Z7212 u74 74),Z764,Z764⟩,⟨Z1924,(R (R (R Z7637 u21 21) u85 85) u89 89),Z1924,Z1924⟩,Z3211,Z4674⟩,⟨⟨(R Z1145 u85 85),(R Z7282 u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2214,(R Z7721 u89 89),Z2214,Z2214⟩,Z3572,(R (R (R Z6477 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z7008,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1452 96),(R (R Z7433 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2675 u114 114),Z3875⟩,⟨⟨Z531,Z7135,Z531,Z531⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7566,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3035,Z4354⟩,⟨⟨(R Z931 u114 114),(R (R (R Z7228 u21 21) u74 74) u85 85),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1984,(R (R Z7653 u21 21) u85 85),Z1984,Z1984⟩,Z3333,Z4926⟩,⟨⟨(R u96 Z1229 96),Z7311,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2307,Z7753,Z2307,Z2307⟩,Z3651,(R (R (R Z6905 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨Z276,(R Z7052 u74 74),Z276,Z276⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7504 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2734,Z4030⟩,⟨⟨(R Z590 u4 4),(R (R (R Z7176 u21 21) u74 74) u85 85),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7584 u89 89) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z3101 u108 108) u128 128),Z4478⟩,⟨⟨Z991,(R (R (R Z7244 u74 74) u89 89) u119 119),Z991,Z991⟩,⟨(R u48 Z2050 48),(R (R (R Z7669 u21 21) u85 85) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3436,Z5224⟩,⟨⟨Z1312,(R (R Z7341 u21 21) u85 85),Z1312,Z1312⟩,⟨Z2340,Z7790,Z2340,Z2340⟩,Z3722,(R Z6928 u119 119)⟩⟩,⟨⟨⟨Z330,Z7094,Z330,Z330⟩,⟨Z1570,(R Z7520 u89 89),Z1570,Z1570⟩,(R Z2808 u51 51),Z4148⟩,⟨⟨Z669,(R Z7194 u74 74),Z669,Z669⟩,⟨(R u68 Z1854 68),Z7605,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z3157 u121 121),Z4568⟩,⟨⟨Z1030,(R (R Z7261 u74 74) u119 119),Z1030,Z1030⟩,⟨Z2146,(R (R Z7686 u21 21) u85 85),Z2146,Z2146⟩,Z3501,(R (R Z6053 u21 21) u85 85)⟩,⟨⟨Z1371,(R Z7388 u119 119),Z1371,Z1371⟩,(R u48 Z2406 48),Z3774,Z6961⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z6983 u89 89),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1419 32),Z7421,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2617 113),Z3859⟩,⟨⟨(R u2 Z473 2),(R Z7118 u89 89),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1640 32),(R Z7542 u119 119),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R (R Z2996 u114 114) u121 121),Z4246⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7216 u74 74) u89 89),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1948 u46 46),(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),Z4702⟩,⟨⟨Z1167,(R (R Z7288 u74 74) u119 119),Z1167,Z1167⟩,⟨Z2235,(R (R Z7729 u89 89) u119 119),Z2235,Z2235⟩,Z3616,(R Z6495 u89 89)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7038 u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1466,Z7452,Z1466,Z1466⟩,(R Z2680 u114 114),Z3880⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z7143,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u2 Z1727 2),(R (R Z7570 u21 21) u85 85),(R u2 Z1727 2),(R u2 Z1727 2)⟩,(R Z3049 u121 121),Z4416⟩,⟨⟨Z936,(R (R (R Z7232 u21 21) u74 74) u85 85),Z936,Z936⟩,⟨Z1993,(R (R Z7657 u21 21) u85 85),Z1993,Z1993⟩,Z3385,Z4936⟩,⟨⟨(R u96 Z1238 96),Z7323,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2314,(R Z7764 u119 119),Z2314,Z2314⟩,Z3668,(R Z6909 u74 74)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z7059,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1531 32),(R (R (R Z7508 u21 21) u85 85) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2754,Z4084⟩,⟨⟨Z621,(R Z7180 u74 74),Z621,Z621⟩,⟨Z1808,Z7590,Z1808,Z1808⟩,Z3108,Z4516⟩,⟨⟨(R Z1015 u4 4),(R Z7249 u74 74),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7673 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3446,Z5256⟩,⟨⟨Z1317,Z7355,Z1317,Z1317⟩,⟨(R u112 (R u110 Z2377 110) 112),Z7795,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3739,Z6938⟩⟩,⟨⟨⟨Z346,Z7100,Z346,Z346⟩,⟨(R u32 Z1576 32),Z7525,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2841,Z4162⟩,⟨⟨(R Z695 u46 46),(R (R Z7198 u74 74) u119 119),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1873,(R Z7614 u119 119),Z1873,Z1873⟩,(R Z3181 u46 46),Z4602⟩,⟨⟨Z1107,(R Z7267 u74 74),Z1107,Z1107⟩,⟨(R u110 Z2168 110),(R Z7690 u89 89),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3509,(R (R Z6301 u21 21) u85 85)⟩,⟨⟨Z1379,(R (R Z7399 u21 21) u85 85),Z1379,Z1379⟩,(R u48 Z2410 48),Z3800,(R Z6967 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R Z6988 u89 89) u119 119),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1431 32),(R (R Z7425 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R (R Z2650 u50 50) u51 51),Z3866⟩,⟨⟨(R u2 Z477 2),(R (R Z7124 u89 89) u119 119),(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1645 96),Z7551,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3009,Z4294⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7220 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u110 Z1958 110),(R (R Z7645 u21 21) u85 85),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u48 (R u32 Z3274 32) 48),Z4730⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z7292 u74 74),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7740,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3620,(R (R Z6889 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7042 u74 74) u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1479,Z7491,Z1479,Z1479⟩,(R u49 Z2687 49),Z3980⟩,⟨⟨Z551,Z7156,Z551,Z551⟩,⟨(R Z1759 u114 114),(R (R (R Z7574 u21 21) u85 85) u119 119),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3061,Z4442⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R Z7661 u21 21) u85 85),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,Z3415,Z5000⟩,⟨⟨(R u96 Z1245 96),(R (R Z7333 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u110 Z2326 110),(R Z7772 u119 119),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3699,(R (R Z6913 u74 74) u119 119)⟩⟩,⟨⟨⟨Z300,(R Z7071 u89 89),Z300,Z300⟩,⟨(R u32 Z1535 32),(R Z7512 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2776,Z4102⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7184 u74 74) u119 119),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1817 u67 67),Z7596,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z3128 u57 57),Z4526⟩,⟨⟨Z1019,(R (R Z7253 u74 74) u119 119),Z1019,Z1019⟩,⟨(R Z2130 u121 121),(R (R (R Z7678 u21 21) u85 85) u119 119),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3452,Z5267⟩,⟨⟨Z1351,Z7362,Z1351,Z1351⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z7813 u119 119),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3760,(R Z6948 u89 89)⟩⟩,⟨⟨⟨Z353,Z7106,Z353,Z353⟩,⟨(R u32 Z1581 32),Z7529,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2892 u104 104) u128 128),Z4178⟩,⟨⟨(R u110 Z707 110),(R (R Z7204 u74 74) u89 89),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7623 u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u110 Z3190 110),Z4616⟩,⟨⟨Z1134,(R Z7271 u74 74),Z1134,Z1134⟩,⟨Z2189,(R Z7698 u89 89),Z2189,Z2189⟩,Z3536,(R (R Z6401 u21 21) u85 85)⟩,⟨⟨Z1395,Z7403,Z1395,Z1395⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3821,(R (R (R Z6971 u21 21) u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z6996,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1445 96),(R (R Z7429 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2671,Z3871⟩,⟨⟨Z512,Z7130,Z512,Z512⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7560,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R (R Z3023 u51 51) u57 57),Z4326⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7224 u74 74),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u110 Z1968 110),(R (R Z7649 u21 21) u85 85),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3320,Z4743⟩,⟨⟨(R u32 Z1203 32),Z7307,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2253 48),Z7748,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3644,(R Z6901 u74 74)⟩⟩,⟨⟨⟨Z262,(R Z7047 u74 74),Z262,Z262⟩,⟨Z1508,Z7500,Z1508,Z1508⟩,(R u113 Z2712 113),Z4006⟩,⟨⟨(R Z563 u67 67),Z7172,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1765,(R Z7578 u89 89),Z1765,Z1765⟩,Z3082,Z4458⟩,⟨⟨(R Z986 u67 67),(R (R Z7240 u74 74) u89 89),(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u48 Z2032 48),(R (R Z7665 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3430,Z5146⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7337 u21 21) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u110 Z2330 110),Z7780,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3706,(R (R Z6920 u21 21) u85 85)⟩⟩,⟨⟨⟨Z320,(R (R Z7083 u21 21) u85 85),Z320,Z320⟩,⟨(R u96 Z1557 96),(R Z7516 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2785 u114 114),Z4130⟩,⟨⟨Z665,(R Z7188 u74 74),Z665,Z665⟩,⟨Z1824,(R Z7601 u119 119),Z1824,Z1824⟩,(R Z3152 u121 121),Z4546⟩,⟨⟨Z1024,(R Z7257 u74 74),Z1024,Z1024⟩,⟨Z2136,(R (R (R Z7682 u21 21) u85 85) u119 119),Z2136,Z2136⟩,Z3460,Z5662⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z7375,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u110 Z2399 110),(R Z7843 u119 119),(R u110 Z2399 110),(R u110 Z2399 110)⟩,Z3767,Z6956⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z7110 u21 21) u85 85),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1601 96),Z7534,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2967 u50 50) u57 57),Z4192⟩,⟨⟨Z747,(R Z7208 u74 74),Z747,Z747⟩,⟨Z1919,(R (R (R Z7633 u21 21) u85 85) u89 89),Z1919,Z1919⟩,(R u110 Z3201 110),Z4652⟩,⟨⟨Z1141,(R Z7277 u74 74),Z1141,Z1141⟩,⟨Z2204,(R (R Z7708 u89 89) u119 119),Z2204,Z2204⟩,Z3560,(R (R Z6461 u21 21) u85 85)⟩,⟨⟨Z1406,Z7408,Z1406,Z1406⟩,(R u113 Z2516 113),Z3842,(R (R Z6975 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6980 u21 21) u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1413,Z7414,Z1413,Z1413⟩,(R u113 Z2605 113),Z3855⟩,⟨⟨(R u2 Z470 2),(R (R Z7115 u21 21) u85 85),(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1606 96),Z7539,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2991,Z4224⟩,⟨⟨Z767,(R Z7213 u74 74),Z767,Z767⟩,⟨Z1930,(R (R (R Z7638 u21 21) u85 85) u89 89),Z1930,Z1930⟩,Z3222,Z4686⟩,⟨⟨(R Z1146 u85 85),(R (R Z7283 u74 74) u119 119),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2229,(R Z7722 u89 89),Z2229,Z2229⟩,Z3578,(R (R Z6485 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z7014,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1456 96),(R Z7434 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2676 u114 114),Z3876⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z7136,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1712,(R (R (R Z7567 u21 21) u85 85) u89 89),Z1712,Z1712⟩,Z3042,Z4362⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1989,(R (R Z7654 u21 21) u85 85),Z1989,Z1989⟩,Z3335,Z4927⟩,⟨⟨(R u96 Z1232 96),(R Z7316 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2308,(R Z7755 u119 119),Z2308,Z2308⟩,Z3663,(R (R Z6906 u74 74) u89 89)⟩⟩,⟨⟨⟨Z277,Z7055,Z277,Z277⟩,⟨(R u32 Z1520 32),(R (R Z7505 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2748,Z4050⟩,⟨⟨(R Z591 u4 4),(R (R Z7177 u74 74) u89 89),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7586 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z3103 u108 108) u128 128),Z4492⟩,⟨⟨Z993,(R (R Z7246 u74 74) u89 89),Z993,Z993⟩,⟨Z2083,(R (R Z7670 u21 21) u85 85),Z2083,Z2083⟩,Z3437,Z5247⟩,⟨⟨Z1314,(R (R Z7342 u21 21) u85 85),Z1314,Z1314⟩,⟨Z2341,(R Z7791 u119 119),Z2341,Z2341⟩,Z3724,Z6930⟩⟩,⟨⟨⟨Z334,(R (R Z7095 u21 21) u85 85),Z334,Z334⟩,⟨Z1572,(R Z7521 u89 89),Z1572,Z1572⟩,(R Z2809 u51 51),Z4152⟩,⟨⟨Z670,(R Z7195 u74 74),Z670,Z670⟩,⟨(R u68 Z1860 68),(R Z7608 u119 119),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3158,Z4584⟩,⟨⟨(R u68 Z1031 68),(R Z7264 u74 74),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2156,(R (R Z7687 u21 21) u85 85),Z2156,Z2156⟩,Z3503,(R (R Z6121 u21 21) u85 85)⟩,⟨⟨Z1374,Z7390,Z1374,Z1374⟩,(R u48 Z2407 48),Z3793,Z6962⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6984 u89 89),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1424 32),Z7422,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R Z2626 u119 119),Z3860⟩,⟨⟨(R u2 Z474 2),(R Z7119 u89 89),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1642 32),Z7543,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2997 u114 114) u121 121),Z4260⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7217 u74 74),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u110 Z1955 110),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R (R Z3260 u111 111) u128 128),Z4706⟩,⟨⟨(R Z1172 u21 21),(R (R Z7289 u74 74) u119 119),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7733,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3617,Z6547⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7039 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1472,Z7459,Z1472,Z1472⟩,Z2681,Z3881⟩,⟨⟨Z539,Z7144,Z539,Z539⟩,⟨(R u2 Z1730 2),(R (R Z7571 u21 21) u85 85),(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R Z3051 u121 121),Z4426⟩,⟨⟨Z941,(R (R (R Z7233 u21 21) u74 74) u85 85),Z941,Z941⟩,⟨Z1994,(R (R Z7658 u21 21) u85 85),Z1994,Z1994⟩,Z3388,Z4971⟩,⟨⟨(R u96 Z1241 96),Z7325,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2315,(R Z7765 u119 119),Z2315,Z2315⟩,Z3670,(R Z6910 u74 74)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z7064 u119 119),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1532 32),(R (R Z7509 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R Z2755 u50 50),Z4086⟩,⟨⟨Z622,(R Z7181 u74 74),Z622,Z622⟩,⟨(R Z1813 u67 67),(R Z7593 u119 119),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z3109,Z4518⟩,⟨⟨Z1016,(R Z7250 u74 74),Z1016,Z1016⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7674 u21 21) u85 85) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3447,Z5262⟩,⟨⟨Z1327,(R Z7358 u119 119),Z1327,Z1327⟩,⟨(R u112 (R u110 Z2378 110) 112),Z7796,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3756,Z6945⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z7103 u119 119),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1578 32),Z7526,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R (R Z2887 u104 104) u119 119) u128 128),Z4166⟩,⟨⟨(R Z697 u46 46),(R Z7201 u74 74),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1892 u33 33),Z7615,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z3182 u46 46),Z4606⟩,⟨⟨Z1108,(R (R Z7268 u74 74) u119 119),Z1108,Z1108⟩,⟨Z2170,(R (R Z7693 u89 89) u119 119),Z2170,Z2170⟩,Z3510,(R (R Z6353 u21 21) u85 85)⟩,⟨⟨Z1380,(R Z7400 u89 89),Z1380,Z1380⟩,(R u48 Z2411 48),Z3810,Z6968⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6989 u89 89),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1432 32),(R (R Z7426 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R Z2651 u50 50) u51 51),Z3868⟩,⟨⟨Z478,(R Z7126 u89 89),Z478,Z478⟩,⟨(R u96 Z1648 96),(R Z7553 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3018,Z4306⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7221 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u110 Z1959 110),(R (R Z7646 u21 21) u85 85),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u48 (R u32 Z3280 32) 48),Z4732⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R Z7295 u21 21) u85 85),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2243 48),Z7741,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3632,(R Z6890 u89 89)⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z7043 u74 74),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1485,Z7492,Z1485,Z1485⟩,(R u49 Z2692 49),Z3984⟩,⟨⟨Z554,Z7157,Z554,Z554⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7575 u21 21) u85 85),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3075,Z4444⟩,⟨⟨Z980,(R (R (R Z7237 u21 21) u74 74) u85 85),Z980,Z980⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R Z7662 u21 21) u85 85),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,Z3424,Z5001⟩,⟨⟨(R u96 Z1247 96),(R (R Z7334 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u110 Z2327 110),Z7774,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3701,(R Z6914 u74 74)⟩⟩,⟨⟨⟨Z308,Z7072,Z308,Z308⟩,⟨(R u96 Z1546 96),(R Z7513 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2780,Z4114⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7185 u74 74),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1818,Z7598,Z1818,Z1818⟩,(R Z3130 u57 57),Z4530⟩,⟨⟨(R u68 Z1021 68),(R Z7254 u74 74),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z2133 u121 121),(R (R Z7679 u21 21) u85 85),(R Z2133 u121 121),(R Z2133 u121 121)⟩,Z3454,Z5306⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z7364,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2388 110) 112),Z7817,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3763,Z6949⟩⟩,⟨⟨⟨(R Z379 u4 4),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1582 32),Z7530,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2946,Z4182⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z7205 u74 74),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7624,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u110 Z3192 110),Z4618⟩,⟨⟨Z1138,(R Z7272 u74 74),Z1138,Z1138⟩,⟨Z2191,(R (R Z7701 u89 89) u119 119),Z2191,Z2191⟩,Z3553,(R (R Z6453 u21 21) u85 85)⟩,⟨⟨Z1403,Z7404,Z1403,Z1403⟩,(R u113 Z2511 113),Z3823,(R (R Z6972 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z6999,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1446 96),(R (R (R Z7430 u21 21) u85 85) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2672,Z3872⟩,⟨⟨Z518,Z7131,Z518,Z518⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7562 u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z3025 u51 51) u57 57),Z4334⟩,⟨⟨Z883,(R Z7225 u74 74),Z883,Z883⟩,⟨Z1969,(R (R Z7650 u21 21) u85 85),Z1969,Z1969⟩,Z3322,Z4904⟩,⟨⟨(R u32 Z1206 32),(R (R Z7308 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2260 48),(R Z7750 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3645,(R Z6902 u74 74)⟩⟩,⟨⟨⟨(R u2 Z264 2),(R Z7048 u74 74),(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z7501 u21 21) u85 85) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u113 Z2713 113),Z4014⟩,⟨⟨(R Z564 u67 67),(R Z7173 u74 74),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1770,(R Z7579 u89 89),Z1770,Z1770⟩,Z3087,Z4462⟩,⟨⟨(R Z988 u67 67),(R (R Z7241 u74 74) u89 89),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u48 Z2035 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3432,Z5147⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7338 u21 21) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u110 Z2331 110),Z7785,(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3708,Z6922⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z7084 u89 89),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1558 96),(R Z7517 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2786 u114 114),Z4138⟩,⟨⟨Z666,(R Z7189 u74 74),Z666,Z666⟩,⟨Z1826,Z7602,Z1826,Z1826⟩,(R Z3153 u121 121),Z4548⟩,⟨⟨(R u68 Z1025 68),(R Z7258 u74 74),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2138,(R (R (R Z7683 u21 21) u85 85) u119 119),Z2138,Z2138⟩,Z3465,Z5663⟩,⟨⟨Z1360,Z7378,Z1360,Z1360⟩,⟨(R u48 Z2403 48),(R Z7844 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3769,Z6958⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z7111 u21 21) u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1602 96),(R Z7535 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2968 u50 50) u57 57),Z4198⟩,⟨⟨Z748,(R Z7209 u74 74),Z748,Z748⟩,⟨Z1920,(R (R (R Z7634 u21 21) u85 85) u89 89),Z1920,Z1920⟩,Z3202,Z4654⟩,⟨⟨(R Z1142 u85 85),(R Z7278 u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2205,(R Z7710 u89 89),Z2205,Z2205⟩,Z3561,(R (R Z6465 u21 21) u85 85)⟩,⟨⟨(R Z1407 u89 89),Z7410,(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u113 Z2517 113),Z3847,(R (R Z6976 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23833 ok23833)
