import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s37169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 9445777878926756741134) (lf 57349)) (node (lf 99517145063557) (lf 9150341751067296202780) (lf 8781713156148537688168) (lf 99517145063557)) (node (lf 139100905906333) (lf 1144019866925006912) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088905816) (lf 8707493781512778776584) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 900812294652502148) (lf 3162395) (lf 792718202718519322) (lf 900812294652502148)) (node (lf 128655344107682) (lf 1116978477548830748) (lf 128655344107682) (lf 128655344107682)) (node (lf 127008023044231) (lf 1117015860944175200) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500509225) (lf 8781496930589865377800) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5838725143) (lf 3342687) (lf 1153011673150980132) (lf 5838725143)) (node (lf 4362477613) (lf 7896161319033439420456) (lf 4362477613) (lf 4362477613)) (node (lf 14698602707) (lf 891811141905858572) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946281) (lf 8781343810401557757964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121508719730843) (lf 1144037459110920259) (lf 8707854098070271393852) (lf 121508719730843)) (node (lf 4362543129) (lf 9297969756748374245422) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 135802303217724) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 8707529813608332689422) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1335431) (lf 70926620958785) (lf 8781388850795878055956) (lf 1335431)) (node (lf 11745435815) (lf 8264925057125391384604) (lf 11745435815) (lf 11745435815)) (node (lf 12953575599) (lf 9371954905720602493000) (lf 12953575599) (lf 12953575599)) (node (lf 64328745951333) (lf 5682263782215928414216) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 96217938911367) (lf 3424565) (lf 8560181047596826542106) (lf 96217938911367)) (node (lf 12685025453) (lf 9298023791147809767454) (lf 12685025453) (lf 12685025453)) (node (lf 13490512009) (lf 1144050653250650224) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 8560280116893024223240) (lf 1925227) (lf 1925227))) (node (node (lf 10330573011789929414664) (lf 3244397) (lf 8191201142220318539824) (lf 10330573011789929414664)) (node (lf 434227) (lf 1026913081534218280) (lf 434227) (lf 434227)) (node (lf 16443416725) (lf 806229005224329230) (lf 16443416725) (lf 16443416725)) (node (lf 2023669) (lf 8191147079233580695564) (lf 2023669) (lf 2023669))) (node (node (lf 12819095707) (lf 7822194189957278826520) (lf 1062958370959065158) (lf 12819095707)) (node (lf 11585104751533025091634) (lf 864790092018352180) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105181121531399715324264476) (lf 1044943977214443590) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16980598971) (lf 738668410120208398) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1155205) (lf 1157563659344150720) (lf 891794095985967124) (lf 1155205)) (node (lf 89462576903014139050622984) (lf 9150422815860589019164) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691421873) (lf 9150548947436481200212) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 693629115311538184) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3440961) (lf 8781650062872800903194) (lf 10403094675)) (node (lf 130304812884133) (lf 1116979577060458526) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315628109) (lf 792708309194244104) (lf 7315628109) (lf 7315628109)) (node (lf 68726792429613) (lf 6051171644292049518604) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85232590957989897477251082) (lf 3539315) (lf 1071953475720118320) (lf 85232590957989897477251082)) (node (lf 101716973625493) (lf 7084387488397454164012) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1112516660839645198) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 8560181039900245147660) (lf 2007157) (lf 2007157))) (node (node (lf 12953297049) (lf 8412679151501408124952) (lf 9445804931310846591046) (lf 12953297049)) (node (lf 35738222026781) (lf 8265096210403906191418) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 1112511168515915868) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768189) (lf 7305757407988951777294) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 8560289130689348747284) (lf 13356032135)) (node (lf 128105521160329) (lf 9298122869240100470812) (lf 128105521160329) (lf 128105521160329)) (node (lf 680003) (lf 9298167937122211463254) (lf 680003) (lf 680003)) (node (lf 57731273498665) (lf 9445471630853560107016) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136283283) (lf 3293515) (lf 9445525689442251440164) (lf 117110136283283)) (node (lf 11745419407) (lf 8486340035802906968104) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 1112518859460280328) (lf 13893165199) (lf 13893165199)) (node (lf 69826572574827) (lf 666609716570521612) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 51129237069837) (lf 3359103) (lf 9445804919216218685488) (lf 51129237069837)) (node (lf 2023609) (lf 963864885774172204) (lf 2023609) (lf 2023609)) (node (lf 103972048137830297584173128) (lf 891811144321777712) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16980549813) (lf 8707863078881247084556) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 6420178592157042720796) (lf 8560289170271767347292) (lf 1351717)) (node (lf 68723570745373) (lf 8486403099391829803072) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862863) (lf 1153049059969204328) (lf 140202833862863) (lf 140202833862863)) (node (lf 9335178535360133824700) (lf 999877188910776334) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548869) (lf 70927023808577) (lf 6493947549655459119124) (lf 548869)) (node (lf 125906229502117) (lf 6862963500321660567580) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401632412) (lf 954873079682203720) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821471) (lf 5682236760618164142088) (lf 17248821471) (lf 17248821471))) (node (node (lf 1155085) (lf 3326235) (lf 8707655920994969059354) (lf 1155085)) (node (lf 26941055082509) (lf 9372062967922403770396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789254) (lf 9372063005305799114848) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807751488355205487591464) (lf 8191246156226359771144) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268893319) (lf 3539297) (lf 8781641061171104284708) (lf 10268893319)) (node (lf 7583703081) (lf 9150539916047970631720) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 135799081992204) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 7305649320498383061004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684861581) (lf 139646433361987) (lf 8707863105269526151228) (lf 12684861581)) (node (lf 12953526453) (lf 8265105211006091182126) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 1112516663926652988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 6493947546356924235790) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 872488965) (lf 116061638501487749844697152) (lf 792714904183635988) (lf 872488965)) (node (lf 15503515811) (lf 9297942725255005323292) (lf 15503515811) (lf 15503515811)) (node (lf 12819325087) (lf 9371972920119112007752) (lf 12819325087) (lf 12819325087)) (node (lf 15906676963) (lf 7305577260705321746440) (lf 15906676963) (lf 15906676963))) (node (node (lf 113261375897743) (lf 3424567) (lf 990876586591584282) (lf 113261375897743)) (node (lf 11611185293) (lf 8265096195010743402526) (lf 11611185293) (lf 11611185293)) (node (lf 15638012041) (lf 806221308240166920) (lf 15638012041) (lf 15638012041)) (node (lf 8255299691) (lf 8560289124092278980616) (lf 8255299691) (lf 8255299691))) (node (node (lf 10268893333) (lf 3162479) (lf 9445579739234849751088) (lf 10268893333)) (node (lf 1482931) (lf 1116985074618597416) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 1112485874513608718) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 9445525676248111906828) (lf 2007219) (lf 2007219))) (node (node (lf 14966579343) (lf 7896107267041817853976) (lf 8707854103567829532742) (lf 14966579343)) (node (lf 105016045559963) (lf 900818889037381684) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218709) (lf 1112519963132674118) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 8707601871202370748430) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8781541973183208931348) (lf 1105927)) (node (lf 92919941079177) (lf 7896107269240841109532) (lf 92919941079177) (lf 92919941079177)) (node (lf 17248559295) (lf 9298167936022699835476) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777095) (lf 8707556831907562078216) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 9445777885523826507802) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 8412490009113151242280) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 1112497968739041288) (lf 6375989319) (lf 6375989319)) (node (lf 110016824881924623630434348) (lf 639588118806249484) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 120409073885339) (lf 3424633) (lf 8707854091473201627184) (lf 120409073885339)) (node (lf 9002857885867424759972) (lf 9297996777246626889772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106505241) (lf 1112519959374577678) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121131061) (lf 990868890010189836) (lf 8121131061) (lf 8121131061))) (node (node (lf 105563720745112) (lf 1008889886931681304) (lf 1071977664975962200) (lf 105563720745112)) (node (lf 68723570860085) (lf 9150539925943575281722) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451359) (lf 1071977669606621276) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719037) (lf 8560136005003482988558) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 79791760605869319544422404) (lf 3375377) (lf 8707908119275567382548) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 9150593952646429409308) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15302557896) (lf 9150621006130030886998) (lf 15302557896) (lf 15302557896)) (node (lf 66527500755017) (lf 8117360100739585015816) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 99516071190661) (lf 3277145) (lf 8707709969688055742500) (lf 99516071190661)) (node (lf 16040452239) (lf 7822284270745919422504) (lf 16040452239) (lf 16040452239)) (node (lf 15101190345) (lf 1112519958971924488) (lf 15101190345) (lf 15101190345)) (node (lf 69826438324327) (lf 8707529812508821061644) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 51131384569877) (lf 3473791) (lf 8560181066288524214332) (lf 51131384569877)) (node (lf 1564839) (lf 1008900882047959084) (lf 1564839) (lf 1564839)) (node (lf 103972048137830297449857048) (lf 990890336124108848) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 991351) (lf 8781695091172493295628) (lf 991351) (lf 991351))) (node (node (lf 55528894341157) (lf 8412426952121298173980) (lf 8707908158857985982556) (lf 55528894341157)) (node (lf 103916399665325) (lf 8265105220901695832128) (lf 103916399665325) (lf 103916399665325)) (node (lf 8265145767599913156766) (lf 1153052358504087662) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 69826438225983) (lf 1152999578523074574) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 286739) (lf 70926889590897) (lf 8117261028144852451348) (lf 286739)) (node (lf 8412490009117514285188) (lf 8264916049926136627228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 8486466154184659615816) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 7305550239107557474312) (lf 17248821469) (lf 17248821469))) (node (node (lf 94568470126724) (lf 3195173) (lf 8117414153830718210074) (lf 94568470126724)) (node (lf 59926672416781) (lf 9150341752166807830558) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 1117018059967430756) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915945) (lf 9445624753240890982408) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671546503) (lf 3408231) (lf 9445732855025110859812) (lf 10671546503)) (node (lf 106114751783081) (lf 963862686750916648) (lf 106114751783081) (lf 106114751783081)) (node (lf 51133264076821) (lf 1112511163147206668) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926084186161) (lf 8560027917512914272268) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121508719730837) (lf 7822122132363240767512) (lf 8781695117560772362300) (lf 121508719730837)) (node (lf 12953526441) (lf 9371954891426951331886) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 1153024867290284083) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315186360) (lf 8117261024846317568014) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2483134469) (lf 141304224751841) (lf 8707655917696434176020) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 7896017197248293535772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 1117002666804641864) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132901) (lf 8559955857719852957704) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288457225) (lf 3522875) (lf 1071941381092212762) (lf 3288457225)) (node (lf 15906218125) (lf 963857189192777758) (lf 15906218125) (lf 15906218125)) (node (lf 876621) (lf 639585921863368712) (lf 876621) (lf 876621)) (node (lf 1941739) (lf 8707908112678497615880) (lf 1941739) (lf 1941739))) (node (node (lf 12416393365) (lf 3309935) (lf 8560181059691454447664) (lf 12416393365)) (node (lf 1482805) (lf 8264925065921484406828) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1112497969141694478) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023603) (lf 8191201122429109239820) (lf 2023603) (lf 2023603))) (node (node (lf 122606218076303) (lf 9150485864056349065240) (lf 8707863110767084290118) (lf 122606218076303)) (node (lf 138001394393243) (lf 9298122882434240004148) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520916) (lf 135804584968280) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889361469) (lf 7305703364793423233038) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 9597689991) (lf 3260681) (lf 1044916484390453268) (lf 9597689991)) (node (lf 101716705222821) (lf 8412670146501176623132) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728433) (lf 9150621005030519259220) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076870068535266394278) (lf 6936714436824497684488) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83417800140907063963435012) (lf 3260743) (lf 6936768495413189017636) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 9297933724652820332584) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 1112510063367127048) (lf 6375989263) (lf 6375989263)) (node (lf 130307900350637) (lf 8707502790911056789516) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 981886983952629915) (lf 3539321) (lf 8707863098672456384560) (lf 981886983952629915)) (node (lf 516153) (lf 8412616112101741101100) (lf 516153) (lf 516153)) (node (lf 53332287332377) (lf 1112492472388780058) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852564565) (lf 1071933684510818316) (lf 7852564565) (lf 7852564565))) (node (node (lf 123158188490904) (lf 9150611964845915668504) (lf 1071978764487606360) (lf 123158188490904)) (node (lf 35738221977645) (lf 9150611983537613340730) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664121374) (lf 1062971569863491678) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527069) (lf 891790797451083790) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 92919001325701) (lf 3178773) (lf 9445795896623801139220) (lf 92919001325701)) (node (lf 12550791341) (lf 1026906484464451612) (lf 12550791341) (lf 12550791341)) (node (lf 15302557828) (lf 9298276023513268551766) (lf 15302557828) (lf 15302557828)) (node (lf 62129454227529) (lf 8781442887394336833544) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117110136283269) (lf 3277149) (lf 8191246171619522560036) (lf 117110136283269)) (node (lf 1450033) (lf 7896107275837910876200) (lf 1450033) (lf 1450033)) (node (lf 1835214) (lf 1112467182681440268) (lf 1835214) (lf 1835214)) (node (lf 110621361578709332299202606) (lf 6493947545257412608012) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10537361557) (lf 3277185) (lf 990895278289256508) (lf 10537361557)) (node (lf 2023591) (lf 1026915280557473836) (lf 2023591) (lf 2023591)) (node (lf 8255152219) (lf 1044933531652653104) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 9445804899425009385484) (lf 2040055) (lf 2040055))) (node (node (lf 88255274414894044026257412) (lf 9371657643955939688476) (lf 9445795936206219739228) (lf 88255274414894044026257412)) (node (lf 106115557138605) (lf 1008911877164236864) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 8781641049076476379150) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1106053) (lf 70926889525313) (lf 7305649324896429572116) (lf 1106053)) (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 8523341883) (lf 8486511190180933402696) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 8559928836122088685576) (lf 15504007331) (lf 15504007331))) (node (node (lf 94568470126724) (lf 3375401) (lf 9445579727140221845530) (lf 94568470126724)) (node (lf 59927477723149) (lf 8264916051025648255006) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646791) (lf 1144040757645934694) (lf 1646791) (lf 1646791)) (node (lf 1117020816129425576) (lf 1062924286098604040) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1253401) (lf 3228009) (lf 9445804912619148918820) (lf 1253401)) (node (lf 105564995961004) (lf 1008898683024703528) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916693) (lf 1112518859728715788) (lf 14295916693) (lf 14295916693)) (node (lf 13577380161132188991536) (lf 6936768482219049484300) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 52228882915343) (lf 7822176175558769311768) (lf 9445804925813288452156) (lf 52228882915343)) (node (lf 16711622825) (lf 1116988373153480750) (lf 16711622825) (lf 16711622825)) (node (lf 105180088500219139439820828) (lf 108863664357446) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8523833403) (lf 8781343811501069385742) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 1157564759124410560) (lf 8191201126827155750932) (lf 11074084997)) (node (lf 57727649128485) (lf 8264979100320919928860) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806492703664705601592) (lf 9372062992111659581512) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134706081079461) (lf 6051225685288554807304) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 149536802701320) (lf 3326269) (lf 8781641055673546145818) (lf 149536802701320)) (node (lf 103915728511117) (lf 9298167906335885885470) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 806229004821676040) (lf 1794255) (lf 1794255)) (node (lf 1925347) (lf 9445795890026731372552) (lf 1925347) (lf 1925347))) (node (node (lf 1269787) (lf 3482023) (lf 990888681219489840) (lf 1269787)) (node (lf 93091568025198314593337380) (lf 7084360466799689891884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 1112510063769780238) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 9445579719443640451084) (lf 1859795) (lf 1859795))) (node (node (lf 15100797085) (lf 8265096191712208519192) (lf 8781695123058330501190) (lf 15100797085)) (node (lf 9224227824150620029082) (lf 864793390553235514) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232471708) (lf 135805524607064) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658288700) (lf 8560081961807954444302) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 8191345242015231868948) (lf 10134610055)) (node (lf 128104447385737) (lf 9371900838335818137628) (lf 128104447385737) (lf 128104447385737)) (node (lf 17248559289) (lf 8412724221582542372950) (lf 17248559289) (lf 17248559289)) (node (lf 1908841) (lf 8191093033839028895752) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371656237060) (lf 3162443) (lf 8191147092427720228900) (lf 83418980840616371656237060)) (node (lf 131403519221927) (lf 810740299420041256) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958095) (lf 1112516660436992008) (lf 1958095) (lf 1958095)) (node (lf 138554371817644) (lf 6051198665889813790732) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 15944730714125) (lf 3391869) (lf 8781695110963702595632) (lf 15944730714125)) (node (lf 1515699) (lf 8265096202707324796972) (lf 1515699) (lf 1515699)) (node (lf 66526963769417) (lf 1112516661644951578) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114389) (lf 8707854071681992327180) (lf 16712114389) (lf 16712114389))) (node (node (lf 1351843) (lf 1134990677303492632) (lf 1153049056546455640) (lf 1351843)) (node (lf 68723839311917) (lf 1135009369001164858) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862875) (lf 1153043562411065438) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131228) (lf 8707754993589701623822) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 900803497552822404) (lf 3326229) (lf 8560027925209495666714) (lf 900803497552822404)) (node (lf 15772115119) (lf 1035913683719208988) (lf 15772115119) (lf 15772115119)) (node (lf 98531217785703672605851654) (lf 9298185957018279116896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 8117414143935113560072) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822230220957683957892) (lf 3211615) (lf 999889283538681892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 900812291967615016) (lf 62125695688745) (lf 62125695688745)) (node (lf 102157552558725185994768402) (lf 806241099718197260) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1076488969238724782) (lf 8117261023746805940236) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86322065875085) (lf 1008923970718318603) (lf 1071960072789884988) (lf 86322065875085)) (node (lf 4362543157) (lf 1135001672419770412) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 1071955129416925232) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 666610816082149390) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499043) (lf 8264898035527627112476) (lf 9445777922907221852254) (lf 99517413499043)) (node (lf 139101174472861) (lf 9150620994035402981440) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313305) (lf 630578720528236552) (lf 70925010313305) (lf 70925010313305)) (node (lf 9408965512754617893054) (lf 8781650056275731136526) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 70927023841345) (lf 8781713106670514438158) (lf 90117)) (node (lf 125906229469349) (lf 9297915703657241051164) (lf 9445795942803289505896) (lf 125906229469349)) (node (lf 7084401006900703232156) (lf 9298276011418640646208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321437) (lf 8781280757807751200776) (lf 15101321437) (lf 15101321437))) (node (node (lf 106507) (lf 3195163) (lf 8117360110635189665818) (lf 106507)) (node (lf 128655344124066) (lf 1134992876326748188) (lf 128655344124066) (lf 128655344124066)) (node (lf 1035945575865450695) (lf 1135030259722092640) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 108807751488355205487820872) (lf 9445579717244617195528) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 84023517438318590189256710) (lf 3440993) (lf 8191345250811324891172) (lf 84023517438318590189256710)) (node (lf 62126769446957) (lf 8265096200508301541416) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 1112497969007476748) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202605) (lf 9445426597056309575692) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10537312397) (lf 126451354222603) (lf 8781641074365243818044) (lf 10537312397)) (node (lf 8120705081) (lf 8486367060699206123566) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 990895284127760444) (lf 14967070875) (lf 14967070875)) (node (lf 113643749955258445950812216) (lf 8781316789903305113614) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1335443) (lf 116061638510497148659695712) (lf 9445471637450629873684) (lf 1335443)) (node (lf 11342766215) (lf 8412499009715336232988) (lf 11342766215) (lf 11342766215)) (node (lf 12953575583) (lf 8486529204579442917448) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971941) (lf 6051198663690790535176) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 95668115988614) (lf 3522869) (lf 8707755000186771390490) (lf 95668115988614)) (node (lf 11879686285) (lf 7896107270340352737310) (lf 11879686285) (lf 11879686285)) (node (lf 1908937) (lf 1144052852273938544) (lf 1908937) (lf 1908937)) (node (lf 7449976939) (lf 8707854069482969071624) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573028832560988180) (lf 3260781) (lf 8560136023695180660784) (lf 10330573028832560988180)) (node (lf 483379) (lf 9150611973642008690728) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 792711603165724686) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056437) (lf 8560081960708442816524) (lf 2056437) (lf 2056437))) (node (node (lf 14966579355) (lf 7895981166252251250712) (lf 1071965570348023878) (lf 14966579355)) (node (lf 94905178124558541550665754) (lf 9298023803242437673012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 1112516664597741638) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 8117306060842591354894) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 8117459186528457113620) (lf 11074183301)) (node (lf 89464347826477860678582308) (lf 9297996768450533867548) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12953575613) (lf 9371909876321398472788) (lf 12953575613) (lf 12953575613)) (node (lf 61029942616135) (lf 8117261021547782684680) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161191059) (lf 3473729) (lf 9445732849527552720922) (lf 14161191059)) (node (lf 130303739076749) (lf 9298275992726942973982) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241755149) (lf 1112485874110955528) (lf 6241755149) (lf 6241755149)) (node (lf 110016824881924623630630988) (lf 6493893502061884063756) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 85232590957988797898440714) (lf 3252619) (lf 1153018270220746800) (lf 85232590957988797898440714)) (node (lf 103915996881045) (lf 7822257251347178405932) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 1062947927880466446) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389599349) (lf 8707754992490189996044) (lf 8389599349) (lf 8389599349))) (node (node (lf 15100780697) (lf 8486466127796380549144) (lf 999920069864292440) (lf 15100780697)) (node (lf 68723839311931) (lf 8412670162993851039802) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 1044956071842349148) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 846754801177296910) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7305658333200028598407) (lf 3162383) (lf 8707863083279293595668) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 9371909845535072895004) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15369674953) (lf 9371954913417183887446) (lf 15369674953) (lf 15369674953)) (node (lf 66528037642343) (lf 6936768480020026228744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 86321931657349) (lf 3277139) (lf 846766895805202468) (lf 86321931657349)) (node (lf 16040452263) (lf 837761897184313384) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1071931485487259656) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574823) (lf 8117234002149041668108) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 51131384569883) (lf 3383707) (lf 891816086218522684) (lf 51131384569883)) (node (lf 1564851) (lf 9150548925446248644652) (lf 1564851) (lf 1564851)) (node (lf 103971162662587912732344344) (lf 1112497971423395888) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547861) (lf 8781650055176219508748) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139809902627) (lf 7822131141761518780444) (lf 8707863122861712195676) (lf 29139809902627)) (node (lf 95507501207548606221221916) (lf 900825486107148352) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862815) (lf 1071986465699643500) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872510601273245884) (lf 1044913185855569934) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 155655) (lf 70927023743073) (lf 6936669407425293664276) (lf 155655)) (node (lf 125906229436549) (lf 7084324429206577840156) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808193998979228) (lf 9371900862525073948744) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843423) (lf 6051171642093026263048) (lf 1843423) (lf 1843423))) (node (node (lf 3020136461) (lf 3391773) (lf 8781442897289941483546) (lf 3020136461)) (node (lf 59926672416805) (lf 9372080982320913285148) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575865442438) (lf 9372081019704308629600) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108807751488355205353373736) (lf 8560181037701221892104) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14429659287) (lf 3391845) (lf 8560289139485441769508) (lf 14429659287)) (node (lf 7583834161) (lf 9298113868637915480104) (lf 7583834161) (lf 7583834161)) (node (lf 51133264076883) (lf 990890333708189708) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926084202545) (lf 738667310608580620) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14832345229) (lf 1135043453861691459) (lf 8781650081564498575420) (lf 14832345229)) (node (lf 12416622761) (lf 963865985285799982) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 1062952878165819452) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 6936669404126758780942) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1409359877) (lf 141304359002337) (lf 8117360107336654782484) (lf 1409359877)) (node (lf 11745419399) (lf 9371729701549977747484) (lf 11745419399) (lf 11745419399)) (node (lf 17114325179) (lf 1035937872975020104) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 666607517547266056) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 927837191354310790) (lf 3359035) (lf 999883785980543002) (lf 927837191354310790)) (node (lf 15906218149) (lf 9150539910550412492830) (lf 15906218149) (lf 15906218149)) (node (lf 647245) (lf 1112466082901360648) (lf 647245) (lf 647245)) (node (lf 16040960235) (lf 8707863076682223829000) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122774184073) (lf 3211631) (lf 891809489148756016) (lf 84122774184073)) (node (lf 1532083) (lf 1134999473396514856) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 846775145766289422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 7305757406889440149516) (lf 2056439) (lf 2056439))) (node (node (lf 14966841503) (lf 8265042148516679974936) (lf 8781641079862801956934) (lf 14966841503)) (node (lf 138001528627387) (lf 9371846808334429126708) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890928797) (lf 1153030368271532102) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 8781388847497343172622) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 9445624759837960749076) (lf 1006706695)) (node (lf 97318121824393) (lf 9371846795140289593372) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 1026937270790029396) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608413863) (lf 8781343808202534502408) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1220629) (lf 3162439) (lf 8781713113267584204826) (lf 1220629)) (node (lf 61026049777679) (lf 8486276985408123666472) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 98415418212360) (lf 7449731143) (lf 7449731143)) (node (lf 110016824868412175078228012) (lf 8117206980551277395980) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 120409073901723) (lf 3449251) (lf 8781641067768174051376) (lf 120409073901723)) (node (lf 9002857885867424759956) (lf 864785693971841068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882073) (lf 1153019920428040206) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389566565) (lf 999876089399148556) (lf 8389566565) (lf 8389566565))) (node (node (lf 123155906789528) (lf 9150593950447406153752) (lf 1153042459476590680) (lf 123155906789528)) (node (lf 33539064438813) (lf 9298113878533520130106) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418591) (lf 1153042462899437660) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 8707709957593427836942) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 92919001325703) (lf 3440913) (lf 8781695095570539806740) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 9298167905236374257692) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14228717700) (lf 9371981935014948159574) (lf 14228717700) (lf 14228717700)) (node (lf 66527500754985) (lf 8191147077034557440008) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117108257235077) (lf 3178845) (lf 9445579732637779984420) (lf 117108257235077)) (node (lf 131403384938639) (lf 7896071247040891846696) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034073288) (lf 1153019920025387016) (lf 15034073288) (lf 15034073288)) (node (lf 110621361578709332567834702) (lf 8781316788803793485836) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 51131384569869) (lf 3506559) (lf 8707755018878469062716) (lf 51131384569869)) (node (lf 1564823) (lf 9150593961442522431532) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 1112510066051481648) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 9445777877827245113356) (lf 1040503) (lf 1040503))) (node (node (lf 88253503491431971867082756) (lf 711654510547943452) (lf 8781695135152958406748) (lf 88253503491431971867082756)) (node (lf 103916399665309) (lf 8486466149786613104704) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161194654) (lf 5239505895649074839560) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 8191345238716696985614) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 548883) (lf 70926889590881) (lf 8707556838504631844884) (lf 548883)) (node (lf 8412526037914533249156) (lf 8412490002516081475612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 963880278936961096) (lf 8523358271) (lf 8523358271)) (node (lf 2105569) (lf 639585919782993928) (lf 2105569) (lf 2105569))) (node (node (lf 10470137988) (lf 3227941) (lf 8191201130125690634266) (lf 10470137988)) (node (lf 33538124849165) (lf 9297915704756752678942) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259986953) (lf 9298276031209849946212) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 990866690986934280) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429708439) (lf 3424615) (lf 8707908128071660404772) (lf 14429708439)) (node (lf 106114751766697) (lf 9150548923247225389096) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327403610133) (lf 1044933529236733964) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084153393) (lf 8707601870102859120652) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 9445777904215524180028) (lf 1302559)) (node (lf 12953526425) (lf 1035923579323858990) (lf 12953526425) (lf 12953526425)) (node (lf 51132995575837) (lf 1153024870713393212) (lf 51132995575837) (lf 51132995575837)) (node (lf 8523849851) (lf 8191048001141289992206) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483200005) (lf 141304224751809) (lf 8781442893991406600212) (lf 2483200005)) (node (lf 1384489) (lf 810733702350274588) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 1135017065582559304) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 8707529810309797806088) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288440841) (lf 3178813) (lf 1153006175592841242) (lf 3288440841)) (node (lf 103915728511141) (lf 9371909846634584522782) (lf 103915728511141) (lf 103915728511141)) (node (lf 876611) (lf 1112467182413004808) (lf 876611) (lf 876611)) (node (lf 16040943843) (lf 8781695088973470040072) (lf 16040943843) (lf 16040943843))) (node (node (lf 101715094446217) (lf 3408241) (lf 8707755012281399296048) (lf 101715094446217)) (node (lf 31339638464533) (lf 9150368781461153497132) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 98415820865550) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056419) (lf 8560136003903971360780) (lf 2056419) (lf 2056419))) (node (node (lf 122606218043535) (lf 9298059816646293913624) (lf 8781650087062056714310) (lf 122606218043535)) (node (lf 12819325083) (lf 9371954894725486215220) (lf 12819325083) (lf 12819325083)) (node (lf 1008927827197329564) (lf 127555362160728) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68726792364093) (lf 792711605648752654) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 1062930883168370708) (lf 10134560903)) (node (lf 97318121808009) (lf 954848890426392604) (lf 97318121808009) (lf 97318121808009)) (node (lf 17248559293) (lf 1117009263874408532) (lf 17248559293) (lf 17248559293)) (node (lf 9076843046387410583718) (lf 7305649318299359805448) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980732527781374738436) (lf 3293511) (lf 7305703376888051138596) (lf 83418980732527781374738436)) (node (lf 11879702671) (lf 6862972514117985091624) (lf 11879702671) (lf 11879702671)) (node (lf 7449731087) (lf 999897532694511624) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590573) (lf 8781289767206029213708) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 981886983818403986) (lf 3187075) (lf 8781650074967428808752) (lf 981886983818403986)) (node (lf 466967) (lf 8486403088396713525292) (lf 466967) (lf 466967)) (node (lf 66526426865737) (lf 990890334647713818) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852564533) (lf 1152998479011446796) (lf 7852564533) (lf 7852564533))) (node (node (lf 2617548835) (lf 1035911484695953432) (lf 1153043558988234840) (lf 2617548835)) (node (lf 35738221977629) (lf 1035930176393625658) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424395685918) (lf 1112518865231642718) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664527037) (lf 8117459183229922230286) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 110511187370117) (lf 3195157) (lf 9445804903823055896596) (lf 110511187370117)) (node (lf 15772016813) (lf 9150611967044938924060) (lf 15772016813) (lf 15772016813)) (node (lf 1630279) (lf 9372062999808240975958) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 9445525674049088651272) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 6641530511650192507012) (lf 3293533) (lf 8560181053094384680996) (lf 6641530511650192507012)) (node (lf 3288719405) (lf 8265042157312772997160) (lf 3288719405) (lf 3288719405)) (node (lf 1835208) (lf 806229005090111500) (lf 1835208) (lf 1835208)) (node (lf 110621361574202983892762670) (lf 6936669403027247153164) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10537361549) (lf 3309953) (lf 999902477678215228) (lf 10537361549)) (node (lf 2023575) (lf 1035922479812231212) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 1112516663121346608) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 5682263785514463297550) (lf 2089207) (lf 2089207))) (node (node (lf 88255274414894044227608580) (lf 6420223628153316507676) (lf 9445804943405474496604) (lf 88255274414894044227608580)) (node (lf 106115557138589) (lf 9150593972437638709312) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690051161) (lf 6493884492663606050824) (lf 53332690051161) (lf 53332690051161)) (node (lf 9445881521099734106302) (lf 9445723835731228196878) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204357) (lf 70926889394241) (lf 738671708655091732) (lf 1204357)) (node (lf 3154452519) (lf 9371720694350722990108) (lf 3154452519) (lf 3154452519)) (node (lf 8523341871) (lf 1008916275210747976) (lf 8523341871) (lf 8523341871)) (node (lf 1053968771944571042) (lf 8707502788712033533960) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1171471) (lf 3457321) (lf 891797394520850458) (lf 1171471)) (node (lf 11068316686594672459788) (lf 9150359766565317345310) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15638012103) (lf 9372063008604333998182) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 1071931485487562760) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48929945346069) (lf 3309929) (lf 7305757426680649449520) (lf 48929945346069)) (node (lf 105564995961000) (lf 9150593959243499175976) (lf 105564995961000) (lf 105564995961000)) (node (lf 16443482325) (lf 1071955127001006092) (lf 16443482325) (lf 16443482325)) (node (lf 1007733) (lf 7305703363693911605260) (lf 1007733) (lf 1007733))) (node (node (lf 10551960982613777399822) (lf 7895963151853741735960) (lf 990900775847395398) (lf 10551960982613777399822)) (node (lf 16711622809) (lf 7084387492795500675124) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715726983196) (lf 135802974306374) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17114833147) (lf 6493992582353198022670) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1122437) (lf 9482770506747171569856) (lf 8707709960891962720276) (lf 1122437)) (node (lf 31338833158153) (lf 8412553052910864777244) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806492703664705601584) (lf 9372081006510169096264) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906676901) (lf 6493947543058389352456) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 3350935) (lf 9445723842328297963546) (lf 1543675923)) (node (lf 130304812916909) (lf 1026907583976079390) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 1112473779482869768) (lf 1925327) (lf 1925327)) (node (lf 2056427) (lf 9445804897225986129928) (lf 2056427) (lf 2056427))) (node (node (lf 32437673631771) (lf 3359091) (lf 999895880608448560) (lf 32437673631771)) (node (lf 93091568025198314593337364) (lf 7896017206044386557996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 999897533097164814) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859763) (lf 891789697939456012) (lf 1859763) (lf 1859763))) (node (node (lf 12953313433) (lf 954846691403137048) (lf 9445777909713082318918) (lf 12953313433)) (node (lf 1548349) (lf 9298023806540972556346) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 130853897093208) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 8707655914397899292686) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 8560280123490093989908) (lf 11208351879)) (node (lf 101716705222793) (lf 8265105201110486532124) (lf 101716705222793) (lf 101716705222793)) (node (lf 17248559281) (lf 8486511197877514797142) (lf 17248559281) (lf 17248559281)) (node (lf 62129454243941) (lf 8560027915313891016712) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 86321931657363) (lf 3195211) (lf 8560081973902582349860) (lf 86321931657363)) (node (lf 105015240155279) (lf 7379535391378320605224) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695887) (lf 1062924286098300936) (lf 1695887) (lf 1695887)) (node (lf 1135037413930598572) (lf 6493920523659648335884) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 33537051025429) (lf 3416479) (lf 9445777897618454413360) (lf 33537051025429)) (node (lf 1564857) (lf 9150539918246993887276) (lf 1564857) (lf 1564857)) (node (lf 53332287234073) (lf 806241101328810020) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114357) (lf 8781641047976964751372) (lf 16712114357) (lf 16712114357))) (node (node (lf 15235063971) (lf 1143997876692451352) (lf 1071986461069115480) (lf 15235063971)) (node (lf 68723839311901) (lf 9298276008120105762874) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025162959) (lf 1153057309192093790) (lf 123710025162959) (lf 123710025162959)) (node (lf 9445872513900345131196) (lf 8781541969884674048014) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 900812293645844612) (lf 3326231) (lf 8707601877799440515098) (lf 900812293645844612)) (node (lf 102266259734690) (lf 9150620974244193681436) (lf 102266259734690) (lf 102266259734690)) (node (lf 98531217821735768159698950) (lf 1035951067114553440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 8191201120230085984264) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080579607) (lf 3277151) (lf 1044925280483475492) (lf 2080579607)) (node (lf 4362477615) (lf 9150485872852442087464) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 792710508217499660) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696787118) (lf 8191048000041778364428) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 103914386186389) (lf 117655261069323) (lf 1153024867290513468) (lf 103914386186389)) (node (lf 3825639449) (lf 1144008871808729132) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 1153019922709741616) (lf 16846135515) (lf 16846135515)) (node (lf 70926621024345) (lf 8117234003248553295886) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 125906229436579) (lf 8412471988117571960860) (lf 8781713150650979549278) (lf 125906229436579)) (node (lf 103915996946589) (lf 9371981922920320254016) (lf 103915996946589) (lf 103915996946589)) (node (lf 1585320401457348696) (lf 8117197971152999383048) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2105473) (lf 9445732842930482954254) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155653) (lf 70927023808625) (lf 9445795893325266255886) (lf 155653)) (node (lf 125905424130181) (lf 6420241642551826022428) (lf 9445804952201567518828) (lf 125905424130181)) (node (lf 9298023808194401697964) (lf 9372062987713613070400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490653) (lf 9445363544462503018504) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 122891) (lf 3244315) (lf 8191147086930162090010) (lf 122891)) (node (lf 1417261) (lf 1144000075715706908) (lf 1417261) (lf 1417261)) (node (lf 963883583378350214) (lf 1144037459111051360) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 108807751488355205487820840) (lf 891787498916200456) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10268893331) (lf 3490145) (lf 8560280132286187012132) (lf 10268893331)) (node (lf 7583703085) (lf 8412670153098246389800) (lf 7583703085) (lf 7583703085)) (node (lf 14698569875) (lf 76971719942156) (lf 14698569875) (lf 14698569875)) (node (lf 62129856946225) (lf 6493992581253686394892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12684861589) (lf 136347495825475) (lf 9445723861019995635772) (lf 12684861589)) (node (lf 8120639529) (lf 7896107279136445759534) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 1112510066856788028) (lf 14698569883) (lf 14698569883)) (node (lf 113643491687329514818043960) (lf 9445399576558056931342) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 89070240841860) (lf 116061638510497148122693696) (lf 6936768486617095995412) (lf 89070240841860)) (node (lf 15503532199) (lf 783712104586002460) (lf 15503532199) (lf 15503532199)) (node (lf 17114341567) (lf 1026930673720262728) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 6493920521460625080328) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 113260302033030) (lf 3359031) (lf 8781541976481743814682) (lf 113260302033030)) (node (lf 15906250925) (lf 900806794409476126) (lf 15906250925) (lf 15906250925)) (node (lf 1646729) (lf 9372081032898448162936) (lf 1646729) (lf 1646729)) (node (lf 7315742819) (lf 8781641045777941495816) (lf 7315742819) (lf 7315742819))) (node (node (lf 10330573028832560988168) (lf 3309933) (lf 8707709976285125509168) (lf 10330573028832560988168)) (node (lf 417827) (lf 1035920280788975656) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 806241099852414990) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8707655913298387664908) (lf 2007267) (lf 2007267))) (node (node (lf 10671546511) (lf 9150359763266782461976) (lf 8191345269503022563398) (lf 10671546511)) (node (lf 11585104751532957909018) (lf 7896107282434980642868) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766869) (lf 1062958375723958342) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816731) (lf 8191093037137563779086) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1220741) (lf 3326211) (lf 8191246162823429537812) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 9371783744745506291740) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12953575601) (lf 8412724220483030745172) (lf 12953575601) (lf 12953575601)) (node (lf 108203214782563847118798886) (lf 8191047997842755108872) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403111059) (lf 3506497) (lf 8707908122574102265882) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 6862963506918730334248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315496973) (lf 1112492471180820488) (lf 7315496973) (lf 7315496973)) (node (lf 110016824881924623630630956) (lf 6936615359831718608908) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 85232590957989897410068490) (lf 3375481) (lf 8191345257408394657840) (lf 85232590957989897410068490)) (node (lf 134702322458773) (lf 8264979109117012951084) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 1112518859862933518) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121131109) (lf 8781541968785162420236) (lf 8121131109) (lf 8121131109))) (node (node (lf 15101075613) (lf 963853890657894424) (lf 1044956066809086040) (lf 15101075613)) (node (lf 33539064504365) (lf 8486457139288823463994) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 1112516666074136668) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 8117414147233648443406) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1122313) (lf 3211535) (lf 8781650059574266019860) (lf 1122313)) (node (lf 8560118009301034123428) (lf 8412724189696705167388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14295834757) (lf 1026938370301657174) (lf 14295834757) (lf 14295834757)) (node (lf 62129454243913) (lf 7305703361494888349704) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339658901) (lf 3359063) (lf 8191201135623248773156) (lf 99516339658901)) (node (lf 12819226767) (lf 9150422822457658785832) (lf 12819226767) (lf 12819226767)) (node (lf 14966972559) (lf 1071955126732570632) (lf 14966972559) (lf 14966972559)) (node (lf 62129856897071) (lf 8191020978444014092300) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 33537050976269) (lf 3408255) (lf 8117459208518689669180) (lf 33537050976269)) (node (lf 1466535) (lf 9298122878036193493036) (lf 1466535) (lf 1466535)) (node (lf 103972048106303450790821912) (lf 98418102566960) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16443547829) (lf 9445732841830971326476) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528357437477) (lf 7895918118056491204636) (lf 8781650099156684619868) (lf 55528357437477)) (node (lf 95509714830349899516968988) (lf 9150485886046581620800) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 122610245099679) (lf 1112519965682810988) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 1062927584633487374) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286727) (lf 70927023743041) (lf 7305604288900155785236) (lf 286727)) (node (lf 6641602578041397330052) (lf 7822194192156302082076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592315) (lf 8265105225299742343240) (lf 4362592315) (lf 4362592315)) (node (lf 17248821469) (lf 6493893499862860808200) (lf 17248821469) (lf 17248821469))) (node (node (lf 5167751181) (lf 3522845) (lf 9445525683944693301274) (lf 5167751181)) (node (lf 33538393350157) (lf 7822176178857304195102) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 1035953266137808996) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 8707754990291166740488) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10671546515) (lf 3424613) (lf 8707863092075386617892) (lf 10671546515)) (node (lf 97318524526761) (lf 8265105207707556298792) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972369429) (lf 1112510063635562508) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926084186217) (lf 8117306059743079727116) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14832607389) (lf 1144050653250650179) (lf 9445732868219250393148) (lf 14832607389)) (node (lf 12416622745) (lf 9150593962542034059310) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 1112518862949941308) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 7305604285601620901902) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2483101701) (lf 141304359002305) (lf 8191147083631627206676) (lf 2483101701)) (node (lf 15503581351) (lf 6862999529118679597084) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 9150620998433449492552) (lf 12819226783) (lf 12819226783)) (node (lf 15369789605) (lf 8117233999950018412552) (lf 15369789605) (lf 15369789605))) (node (node (lf 1006739465) (lf 3391803) (lf 1044919782925336602) (lf 1006739465)) (node (lf 12684992653) (lf 8265105202209998159902) (lf 12684992653) (lf 12684992653)) (node (lf 630851) (lf 639585917299965960) (lf 630851) (lf 630851)) (node (lf 15906726115) (lf 8781650052977196253192) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893321) (lf 3260783) (lf 8117459201921619902512) (lf 10268893321)) (node (lf 1466531) (lf 1144006672785473576) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 1112492471583473678) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 846753701665669132) (lf 2023651) (lf 2023651))) (node (node (lf 87421577519247) (lf 8486403077401597247512) (lf 9445723866517553774662) (lf 87421577519247)) (node (lf 12685107355) (lf 8265105214304626065460) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218653) (lf 1153057307581481030) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 9445471634152094990350) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 990873288056700948) (lf 4764803079)) (node (lf 128104984289447) (lf 7896161312436369653788) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953559225) (lf 9298185950421209350228) (lf 12953559225) (lf 12953559225)) (node (lf 131407143297191) (lf 9445426594857286320136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801155093) (lf 3211591) (lf 9445795899922336022554) (lf 46732801155093)) (node (lf 61027123585039) (lf 774711502401011752) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302181903) (lf 135798813556744) (lf 5302181903) (lf 5302181903)) (node (lf 110016824881924623227781164) (lf 8190993956846249820172) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 837756402579759250) (lf 3473785) (lf 9445723854422925869104) (lf 837756402579759250)) (node (lf 9002839869819446395028) (lf 9298023798844391161900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 1153057303823384590) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566549) (lf 1044912086343942156) (lf 8389566549) (lf 8389566549))) (node (node (lf 123158188507292) (lf 8486529178191163850776) (lf 1044957166320730200) (lf 123158188507292)) (node (lf 68723570860077) (lf 1008908578629353530) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664186958) (lf 1044957171353976926) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653501) (lf 8781496933888400261134) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 110511187370119) (lf 3490065) (lf 9445777882225291624468) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 9371954881531346681884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15302459524) (lf 1117010363386036310) (lf 15302459524) (lf 15302459524)) (node (lf 57731273269289) (lf 8560081958509419560968) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117110136316053) (lf 3195229) (lf 891802892078989348) (lf 117110136316053)) (node (lf 131404458745999) (lf 864783494948585512) (lf 131404458745999) (lf 131404458745999)) (node (lf 15034073288) (lf 1153057303420731400) (lf 15034073288) (lf 15034073288)) (node (lf 110620845065368920025317422) (lf 9445399575458545303564) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10478020865789331144716) (lf 3178881) (lf 8781541995173441486908) (lf 10478020865789331144716)) (node (lf 2023615) (lf 9298167914032467279916) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 999897535378866224) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 8781713105571002810380) (lf 974951) (lf 974951))) (node (node (lf 88255274414894044227608610) (lf 9150296715071022415900) (lf 9445777921807710224476) (lf 88255274414894044227608610)) (node (lf 139100906021045) (lf 9150548936441364922432) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161129118) (lf 5460866824533992112136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 8560280120191559106574) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548899) (lf 70926889590849) (lf 8781343814799604269076) (lf 548899)) (node (lf 8412526040113556504708) (lf 774704905331245084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341807) (lf 9150548940839411433544) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 8117206978352254140424) (lf 6913040483) (lf 6913040483))) (node (node (lf 11543879812) (lf 3309861) (lf 8560136011600552755226) (lf 11543879812)) (node (lf 59927477723173) (lf 7822194193255813709854) (lf 59927477723173) (lf 59927477723173)) (node (lf 57730333745161) (lf 1117019159479058534) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899561) (lf 999873890375893000) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642887) (lf 3178857) (lf 8781695104366632828964) (lf 14429642887)) (node (lf 864788446912544936) (lf 8412724196293774934056) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804051) (lf 1112516660705427468) (lf 14832804051) (lf 14832804051)) (node (lf 13577380161132323242032) (lf 8781388846397831544844) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 17044242358287) (lf 7895918115857467949080) (lf 8781713131959281877052) (lf 17044242358287)) (node (lf 16711688377) (lf 9150620984139798331438) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 1153024867290767420) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 8559982882616152113166) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 9463472261) (lf 141304224555201) (lf 9445525680646158417940) (lf 9463472261)) (node (lf 22542605918217) (lf 7084387479601361141788) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862567473) (lf 1144024264971518024) (lf 70922862567473) (lf 70922862567473)) (node (lf 15638241445) (lf 8781316786604770230280) (lf 15638241445) (lf 15638241445))) (node (node (lf 149536802717708) (lf 3195197) (lf 8191345245313766752282) (lf 149536802717708)) (node (lf 97318390243469) (lf 8412724190796216795166) (lf 97318390243469) (lf 97318390243469)) (node (lf 876635) (lf 806225706286743560) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 9445777875628221857800) (lf 16846282987) (lf 16846282987))) (node (node (lf 12416393353) (lf 3441009) (lf 8781541988576371720240) (lf 12416393353)) (node (lf 33538661720085) (lf 9297942734051098345516) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553853078) (lf 135799216209934) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056403) (lf 8707709956493916209164) (lf 2056403) (lf 2056403))) (node (node (lf 8191210140077751713934) (lf 9371846792941266337816) (lf 9445732873716808532038) (lf 8191210140077751713934)) (node (lf 16845889723) (lf 1035926877858742324) (lf 16845889723) (lf 16845889723)) (node (lf 1135030266232520860) (lf 135805256138840) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419804) (lf 8117360104038119899150) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 1071938082557329428) (lf 11208302727)) (node (lf 128104984289445) (lf 9150539909450900865052) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953526449) (lf 1135023662652325972) (lf 12953526449) (lf 12953526449)) (node (lf 9076870068535266164902) (lf 738665111585325064) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371656237074) (lf 3342663) (lf 792723700276658212) (lf 83418980840616371656237074)) (node (lf 16040468655) (lf 8264925063722461151272) (lf 16040468655) (lf 16040468655)) (node (lf 1695943) (lf 1112511162878771208) (lf 1695943) (lf 1695943)) (node (lf 138554371817700) (lf 9445372553860781031436) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 981886983952621714) (lf 3219847) (lf 9445732861622180626480) (lf 981886983952621714)) (node (lf 516119) (lf 9371846803936382615596) (lf 516119) (lf 516119)) (node (lf 48933972287513) (lf 1112510064575086618) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980582645) (lf 8191345237617185357836) (lf 16980582645) (lf 16980582645))) (node (node (lf 6644080675) (lf 9150620972045170425880) (lf 1062977062656868440) (lf 6644080675)) (node (lf 68723839311925) (lf 9150620990736868098106) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658223678075989245982) (lf 1071978769118249054) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 139104664395965) (lf 8191246159524894654478) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 110512261243017) (lf 3227925) (lf 8117306067439661121562) (lf 110512261243017)) (node (lf 15772115117) (lf 9298185919634883772444) (lf 15772115117) (lf 15772115117)) (node (lf 98531217821735768226848834) (lf 9372081014206750490710) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500738633) (lf 7305757404690416893960) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822122132367603810436) (lf 3342685) (lf 8781541981979301953572) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 8412616109902717845544) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 1112473779751305228) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983758) (lf 7305604284502109274124) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12684861595) (lf 1135006070465912884) (lf 1044938474623008828) (lf 12684861595)) (node (lf 9076653869361316282518) (lf 9150620983040286703660) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 1062947930162167856) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 6493920524759159963662) (lf 2023655) (lf 2023655))) (node (node (lf 99517145063587) (lf 7084306414808068325404) (lf 8707908159957497610334) (lf 99517145063587)) (node (lf 139101174472885) (lf 9298167925027583557696) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329693) (lf 6936606350433440595976) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 8560289127390813863950) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335429) (lf 70926621089889) (lf 8117306064141126238228) (lf 1335429)) (node (lf 6912598055) (lf 6862972507520915324956) (lf 6912598055) (lf 6912598055)) (node (lf 8523341855) (lf 9150593976835685220424) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 8781289765007005958152) (lf 1876069) (lf 1876069))) (node (node (lf 3154370575) (lf 3457325) (lf 8117459189826991996954) (lf 3154370575)) (node (lf 11068532865974057410572) (lf 9297933719155262193694) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13490512009) (lf 9372081023002843512934) (lf 13490512009) (lf 13490512009)) (node (lf 1117020816129196200) (lf 1152996279988191240) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 48929945329673) (lf 3178861) (lf 846773492874969136) (lf 48929945329673)) (node (lf 105564995944616) (lf 9298167911833444024360) (lf 105564995944616) (lf 105564995944616)) (node (lf 14832803989) (lf 1112519959240359948) (lf 14832803989) (lf 14832803989)) (node (lf 958563) (lf 792710506137124876) (lf 958563) (lf 958563))) (node (node (lf 10671579287) (lf 8264898033328603856920) (lf 999907975236354118) (lf 10671579287)) (node (lf 1531963) (lf 837768494254080052) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726917660) (lf 990900781685899334) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980599019) (lf 6936714440123032567822) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 1157564759124213952) (lf 8781496937186935144468) (lf 10000375941)) (node (lf 57727112224777) (lf 8486340029205837201436) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806492703664705568816) (lf 8265105231896812109908) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443547813) (lf 6936669400828223897608) (lf 16443547813) (lf 16443547813))) (node (node (lf 1812111379) (lf 3375425) (lf 8560289133987883630618) (lf 1812111379)) (node (lf 130304007577741) (lf 1035914783230836766) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925339) (lf 792708304630841352) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 5460875833932270125068) (lf 1941613) (lf 1941613))) (node (node (lf 32437673615379) (lf 3391859) (lf 1044931877553242160) (lf 32437673615379)) (node (lf 103916265447589) (lf 8486313016404165951532) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 1112511163281424398) (lf 66526426882133) (lf 66526426882133)) (node (lf 1728691) (lf 8117459182130410602508) (lf 1728691) (lf 1728691))) (node (node (lf 15100797081) (lf 9150539907251877609496) (lf 8781713137456840015942) (lf 15100797081)) (node (lf 35738222026805) (lf 7896107285733515526202) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690034775) (lf 135805658841176) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852675792886373586534460) (lf 8781442890692871716878) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355835527) (lf 3260685) (lf 8781641052375011262484) (lf 13355835527)) (node (lf 128105521225897) (lf 963856089681149980) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595545776) (lf 1008923971792142422) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 8707601867903835865096) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190675) (lf 3244363) (lf 8707655926492527198244) (lf 99516071190675)) (node (lf 131404458762415) (lf 7822257249148155150376) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972615) (lf 1062947927477813256) (lf 14966972615) (lf 14966972615)) (node (lf 138554371768492) (lf 6936642381429482881036) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 51129237069845) (lf 3441021) (lf 8781713125362212110384) (lf 51129237069845)) (node (lf 1515687) (lf 9298113870836938735660) (lf 1515687) (lf 1515687)) (node (lf 66526963769369) (lf 1044933530847346724) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549861) (lf 9445723834631716569100) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368227) (lf 6198817663272125448220) (lf 1153051255569743960) (lf 1368227)) (node (lf 33538661785629) (lf 7896107289032050409536) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862871) (lf 1071984266676387944) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345000124) (lf 9445624756539425865742) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7379454317793297612932) (lf 3424537) (lf 6936768489915630878746) (lf 7379454317793297612932)) (node (lf 128654538801314) (lf 9298194926834138529820) (lf 128654538801314) (lf 128654538801314)) (node (lf 127008023060679) (lf 9150621011627589025888) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 8560136001704948105224) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5838675991) (lf 3293535) (lf 1062939679261392932) (lf 5838675991)) (node (lf 7583703087) (lf 9298059825442386935848) (lf 7583703087) (lf 7583703087)) (node (lf 14698586323) (lf 1112485874379390988) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712428351662) (lf 8559982881516640485388) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 121506572230805) (lf 123152819290179) (lf 8191345264005464424508) (lf 121506572230805)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 1153057306105086000) (lf 14832853147) (lf 14832853147)) (node (lf 70926621024313) (lf 8191020979543525720078) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 99517413531813) (lf 8486258964412544385052) (lf 9445795937305731367006) (lf 99517413531813)) (node (lf 139100905971885) (lf 1116998268758130752) (lf 139100905971885) (lf 139100905971885)) (node (lf 12987084341976450695256) (lf 8190984947447971807240) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 70927023841401) (lf 8707908115977032499214) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 286725) (lf 70927023808609) (lf 9445804900524521013262) (lf 286725)) (node (lf 99517413499013) (lf 6641602571436743295004) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808194401697948) (lf 9372081002112122585152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321437) (lf 5460875831733246869512) (lf 15101321437) (lf 15101321437))) (node (node (lf 221195) (lf 3277083) (lf 8560081968405024210970) (lf 221195)) (node (lf 33538393350181) (lf 9298275991627431346204) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035941177416278150) (lf 9298276029010826690656) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108807456308923179341512744) (lf 8117459179931387346952) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671562903) (lf 3514795) (lf 8707854084876131860516) (lf 10671562903)) (node (lf 4362477609) (lf 954855487496159272) (lf 4362477609) (lf 4362477609)) (node (lf 981902380739747986) (lf 98415686647820) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 70926084202601) (lf 6936714439023520940044) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14832345237) (lf 138546787516483) (lf 8560289152679581302844) (lf 14832345237)) (node (lf 8120639513) (lf 9371846805035894243374) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 1112511166368432188) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445145505848) (lf 6051225688587089690638) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1089541) (lf 116061638510494949099438144) (lf 7305703368091958116372) (lf 1089541)) (node (lf 11745419427) (lf 9150368772665060474908) (lf 11745419427) (lf 11745419427)) (node (lf 12819325103) (lf 9150611991234194735176) (lf 12819325103) (lf 12819325103)) (node (lf 15638241507) (lf 6936642379230459625480) (lf 15638241507) (lf 15638241507))) (node (node (lf 113261375774854) (lf 3408183) (lf 9445624763136495632410) (lf 113261375774854)) (node (lf 12684992677) (lf 9371846796239801221150) (lf 12684992677) (lf 12684992677)) (node (lf 15638012041) (lf 98418102820912) (lf 15638012041) (lf 15638012041)) (node (lf 8255283307) (lf 9445723832432693313544) (lf 8255283307) (lf 8255283307))) (node (node (lf 10330573028832560971784) (lf 3342701) (lf 8781496952580097933360) (lf 10330573028832560971784)) (node (lf 417811) (lf 9150620980841263448104) (lf 417811) (lf 417811)) (node (lf 52232775721031) (lf 792711607729127438) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 8781442889593360089100) (lf 2007251) (lf 2007251))) (node (node (lf 12819095695) (lf 864774698855563288) (lf 8560280150977884684358) (lf 12819095695)) (node (lf 12819341499) (lf 8486403092794760036404) (lf 12819341499) (lf 12819341499)) (node (lf 121510733455517) (lf 1071965574978715718) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816699) (lf 8560027918612425900046) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1351813) (lf 3514795) (lf 8707754996888236507156) (lf 1351813)) (node (lf 97318121824421) (lf 864776897878818844) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 9150593983432754987092) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214755541699262988326) (lf 8559982879317617229832) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161240211) (lf 3522881) (lf 8781695098869074690074) (lf 14161240211)) (node (lf 1433647) (lf 8264916056523206393896) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 891811141637423112) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 7305550241306580729868) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 102815008792731) (lf 3408249) (lf 8560280138883256778800) (lf 102815008792731)) (node (lf 6936804533563976614036) (lf 9150422824656682041388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882121) (lf 1071955127135223822) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131093) (lf 9445624755439914237964) (lf 8121131093) (lf 8121131093))) (node (node (lf 15101075609) (lf 9150548914451132366872) (lf 1062970465587003480) (lf 15101075609)) (node (lf 33539064504349) (lf 954865383100809274) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451415) (lf 1062970470351863900) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067049149) (lf 8191201123528620867598) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2751668233) (lf 3326223) (lf 9445732846229017837588) (lf 2751668233)) (node (lf 8560081976655523119240) (lf 1008892085954936860) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15369576581) (lf 1035945569556414550) (lf 15369576581) (lf 15369576581)) (node (lf 62129454243881) (lf 792708307113869320) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117108525703317) (lf 3227993) (lf 8560136017098110894116) (lf 117108525703317)) (node (lf 16040583343) (lf 9297996775047603634216) (lf 16040583343) (lf 16040583343)) (node (lf 16040714383) (lf 1071931486091722760) (lf 16040714383) (lf 16040714383)) (node (lf 69826572574767) (lf 8559955859918876213260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51129237020685) (lf 3441023) (lf 8191246184813662093372) (lf 51129237020685)) (node (lf 1466519) (lf 9371909854331165917228) (lf 1466519) (lf 1466519)) (node (lf 103972048137830297584074776) (lf 135801497911344) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443416757) (lf 8707908114877520871436) (lf 16443416757) (lf 16443416757))) (node (node (lf 55528894308389) (lf 8264852999531353325596) (lf 9445732885811436437596) (lf 55528894308389)) (node (lf 106115557187765) (lf 9371846814931498893376) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 1153051258992459884) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023726687) (lf 1071934784022446094) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 286731) (lf 70927023611969) (lf 693635712381304852) (lf 286731)) (node (lf 8412526040113757855906) (lf 7895981168451274506268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 8412679177889687191624) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 6936615357632695353352) (lf 1843421) (lf 1843421))) (node (node (lf 81000834017453136196747268) (lf 3359007) (lf 7305757414586021543962) (lf 81000834017453136196747268)) (node (lf 59927477755949) (lf 8264898036627138740254) (lf 59927477755949) (lf 59927477755949)) (node (lf 57730333745223) (lf 9150621013826612281444) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608659625) (lf 8781541966586139164680) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429642899) (lf 3359079) (lf 8781650068370359042084) (lf 14429642899)) (node (lf 106114751783085) (lf 8486466136592473571368) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327672078421) (lf 999897532962947084) (lf 64327672078421) (lf 64327672078421)) (node (lf 62129722695729) (lf 8191093036038052151308) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121506572181645) (lf 1144052852273938499) (lf 8707908141265799938108) (lf 121506572181645)) (node (lf 16711622837) (lf 9298167915131978907694) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 1112519962461585468) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 693632413846421518) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409392645) (lf 141304358969537) (lf 8560081965106489327636) (lf 1409392645)) (node (lf 15503515783) (lf 7084360458003596869660) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 9371981927318366765128) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 8191020976244990836744) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288457229) (lf 3440955) (lf 1062934181703254042) (lf 3288457229)) (node (lf 15906349229) (lf 8486466131094915432478) (lf 15906349229) (lf 15906349229)) (node (lf 745549) (lf 806222407751811080) (lf 745549) (lf 745549)) (node (lf 16846266603) (lf 9445732839631948070920) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876937) (lf 3285391) (lf 8191246178216592326704) (lf 10268876937)) (node (lf 1466515) (lf 9298275998224501112872) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 891811142040076302) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023635) (lf 8117414146134136815628) (lf 2023635) (lf 2023635))) (node (node (lf 105014032031887) (lf 900803495874592792) (lf 8560289158177139441734) (lf 105014032031887)) (node (lf 16845873339) (lf 963869283820683316) (lf 16845873339) (lf 16845873339)) (node (lf 139103053717661) (lf 120958292295768) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492541) (lf 6936768483318561112078) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 999880487445659668) (lf 4764852231)) (node (lf 128104447402121) (lf 8265096193911231774748) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953559217) (lf 1035944470044786772) (lf 12953559217) (lf 12953559217)) (node (lf 9076870068535266394310) (lf 6493992579054663139336) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46732801187861) (lf 3227975) (lf 9445804907121590779930) (lf 46732801187861)) (node (lf 11879702695) (lf 9150359772062875484200) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 990890333439754248) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639781) (lf 8559928838321111941132) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 981871590655615122) (lf 3506553) (lf 8560289146082511536176) (lf 981871590655615122)) (node (lf 9002857884217955877012) (lf 7896107278036934131756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 135799618863124) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566517) (lf 1062926485121859596) (lf 8389566517) (lf 8389566517))) (node (node (lf 123158188507288) (lf 1026904285441196056) (lf 1062971565098647640) (lf 123158188507288)) (node (lf 68723570860061) (lf 9298167921729048674362) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 1112516666208354398) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224522429) (lf 9445579720543152078862) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 110512261111943) (lf 3522833) (lf 8781713109969049321492) (lf 110512261111943)) (node (lf 11745468579) (lf 8486529180390187106332) (lf 11745468579) (lf 11745468579)) (node (lf 125358554284164) (lf 1144031961552912470) (lf 125358554284164) (lf 125358554284164)) (node (lf 66528037642341) (lf 8707655911099364409352) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136348821) (lf 3244381) (lf 8117459195324550135844) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 9150449844055423057960) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1687752) (lf 806222408020246540) (lf 1687752) (lf 1687752)) (node (lf 110621361578709332567638062) (lf 6051225687487578062860) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10478164998020038557708) (lf 3211649) (lf 9445624781828193304636) (lf 10478164998020038557708)) (node (lf 1368215) (lf 9371954890327439704108) (lf 1368215) (lf 1368215)) (node (lf 6241869907) (lf 1112511165563125808) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 9445795892225754628108) (lf 974935) (lf 974935))) (node (node (lf 88255274378863047984037892) (lf 9297870667660967264284) (lf 8781713149551467921500) (lf 88255274378863047984037892)) (node (lf 139100906021021) (lf 9371909865326282195008) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918370892693662) (lf 5682227753418909384712) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140203773386943) (lf 8707854072781503954958) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889525345) (lf 9445426601454356086804) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 9150359765465805717532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341791) (lf 9371909869724328706120) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 8190993954647226564616) (lf 15504023779) (lf 15504023779))) (node (node (lf 11544002701) (lf 3326245) (lf 8707709964190497603610) (lf 11544002701)) (node (lf 59926403915789) (lf 7895981169550786134046) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477237858288345096) (lf 1135033558256975974) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 136904835670185) (lf 1044909887320686600) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7895918115861830975622) (lf 3211625) (lf 9445777891021384646692) (lf 7895918115861830975622)) (node (lf 97318457409704) (lf 8486511172588747358248) (lf 97318457409704) (lf 97318457409704)) (node (lf 121510330785941) (lf 1062947927746248716) (lf 121510330785941) (lf 121510330785941)) (node (lf 13577380161132323209264) (lf 9445471633052583362572) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 34636696870927) (lf 7084306412609045069848) (lf 9445795918614033694780) (lf 34636696870927)) (node (lf 12416524441) (lf 9371981913024715604014) (lf 12416524441) (lf 12416524441)) (node (lf 105181121531399715726983244) (lf 1153057306910392380) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389615675) (lf 8707556835206096961550) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000343173) (lf 1157564759124410592) (lf 8117414150532183326740) (lf 10000343173)) (node (lf 26940786647049) (lf 7822257242551085383708) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 9298276015816687157320) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 9445399573259522048008) (lf 16443613413) (lf 16443613413))) (node (node (lf 149536802717704) (lf 3277117) (lf 8560280126788628873242) (lf 149536802717704)) (node (lf 130304007577765) (lf 1008893185466564638) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291233317385855844362) (lf 1112470480947937288) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1958123) (lf 8781713103371979554824) (lf 1958123) (lf 1958123))) (node (node (lf 828746454143238280) (lf 3457393) (lf 9445624775231123537968) (lf 828746454143238280)) (node (lf 64324987297813) (lf 6862999537914772619308) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 990890333842407438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 8781496932788888633356) (lf 2056371) (lf 2056371))) (node (node (lf 10671595673) (lf 7896161310237346398232) (lf 8707908146763358076998) (lf 10671595673)) (node (lf 16845856923) (lf 1135006070466281524) (lf 16845856923) (lf 16845856923)) (node (lf 1135028616763703452) (lf 129754385449048) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658419772) (lf 8191147080333092323342) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 1153002877057957908) (lf 13355786375)) (node (lf 101716168319113) (lf 9298113862040845713436) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197695665) (lf 9298276022413756923988) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 8117306057544056471560) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840616371454885892) (lf 3424585) (lf 8117360116132747804708) (lf 83418980840616371454885892)) (node (lf 97318524477583) (lf 7379508369780556333096) (lf 97318524477583) (lf 97318524477583)) (node (lf 1827023) (lf 1044933528968298504) (lf 1827023) (lf 1827023)) (node (lf 130307833233580) (lf 5682263784414951669772) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1286173) (lf 3375485) (lf 8707908134668730171440) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 7896161321232462676012) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426865689) (lf 999897533902471194) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114405) (lf 8560280119092047478796) (lf 16712114405) (lf 16712114405))) (node (node (lf 11208532131) (lf 1116976278525575192) (lf 1071984262045827160) (lf 11208532131)) (node (lf 35738221912093) (lf 1116994970223247418) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025195735) (lf 1112519964743286878) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104127525053) (lf 8560181040999756775438) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 756688309476966532) (lf 3277077) (lf 8191093043734633545754) (lf 756688309476966532)) (node (lf 12550791331) (lf 9371972895929856196636) (lf 12550791331) (lf 12550791331)) (node (lf 98530627489893313900199942) (lf 1026943867859796064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 846751502642413576) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230218758660702340) (lf 3162463) (lf 9445624768634053771300) (lf 7822230218758660702340)) (node (lf 3288719401) (lf 8486403086197690269736) (lf 3288719401) (lf 3288719401)) (node (lf 6107619411) (lf 792710503654096908) (lf 6107619411) (lf 6107619411)) (node (lf 1144045712696983726) (lf 693631314334793740) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832345243) (lf 963880277192015883) (lf 1062952873400926268) (lf 14832345243)) (node (lf 1515577) (lf 1116987273641852972) (lf 1515577) (lf 1515577)) (node (lf 14967087323) (lf 1112518862144634928) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 7305577264003856629774) (lf 2023639) (lf 2023639))) (node (node (lf 125905424130211) (lf 7822176177757792567324) (lf 8781695136252470034526) (lf 125905424130211)) (node (lf 139101174472877) (lf 9371954901322555981888) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329689) (lf 7305541231908302716936) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445881518900173848766) (lf 8707863079980758712334) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204359) (lf 70926621089857) (lf 8560027921910960783380) (lf 1204359)) (node (lf 11342766243) (lf 7822203199355556839452) (lf 11342766243) (lf 11342766243)) (node (lf 12953575611) (lf 9298167929425630068808) (lf 12953575611) (lf 12953575611)) (node (lf 59930430972003) (lf 9445372551661757775880) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 81605370723245044522893318) (lf 3391797) (lf 8191246166121964421146) (lf 81605370723245044522893318)) (node (lf 11879686309) (lf 9371720695450234617886) (lf 11879686309) (lf 11879686309)) (node (lf 15638012103) (lf 1135043453861691504) (lf 15638012103) (lf 15638012103)) (node (lf 1117020815994978472) (lf 8191345235418162102280) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 48932092846101) (lf 3195245) (lf 8117414165925346115632) (lf 48932092846101)) (node (lf 1466419) (lf 8486529186987256873000) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 1153057303689166860) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 8117360102938608271372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671579279) (lf 756688307798474776) (lf 1044943972181147718) (lf 10671579279)) (node (lf 67624059232283) (lf 9297996781644673400884) (lf 67624059232283) (lf 67624059232283)) (node (lf 105181121517887267174711324) (lf 999907980940656710) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980599003) (lf 7305649321597894688782) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074117765) (lf 1157564758855778496) (lf 9445579723841686962196) (lf 11074117765)) (node (lf 57727649128457) (lf 837755300114546716) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806492703664571351088) (lf 963886876006727764) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 9003074085041039229092) (lf 7305604282303086018568) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10134659219) (lf 3408193) (lf 8707863086577828479002) (lf 10134659219)) (node (lf 103915460010125) (lf 9371981904228622581790) (lf 103915460010125) (lf 103915460010125)) (node (lf 15705260238) (lf 806241099449761800) (lf 15705260238) (lf 15705260238)) (node (lf 68727060930661) (lf 5682236762817187397644) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 85232590831888008332066826) (lf 3424627) (lf 1062946276331159600) (lf 85232590831888008332066826)) (node (lf 103916265447573) (lf 9297969755648862617644) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 1044933529370951694) (lf 48934106603545) (lf 48934106603545)) (node (lf 9224480056518695862450) (lf 8191246158425383026700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15101075615) (lf 8265105198911463276568) (lf 9445795924111591833670) (lf 15101075615)) (node (lf 35738222026797) (lf 9371846811632964010042) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701915) (lf 140754065293400) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224768237) (lf 9445525677347623534606) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13355901063) (lf 3293453) (lf 9445723839029763080212) (lf 13355901063)) (node (lf 128104984289417) (lf 9150548916650155622428) (lf 128104984289417) (lf 128104984289417)) (node (lf 581699) (lf 9150593984532266614870) (lf 581699) (lf 581699)) (node (lf 57731273498697) (lf 8781388844198808289288) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108257235091) (lf 3260747) (lf 8781442902787499622436) (lf 117108257235091)) (node (lf 131403519221903) (lf 8264979106917989695528) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714439) (lf 1062924286836965384) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7305577262904345001996) (lf 1957999) (lf 1957999))) (node (node (lf 33537051025421) (lf 3539325) (lf 9445795912016963928112) (lf 33537051025421)) (node (lf 1515671) (lf 8265105209906579554348) (lf 1515671) (lf 1515671)) (node (lf 66526426767385) (lf 1112516662316040228) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980549845) (lf 8560289126291302236172) (lf 16980549845) (lf 16980549845))) (node (node (lf 1859747) (lf 6346391615862070296604) (lf 1153052355081388120) (lf 1859747)) (node (lf 68723570810925) (lf 8265042170506912530496) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025162911) (lf 1112519965414375528) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513899808129212) (lf 990869989521817614) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 900812294652502150) (lf 3490073) (lf 7305703371390492999706) (lf 900812294652502150)) (node (lf 128655344124076) (lf 9371981903129110954012) (lf 128655344124076) (lf 128655344124076)) (node (lf 127007083520135) (lf 9298194964217533874272) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129453998121) (lf 8707709954294892953608) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080563219) (lf 3318163) (lf 1071946878650351652) (lf 2080563219)) (node (lf 3288703017) (lf 9371846801737359360040) (lf 3288703017) (lf 3288703017)) (node (lf 14295916691) (lf 1112492471449255948) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 8707556834106585333772) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 103914386186381) (lf 1135030259721961539) (lf 8560280145480326545468) (lf 103914386186381)) (node (lf 4362543145) (lf 9372062976718496792620) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 1112497972228702268) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943320) (lf 8559955861018387841038) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 125905692598437) (lf 756690506821730332) (lf 9445804944504986124382) (lf 125905692598437)) (node (lf 139100905971869) (lf 1135012667536048192) (lf 139100905971869) (lf 139100905971869)) (node (lf 1585337444088922200) (lf 8559919828922833928200) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 70927023841393) (lf 8781695092272004923406) (lf 70927023841393) (lf 70927023841393)))))))
set_option maxRecDepth 524288 in
private def p37169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c2364205865608129bcd3791eaa058c77d537982be05ac85a5377833e4c229bac7a50fe94dce3d986c8a6e302cc7b2536f806a4c02172c2e506e94db6028803700ed0ee61958429077109e613c84bea6d70a0c9b4c021242949963b89264a6cf1ccc35a86530dfd4d9619583b8a6c71adc13e536185524d7e0ec82808a671ddc29949139296244a9aec1cd03960e4c22e535b89f61cfa9acc6b70df54d5e0108210a6ab007c052533985d21adc99c5343a6861cfa9a9c0bd26a301a4069934f909e21ce4aa8872a69b128c275534b8232073a46bc94b11ad4d262f38777022614ca9a3c02f005637da43ac94310e9240e4a48902a68b076410953438d7212fa9a0c6bb267f1ae439f52d78aee4b5a99ed33b097d4b0e3bb92c2a6771ad4359873ea6730a0c01080aaa607068c9815337830e16ca99ac60f09d94cce2c18150a663077c141532f807204d412b8080a65b00fc1548098a6571adc99353298d6e12fa993c2a925294c960ec820ca64705cc04948b592aa22d2990c5f50b394c7e0289214a63b184c278531b894a48ca98cc13106ea1cf429953178be213c298ac4a525cd49e61549278a61f00fc0ec930e916f24bc45b486191762182989c2e9014d23b64aa88eca6230064052530f85520832986c2e90d6e4a52985c0410c6a11b2984c0c10fc54c1e02880a4a60b1adc14153038b06053a980c18b01254bfe1b2873b0ca14bf60c681d0a5f70b7c0534887925e221a97cc1d905894bde0ec8282a5eb1f043e4873ea5e70a9c0ec8210a5e30acc18a52ef924a23ca976c44908b20dd2975c32f065a0092974d2190d91484e9098375090e122410f84dd004a140c29852e7808a147423552e5834a069c1ba52e3898a00bc04792190d8d249647f89248bdf011c23745eb8bde12e42f552e1821e14c2952c77308564a923fac7730fe94b7e1cc826aa5bb0ca4072838d06954b6e0c681850a454b661af835b03694b5e30385b4a5ab109422e478d8ee21e32937c77124dd4b4e0568e68a56b02b473747918ee21e424b0d2b512c1247e4aa891ea4731dc491c52d1873648e21d1c32302760e8a967c32307454b363b883990f154b2e2ba8199027d4b26465891ca58f1f5c2da52c5827e220442b526f8d2e49ba961c4fb0a654b060568e72918f231c464895e9143252c45040cd819a0cea455c96311554afe1128652a5431dc41cc92a0a57b1dc434a878aa57710bc37c48a382d23be2424c84911450cee190833aa5731dcc3cd87f0a56f0ca41fa83890ec20d2a95ac9631289226e49c889aa56723044a4c94b12914ac63ae87dc869f0ca41a752af913624e44a6503786520e241a5500ba016058481b52ad8ec21f72955c849118d21f64a5887ca553019c092493b8ee21d6c1c7878a9097212c49d871ea54f185c329489f92b6227a952c7a70fe9229642588a506ad243e4b1890ea54721f44a588c0a5431d543c54937927224da94fc73706e94a763b2834c90ff1dcc21787f50fee1cdc16c8374908f211c43f434986520d221a6c32906990e8619183a091cb258c472529b8f361fca94cc6b125294a5e0c381d0a52b076413e5293872e042c09b529183ae08c243bc92f10ed1f8e2be814e868f0ca41a347df8fc61c8c3ef528f8eee042c27d8530a51b1dc43ab89bca5131ccc31f52638ee24a22912c75f0fc122f6207843d06ae489445e4aef8ee2498a575c775045218643284ae995de2bac29e8ae8a5171c8c39a8522a5130e643ac878ea50f0d6c1b4826897fb2ff464f880319414a160c3851d0b654a0e060814ea503062c93fc041012549f61cb826a9237060c22bc03d0125111e22b844706e9210e421891aa4f70b0c93cc03f0129063e01e818f012549de1ca8790a4eb010423652738ee249ba938c041012949be1cc8790a4cf499c1b587f6a4db1a2c48f8955122d49ae15a8094a4d30e5c19781052425499e3b985310e6a1fc2136c2250ca9099e133835d04d926f61cc878e937326e44de89c70a72272a932c39b0f21498e1cd878ea4c3497c5898b1b0a722c2292fd25f161a14f4581525f8a86153c58049b9936e26fc29e89b8936f150c2a789b6a4bb08b430b8650a4b71d5c3c4525985aa1be292bc59d24ab2174478c92f11e1494e35884bea4a31aac25f524f825e03ca44ac8ff112949361d481a10299492e35586d6a4930af404a524789aa13ba922c4db09dd490e2c184bea48301e491fc1c309e548f63d986caa477007491852398eaa1e3291bc2b1012948d626d922ea46704bc03c523185460252917c2d3014d48b612f807aa457067c0525229872e099249ec95b1279232e4a988caa44f1c14363522592c62292911c01d08d9488612c807aa43f136427740e388621e6c071521d856e1b5a431c95310c5486e09683749103254c4404865910625544325219924a23fc42f521790b6224e4a18892a42b136c0534905897613b2415c35306aa10e2295c907120913d627a852a81c71dcc2f1882b0fe9036e06d80e30049484e3ba822506e9081621587a7077107de0fb8205004948461cb810b0a66097409b84dd00ae01d4243520f845a195a906d20d192a19cc593520d8cb61984594465f8cb6197c618520b844a1942904c65b0c2a18920f4c379064207a41e8833884bb042c298424d84ba09341ba52078c2a19123bfc7690efd) (ReplayFast.packedGroup 6 0x1cfa9dbc77b276d519e07980f50ece0d22a32c765069d518e05e8159125151863e586d8a8bf1eac2cb545d919e23baa2dc52708ed516615286d6a8af0ba41415455915223e2a29c7070ef6208a1dbc587076e054aa28c38f0f19513e0618506a89b008c108544b8c764dea9d0d3a10695512635882a504f91b3e314863708c64e142db86cf097d24462c2873e91ff499c16f92ff034e0694972824d08aa0c6a312c91111fe1892a23c19f27c14fbe02293eea88b139c355926705be4bfc0d4819f0df21bec32987a50e721622a03c159280d4876355921ca8871ac41529412a88300d491b543f91f2173aa1ec4e1014d4c4e2739312a42700eca07407792c601da4a0c7cb0da91fbe26f86ab00ae00ec24e940f08d601ec2428135025a4a3c90987ef05ba1bea125c05700761274a0792e108d601ec09786290c5e092c3288940a8770e2c3b3834a857b0af49385439808e18ec2385437833e02a2a1ac841107e50ce3cd87f8a86310ac3d387f8a85f185c328542d89761b5aa15d2e5014a02a402c82db06e950a6052805906e9509e27d8530a84b077c1405423910e12daa10c5730285486e09a921aa7f315b49fc494192821222a0fc42726c950762e7941b91f62342a0cc6370db61d7c23841e58d12079434154178ebe1f72a0ac8cb1099504e31786d6a82300fc15a8090a81f127402b8078a81b02f40ae813ea8171ea41dc540986ea04340888024a80f02f409f54058316025aa01c4c10f5a1c443665401803e01e29ffc2a3271d4ff63248482a7f7055c93f53f98be616629fbc4e324854fd623593f38ec618fa9f8c03303e6035c30e93ef8a1211c29f6c8e111dd4fae9ce8076a7d30a8c04853e7854649c29f2c7eb11b6259a9f1c45b039d4f860b89282a7bf1cd429953dd85a20dd29edc2d301514f660eb8024a7af146439f53d582ce00bc04753d3808a11c29e8c4b50b3926de0b889b6a79f18b431e873ea79b185c31f53cb825a258a9e4c64108f54f1e14f8210a78b24c437653c1910215cc09f801310f54ed62b993a3817a050a9c5c64308f14e0623c93778dda4d9e49888d2a63300e498c533984a60c7298cc25300ed4be622293a2a5c7011428e8470a5970b4c18d52c5825204c41ba526785be139c054521188b60732903c4bb04f926de06080f492e715e42bd862d0e7d25c635b930525f209fa4b1c24b04b60dd24adc4e100ba02924acc05727692556273933892a71cac9b3494b82164c624a1c08325c5250627d9210927f00bc9624939853e4f02497c4d9263924a604392ca92331dcc933490d8aba26da3f6c76d240d191e3b686468c8b1db432243a586460e9227ac76f09e91e0e3b487828f0f1da43c347818ed21e023c2c7690f091fae3b587ec8cbf1dac3f5447b88be11ea0a2c0870289050e04381428283021c0a0447588be11d223cc45f08f10ce632e865e827f021c09f432186420ce204fc085013d11de22f8476811f020c047490782e24dda464c4e7270122c646488b0911b2324446486f919221ba46dc94b11b50d5e4a583569177252c48641039176040a00bc8bb002d22e645d88b8912f22ec44b48899176222243cc8bb10f1219e45d886691532554454489192aa2242436c90710d9227649c889c9217256c4ac48ff92b6242a456c95b1159222e4ad888a911f258c44748f791fe25ca27cc92f09f123a6497897091cf24bc47448e392862462470c94311cd233e4a188ce90f7254c43d48df92a624a246ec95311ed1c7e4a0871e91b724fc38f44f991c613e225bc8df096d236646e84b69153236c25b48a791c212da43dc8d9096d0d5e4548356908b229c1ab410390f6040a00bc845002d4b8601d846ca5a31dc496852bf8eea4afa95ec50325c14a6e3b9929aa54f0e6495e52778eea4a9a92dc77124b549763b89276937b1dc44de520f8eea4972136c77504d91fc63b987f08ff31dcc3fc47f38ee61fca3c7c7710f1d1e2e3b8878a8f131dc43c447f78ee61fda064c32f01910d2e194834a8ca71dd432947538eea483a32bc7750cad193e3ba864e83d31d4c0f4520b8eea482a328c7750ca119563ba865484bb1ddc12e452f8eee14ba29bc7770a6d14c63bb85308a6b1ddc29a52ff89ce4e2a398c73125fd4f0e26d9306a5330aac94c528d8d2a4a329e0c2d3033e02a425d9294a77f0174270922ea77b24b447dc92f11f54b160418159017a4b1404753bb853e4a529dcc0470a3618f423853b78fce32829c2c57b27094ed601c81d900494ece29384b708ee236c4aa88cca76312e42d953af833e1f8c0e6801f018a111422a80a3275b0b5c1ba493191fe24c29d5c6270c661cfa9d4c29f05a6076413d929509761aec1dc80a88ddf1f9c37753a789ce0b7c37c52fb89ce4bea9d2c2d127394e8e22a939ca743010c108539d80a64e729cfc44505ba0c6a9cec05506e94e6e3218682a733062c9cbc2a3012d4e5601a809290ab22ec42a53938ef63072040c25f00ff01fc00c8080a7231d743ed538f8d6e0b5413e538d8c1a13c249ec7b30b39085e1ab871f127a229a107c217003a083a9c5c05b05d6029a9c4c38b01e54e1e27e8588835b06b41ba53858af21cfa9c1d2ef0d950986130837491072554441538185d24d62998c6b926614dfe34f869d0c2e195a42cc95510b1360e6c18d8506e94df60ff8266a6f7)) (q (ReplayFast.packedGroup 6 0x15c87990fb09a206642b984c30be6149c2e788f910b223b4441859d1252050400283cd011d241e7888a4921b602cc72d8037025e241a524cf1109b602849ed84db037213c2099c857011d02866af8d5d014204cc0cf81a1033a3e9c05780ad21b6396c4b18993825e129403f41339abe357409940a19abe35740508133821a3e9c05780ad21b6396c09795550391043626d93070152396c05982d321b502866af8d5d021a3e9c26d81a50142264c0538a4921b602cc72d812f26da04cc0e84a49a75a04c422a81d09327069c6af8d5d00a2016c72d92e5258a02cc0e8845521b5028626d8d5f1aba06f40df89931cb602cc86d922f003e0064050805b01e64b941c5831a932700dc483c0510f23129403c410da0f2241c8828573098601dc6af8d5d013602bc05690db1cb6555401b812f03a217c43058613221643ec268810d036a0d6c3c884a500f2015c87985350a4e264c524855f14bd043601b819300ee0444086807901ea128428490f30b32149ca5f49079abe3574307844d1f4e02bc05690db1cb6555409781d0889b136ca91413384420e4497240779abe35740ab950500ee396c09990db2aa63c440568fa709b6113483c815f02c2439c882844f0c1e07440e6812902624eb402d92e4889b055c6af8d5d120e067c88280a5015205ac02d82db21ce4b1422781c8826701dc72d950502ae02ccaa04077aa0a055caa0950500ee436c0578fa709b64c1c0cf907902be11348734077825e00dc0ab8d5f1aba55540e481d10c1e44140b0816b20f2439c06081a1033a04cc9ce8076aaab04bc01b8445089e1154a33939d017e01daaa9d50502ae115aaa0c4571e215416a828f11203e055caa0910502d205748739079272a025c0498e5b0572006486d80b11f4e554626d922aaa835414788901f02ae4dbc04b80931cb6006caa890e702b641e43f1819f1f4e02c4aa05551855a025aaa5c35d026d541680f815702ce05640b2910520f2439caa591132a0a436c05980af1cb63e9caa6c19f278554162be8d5f1aba113caa6819f034606840ce8fa7221602b472d860f12c616d40e887cf0f36486c88b90fb0bee5414aa7c2a10629541616c91150e065412aa6c44f0c1e0732aa5d01f02ce44140ac90790afa059487381570fae5522226c1571abe357405980af02c2396c7d391050c1e04bc028936d09b6029c0e88221089a4b92aa4c60f0b6904ce0999547867e03caaa2c1532a87008c14054a989b652a2aa0c2a321b554fe060953d875a054aa9dc56d29d954e63fb87f106b61c8c3c646978d2e26f2a9bc7450efd54d61168650aa670094975822706e954c63ce879f097d54be00c802104290bb6176952d834e02a2a95c18b0b6554a6946926308dd549e41f883d0eaa26f2a92c6b72775548e30784f0aa43107c9b2543d80ba50f2a8fc7930cbd0e063a6838107aa0332a8ec7610f424d941ad842725320d22209c803082610e2a8dc3ff25b954662a78782aa2f104440a83830f064acc21c55158d561b623cdc79b0fe94c862b69320aa2715dc27184bea9af117ca6b55118c86542aa86c2d30d6e139c97d9267097e00840cf950caa1f005c46a550da8164c12a85c6871086234a9d4c939275154263d08280aa0f0a7c0ec84bd0afa15ec94a828105a24d92a82c7e71909540e21887f8aa030a1404754ff8f5616c2a7ec6a10f561b62a7dc03f260153e62d985b90ad61eaca7bc87b123a1b22a5ed4bd25054ebe0bb93aea9eb12f436b54f382ee15f42d954f1897a16ca9ebc52127ad53be0b085730b3153b625b94eb91e2165aa74c17103464a0aa73c7710d3151a636e86d70f3a51a2a72c62f2495538e27281a9014952d69fc856d29695386023863508e1537e16380a8a9bb16c4357c6af0d5a146c28a873ea9b7047406954d988b60c7244bc897124d535e0d786a311b153560c99266a89f513c99d54d38ae622a2a68c1a924cd4fde35b93f6a99f1aac37d54c38eca530aa2bc6b728ad533644981eea78b4f1445354cb8f424d920d9c1b3014953262c086bb097d531e2c0857f296d531649288a691b3233c46c54c384120d22a3ec4a728f905e60bc927ea9830df43c054bf8b9e237447547a78b6a16cc3af879d0e7d10ae3d3842b0fe552f62148152a977239c46854b98b0e1614a5bc6290c6e1cfaa5ac8f1096d50fe441943ea967153429c8476a963149c60954af919e2212935c04124d552b6430808ea957044c29a52278d46489aa54c051245d09861278260a94f133c43d53ad814a4eb405354a5871a0d2a43cc87911e90bae17582ed06e9528e0ec82ab04210b9617082e4a75b10b49d654a18a0614caa4fc193014952762bb85b0a9371e743ed549983f60092a4bc05900b60dd29c5c0470b0e16149e78470835f132c9c541ad835e06b2a4ad46b097d524e099939ca9230084109548f80c20dd29e3c1d9278d147e3e8851f0b6d523635593f6a917077c30d5489a89e1cfa90ec63b2439521e13e82810442109c17754858bea165a161c62f24e90266161803f0131520e43b885ca90321d444254518eb65142a3fc199127d51f631792e0a8f7149c23a54798c863042a3bc39104c91fbe167827c84971fbc12554758352139498354738a4e4fe4a2e8474a8e318442da546f87160d2223ac4cb0c8611d2a36c311039151ae35794698d5a) (q (ReplayFast.packedGroup 6 0x4a2caba41f1a42e07c2b01c7cf0b6958063cc87eaabff0e2c3b28203069957f63cc85c50fd557e63ad95f8abf702f406b55f9871e1e3aafbc38f0eb60d2245bc8b710b957d63e686d8abe71f5c36c52c7831a4b1aaf8c4c5011d4b560ae8ef6905f0e5441792d4abdf01ec87d8260a20b135488255ed8de24ef42e65265a4ca49cc03f55eb90ce2402432c1991252219433c4825886a1ec441255e980720cf412b820cab6700d4ad9553d8afa54f20bfc57709ae05faaf3c2050bd557961d6814caa7f05eca9f55e380ba0092adecaef03a105fe30185ec812f05fc04b42bfab7a4c1201fc03f057e0252af0c4e100ba256c24281930a4a173aaefc38d068d577625a86eaabb7015c03d55d9876609eaaebc04f035d57562888562aba70b7ca1e55d18526023a903c2a3240d573e4078be4a6af00649ab55cd80422bac2435595899656529bbc4cb26ee5652ae5c7e70bee3222ae4c039278d571e01a9230ab8b13542508057090d570e30b864eab831f9c3bd8c38ab7f01a49a780d0a82b505403455bda54a1bfaaddc03501294bf622792fcab7306840e455b7801604faadac0c5033a053aad9c189012156c61a1820cab5f0a9c94a4639830a114c205462b8c7218ac39f55ad8ef224ec34486830466187410755ab8372256aad4c7b30d460282ad3c38d01da04da323c6150c8d56961d6827eab470aac9af520785a6025400c801d240e029aad0c491009a149ca0e8476ab3f00d4acec2ad0129566e0c994deab331264234559783b20eb41405595809a11e2ac9c60309d956460ec827aab1f044c298558d893211aaac5c0c70a0d442e885808eab131d7c29144f58352256a1a9c44b04a20c72093c10109e9048609383530241523e1be878280bf017ca47558789aa135c29b5585808211c2957c243255e1e12ac1c1d90429560602e84e109094ff626f93fcaaff042c299549180325242abec4db09e155ee2669114aaf3136c05255778aae1d1c3c155758b521d7c3ec555d8bc603ae21887f681bf03ac06f8024967314c44864b37a79e282e023847087bb0f5c1ee83cb1735281e59b83c7140e0ef450543c7966e0f041e38b3895ef557457d866315ed2d06298848a966f282459b83d3168155ce6798d0f033233ba974d2e91e352d360c68408967f55cc5a68b3f077a2d22ab9d57316820f2459c557387860f5459b5571840a1bea4e3c10703691b3607689c6820b042408280248d8b1b1425886cc85cf0b8c1738374aadf06343e785b8aadb08e419a81f2aad7012c0278df6aad3043c01255538eea1dcc37f49c78ece0d324dfd5531e3126c614c829721a126ae4d59125052643724d5c28d051243a2424c849137e271c4d585431361271e2a58545183926fe4248c0d1352157460a4849909255a44df8559138d55a62af855b18bd21262a085470a92272a38fc33b10921c7a45ec2f5043622f2ab3c35f036955961ac878e8cf3013c266809e8ce719e43395563847e08e472e4f0785220a2c1478f06a9831d24a6055618cd629e2aafc8ab12ad557633e86671859556e332867b0cfe2c9aaacc7750ee61bd2aabc04f00963992aa9c2951e09550602f8486aa0b010c079540d86ce310603192ea93730cd45d2490d9372243462085450a7e311a620cc410aa2317a486c557121a152c61e4af58d1a49da33ccaf50cf219fc3388b228cf32bd4594867919212bd633d86810cea2c82339caf50ce6309433b8c308ce719cc33e8c2695eb2be457d866f15e94ba679085271e39492626c84eaa45305842b9813ea21749542cc510580ae121287dc111020e01e2879c07900f641e61109228a03f00d49244fa789b613b2788c7e70ba1396e26b84f085730ae404b47918036024a086c39704d1028626292e9011d01de3c88f1121e6396c0568fa709b6548c88284f10f223c4426190f31cb602b47d380a1203e01dc305910b21f615b4550810d11d6064c0cf8881281a41e2983c44f063143ce01d90f2a22f149c88ac04f08ed17a62c181a30bd1444e9ce807aa1e7444c3c88f1100ee1294970846b0a12439c879911700f201240288fa7260e357488590fb09e6183c882936d243e445288bd0f30a121d8c88987911e2201dc09692c321f6445c26384db09ae13647d3910b222a013c9b69105297f183c279536d8a4e020c26193f90be615b447588cb11ba21ec23d86e90b99445e87d80a100ee4cd427685230c16070c0de84ff09fa442c9e1814f0a4e3e9c83c819913c9444e22f90f321cf129492350db8ae65032524c6b105011e463c89281220a130488982b1856249c23c8c791250244123c8c0a1203e1e4472d802b00ee010404a809302e6062487d907921ce144408e80bd0ae6034c43a88ef0b3e1ecc15891128f2300d43c88a48954314449fc479195423e9c02880352786024c0db879095434dbc88284c10d7a00d4050901f00ee021404a809302e6062483c90e7017a15cc3d982a321b64c1c2528aa109da135c26a84d9221643cc88a892908be1a8ca114aa1a1ce182c0dc8613038a442c88b87df033210d45505307898e1344266910b21e6182c91bc4a109d9292691b9112917322e447a40a192360282483c88911e9028678880a1030e05c40c29079120e3e9c0568e5b006e04bc524910b1abf12946aec60b09e529260568e5b220a439c03b84a500f2) (ReplayFast.packedGroup 6 0xbbab1cc4a9297d583612c807eac1315b42e755b9894213ba19fc3ad2a8605320cec0c11d06113c0b8953f075a0a8425e96270502100c13f819d0042007419f9532ab6317d47885483875a589aa37c7ad0d4653b2984c5092611503e01b9233025e05c46cb92f92b714f2e16a95a4a61300dc09789b6a5774aec37a524d80725832905c4a90102097cb0484f2a333149c8cbc48f0ef630528c9c1a1088a07328c6c6170d1e482a8c2c57722f7181c2d9516f808656c2894c17d2611445624e92e0a1331294970503f8c1a13aa7e7d48301a13ce62bd94b69d0705d49264d979b2e01e49e5807a9b2f0154029921b12c601fa6c9c2a1074e0b4413d424b8d6206de1d3827e801b003474184a51aba58f48c28d97231a15b40db8f3909860034741803b094a11ac28491292326020c3428fcf09a2426481f802f1b2604648bd93f911d623bc43a80d32c5a004c8cc824b10f5364e84c903f001a3a0cb1e91851b2e46340db8f39098600eca07916f2c72364c0db8f392c7a4614261918d2252464c04188eb2c761a8425f84d92332092e351824b232d42668c6800d1d061a147e784d12c7a46146cb81b71e72130c01d84a508d614248949193025e503c8bd916f27f2149c24788eb119644526cbc00d1d061294970803b08d61d8c0db8f3902ae059c0b0903f213204bc060807f01e6080ca374d93ac7a46140068e83094a4b8401d846b0ec606dc79c8d971b2613f4b20815702ce058481f9099025e161c060807f01e64f3ca375641801a3a0c01d84a508d613f425c918d2c7a46142b681b71e72130c97087630a1244a48c9868509da3f3c2f884d10b3245ec29188eb025e232ca07916f0a4e123c88a563f852e023ab1ec00d1d06581625294beabdf1aac37c53978be23e9a919c037246544a60db8f39272e44a4b02800d1d0612a46cb8d9300a24f0c98f842d007657ba910c039244158160578fcea72f365c006922d1d051a6e3c687250eae195c34d522d8952097c03f803b25c248b4235962d2c661d8c02a937f246f0e6c3c6522d8076233e253922c836f003474184a5272e42640068e8326de46142b9917b246e00d49ca891b1aba06dc81f918d2c0a3f3c86d84d10be6221444188cf11f2445c2e7916f0a4a441291fc4d5090948de8bd800d1d0600d4049923f2326123c8b784d5246e070c909539782e64e5c7e7819f2646006c00c95ab829e12e4052550d833e0b4c37e484b81ba00923dcc84b12ae1ee2a4fc049293d4d4635b827ea4b31d643c450eb8a2a168c99e48e38946238a4d4c6b724b1238e31a937a801b238c8cb89a91e7202b40598fcf2252136ca86800d09dd26a6020927f24f248c40ab90eb225200b411b891b02e64a0481f9099230a02f44d4848d093245ec8b78511023a01349a849a9808248c4894891b207e02c47e784db250249fc276927508d635740e195ab0ec646348bd852322de124408e852709f626a2006c4a3001a464ab1dc45f0ada132443d5639954245ea2f1c6f90dee10c435a85e30fe958de24994d6ac6b187423454e98b0653a2471c8e305623ce2471c8e3230a02b42268fce91c7162c05688e309b63f3aa22c4a30c5e11b2471d6331b2e364c05680b31f9e44a447191990d5623fca2284beac67135424c84eeaa9b1ac413e54a789aa494aa05c03b093a11aa0a5c14b28154e5e04980351d0602c49cb9128a6370214027848f29ad43ce2e6847b0dc61b1a125c6df0cb2365c6c988e31f9e02bc05691291d06092c01d84a522de4b846ae846b0c8618a48c6917b0c9e3656293848f1822364627d852e927f129427748e389b61a1474180b3225213bc2789523093217c4305918522f645bc8c684cb0ada568438fc19327b51a1602893c3007612947d38571837a01e2006c4db098a003487593a922520a440598e8328ea5534a918051278600e48c69099230a064c2b6893f263640fa2b7c56d294d00368cc865903c215bc006823d29523a0a2b7d129015e02cc7e78e8300a24c7c01d84a521e5003631182970062131435187010d8e248444981ef03aa005400681f3124e2184471891d11be232c0418d911b2a58cc74194a91f9e134c43d963522de015c25084d5090e4cd432091850d0a4f542b8856f06fa1d2438f56358c8606bc23d86eb091a171c6ae918cac6702b47e782d3287a45bcb18c493035d58be35187010d8d58b6252921e92a7254c9b2523f806a12a491f962d00f148fe9ca84a9247d58b602b916f006a4e5425481b71f9e487c8cc8157123605cc81f9099017a13cc0e1860b01024634894962b859221920dbc051278606dc03c5629817a219237ec4db01511bde37e84bb0ded4c4604984db2621589e060814ca7b301849ec545b8992516aa92c16702ca39e2463c7f7254a1094204479385aa5492209c793118e104ab12c7970f71588e3a587970d7e1edab0ec74b2c39049e2e181268fdb1d9c07694a4843b087437287ecac431d1433b961f870a1e02b0ec6c10f2e0f343db5577870e55dab0dc3850cfa1e1aafec4192bf958663a1878281fb03f4091561787061d0c1e187970872231e46387b686431d2419056158ec20d221cac833072a48e2b09c77b1ecd58460c69602ac1f1574a47c749291d58361298210ac171d543c45609838e0c72b03c42f0fed1fae3c987eaac0b3f3c0cc918ca42f)))) (q (q (ReplayFast.packedGroup 6 0x1f562be818d075a2d340a987c70faa008c063933f05011d4e02b84a124651ab6a849660872b1b7436b924b063a0c5c35683950ea61a62ba8d751011d5226060817102a5147e28f85b70f865222bbdc61d28b15de615286d8aeef0aec36e87d328d145ee2bb818722f559de0b596772ee55dd60c2844f03a15dce3d89320aee3149caaac5f70fce318a698cd2f1a621cfa98cc12f2632555234dc4f30d3a183490f869b26fd5dbe2549710aedb0774141576b815a3ac2bb4c0ad1cb95d9e06093eb82e203ca125c2d1049504ae09593eaaecb1f9c5964f1189a615d40cc8f10a06f40dc18e5493806e01eca49807eaec70dd416c831b084a1beabaec4a9243d0b6616c975c8d3b1dd43b8869caec30ca4196820caebf0b442208314abb71284aed575d85ba0dd2a9ec1812a795d6e26c86faaeb3112c18c57578be213cab65c3292d955d5616a9304a6b30b549ac575382ae0542ba8c8cb10ad5d3ea9f84bd2b495d3625d93baae97067c0aa574982ea0722ba3c61328695d16195832d050526f6a1a9527137a1c8c3fc574388b60c62b73d6e7011d18963d78624acaf0accb2b52af870a4ababa0d6eb27514bc622792f0ae7f0b4c0d4573d891a52faad4c7032b515cee268887aae731eb4312538f85424e3ab9bc021003a01e2a52c76529495cd625b973391e2167aa11c0830aea508ca31448980ae1222b98c2c72d0d5cbe3ae87d8ab93094cae4572d815a3ad2b95c0ad1d415ca6056972799b2335c1ba5725848e0b3c18a47858aae1e1298cd2f926315c8e35187030d855c8635187010d855c7e3b986f6ae3b008c00e80f8ae3702b47305719897213bab8bc2c72a9d5c562b68e7aae271c0c351970eae2304bc040570f8f5e5c360b280a08c4b1c0c312570b83424f82b84c60f2a46061c9d856e9889e5ba2b83c165011d5c161638314ae0707441ca85b8ae0314244db56eb889e5baab7fc7710ee620fa083c10703a15bf616a96e8820f041c0e656fb8f562102b39c2b32ce55be6097807eadef12a4b7656f58a4e5822b79c8cb222d5bc6b318154addf068cb6256ed8c2613ca94bc12f252d5bae159831caa3305aca8c56e985420c62b73c15703995b961159532adc7116c14f831c8edb1834924476b8ed61db437556e18afa06042da549d8c065272099c1592d9204cab6fc15703915b76229883cadb71874ac1568382ee5a0ab6cc1870b715b5e0b387ad014159ae264966aadab0eb416256d3845a195223cc00b08f15b4637085ccad9f06342dc41458016220c0a256cd8d7609f2b65c38906e956aead59322ad93133cb3556c7823a057406956c5ab2e0eb40ba84bd02a15b0e97786c4ab57006400d819f02e656aab60c0a5003e03cc1c481c8ad7f451c896864322955af63bb87730bd55aee14787b30d895ae6130921b00fd5ade3d981630b39520e0ba9482881720b494d4407881609c420356b58fda0d2c3b085b8ad671f3c42056b1809a516ab57c6a30add5ab635184cb10f55aae35184cb11515aa614787b329ed5a9e21287f6ad4b220c0a046258d461b2230ac6150c4a191219ec1d9054e0cf410a56a3847e3d9ab50c2e90d6e1bfa062c0c500495a7e194832d04255a760fe838b07f60d1ab4dc037025602fc07a425784ae09241ba417b82f6054ab4cc10706e95a560ec9694ad2f009405f82e4822f04ac05f8116ad2b0a9c8b75693854e4c32b42c03904ae5a12ac1c2a72b055a461479372ad1f052c141568d91be1baaa7bc6a30e0a53dab45c01101ad5a1e0ec9686ad131f942f65687875a0a9c13d56858682083204bc2ad012d5a0e2be8150acd7021cb355681875a1022b3fc2e9287959f646f891cacf7014401c92eaacf30b6c0548423063152661059498a89b006ca265677a4aa023a0d9c059036559d62b981610b3959ce1a181852cdf113c205552f897a1b62a15c0432856083ca978215048e0944b37832d285150ae194834128560dbc9d6c05b275959c60af81651c4159be16d81a7014559b62b9856d1c8951663589458abe70aecaf9566b8aea21eab2bc2512cad59a6197832b02a522de04788b707c54d563f3852718d51f8e0bb819f26aa1f8ab33c1d92cc1599646e85ccacc7161c48856618502507c13e565f842a547436d433f8d620cfaac1c0430686560ab2ec4bd0db5596e3bd8568835313940d480a8acb3190c9bb5657867a083ab2ac765069150a69729428a9cf1dd4a735653830a4b140e45651862e0c641c88268ac2f1f5c0c692d68ddf133c37755a98fce2deaad0c6430e0e1f9c64c556d89b6556e25484eea637132c98d44139006104aa8cc2992b5122f6019956c86ff0dfc45e53c1810e4f02463d2b9118d545e40a961687bb1324ad043c787ba0f1aa3fc57528fd50363a1951692971ddc4a55117899a445a4d8c29113612bdeaad8af689f30d94a0644618e8e54621bec46109f1092e157824a824f14e4093421d8cb60872190c37d0641580620c9600ab2f0a9cacb556f8c2255baa8ec3ed2a390bb627382eca7ab130c9ea53b582ba4ed2ad1c6b12b454b4641892d0ac9f0104235548b8d72522a366c38d0d99546e3b0951aac9b042c96152bd8eee4af2953c757254d592e25d86d8ac93113c18e53a1a742083ab23c4d92a45491e24f9246ac8b181c72d564389ae182c27856418afa05dc2da563d8842) (ReplayFast.packedGroup 6 0x12ec36a45718ae244826c3c4d909e115c62b893e71e6115c6c1984db0ae260dc8c34571b06615c44c8c499248915c6c1994a91cf6136c8b98659054645f48b385712072059c08e85111b0e462c49782df24ce4bfc27881b90bc606f4329899123131ce439285229b0f52a473d80292f6254222b8d833295239ec8b3804d09b645cc24a8029054645f42618d87008a50042b8918b035e4624ba8457189b64bec16f926725fe007c27881b9037a06fc0798571063550060b09401212546268b3983309b645cc32186df0cb24624ae1942aaa134ea4872542b8cb213c4309800d306a5e4a8c4c08b050a60cca548e7b09b645cc24a804d035e233447682a322fa130c6c393d328561424872950b2a124622c1bc4a309dd60d692d925927a560ce7e380ad1cf624fc7e38d8709b213548c5916722e602b473d84a525c25bb4006922d24ca461cae1983085470a8cb028e7ab0631dec321848f185960be2519248ae071354a02c49926690a8e2268fc72e06501422682a31f8d60b626d93130d6e0ba401084bf0152052c982582b808a5632b81c0ad1e615a6e0ec86ac9673183c0c385b30af204bcb4d9703167160a625192e6b04f1294276582580324852c11c48330435504a134393839607341c9813685470a8c05891208fc7136c3f15401833e4f6a9e5c5df284d314e15093ca937730244dd855f18a5006e00d9400b03b6084c0e535f854e4d7ac10c7ff194a30142a38beeb03f0a64146915eb03b1ffc6528be68ae30ca41c592e480a34f0c0288570b03704bc0c281c8a4af059c92b93d4b033152c4d7581782d65742c0ad5d726cf4d9c376c7010c861a8c26586ecb02715cc2f9981183325072a39c48f28e515362a6853b0aa6317a4d8c01b003e01ea4d5c9b11355603e21689c6b01b059cbc3510785120a44883580b9fd645140578f54b00f109c1404ca599462ff4601cca319491ffe3ff8bfd1946601a3ffc805101a1ffc6015809885a0bba652c8191949328e40f88091945601e40287fd17fd328e40a8ca2b00b1ff44038bf4b0070d9c39e8530b0030a240578fa8a77b4ef437557ff814a02a400c822b258a5b04a14417d8afa05f42d9417b8b0e05eaa38c7cb28e1517e284945eafe300ec970846b0ec65fc2bfec4dd2ff7015c243918d00f55fe639f97f78a32141abfac51d22f5018600c8061285e11b2ac9c4a52b255fce35897f18d7218fabf7c6a309821c14b48559389ae564abf6d11527e6502ab3ac4c32ce9186611486190ca54f469e886caad2f0764b4b541d89a2149ca0e957a946b1d6427d8522945f19f4a604a2d82c23542503c63b21310f1e50383c7146a28b41df8a2e946b0f441e28a349e5f010c1a182149de702bc0598e089dbb3cbc76e815d1de52cc65988ac705e62b52598c2f705fe2cc2aa5c36f2a955fae26d938c8bc31e641d045d98bc2176425f40c5807208441c58257273a0312bf4c1832729140e281810f01915f9e3ac878cafcb14242f757e3865a0cac14f827aafc30cacad157df80ba138424353eb806e4faabeec32b065e067c0b8814ca7d70ca4197812f27d5493e01b924ead9f1f5cb6757db847a08e465f55e3865a0cbcaf157c182ee5f02becc17327295f5e1b283592f8e5f5c15b826a94930a1452457d7865a0ca431d8212afab18bc24d846cafa70cb41959456afa301c40358024af9f18bc36a57cd855e2926196832b14915f2e15497c8855b0ab493857c986ca0d8c196832b04f60a0435b82ee973b0f541e18b9caeab0cb41959754af8f0cb4194863b04295f16196832b054a2922be1c49b2f7157be16f84e72bdd5e76028979caf8315f4b3457bf81ea0e3407c5715ae2a39e2237c77b10510ec6260891d11d61b1c2cc861d0a1211ba0bdc0c1076205ea312c4c505321892a7fc92529fd5ef613695c315d60842bc4d78911a55eee06180f8872b09543188394ad6b0e34b5a54ffa772011c238861d0c5a1b0c9c294fead671144b594f398af23ce2b18c04d2c615ee63178468af6f132c29396b10fce5ed646888fb0b995ece060817aac6f01342659636a95b52b4493573988be15b446c96b0ae471304b9c471f8ada1c7c1ee55958f5a5c8aa85c6430e02124c11e86232a165652bd8c493009a08f4bd7d415035d5eb60d792c90d8d5eae1c28242af5305a43d985a0af4f1d841a757a58ef6149c62f57a390861a22bd0c8970d8d50fe2ba943f280d5e7e0b393d524aa2a82bcec03b25d55e6e26587e70bee149c2e955d180625742462c5c10dd521b643688c492031dec616488991122402bccd3c111d551ee247947aa8c312eca3057878c465e1a67ac52718b9042e085853483e3059419a81f1011d13964788aa0836713940d94cf399ea33cc1ba544985a65122bcbc7e718dd2c3e5878c670cfa31a2bcac6432f271dec3838c94af230564848578f8232158aaa7c2d32a9d5e366f18de506e92d0639e87311681402e805815f02d64042bc5d29d08095e2649886eaadc31f5cb705787852e1a8c3808942af0b0a8413e529f8e564a7abc1c6091cb55e060c2834308055dfe57b8c31185619ac57c5671ace238f40ac8e26acb717e4b2d577dabb24bc2b40c2c706315766128824706e954ce16895d8aa131b74a1687ab09e217c42d0533f82ea5a0291fc057094248fa063c0c702a52d36a99822b06e9)) (q (ReplayFast.packedGroup 6 0x4232483c4730b7609e481a8037094a11ac28c852f1afa35ec3428fbf0b9e45342f9856d0a4e04bca0e9813032602748468b8502e252f421081c88b9f16ec13c90350a3a2ce213cc279094a173ca5f914c8b9f450c483908d12aa3ca426182792a1e162c01d80cb1abe1a14252909908d645547df87630ada463c26885f31542148ca9588eb09fe13f427d88dd029e064c2e78527220a44da483d14312aa3ca426182792a1e357c8aa9595120e2a824aac2792fb242349b7914d1abe1a148aa8fbf248213440cc914300ae17cc89b884d8a4e213213cc955229a09e49408f2884f325548a682790c1e3e9c9608fbe92ab450c13c8e7312aa44dc4d98f2902ce130c6ae91551b1a4386a2e8aa0936739cc4aa9137009a450c248811d0b1609e406580412c9e49d4a1984f301264a2c3b1915b0312070c3ee9401001a26cc3d9915e92ab135413c84ee909b436c444960884f339cc24684990946450c89b915b009a50cc79480ad1f7e136c13c9523229909e689b804d228604748ad848d0056059c261851112aa42340cf80a9014a007c010951301b20cc413c8069109e213442c88ed11964f545509631291909e68ad8d7b1afa08cc11e90e1008e084c231863d0c5a4e2c13c96f0aa2721c443b88cb10ba3634b1893d5291b45548b0948d2abd2556288802b0ae602f4b6388711102232ca0393b52c62064c1ce8954a8670474015804125024c8c8a6908d0a2202f4b63887710a250cc034533ba676544aad6c0bd02b6034aacac0bd21b624a40c993c31f7d56062469244aabf457cc0f8297001a5bbc870552b8986162c0ab86851f7e450c55088eb1102518c8468175001a54ac1498a0721c154ae8a6800d303e463c8a155178b0e16149d5550f82ba059c84697d91e51535e27f84fd02a525564aa9160a86708f493c90e09947557c96747bb8716585238dc7bb0e361ef2600c32907160dd221fc42f286510ee1fe81fd2bed0d4621f835108752e6e5cd81830f5a45c25cdc7af0f62471a1efc3df079a2e6a5d2c4910a4e2e925b3c45f009a543c6c64a9f901220345944a97952e2d7c54c85cb16dd2a5e5b38a970b822a7a5b3c5c30b8a2d9a5cfc3bf07b20f445cf4bfd8ffe2ff46518c009357060c78389ab1e31484e02b849d0076484c03d928f231a1222a5ed233025e05c4a49939d07220722a50c6b10da95276bd188d280fb00ec24e805700f951e611b93cb847e01da3ffc7e50ffd4db64049804a6a7011cbeb5195898256528c7c4c32f3d4606150975ea2f70a7cb92517788be59aa19fc2af067d0d4e1598352a2e71034a8b516b89b24ca2892c0c12979178602397c6883310642f0411780a6045a629c6b718a543a608993ca821f043ca505097899e4db281dc4cf2bd93f2e01595be9e6b1964ad64e7f8996535a3d3c4bd0f4d362e3d184be90a75574b0380a88317210c42941839e6a060c93a804108d61d8c2848d8b22e639fc38f912522ee024c48d815702e6062c6ae903b0a46425c151802b09f602f40698871119602c47e5958122d6363624896b08307362c79a804122e639fc38f912522ee123424c84a322d6463c026823f03064604049891b02ae05cc81d9097005614449a94d8b9e6a45cc73f9177023a51e20c1c49922d63cd48b98e7f21d20a8c0c1851b2b0a1d74a4e4183a2e639fc24c916b21d20a8c2bb84d7097e45ec38f91250946463c11f804d091a36346c581830a3a145481d933b00565ebc8ca4183a2e639fc24c916b21d20a8c30181831e6b45cc73f871f224a02cc79a517ba2e639fc8bb811d20764b9c28e849922f645ac87482a2a2e745cc38f91250d0a3f2ca958f352c5a4654164939502ae357c15197d92fd2425cb14903aaab7357c151552b8d0a3f2c38f80af224953ee26a955aa8f3246c81d53e98c1655f29d7c02d2f6148b628c93aa8e3f1c7c8b9d63322d51c7e8b98fcb245a39fc38f973f05451c7e8bb84db21d246042f9871ea2e748b473f93e722e548b68bb8d8d1b1600ec25290992c5a357cb768d97232a0a8c916836b06d2463ca1795c522d614d49ccc527230f123ca3c517da81644543b18522a2cf15f4022851d22524a140de89b6830715dca95403d830600f49f450e9a2ee43a481d91671f96063c8b9c0ad1e69459e8bb90e9207612446c68d8b031e3cd40599173224943a6026849128b6235442a802b023a01a48b39125016608dc79a94fb21d1459e248804d28b6235442a802b023a01a46c68d8b22ce463c11e90e924d63cd40568fcb22e75fac3079647275e00348ca90970bee15d4bdb5167b06e136c7e580ad1e6a491c8b5804d1236590c8bb903b05461244293945b023a234447390e527324602872c5f32ba9424e24f84f2a07301fc00d946703fa03ca7e3c4e725fe0bb4a144f3189225ce273dc45f2d5915c60b9927e85470a8c8be8571303a39ec05980b11e623f1c48d95ab24fe136c81c909302ae00ac05e9173023a1444069887110ee220442890db032602944ad804922ce12440348237047e43944719186b03b15c4151803b094a1a1484c846b1f8e02bc79893951236490402998330c2607140e19427001a45cc945807f282e4a9c90f87f1303960ce25284f2aea31304a62c6a3298a489a920d395094a00ec92055098e7218faa15c6f525764dd2a00c0412889462e3099248a243) (q (ReplayFast.packedGroup 6 0x17cc9ec8d2d0a6e39d47078527155a0274425822b17110b5e0e381bb018a1fb4812841f071a0b5c6c18d2d0e3f02b47e242d7838e06ec062894b05460b5c2f9871e9297135ca749521040a1ea42f6471f8376107c38f42d78376107c16b871f9b025b2c69680ad1f850b5e3f681c70376031407480dd204a0b5c0ec894b1a5a02cc056806f08b6514400694390e3e238c3ef87ad1f921dec6434d2d80b655e24a5c4c3010604bc0dd81c7083e5b2c4a587750ee635fcb5e84910546149c2648c6318b65ce442580b30dd2018c03792671b1d0b5e20f895b27b25b2c0568d2c8147016c16b80a2a04b44a4b6c87a12a413ebe01795189e33007c117814f0972160c37c94309cc7016c0514231898a39fa062c38d06961c84194841f038e06ec0e080c5053e4d74138820703fa5b2c39281d9026e4e7411895db125e5bdc327447d88fa14ca638c0b31cf1031620f838d06961c8c39095210eca076419480c5026d1856372861496c302c47004b5f942228642c68a0c8a6f03a406e93d90a6e1cd428092832a410b9e20f838906521dcca1896cb03ba0b9c9b14993a9325952111c38d06520dd44b1954b043f088c10f884b81d2212a2f7c223258110664558418891300ac28896c680df01bc731964305461224940927f1236447c0ab8173204a41f401580bd223a047428880d310e2220446590db125236340c98faf12b6446a244c489223e01bc73194331e31122ea9a848a89133c64261806f1cc600a4b2182a3223a12248128167023a144455080ad11d623bc7d788cb10ea136c6c680d3223602f402e922b20f91226b2182a3223a17cc2b6806f1cc6122425c84d509b6446c7d7849107ba604c0c9952a8913011488e806f1cc617bca229123092a1224276944b0c264344133800d306a08f43bd8afa8bdf3c6404184c30bde41f488e9643054615b40378e63030660dc89184951326126488d98132c6e52347d745efb06e590c151856d223a17bc0c185f30b1601bc7319123092a264c24c911b0a4e0f7498e8193001a1f7cc1a93e10f5a1dec63885850a5d264e0c1858b09da184c00687df306a21363d68b608bdf13bc244d643054601bc7318499298e4c74006406fac861294037911d1326409424e800d054617dc01d84891e3201fc03d812d00ae015429a911b0a4e2134a5e85ef058a26ac5af918f0c1e447a4c9c99300df12940378259049200e424e884d2236015c26a8079090a4a3cac6484d801a448ca5e8183109a449c26c9335223e1f7c3d6911d24ca123c5b0c77b186d21360069123297a060c38684730dbe190c32a8c2b091e447224ec4a52dd901be24e96f7001a129403782a3091200ec84c9445224a11ac03c8183058a26ac893928f24264474381911b0a4e2d8224ec4a5091212741108225043e571488d94bd058a5fc413e449d894a01bc1328135007601e2037c057223601bc03580530546122488e85350a4e52f416289ab169e268c247855f22462d8c34a90988913246c01a936f223a213488d805722fa1274a05911500f613ec242848909be4632426c6851f5e4dbc88f97d920fa246c812955b099b13340cc85f3109940e603f801b271240e2a87d7fd242552f6a5e950eaabf39ec48e52218e0e1dec65045efa44218d412c85ef00421fb4109552ba7c241f2a89c7ad2641543e90f9126a98f446c3fd85bb091a01942519123223a363429385f70ef6234447385670ac2047428490252872246cc1a90d104ce3c6411e8b1b162602b427494ab07f23ebaa5ed47d2246190c36f847321321294ae191232dda00349329793223952563bd8c94a91b60b489354338c1e02b4abe8fae81c71aac97f82df2bde2bd405486fb01c61b529e8c78924b61d5436a535185aa4d429e5c1fd0f7503f62a580fca583087c01252898e8a19bc3c05161a9564af4297850102a9457e15480948f471e8c3f8515b8a4e17dc2b0515584420bba8a6c04703b24eec14f96cd0d72450e9e78b370e7e1d9c10a432789323a12192c325064e005a89bc4e724a14496251921e87f3256c05280590a6907ce2d683f90fbd07b6358827e800f07cc00381eca20b1ea4b305097a12e435c9e58e56a12f425c8a382371d41425e11c823d1cd142362519244a06b1c8c94445df8bbe52aa7dfc7390e661622739c8ed123e4f426bed733124535ee2648f309673128c2794b23aa4e0c6a58fc667164525a64b48b1f164219745924b1f8cee19ac64649698cfa198c3378b1e926b136ca98471d89aa12fa240d2bd004a120408a85348e2f1b9c32fc65f0e2e24dc4b446458dca1c5c49a89131292191438e87809367531ca4a49558a321484a34426184c2590c8aa4907808a135c252909908d61d8ca6385192929173e37d86f5045a194a130c2612c6644da175c045296e11b213cc0452fa9098613c903504c2246c794426184c239cc0568fbf09b613bc1308e732286363446888fb0a4e02b47df84db0106132423985bb04f240d46bd8d7d2a464534261856d0be63cc41ee85cd0d42064c3f280450946029425f915b00b6016429a82eb22c2195432186e118cd0bae052805900b602a417686f505d64b1432996c10e721ccc0b8858884c3450c13c9035025e00dc22f8d7b1afa173c8a684a508d648cc03f85090092014c483848f22b6487c13091612e32425c0ab8161224a) (ReplayFast.packedGroup 6 0x504404880e92bbd111e0eb8210868b111c1a28a2d1b090d160b5815f1aa90936126838d068a18d4b2a444786e20db46868cf302c633fa126c38d065209541a48721088a09321a2c0a3071a0ca4a7383450d321d6cafb93a128a2075c2234345868a028e0ab87ed038e115c05185cba762548a051c38d2986031409381c7088a06ec22d89630626228ca2880a31326172c0b18d0d0e3e3d5a2e5c38d1dfa172c6794993824e33fc799871fad96172e1738698814703140e384450376258c451812f0b9605ac0b08d511c7a5b2c05180ad1f15172e06281c7088a06ec4b188a3025e0e3438f815f1aaa390cb6580a30b951c7e6c18e7901461c7a451c8a31326402c0b397909327228c76e496382ae239616b815088af504422b95de9133057c0b590b6906f3aa40568ff48d03283451b83cd14ad19ee4b194928ceb071c279467193d20274511464d845611f614f9590868b2dd418b430f8ee21dcc41b41278cb257e409342d9963e5dfc57b86690d022c92120c64d0d56137c10386fa8413082412089fd0cc627fa120c67d2ac108265008a810cce29ea103c773084a5b2a093c1bb038219c433d830f062e08241c682e503f219d4117884b069619ec1c68345026e19ec1a28727040e19c416c830f062e08244c9867305ca19d410c81e105e21fb403281c708b65ad423e8a45070a19f41208c4b18ca2aec63b889911ca049a522cb21160a2c5492f881d0b1e472a4c9ca710cfa27ea33ac7750ce90c3e16c86710cf603141c6830f08422dd4172876506964b7406e9411132608acb658a630cfa19ac5e98b73148a29e2531ca630cc627f45658a4515c1298e4ff8ae3148a2b3216cc67114c62dd4172876525ba0b625bac4210eea08b4b6542d98cf650445318421061e19c432c80c50fda0e3419487650696037416c949904565b2c0e38b8916ea2b3c3338b7697131ddc5c48bd10cce29ec5228bd497a32a045228bd69713280457292610796022c79642d98eea0b649074b1faefe2bdc64a866d1651298e33d80c50382298cac84a978c2e0b9c23f865294c719c4103867b0cb20e3419481f904120adc539867305ca32443ba8a6305ce212c036847f0ca6195403186b309ce5d8a531c207018a2f4495b8c93079e060c386845b001919c633d80c50ce1291604583cb19fd081e33d80c5040e19c6188831303ea09ea19cc3390ce230b43378c2a914729144518ed702c63b8a451c15b114529160b2900a92f30e34194834b026e1c8490d81d72499081e0e081bb088a187433d80c5071a0b943ba96cb045a075c1178317040e25e425c82e7004a05444f2c34b0e4e03224bcc1c709e119ee1c683490e4225e433ac4452d95199633a8665191a19ec64746658cd219946484675984e308c3318c248ce319c433a8c9492f30e34aef80dd01d257dcb2a85ef05ce0b92459ca7b0cc228022c9ca391482201c522453794ea28ec1e68a1285cf08a413a42e592d248346488b1f191d03161c680c506921c8ca9095df01ca071c0dd928305af12e42784275845e212a062c41f03b2071c0dd81c1018a03a406e82d70b2614dc13a82e50b820b9cb65932d1a210b9e15187ed038e06ec812812f03820b9ca9087a1265a37f47a58f55116617e47b28d2d08b63b340588f20916729ac42587b304564a647b04593883e5af445993d92d950b9616b87ed038e06ec0629025068a04bc07481c1071a107c0ec853704ea0b94b65929f2a424a0c99184b9097a34346888cab1a12212c2f9859312b633c44bc93bb016233f24bcccff083e09c454b83e112f25564177497988b60b5468f87dd1a3a22de3f38c8a8b2717cc655877500c6340cc168527099234746318c5b12f230f437485931e610b9616b87ed038e06ec0629025025e037407481c1071a0764194837127b20b9ca90932d13ca5b3417282cf116d2796996829f04e2398c45bc8b71e3e3b2c49cc0b11bf522de49c8163116e0a8a49ccdef1de202c475f48b782c63cb47628df51e560f8e248981285cf0dc41a2832925061ea42c28a6310961cfc104822f29150b5e3f681c703760314812812f01ba03a40e0838d03b2022416b89e512724f6445983e302d6057c9bc928314c60b9c42548b3a9d222cc9ef952087c703141c687ed038e06ec097902505ae279449c83e31d3e02b46968fea916753a4af343e389860e343f681c703760704062812f204a0b5c4f2893906e20e74219833106522e241f188b7116600140148881284239149c5928297130e343f681c703760704062812f204a0b5c4f2893906e207641948285051a298c94195212d9a0b941678fb7155b02b47354a63897a212c11592949273107c1ce843306625b2c94f96bd19aa3704a908029098605ac45b828d015a35bc49c8d3c93cb0b5c3f681c703760314812812f0382107c0ec85bb0a6e09d42e0816b02be2794b658cd11aaa4a0c25c808b152e09c405480ad1a7127962e0815f02d6212c173894b81162a5a173c345065208241b8805b045e0b9c3d492831c86172e0568f9085cf5484941948b122109d620f8773040a0b9cb65827104ea3c644254537818a07040dd841f0eee14dcb6545c18b82252c52d85cb14d9252e2e285c314c517064f389e50b8227c216bc7ed038e06ec0629025025e037407481c1083e07644a582a305ae331473c8e772d96))))) (q (q (q (ReplayFast.packedGroup 6 0xd1633b8a75144627a452882418b1a027412042f394aa2a1c5138a7114021634120c2f71f69088e11188b314e5088e11189fb0cba27f2111c66b0cee29ba04cc1f9038211fc3f6838d01321d94b2a82230695026623f8099038207e410486590b96028c062838d05e60d2439286510ca609044b842f38fda282a111c0e90cb207ec101820910962a5c23541f9871a07e43b0822310661e32111c34506da0ca497681f9038e4adc1c696150132070423f83450846081c3f6812f2e121f7c95687350e661e7c3ce89350e3a361cabf86570b8217ac32686310dae4f2c34c41f98fda03141038345084611fc0e0838d05e6530c0e3853703f2088a198c54f22e1088e51d89e914ee29445398a650b8a27c44b041f98a6e071c0e0847f068a108c10380c50fda112411185930662279c0fc8a6888931d143a88a54844714dc0e387b5025e088a198ca8b13be295a111c5370cca02640e087ed038e16e4179828508fe0d1421185cb040e028c062838d02320cc41a58741089226ac111865f12d62a2c4efca3914d6258454349aba1663d4c82b91cb017a00bc7e793d48f6b02641a280a3089209843da8e9d12cb02cc7a947b5868a11240e087ed0b7211fc21185cb040e028c3da865f12d62a1a3dac1c10fda16e423f83450846172c10380a30892197c2a7896b14d517062dd810b0b8114de1c6834506da0ca43ad92ed0f19106650f89e1143a28ac5148a2314421d443cb85c5100216343f5896512161ed435f8a24879b528416242f38132070423f83450846172c10380a3018a14dc20c82f3038e1fb434087510b7209341e6858d1356277c50d8a090b8a25845098a1693571b040f69148879b290c5458a3912c2284c54342f3818a172c23f80990382028c103853708320f3417989aa92c3153c4038960935714dc062847f0132070405182070b9610641e682fd1429106650989ab1432286c5048a170ffa10644ab9623142926ae0f69591135514de0e0847f0b96028c06285371409284eac895f6940b01bc1c68a0514460bcc5094537838211fc2e580c5071a14dc502d5912ca91a4e34995f8879b287451483cd140927c63a3874d150d02660e08099031e298a4f1c38508c117fe33e961e813317fc2e5838d2c2a1d84a8d80990fc21e7499345ff88fe0d1421185cb040e028c06287ed14f2071c0e085ff28a2197c4b58a870a9e29aa4b5d45112d629b45108a690ffa098417e8a6692d7153c2c689ed151229c440085c51fe606a48f3465f949e287c52b8a591002098417e8a528bff07040e387ed0cbe28dc4f18a4f14ae296440085c52bfa25ac29585fe8cbf07040e3865f28a227c45438a8b145229ac51c8807013a474c0d48fe893e351444f88a6d144229a404e87fd26223fa24f8c58d2396279e40988011511197e4f889ef13ce20042c691ca85f31b9c17c865e947329ac4f785c51515093651c824d14d529e6194834506da4bb2538c9ed013a289a531d32d2bbd19961a28423018a199425e81c102a119960e0866492c31dfc4b09600949b29a4532867713f119962e580c5068a108cb1392f72bbd11fe0e3847e86730ce43324a419482163c2c88c4c948331142ca8c7883b7076c39f447f868a108c2e580c508fe055caef932d14812916037902b02b6420a520c15712c605340a88023097a0a0a516c06f2056059478f447f868a11240ab842306da172c05180c52c4e04bc23f8837123625e44f2806f2106057c78f49e5816602c437e8eca92f3390c6fd815f1cf120de097891b0e3e20dc4bc8161016638f24bccdf501621bf4762483782d6058c6f780b10dfa3afa38fc06f02d6058c778462b9606165458e461ba16e42a43bd90ba8b67153c40991ca88ff055c3f6838d065216e43b0961508fe076c9c285b288ff055c3f693b101521fb49d894f10b7211fc2bd85b288ff0e34b0a8761025e1fb419487db266e212c2bc938500c618ac30d847f09d90d162e58207014603143f6838d2d96071c0dd81c10e420d241a580e92c4e04bc0ec915f050619d4a7883448b97028c06287ed071a1084b6581c703760704390834b01d204bc21096cb0e420d2cb138349040e457c33a85cb068919d6b5e87770b82344466a80b31add193641b8f5e88af108411596ca84ab0e3406e89e4849b0f3450841f98ffa29b2051c38d014607e43f6965527a5049e4098a828147049c22d9451049a115c0e080a3038e29a429c825514bd093609387ed0146070422d9451038e07e452a8a4f0a8629343bb824c88af028c0e08127038e14f42a78a5b04ab1ddc0fc824d81ba03a406284452d96075c3268024844728dc520854f1471049e0fc80dd01d2070405180c5071a049c0fd94c3004a071c0dd844508fa0374074822b0446081c3bb96bd0b8236c2093c329024e07e4222824d01d24f1a126c2551b6a57620fcc38d026e09341c6834b0e4e03243b286752bbe01cc036844512f207e4012424d818a09340728456849b0e341a587212bbe03143f68329037607049c58150814703141c6832902ae028c1268a2d2bbe0d2c0dd87210eca1114aec871e945b09340ab80c508af06ecb13424d8146055c22b824d0146049c0e3844512c603a406e82231b1235640af8d1484470e34b6582232dca0c5a4c9cefd1e66058c7ab496382ae5ad4451471fac4e0534a2695de88af) (ReplayFast.packedGroup 6 0xbcc12285910b1a27da179cb0b163a163c50142e796620b9c17c881305e50be656782f716650bce56882f716690b9e7f980af1eb90956883825484eb114c02f42559eb20a2c786424daf6605ec488424983ba0092122c62b13f109062c78b5c844f071c02f83f307ea16e484c95a684470924223421f89a2508a10cc03926ae01ea0fcc3712759075e6f98f23047a3c120cdcc4716b62c2462b808b05fe164478f4139827205840ae8eec82733d740ac905e820302bc7c840c580be0fc41fa86dc814717e42f98f6481333b8496a8f4880e303a409b405f871a01c402f821f2bbe092409b405f871a028c03881c1037603143f6805f0132585495b80e901ba040448d96270e3e5c2409c410183760704b13836906e25b9409788372e12075a04cc05f071a028c03881c10376071c06287ed0b7202643ad95f70696589c0978101033620dc0ebd32d13ca25e20cdc1d70456212a080c0a300e2075c0e081c70fda16e40dd8371018a212c22b9627106e04e204cc38d014601c41b481c1038e1fb42dc805f08ba1fec06280990202066c5e78bdb15ce163c120419b80be028c0e081bb018a16540cd8ae502720c245eb419b8e9a017c2ca838d014601c41b4845d0ff607040dd81c7018a066c56f854f02722b8c17e83050c022b4c562852b16ea530c4a789690efd066e2ca80a3038206ec0e380c5033604e41848bcc827301bc0fc813902be291448d8f1e8337028c1c6807106d211742ca87fb0481040604c838d014601c41b481c1038e1fb42dc805f08ba1fec0dd81010b2a1d341e78797044e01bc4ae895712be2524455888d03360d2c3b2821904460cc454796211569088e051806f03762a441848ac08433105c1d1419b819604bc638816e82030c8c04c805f071a028c038836908ba1fec0dd81c70432088c6438b1d15721da43a38385082e04ec12680e901ba0b9c63f866b2c3e25144a6890f111e229444d810118c209541a481e127b20914bd5810b016216ec0cd42558e4e1d942998c7908e6191a126c385071a577c1a581e10eca31e433b9621129a226c1228065026d088e02f80990b1e0e34051807106d211743fd81bb04462b0c54982418a9e08244f1422380be02642c781c1038e1fb42dc81bb018a04ec1208b2f0a9e088cb1390a88483031405181bb0382071c3f685b90b1e07e412096272152153c1848c9e848303140dd81c1038e088eaef88e5265a258a0fcd0832c4e05343c88a2c8133017c1c680a300e20da422e87fb043203143f681f918ae2f2c585838504460f2c5ae94c3189a19dcb10894d113624dc62a830904861c640f086bd0132577a111c06f061231520fcc38d014601c41b481c1038e1fb42dc805f08ba1fec0dd80c503f22c0c6238aa917821d0c20b813b079e1e5c967806f115e22c417f894912be2d64b108227298629020fcc05f071a028c038836908ba1fec0e081bb018a1fb42c881f915562f2420b813b079e1e5c96790911162589c4af834b0e82089a0fcc05f0b220e34051807106d211743fd81bb043203143f68743044607e433b866b0cfa09041e7806f047e39e4097834b0eca312a120c7ed071a2f0c5e2876505ce0d2a0fcc7fb0b221d0cb0f89471216089c0fc8bc6844f0f3cb124223951a2b7420b813b079e1e5c651962483f31d0c3fd83852c3e0c244a6806f228e226c49b83cf07c25bdc1218719168604dc0f086bd0133246c162405f871a028c038836908ba1fec0e080c50fda02640fc805f0f56088c52a89f70e86587c4a6893714a60c2403787190d021afca618a5084470e34051807106d207040e387ed00be1eac2dc81f9013211743fd81bb018a27c4120858d044e16ec11189ed150228042e1830914be451cb76849f0215088e2c6822284831eac1c68a6914ce27e42ff8309129a01bc49b824d2986299435f8718844f1eac4f887fb0b1a089c5408a010612590c8a242278a9e1dfc48185fc8447153c3bf8209929e14ac300405f83f202641c680a300e20da40e081bb038e117406287ed00be2a0c4168a53150228fc4f58a67150a1d1c2e2896080bf07e404c838d014601c41b481c10376071c22e8371018a1fb402f82232c2a4adc41681d701d203749ec85c11096115c50f8a1d1442289c1048a2a844708643f68a2914ae2a1c5018a6b0456089c4f8884b0a9e0c24aef81e1255d017e0e081bb038e1fb41638e6300be088c4f78a57150e280c535809d0a9e0bdc7d9422385ce4ada104c74712c1017e1c6836903760b1c22e87fb0382071c10c837106520824b0a882d25221bdc02f85c104820bf411142418dce1b9453f42239cb6454a104ca87140629f41c282f70c8907e604c838d014601c41b4845d0ff607040dd81c704320dc406287ed0eb657dc4178833069607840eb85b903f2212c22b805b2dda1a4c111820914862a2c5018a830f32105417c42098dee082452989eb14ce09044ff420985fa082453b86710dce3ef2111c9e1143a105c20c42098d7e1d2c17e8615147a29fc3cb84150e2d07e60eb827481331964afc81f9014601c40e081bb038e1fb41118b751cc6082404c92b6841329342dc82f3068a27cc50189dd13ee16342a7809d1fbd07e61c6807103821d941a580998cb257e4173820880e307e432c95f903f2199412a80a3013219641c6826524fa01c403581f50049)) (q (ReplayFast.packedGroup 6 0x4914a5f93e706560cbc03981931aba5c640aa957280e74f9c039846b007632a4685963309de13cc68084d70be2343c2b6824880e74f9c39d873706ca0d8c39e83672c66487c27797191a02346c32b958709ae136c68787f9040e59a40da957300e62ac455986e3155d081e9f384ef09ae343c26d83670e7a561cb1983650e76487c32b8d1b1a021ca468385230a4e039c8c380451a264bac0408062827b0b4cbf140738a4e341a038c0711ab6238c09e935306b20d94135820d050a35d40398cbf1ae2011c19582a9054e33e4103897105d208aeb1984f8840f01c46ad8d790d461c04056822b1a4904f60388d5b11c635c439d872906ca0d64197967b21321294be4895903fe0bfa038c13d00e20d941b1979d05de129427784bb2e89078e2548d5c827b58b403840ff8ffe3294603407180e235c407f92471ac103fe10380ff1aba35b207fc3670e7a11cc2998d65197e124410380711ae200b41b281e106b2098c653831f06560ca46c68ba50992149c4688977177a2bc447d82350476078c5b382fd1ad217cc2b696090b9a105c09e80ff0f32211445683a485fb11cc1b283590d35081e03884a31ae101c61b281e106b2098c038873b0e521cf41b386592fb60bf431f86d30da20c8c24c8af508c635943c785331ac24984274861304c21dec5938b13040e149c37a85d91ad90c8e32c87290e7618fc35e836506b2098c65f832b06520c8c16c87310dbe359424a8ad715b62be457e8afb0e9e1e5c1e488110e2a1edc485893286471ca4ab242ff8ca60c8a17ec65906ca07841ac82630e520be43c7867285f3196439d872906ca0d6424c878f0ca60b92038c1e10e761ca41b2835905f235c413282fd1aea18fc31182ff2fb62c8438080711af10bfe17c8d7105fa35d431181e10e521cec31f835906ca0994add82ff19f2194c14b84a116e22b2433f8b5085ff1ca41ac82f903c20d94132873b05fa18fc6b8878f05c90bf61ac81e106ca0be413282fd05fe35c43948359094a0c8e3c782d885ff1cec1b287310ca61364adc42fd83c229241ac836505f209946b8873b2fb60bf456596330ca50bf6566872906b2198c3c78ace85f34234be4420d865a0ca4023820c85e72e0c5cb880917290b9e26d836700ba13d45a0427b8dde59f4b91424987ba341a122c91d11be1bb2120c4992fbd08ae6bc97e11aea1314363891d008e232caf196311ac101ce30e836506b235c43118d5b213209ac03942079af2190c6b041278ffa20045c640e988be53da06ec329065e493a048ce7b10ad01d624c927480e7011cb4f4071afa65f22036c6371365017e038805f07e20fcc1c6806d007e0244074929c80db017c227806d071a04dc07480dd06860be403695a700be110c0dd844f024e071c1f883f307ea01d403982410116081c3b98674840f017c1f8806d08860e3409b80dd01d20f9c115407580be0fd41f983f1038e113c03695a7024e110c0dd820700e908ae11596ca840f090412282ff040d01ce03996cb1ad602cc66840759e3e343403a42279cd237cc0b38e24824f01b40e3805f07e60fd4ad385b880db071c038805f07e60fd41c6812f253a049c113806d0b6a12e499a42278b72082caff846300f5049e038838d025e4a7410595ff0eca017c1948127044e118c0cdc05500f5049e194838d00be0f9c1f981bb088604bc038929d03f6082c12481c7089e114c1f895b305fa57fc1fa827b05ce0984179819b1e3e40ac198812706450cc60ac9083266605449ba894b2289066e13082410bf20c8c0458edb0a22066c624877b04ea18c47914323949e296c29e8a6885e70e3494e820b2bfe0ca46b382f284f70ca41c6805f07ce0fcc0dd8443025e01c494e81fb041609240e3844f07e256cc17e95ff07ea0914930827b22710bf63bb939d004a4af4999850285cf01c41c6812f253a082caff805f07e256cc22181c707e60fd419482ff04820b9c68682f3a73a0bca173c05f07ea0fcc1f88249038e114c05781bb2b660bfc1208071071a04bc94e820b2bfe4f0c1738d3908ae0bce252807a84f73d2405793c31fbd049e0938a87102e2a02093c81d024d0826bf9827e80e301c410495a684eb3ca43d68f24844f110c111921a8413017c1f880710d9a08240768767044e09d411196ca84eb110c02f42238e5e148a03ac0752d95082601c822280e3071c03840c5841254da038c07109e501ce06280731cd109263ad805f071a0922038c05f071a01c43ad824988a61e32062c0b3015e34b470a40759bf602c46968eca80e3089c02f83f107e60fd41c680c500e2426409b81c7037603a4120844f088602446b58f1f1cd25b2c039c0ad1a5a3ed2038c0c5038e017c1f883f3071a01ccad98071012101ce0dd805f07e20fcc1f3820700ea01cc979824902a2053425e9542849304bc02f844307e20f9c1c68329069a1c84393921b019208aa103c05f088606ec22783f107e60f9c1c6813701d2037411582072d9619d40458cfc845709240ee822b04f5031613a8227018a017c1f883f307ce0fd41c682f1038e06ec84c813701d203741a1962701220bcc12a82ff048a0be62f7826285e7090417c82f315322a5454e85b315350be65a48b45168616cc5a3424196be0be41208b6c85f316542c88b5885e70bcc09d8a0d142e28442d98a1885e7390c0598ef8848b) (q (ReplayFast.packedGroup 6 0x406323815902ce179c721983302ce179c0ac81012106022406586471c86184c30584a50d0242dc932861b2c5a42d48548d551aa6426401d8d970bca0dac84e85350d5b149c2478c148d03228c150920a8203059c2f381590c8e390c34281008bcf056432380cb02ae5814b3886810196026c2f392d70d26183c22792fd039a041c96c81368bcf026c30787cf0f8e591c0578e3b089e4bf40e68107026e5c0c1ad92d90fe615dc26b91852c9a179a34dd5c318211a669b3947a8d273bcc71d4681889a382233fc4a52669197e3bd915a8c8f0564323865f015a11347c7467d8fce133c33ac6432f1258c232fc0ad0cbd19a63bb87750905199679c965c8cbf02cc08e864702b2059406581570cbe199422686688ce31dec2fb85668cd3183c0328f8b1f12113cb2381d1039a041c7cc8137275e4b647c38d5d230a118cb2b4665889a5c0c7c6465f8c8e0564307865f16723e5232fc44d0c8d19362bc857b296e1b52323c15902ce191c05990828c8f05640b380890196228c01796332c8642a484e90b5023a1244026945b11aa02b442a8f9100d2423411990b72dd608f483a46459912322c40a8bf68c634e1428a933c8c5741340b0900e8c2b033c19d45ff8f9a0abca8a45fd88e6190cae18c948bcb135425097fa87130e241c882128bc30b0479745cb8ada1eb4a4242e183ba0b84aa645c38ec20d2a2e0c6b12b2e0fd22dcc36906b609aa17ac5e52b1d090e07295de8437086c17a8242867f05d419f45b58ada133ca7645938d564f422bfc5772c2114de47688a929fa1672197c56d065d122605e84888a6713043d696c32a250cc69238330811b14cc73b94a92c5a3f0c8bc853703060af4a3e808d1e5914de2998e770a6e571c79645378a6639dcb1691790d461af42529099007611ac281916308be52a47e184d30a1202142628d5f2dda0a8c00684f30be2183c8b88b9b2a7514ce2998fc30a6e4ea487145378a663f0c846899122c645d429b91792a160d140c145378a6660b47e14533815a4f9c796452b8a1258d2046c6b10dbe45d4046848d015e01bc15284ef28b21b6487384d72b861d74151822b2dda0032046c52b0d621b7c8ba82a528b21b6487395c30f56458c32195d7119a23b401d84a508d613cc5a985090b5217c4046808b0b4245c2295c0af00dd145e152946124a5140e01d950e893f0a2c03744418d5a1b621d5c22104c502fe1a180452e3a03e4797916f018602fc9e795d908820eac201447fa51656121f0c22107c209aa22bc6bb075e4d7a224c0c3008606441a1851701f1111e26b857f097d10661d6828103be093220ac2850dad0fd635895a303b218ec023965e87e71264a2543ef8ef630c21f3cd8d28ba4fe21f0c35b05dd0f3e27e8522879715b426094030f5a17d41d2d4eb12450e8e3518701091e5eb21cac51b21d50e1684c86172fd90d8e91d93fe868b5124169936881c71364abe924505be50f40714339894611b2198c2b707290c5e0538059062e59e4aec432f810a5cea196c32d06120c1c523432d93fe0c2c4fa432980865a5a191c42526e90c7e216940885ff10b4b4c42e78eb248da03cc03700f1045608a9568849f041402f423b87de532a11ac7a325721b62115c6590dbe1fec38387e7257230d464c86690cda32849668b2c840f081c02a80532d71081e03c807b049e486a0fbc5f705fd06d603881b5040e4264252873b0e5204bcb8881f6840f00ec252846b09e61ca439e860f0a4507de03f82532f8a18fa0dac1f700e2081c11a823b036a011411541b5894635741b38359026e332c65a8caf094601cc1b18cd330061344b198cc70a4e0b9c0da8cb9033250fc551855b13290b9e6698ccb0a4e600c6698ccb196a128c39b872906c61cf4b7697c1224a33ac3fa8ccf0a46339428887e7188508ee03881f7046a128c10380732dda13ccb199643224a183c2f8823b05ce02b469d8d471a5e352c2b682ff89225eda173c0ad1a6508ee0568d36846b081c039836506c60d641b397291a7d081e1b2836306b20d9c26d92452c6613c424684a31b425c9c6d985f1089a184c3058dc31bc2373411d97b707ba53546ee41f7840e196439d872906ca0d641b3832f0f1e58cc3298063046a123416c833903ee09a211ac36506ce58cc031823525d5081e32c80710e761cdc1b28363040e0b7ca68943d0ca61bdc49787f4840f01c4be2820684931dec293823d1625081e0389245091a19641738731089a01cc394835909b613c410385f10c26182c3c792eb009209246ce8dc71b5e37246e586430e025252124c08306ca0d8c1ac8367098608ec1248cdd1b4a37446db978d2f6e379a124c3670e7a14cc39483590cb21e3c1248da71b7637a46ea82fd8ef61c3417cc52718d909263808e7f049108ee2b585730ada08ec6ab42498e6e0d8c3fa872906b219643c78d991b564edc6cf423b86560cbcba542358e7619641b286530e520d643c7804704d2081cbbf420d8cc63052039c20d089a4f9c10684db09e217c403984991a021294654804d06ce1cf42998d070e520d64251878f1a261cec1b28653091a342c11a8d0f0ada516c29383dd11a6064c49880a9058e0b7c68d86430dda2c3c68b8269061a178211ad3e9041b4f9c03984a31a26081c24c8367094a0d946204207894a128c1b28359008e119c13482f880e7) (ReplayFast.packedGroup 6 0x1184b0787831852032c60589b50a861d8c60b877709f64a4c947964d0a464cec2814123847630e45f380cd1842208410e8b550246546c0728c3b107657fc1ec8c29001a1b041f59173177d048e11d8c3917ce03346108821070608745aa8799136a073c2ae883f019e0d4400688c107fe2524b0c8c3a819f0f640a38c3a819b08ec61c821d16aa1e645f380cd1852033c0e181b9136a2a9c09183bb07a20efc1ec8bab177e30ec1c587a10b5a1d843f0834b02e25472091c0fb08220e0c21b88c1114221f40f48bab071603f4091940d18760ffc2e141238aae302c3b385ab0ea103f606580ef0246155c60540cf819e2f9c11d8c39043a2d543cc8a4b07ae022c1bc83d703c2230c44e829a819f08ec61c80cd18521d1410e8b550f322f9c0678bab01fa1d9c3b08c0b187620541ec86c106a2230445f8949121655dc3de89b50b2a1e7207ec0cf17560e2c11d8c39043a2d543cc8be706920d341dd80cb030a292c045813b177e0fb461d881506a2230445f887d111603f40b78595181504ee10e8b55019e2eac1c58349069a0614525808b01960eec11d8c39019a30a43a28be707061e642068437118222fc4a4887d111603f40b68c0b02762a9c0de89b50aae1e1409086590cba0194617822504d1033e0668c2917ce08ec61c821d16aa1e641e881e9113e22fc1bc40cd97ce08ec61c8383043a2d543cc830d06f22304450894906f62eac3a4833b0196033c0e189b5019a302c3b185ab0ea21d1c3c140cf97ce08ec61c8799043a2d541868379118225241bd8bab07321d241c188a10676032c19088c3113a292c04580cf18161d8c14e863f0c1e462214ec6bd05390e6632c874729810e061cb81052fa204da1bdc23b18722f9c10e8b55061a1e641bc88c111420c8445f888b10fa25241c596552bfe032c0c28a4b011605bc0b680fd1816165461d83ed177e04ec55381bd136a1d1cabb40fd97ce0e0c36689b5039203f48748c1686430784101832117550de63a38350861b0f641bd8c3a847708743cc8be704760c345aa838118760f641cc86c106f2302cbf392630ff619641a88c35118624dc38c437996aa0e0461d86c10c3a0f6461a86dd1032060c1a888c1117e228448583792c3a1c6c5d58bbf0b2a0fac5254381873220c491c423baeae30820a3c3bf07ae2efc5258147085208ea1bdc3bb07a22eac10187ba861b4a34614421d8f322f9c61a86d3187213cc1cc821d0ff6206491c8c3a843b0c3461d837b06a22304450821d2bf22eac3ad83798e9e0de41c0861486f70e641dd83d50e762eaa10ec69518521afc3a58691185e244c45d821d24122e1c0f0837b06a20eec1ea95f717550dee45f890b04e22efc1e19622861b10ec9688831175626d413092a1254e0dec186869118521ca45c38c2f1182244c10e46d3986a1e645f38383103e13cc39b87970e522eac460874912924a243c08c290cb2198c0ff875d0da64f34617473797ce30d440f83830ef230ec41c874304c20c345c3840f0ed21cdc4608c29114225240ff87810cb2198c6178617044a194493b84df299e18fc3b1876518162eac1ea879e8e531da43bf87288f3f55dc30ac615136a1e760e18a4a8f332f9c1858c348f2f0ff49e5477f881a10e41dd83bd07862eac9e58c3a8ed30bec207843c8eb7498c6054759806e40e23a8c54b0e9b148c27d8c168e8f207c61a473b8eb607f41a44737870610f495992888e63086c394cbbf0c5709c45c3409981320404315471fa92e02aa02fc12900bd08b637a822d0df51c5e31d86d68e2b53249a146e7809a047403446939eda02bc8ae4647807611aa31cc0bd2c55177e2b98163052a5b0c2ce41db8d6e4c14bc2820512a502fe0ab81011c421b8c721816b1c7a130c72081db1c9202fc2ef86391c9a184cabe8e0909e624bcb2196330946392cb368e3f2636391a31cc639054e38e231cce431c921eb472084c3010618e472384a3243e590cb198e4b2cda38fcaaf97228c7307843fd86590c461dec38698351922327c81a972e8bbf02fc72085df1c9a191c31c8e468c8f3934251921f2c86392c46395a91c89177e2ef80bf008a32ec65c86130d2638ec3238e4709460ce4373846a8d27114c30997752c925d0c0e6813105ff088417f46478cb238e471d82670e1e08e456645df817e390402286e31c8632ec65c834311c6391c2ef86391c9a1f0432346398ff61dec386983516ed177e7238e410c723934c1a87ad0ef62df20edc1011c421b8c721816b1c7a32ec65c85df0c76076c16086dc8bbf04047108045288a391c72081570dc6390c0b58e3d1c72177c3498e3b04ce0a2411c82af158e17e42c88e4d0f9a2b42349d6432afa113cbba82bb0632603c0e645df9c7204047108045288a391c72081570dc6390c0b58e3d0c26182c72698351c8a1dec34984991c7e149c38a8e3b089e0aec2ef808b16c5177e08585df03911c5617887130472099c5944693808a32ec65c846b248a11b4290851928d652dc3e286d905761a4a373c463015e3e9c70446e38a3a5c22368d2e3250a4ee44b946818e1a17863bd8c6c88934b8c22493ce8af715eca9885b683b71f143e994390c7614640ed85e08c8f560c9e785192f7502fe65d8cb9050a0a4414b8e3b1c72560c22b93cf0a3202fa30dcc81190620545f845e78c22580a0acc7592b79)))) (q (q (ReplayFast.packedGroup 6 0x5ada3c3c51528711406280852e8f0b1dec34441db8d62076a3c1c2a50a6d076e15795a4834f139c97d92670042016c0cf81a703b51dfe2be93288eeb397ca548faa8ed33f7ca548e92861f1f2c308952f061e537436c475b9d3652a47f34751aa4e53623a7c045136d199633285b68e9b02f40ad80d68e970aec98343b587921d3c3dc4209854a0ed410447498afa0f623a3c2df0b9623fa19fc193067d17ae91481930bd51d160cf833e8e871b54a2f93d28e77064c9f0473782d65dca34ed8191861025e04b869c8e6300cc0b48287066a0044143833527e11ca6156982c8e373fb4a548ea088830764220471982e64c0a06ec0dd03a116063c98e1c89c7138c2c046f58f66003236ec6b72b2d16062c086b5097d1b4e7af8f6128fa37f2360d2f30fda4d1235fc34f14610556a3e8fe2800b213c4398004821f043c0aa469da7ee0a8a34ac51902f64eaa348c50907ad1a3ea3e8f4c849b1ac415783ad283209321f2c287066a1ec41f2468d810e534a323c0c32fed18fe15d87c52a2918ae1d7828084ff0ebc13f44b38c460e8a0f7c5753021005600a84b32f4207ba30ac28f0f660482302d1050501179e97d8021271e60b2220c6b10881177e10293508b8317049fb82048b971dd4b8f45c382d624f22e0c4e326b116ce0608045004916b60b89626844b089434792768b2b21d4b454591a7ea4b822c7d139007a3d222c6c76326b501f691f95c521320e0c8c6928f00f915fe2608e728ac71ecc2ef40d998be202463140d581aa03645f9854117d903662ac854717d103565f28bdf0a862f72002c0d9000a0352117c42b27ee4a92114c229045e009224fd3751b161fd2241c02f0202023a230c45f0ada4eca21dc48f2839091612284368873426403d8382886f1314b17406189aa12642428061090510962b68e7e87d30a0c1f4827c8847114c4204295852a127a208c4531075103e1ae838b069510363a2865d0f01102e0578e6687ff02cc0568fb287f702c478e43f586be0dbc13543ed834617b21efc4272b450f6e110980883e300cc0f840dd81ba4c621aac29906a9090e358824287b306342f343d78982172a1e9c2bb2be90f46302857e87871304a894327894a0c9a028c05109e50f061ec83de877f20346014347805e0d1a1d5c2c10b810e6615583f483e720d40f9408d811a44721c1c4a50c8d0bd628082f487031094205437b82625b02099c02f026507c614981f086f35f043ea4355805e5c3a1a8c02f2dad0d2e34e937e8693130c92b434785325c4a19dc4c12d210c8622f96aa86274faca07430d850e22f20f5c4312535004600881ea860702cc1304301a8c652bc88b42ff8202405a14ed4bb0ac5095e12b911285370594ae841db85aa076a121c3ad055e551211dc6ab2eb508b60588f22843b380c10dc0b11e4d082eb188f3e840302c478f41fd8c2655f20fdc4d903eb08b493b86f483d33ddcb188f8282db194cae184d90459054e0a9816d16de20145b541ab815a3a2a0b7ce31015a3dfa0b6c80b103a2dfa0a9cb7716f6201c5b44147abf2498c07b4125862601fa091c15300460a0a090c4c12c9e49d4284861d2d86167a07ec49b27f903ee265938081e30e5c17f40e58b5e505a067d13d1fc652a474b40cd8d1a570a062c423084202a203dd18927e5015e61c8be7070601ec5d58057129a226c066838d019e2d5406283bb298630a40788c3b07b60f0c5258bbf01ca5a741218aff03c219dc10d862a81e30e341dd94c318520e0ca8d87972c2a292c57f81e1078219dc39840c5819e2d5403d8bab019a0e3461c8be718422084078951b0f2e0ff45258aff0fda530c6058c290a9e163c33b80c481e3033c5aa8c3900f62eac02b894712162f9c6108821187620ec3a1800d07d20fec5df8a4b0b225892067c0cd187201ec5d5805712a24aac5f38c21104203c41ec83d71876546c52540cd819a2bfc6108be7136a30e42ae807b1756015c4a892ab129e211c4108383060e10f41aa92a8819b30845f389b5187201ec5d5805712a24aac4a7884710420e2c06681fd16aa033c078c30106a1033e1c183bb07b20f5c0678c3b14962a9c3b080fb01fa0d2a066c07b17560e2c6108be7136a30e42ae805712a24aac4a7884710420e0c06683bb068e0d24b0a8767187620ec605858d2db216ca066c43906a220ac20782f1024a2e1c03283aa80af2f9c6108821070611846058057136a15743c187870e861d1432c8c3b1852048c57f95ff0716080c06580e101e258542f783bb04d2099403282f102424a8c1a8405797ce0e0c610882108c2302c1c686cd01da033457f9621185207ec105810500ae048eb0d8c3480f730e46108be71042048c03d80cd15fd01ee03d8c3882472f9c6108951255630e4091882106a230e41c1812312a24aac4108439081e10345c38bbf04e22d541818c34824720841c183d107a60f541de8b55149630ec5df8271170e048c4a892ab0ed104ee2d792248247583c230948f136a302c2a180e70b5e1d7c3a6407b945e30d202bc543026e305c03d80572c9903363cc81b517ce08745aa823b18720e0c0668c21104204ec5d58123149607440e683d706a223044a4846118161b34076820303ea080461487450f061e042a1865d0702305c617926903564af209dc82107061d241e88351118222844a481e90676) (ReplayFast.packedGroup 6 0x4f4cbdf878b01f11a7e31b86da8937126cbe1862f146a1a7a4fbc5190a6127d60608045076e4f5cbdf49f3acc64f824f8c2a50d621c5a4aac0ad1ec11f4e3d686f48db751ac3f644e38fca4d62216c23325e10bbea1c863b12a903f624d92750c4e593c07e84df09c616320f6c2a503d9076ebe682af0d62076c1d68281004607740ef82ef2c7a0db41ad842d2de21f4cbc586da83e72da450a8b4b03e62de24f7c285231d27b6288947293d70cd42938b3a93d302f488b94af12510c36311830c93cf00bc0f849e5acca23aa4f1c28d0522060a4f0c33502ca03424efd543076d0e963d983a5067527762b98efa8c930a3c19a82390c4619224e4c289231d1f163e286d89207584c7a745e18a4e17822a4c2c91325151e48185490a8d27163119402936b149cbcb49b382ce1eb49ea835110ba12d4b9947a7854e06342be96c5075a031cacb83790d7206fc3d349ab8fbe05ec3ec49958ae639fa1e4c83d10820814afc83c891cb1ecc22f85730d1a21ec46688eb11c9264e247981492b304bc4ac49718d6e55c44b849798ae615b484f49778a6e2164a804973ab86193c8c4847092d7190c2938c6692c700c4144808e87bf0f7ca51496191aa219c33c495f898235ea4aec297231d25660c281d092af12e41ec4953805e5c1a4a8d45b28ba170a46cc7012a310d2e26488d91b1909ce08c970084df01541a542238e42088a0d2ce190c46382a064c05d09c20104ad5891b24e250f44ad8273034a09bc06484be929f188cb17494d983627242af8c808f8352ac1fc4423a8f21f020acc611031a114c21181592add0ef656c8ae3077a2bb24a5c7c70911251e13984be928b00ecb2791890b2124f6b7988ea884718443e78422926f149c4e28c6d0aae30fa1d4c7272a1105460d083a902a1151e2a389d6926b5444a3d4933a4ee08940cd49138ada13042f987b30b2d244624488791541243e308818d08a61f3c08381d110820e6c09b490b866a2ec20f8c16503e10f6e1ed981a9207304c4e2855f18d9225e30e97e48c2f185c9f94649ad76225c00344df8936192426f982101f923fe945858c91cb1e5ca59859e91b7035c461c8790b3d084eafc926304252306097879e8f0f0bc40da82b727721e1a457c4c3115d1e1e31d878728d1140e88a8503281522fe31b86d48f1718ecb2a461b8ff63214b5392b90f16186a44fc8bf113e3baa45fc1011eb6057478048bd8f461fc43d284be91774ef42e648b991da25ba459c52718dd22c63d092b0915f00c41499676903b134c0cc8f112bd6027a405caed153e2cb2063c175018d05460ba815090132f8c618880918690f061e0881d10162a2244fd05d02c24052418c6b105561b6240bcc31186a1ff461943d597c60f545d443dfa5320f7c8aa478b8fee1fc41ad87230f15204640b889f0202410a401c4b928551ee625e88308ceb54943dc4441855611022e1c4c10b85103e2658674871f0e3c207432b86562042107d25b041d096625e88028433096410c473789861cda3cbc4c10f2d069e9df81a68b1b1ddc2c64605897a1812373c4910dcd07e61b281f88c571aec31548ad808e450a2fec6df0bf908ae2dd822a82db185c0b645638982158a373c02b0dcd140e2318502870b0e14ae241f986de07e2452d7e3229922860e1807e913f205c0b081012019206640c816b02c63bd2399c7250e661f7244ec36106e209aa40ccf2b211e05848b248179e7a3b7c0ae8ef490231ea4282873e80af015c408936d2b9d20466108c1f0ffa307217fc8e10ac1083e49d9273041d04e609c82ff1e050f1e1e3806e90071ea4b3343c9913a2ee45d083c917fd186e30d8803190e207c5fa48039032205c4088bf2824f2e3c0938b90886310c424f46458c8a4db4643880317e522765ce8bb7077a2f6244cc1d905560852402c993113242540b0917e8fff003440287ff1eb920160b5815f21751ffe0b18f02878329a44028a6c877f227459f83c117460f145dd40ff8ffe03fc5fe83bf1022301244ec433173e2cfa44dc261228e1dec89c489188621e6a446c8dd1119223e0c9934a911b14942e6488b82d25dca43ec02f20310dd6018851103e104ae0958374822f00dc87d811690970b1c1ce81ec908f20ec7ce828d1f35004619a8165002120ee149883a908b4e74403483b851201ba18cc2bb2eb10b7616e844506311f063e08dfe87ab0f54619459582d6574492a93f88a1f506ca2d450b8a1e142c46d41f1866a0a6c0f8859510b518ae157862a8bdf17bc13248398ef6149c60a4837898615cc0b0910a8023004406b412b806e04aa41ac169086a1ec499088b907c920ce2938a308fa30d3c3b387d10b6d20c625c83230df520be08a853485830b043cf80231e5d20b60cf85ac848705d4121482b891e604a410d0e1222d204e355863b05561b5a3e0c7c1047237c2061c0c301821622403c0c10049200643988910e611fce0ba94b904851fb6a5c84be8fab08f486e47c7a902436a064c0250a0a03223e0d47903ad1ef61ac836504d65d823ddc36924ee4aea3dcce2702d638b23dbc299052201ba3dac161017d1c7e22781d905a6364cba0917b2f0a094425d942881e307340e880f10631129e5a6871e8433129c31a82188f3f0d0c0c295048f3b08a432b457b8a3a4e14a2784be889314742bd84488f3315cc77847978ae6)) (q (ReplayFast.packedGroup 6 0x4a0405c86df061e3b3c7918ee71e9a345402796450c1e3d7c3c384f30a4e01dc366848d094a55ec0198f331bfe235419a811d10aa219c0348233020651641528f6b28ca08d43f385f717650c3e05c86df0c860c3c78e8ec31db6123caeb88d510aa0dfc6f986e707c2075a1bfcd5f25d20d5a187d73d061d0d5e1c184a52132364434d430f817259140da860f2a4613cc25d830f062b0adc38b430f894a183c36f8357061e3b944449459054a0c5477643578dbe3d2c4449459054a3d4c18ac0cd046a5682187c30f1bd62804760430f854a575c469884309761b7c18786d70c3a118c06694f32762055c18a83570e0e280470243578c864e6c627854f18f50c5677789e91e1d02e61dc80b905960c549f39139228e44b402082ad091e4c8c51b4315862a44b493582f2862b00d436f95c72d7e44e48a39145070612944b98d9485e712944a242cb9e3e3b2c7ab8f591e923cf47aa84d313261a8c380864328f60b1c46988d1126223ec37581bb0fca3d7405dc613141902e61dc80b9250202ec7a18f1b0c1e3cec7a087011e7e1b7c1658f47059b1f9c2fb861a831708f4311806903161a2a165c60f1e8237dc9c6845b121e12ec79582cb05a250d44de95f929b20a7c1388f09047a0ef2165d3bb0636093e94389bc817702ec6ff8f671d9e3c8c7738f4d1ebe363446988d111aa24c447d885510ce1b9c11981bb02063daa0ddc6a30e065e6c04e86ee8207116ca6c831b058e09c433c819303325a0c77e40bb8dbe190c08d81031e3a37cc7928ec319f633dc76d8f2125d258c4026950b0d461c044c9811d11a22354782840f013a239c42a804703b21f9c05d86e7105e0dfc11985650376570c02384710d8227020ddc9c3155e06ec5f5411b8926123c6fc4103820637e47a78ec91e96542c3518701302a3c2c20782c7053e1f9cba18f528207040c7688ee91ec23804aeb811d0a4e234446a93af11ce215478986710dce0a7c7b7823329b1040e321860f0d461c040818deb1d9a103c9bb87e70fca0b1c5068ed482071c0435186430c1e132c36f89932bae0b1c46988d51262210c42a86eb0fca2834081804703b20a7c79a882f2f7a046c3f3877b1a2231f463488a50a721454628411b853e07647028eed1eca1b9c08e85270466270c18a824f2649040e06c87e7141237f206cce052a163c5a05cc3b926de1b7c25290992b8602e479d8f411e363cfc30796ed24ca3d1c3f385f70ef6307463e8c890cda1fc458d8253206902e636f90992b860e0c6c884a50076019405c886f121221ac46b81b50c1e040c08d8f23092e34547af96ed1b2e149c9328f6b088a03542fb80d918be4ae440a8c60823712941c18515213200ec0da86df091e190c6848ec91e3a3d2c6cb96ed088a49947a987e705a222949f9903526621fc421482f3013a2afa081c3831b2212940818f4d1ebe5bb42938f6b0bee3032081c6df2132570c1c18d91094a190c6088c190ede5bb49328c2d0a8628d43008ec91a0a17ec3be981505960b3429483568177046c05d8102877359146af83b914764f9c8964a3b80820ab49918d5d091a28da51cce152a163e8a51bd3e724f23ed489c902b212e01bc734908321ae013c08e89de8773357c26b8dfb1e3e3b2c7ab8ee31eb23d2479e96312a16264c30587010d46235478682c7081e532442a93bb08fa1f9437384bd0bda08cc0d192f1077103c622d94d92dfe03c251acf4f26de471a50ac575142928be1e1800c945b1444bd44a2b866a236e2b980bd11b526fe78389be8a17094c01c95c9053e529499244498a16259a0c8c191089128a628880d68cc30a841d3935088f323dc41440d78536216c43a88571196217c44a8165066a0a4c01881f10022035c3308478944f1f2c30885b090fb43d48b6904910fa07c21e4d641079128961bc81012f0d288e1bc848290fb00c443e420985a20822510c44f05424cfa50fd5172a7d287657587ef285d137626e858c81cf0114073846a943339f43118e5091331f9c4c442bf8d6e0afa2d6c19f0b5a511c0b883b309725ffa1bdc0a500320dea213c64120750b8615595a32532528c44c82e1084e30020afc8dd02bd0e360c6844f25fa041c1c681368d9b063415d87d72cde4bf436696ce942b021435194551e21254eb66847d2a420c520afc56d2da215ba05fc15f017d22263e5878a8867061cb6c94f12d350d0621981c88653010c94c889906820ca2105c20b1ebd0b6e16d952c8e3f1c7c9d448858532254a09fc0bd033204fc4448f1081a302f4019833502b624a4442887501ae155406846db8062397228fc6290db64e1495e851e942708f44ef4a11823a41c2506c45b16450de6227837894133d7c7728f0f14023d2a502d54b0219280eb64891c940304749d749ff9b1a27f6293829c93f7067ca6f4677a8621012332c2bb0fae063433245658c3a19dc50585090ac90de6150837893eb4a1c3fb49df817a056c19a8fca82fb14740be41ad93ea06b2229c2610f5a09d40b090888813114c97a8408930f03fc1304887855a01ba2f5c9892572261a1f0c047253218ec15581d907c2084225bc29727a9002e22f857301061a8c25b8887064224ac46686431cfe11d4375800b0a4a1f942f5476182ea113c15083ad267e100c3b087d90d76277a4fcc09d0de11e2e358977889bb1374a6446db808a) (q (ReplayFast.packedGroup 6 0x123c161812c86df135424c937b008e0184ac6862d09f614c41b786512a8118e60958f3e8bf757e49469324877f4e4407f83bf001916a6383877b0bf9163e25184ef09e618bc2a085a9224116361fd8df88a83128cbdc442b956e52ac62e410f8856043a24bc3d51bee12547a043d58922123c6ff42cf9bfe1c0470042c391a6210c9cd412d891e575a095cf5f13263d8205cc07727323c3a035c1d9053e5a1403582d1059e04aa035c1d9053e254a02bc0b90cda04b424b927900ae3ed47d18fdf12363dec69b84a30586010419c846b055a35747f7862728ca4a2c7e28feb0e0a163419a92471fa6149c5d74057a4f2246c251804124fe0ce41568d5d2646055ca328541248e015c89c904d2336470c31c90a880af128c020833908d6246c319852309f6491c284927f02ae4c8c6ae82ad00ae01ac1ea902b016238b21eac3d5016244b4037833517490f560198e791c860cd405e85fa80d745140588e9e80af0104251846b12360ce4319852309f61cf4156927f05864a2c09d82232646357436f96f72482081c3f8804900ae40ac82c901120be0b242fb881c80af0d6cbf380330efa015c0358849038a03fc85d8261001a03441ea870523e1015e28488a100fe04640e080572176163c006477da28a478c15191e705920cd421a87af170210845d14541a1ae40748819075059202f443280b121de53ec72b4497a7ce04b212ad3950952097c09ac8a109e504b6b19866d1d9602e4096813504aa3c7ca3e893884ab3cf47a4976f2c8637ec7aa8d8d119a234446a888311f6219c12a8f5d03ee5e6c2b5857503264f8477c4255ac863d546858613092e0a9407841359e7a3d2412a8f1f12723d642a096f7025e3d74b0681348a8312a449c42559eb23cf47a4976f1bf6124425180452dda35742358f5d1eaa364438194b0825b19b479e8f491d9602e40968dfb092202c478f82551eb2590c7aa85272ef6128c31784691b22303a12acf491dc63cf4248811d09465bb46ae8f5d1eaa1c0c29389af0216304a096c0b928fa19b405c96f71eba3cf47658f590e0604b478f88e31eb23d2409ac255026a357c7aa413585921c0c35184d30a4e1f9c2fb86ef125624b448f88fb2132173430e84af244d04b6b7b8f5d09523cf47a4808104be04b409a81e309e614d47aa81c70a4e1f9c18d887f18dd0356027881c80af015c32280d50a82206c4078c748edf37f42488f3e8d8337c42488f088d3715d40fb466d8c0e02e21c0c4a32dd907ae307954903d60e040e646078c1e2ce22c7c0bd02b6163cad6460186f24b622fdc74d0b1f520449443938c0e15dc0bb95b503460e4a2b2c2a529b1153e08e8a128a933c6c1bfc0b11bed0c3e38393b68597134c2fb8a1483972d84792418f861e3c1208dc0b11bfd040e03a80610082563406ed18911fd02e6b1980dd05e202e4081891b1d963d5c7a48f3d0a9202c4164804f091e37ec0d788d510ce19e408d860b0c26602c2a18f5c8237064c097891b1a163b2c68681cb02e23be40cc89071ea9040e36f818f030e183c08d83bd02063cec7a08ec71e8e02c43bd8df7252e4974b228f3f2d4e572a081c11b031e0b2c2658187077a063c384864306fe3b2476a848f0ef659140818ecd11a61f9c2fb893111ee209c17d86f086ff061c1de818f01624c546fc8e050a8659146fe411b831e046c76380b1262a37da08dc18f02360b2e76780b1262a37fa08dc60f031e1b7c321811b19de33c42a786d106fd046e0c793150771037608d81b50172163c48d8f1f1d963d5c79e804f091e06bc46688d51106219c16596431eaa150c7ae845b0c2603746fd849703a203c408c82b7275e3c322a1c48f009e06bc46888fb11a624c432184d30e0e1f9c4fc979a81bb04bc68680dd092f055c0b88ef90aea066424b42cb823602e448d8f3d1eae163c2478ecb009e06bc46988431262190c2698f1f1eb20b2c35187011326182c37582c70fca28347ae877b27361a2430e862304663c3402293c6892f050433c839d058e07b21ded4710972548a08dc6e30173125c15880b9092e046c17886df1d963d5c7a48f3d0162190c2478dfb1abe14a4c05411ba502150c36f811b1d923af4767848f0c86153c1de8dea8a9f3b3c764848f2b260d5c2938ecc8a53149c1ab411b8162183c294860f059202c426582f10dbe1c2432196050236575c46988d51262219c1f086f10cf237c413387e5032608e40bf8dfd0b8a2c6224bc0b9092e15242a78fd324e202c474382a905e5153e2a78fed20b6010493f80b105924c8c0ab8ea1216e357c05e886523c1153e2a78fef24f20bcc51c454f81620b242a78ea313263a4a2a7d27905e515267658f571eb23d242a48f3c892f02e424b92810a873b1c058860f306637da24bd2810172183c24b8ecf016214a6c198dfe892f02e4b02811b077237ac7648ebd077b58c4026802b023a08fca0a437f86fe0ee46f5950b1da10ee605882c91c02264c6fc437f9d820c3e0588df08207575ca3d8ecc817302e4081830f225a0af479e430f85621b7c78f8ecb1eae3b8c7a4804f2c86190c24781af1eaa234446a852711ce21541ab8dfb023a1b9c9d7867104663c347ae82b729b1040e05c810325023cec6818edf1e823b1c78d860f09e61e1c24684a51e121b346fb8f2b0096047411e89df1dea53cc23194588207) (ReplayFast.packedGroup 6 0x3cfca858f6081b33dbc06c8f468317011436f976f0ea6357c252909907062194b7692650c3a40d449987631b2211143ec87f105ce03fc7b54005802e015c0c585ed2c860e14b1980050c361de6251862f0a821b06b7684ef224250b435fd28b0cdb0aeca0b461b9bfe125c7738f5f1e823634288811d0be627f2002d6430cb2186c2b685f3000a19b42888edf1dda07dc6f6466d8cb2125cab5866d1bee3b7c7a3802d047a04743bd80690ad2239c428466d825a149c46888d511ce21542b0877b1c0a3bb41e9c23d0dcd00162f9856d0cb2125c309845b09e212ec1e980050a223b7c6f6941d111e4eba002c5f30ada196424b956b0cda37dc76f8f2b005a08f408e8169066a0014034466d825a149ca0e88d10326239cbc781ce8c3737f45048f3e8bdb062c00b82f1036a439c03296430d7a1b7c252947d21320e0c01d96ed12e6187431b925b04464a2c6c88d970fe2111417386d31e823dac29385e98fce31cc5f7881f18dd0b9e13787070ef603fc161822b1e7d09be7a393991ec9097e38388088317005c02b818b04be021413784a3248e13cc6ae96ed05ce38047a18f611ede15b40fb42e78be2130435182e70bd2144476f8d7b1dc917a626086a30be20b9c2d087ad0e061b7c1cf876f0fce17ac2da45a19e8e35ec7b2439f8e061eb4604921718650b9e35184c11bda37dc6fe8e050a22117c286426f9ece37fcb1986a3098202147a08d7b2c862822087c5e9021e17b212fc6df0103140c2528383007610e4b768081119e097c173826e8317015c1c2839f2c66062a289c77b0f5a1f9c4c685b48317196424b956b0a2637dc7a18edf268e08f426086230e020474034818b109e1de43bd891f1e8e5c84309845b2df5144eab58659092e134c042812d11aa21542898e0109821a8c23096431bf9144e11e950b0dce3ba21cfc65908710e16b218f0f070a0e7c03b976f248e37c478486c10b410e7eb218f0f073e37c424a85130b4317cc2b6981303ee0f747778f17032605c43099210870b0e14b218f0f0ada168403b92471e12128ca3e96ed1be207dc78b45a19db2590c787839f1be2047424a85130b3704b41f6c52711a2239c872439f8cb23c3c36f90e71e12123c3218528870b021478983851be20fb41cf80770a261a8c260859a873f144c35184c1010a4c6c6bd839e87db0e1478983ed00ee58cc6f886a309820214784859b9af63c3c28bc4a31ab90fb61c28df11e260fb4289d6331e1114363d685b487db1c0432c86a30982021498d840f1af615ac2b987e514123bbc30584d707d90e1678986a30982134c04283852ede1d4c03b8f09009e123c98d8461073f15cc78794e91ddd0e167898ed90a220e1403b920b2dee078c1428f171e1e5c8c1cbd2ef07ad0e167898659070a1a8c26084d3010a3c24027848f08c2357c78741418986605a04fc8631102027c42581408727595407c429b8d620a94aa687ef27b9085e2d084af0b35079604781d58e0e1dec0f24195815e39920b7c0af1cdd005e3718016823f3ae474884c52635005e303858b0cda581408f8017015a02bc7364017823e58142c5866d002e02b40578e24802f162c33680ad0b1619b4b02811f032a05bc057860f002e06343eb96172dc255241de8e6b020238ec2b582610bee04fa00bc60f198232f40378165066a5c0caab8e6508be04b446688d510b221cc441829b095e005cb228e3b1cd615f40bb95b529e6149c3e892c314610656056816f015e39bc14b86232f0e183c21b816502022474037874907265c0c465812d03a505be0578e4e823f58142c5866d023e06540b7858b0cda183cb2195230972145c05681978dbe38bc0cb8e36832b047cb02858b0cda065430796432a465c0c36684b90976145c9e880ad0c1e13cc246952309721b7c7548e8b1cfa3ad418087e70bee0594723861b02ee07ac1e04195823e58142c5866d015a219c2c5866d0c1e590ca9197030d9a12e425d851703a621bc14983350329074e36f8e891d22065e3f385f70e0e186a0cac6df0c86050e15294592b86519459e411fac0a219c2c5866d023e05bc2c5866d015a38ccb8184c5052e188c4358e28823f5814433858b0cda047c0a19703015a113c307818d020e4bf409b83611d623a2c26282971446215c431839682875c0c0568eb11cfa3a2c2628347110a013c75a88572dda232cb22848d28b63aa208fc8670b1619b43079703015a047c0c6844f25fa041c0e681372a9604340c98361144a3a34b8b8650823f235c0c18e8d19be336c0b2833508be013c09688cd11aa21644398883053612bc00b8e490afa05dcada839329e614d4755851b0a4e1afa00bc33502ca00c404280bd280e1d340a180171212065c0ca850d0a260e7c0e981d5023e085a46bc2970c465e1c21b8165123a235c73a490980622782433c58b0cda5c0c4338907815a394a433c0770c1e04b446688d510b2219c1cb89072c8a13c425c85170a8702b472c85431cc1241e4838908872f0a841cb4909815a388a483c0ad1cba394447fc4c511090e5e307818d089e4bf40e68107026e064c1cb97050cf1235e465812c90ff592c49f44b3809e131414b84b290df0a8c9e8800d0e0e1dec2fb8c8090d7013c1d14865807612942c8872d1b2d206e6c893988efb0a64af8465192c204b2298c4d5090e608c00c958c8587)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x491ca2296432dda11acb8c8d91015a1b7c7438e9f1d463a9c22f8527098a1f9c38182cb18de390cb8587f681b31b7c06c964303ca58cca2c82a52b8607c411a8337815a0b5e7508e871d3e568475341f18c26116c12794d883cb0114259818b89aa1264ac6846d0c2e608a06cc045025e1d4c6af84a521320e0c03c973700fe5bb4499925b1b22014c12d80d903160b5c0f285470e0e371414d41e58fce426492d84a5032e149c1f791a6832f0e0c6c884a50dbe0d5c60b8c130dca581c5c2418ba3c246948f3848f0c861c1c61540d9894a5bb484c925b1abe1d4c1c18d910a42011449986df10ca40d422287f10fb2036407f82d681ab0bc40da86df01aa065c25192472c865bb427984ef0976161c04081e5015a17c426981f1066e38cc0c58e36866f059c28883370ada463c14b82931d72060c3b0813f1c910cde2618eab1d5e0a5c38189b283e3130c269808503e238a47198e2f009e0cce351846083e3130c0b3851103e2463c41082971d1907c6755839f1d5d079604280ad0986388c72c8e5d1ca639840b3856d078639ec475419785e206d406a81f10666590cb198337032e02b4b219633035633647188ea910de13341498e471cfa1fcca2c4197866602b4b219633066e1b7c431819703ca123424784b71d1251643c586372b8608aa0cbce29032e38dc71785f10fce15b410541e58dbe079425b8e890ef61c1c3f39459054a496c11a8ca083cb059c01884c3025a190c41088cd11a63abc42c884303c90cde03b8907015a123c2618e2302863962199c333091a5bb46ae85e90826123426986df091e125419b84d500c213b429285f1103e219c719818b9c5e0a5c3f3818b2e45219e26181670a225e1c755856d0fce27949fc481f9c6e603475c4337896e1c1c19b45e980ee1254b8d97691c4639642fc877b0e0e1eb40b387e7078622e44114333ac66590c43385e90666104eb9684130e065daa199c333103e1c1c25b48678dbe184c22d824f06360c74163828510ce21ac056886f9c62463c754486b8062130c32880ad1c52463c7444651825a1944466819310b25b9a433c0772ed26054483481f866612dc05683379d1a0cdc71445e9920e150c03b44b7815a3a42209d72d015a3ac471883378d460a5c1a84333825a190c46688d310b2247c42180ad066607549ea97231c650cce71b84b71d7107c617881b501aa1b7c04085031abe129484c838300765bb493284f30c3a18dc499850904464a2c6c885f11b2e1fc422283330d7e07c4209833710d5104e293848f0bd200c4261886720d907c6018861d0986104c247904503e2202612582a28d7f01dc24790f121ee08ac07f433386b64a7436f87f10c3a130c35f83330ede21ac3f388091872207c5f3486b8062130c825886783e2092c006476f89a60214027852708c2304c3708c1686671b7c3f886bd0826097c19991b488271b7c3f891f9066f03fc12592b08667130c269825f025a190c83388cd185e2e9c5f08167145223b419b83330826085a35fc4c300ee097c81190f72222050e0b3882081ab03540a184a3248e590cb7684ef0976161c0568e2d1d0e3a8c74f8ea708be131416583471c861d8473c45878a82504c35f97ce82870354b1981430487090c24a8491234d090e750848f1d0d050e05680d50ede58cc2c396430dbe33447508e2d1d0e3a7c32183011c865164a5c82431cf20a4c19a81428edf58cc259473b815a3a8474f95c11d4d12ce2c3972b015a3a1c2598ea28b0f02b472b43859d0e605475140d58dbe02042818d5f094a51f484c838300765bb493284f312e618dc111928b1b2217c42918d970fe213fc22280d905ae03fc958822b0e963a0c8d382c701aa42da16bd1ed273246b206cd1e1234a479c247825e800b0bc40da801701b20012105c4d3025a149cbda40d981b2590c02b80452c66511439d849704163d047af8dff302615b42f98efd283a07dc0c98f6b27c2184c16b420b81b20114a22963300ae1cec24b9643070a1b7c3b7823d10c660d410585870e0e1dec3f38b2913ea32822c3c0451e8e347c43393af302612e425e81191e061fb44db85870b0a1b54bbb941690cf17cc2b68f4707ba604c0c993e11e05082e79f8f650416190c383877b2939218eb2186df0acb184c22d824f0ac91dbeb2184d31bee37f4096856d0be6149cc09941d11a237bc0c988fb27c2173425c87e709e2184c702473b808a5114b1996430d7a04bc2529099070601e4b9b807f2dda49944998d9100a6096c39d85470ede345414d476f8e0e09ba39dc0650a763d043698d1530260c4c77e453b84de0fbe38383ee81b3036402b418b8ada247449188dd11e2173429d83d681b3062cb198045070a021406c96430bda128c19c84f32dda11ac30e86330be2142439d856d0ede212c7a18f47072f0e5c8ca484b8ada36340fb88cd1ede1304190476f89a602147008df71c0a130435187ad08be53b239dc4d3010a1dbc79f8f611eca117c26086a30f5a1c0c61994ed135627722f6cdff1ece3d7c7a084c105cf1a8c6bd40d9aad6021432c84972c860b9c2b685ed047a1cec06c87070ef607dc7a1862324da465239dc0852ad6196424b82e70ada17b411e85f30dbe184c22d84f109721cec7a18701049e2c6239dc5f30ada542cc09941d0e763bfa2f6ce011bee130473f42e79bfa) (ReplayFast.packedGroup 6 0x68626184d3010a118435192b4831f02e406c86df0a06129484c838300760ec44998d910ec618a428496ed0f1209842fc818f034222bc3f3806f0416358c126812f27ae5cdc315424d8ada1b7c81381db02ce04fc83f420b8ada130c2698527041617346b988f911da4fe40b38161205e093484341a1a25e60c48a7418fa1b201dc9cc90d281b303648a291470dbe140c2529099070600ec499881b225902e602b80b9031e128c0d083bf04f651142a08019008a0dfc26a8487090a192ca13849b04c70d7c131437f80ae09ec2a09445008a4a2c36f84271b220e043f880b11bee3814293870b2f2d09ee16484a306fe135413784270162380470286a305161c1413d437f89a60214213856d06fe117c05881cb09820a2ca7b87ad2dda3812213c0b11bf90efe02b80b9031e06842518f210ada491c7908df31e3607dc16cd6ed04c109be309934c8343128c04286df0a0642641c1947d2dee18743b186270a12028c13782d903423cfc7a1839f85160f2a0d0c70b059251f401d84d308be013c0d0856d0a4e1f9c40e85cd11f223f447688f707ae209468b8d191dfe060c103966302a1068601d80650cb2134c0428d0f1a221b4c10384c105161eb48ca94c5124615ac2b988f11df6085c1d981a12ea50b6626980851ede3d94260828b0ada531422f8f46824f1914b1e812684df3c847928f1b04ea1304351845f0b69063e05c8057031e099c13780b104ce09bc36f81d71e463c8424a856d0be60b64309826103ee1f9c78d849900c2246457f42d99e46125436f8af309323c6c1ee8643013a2c5cb698ad484df1b7c6fe8df31bfe15b42f982c904721c2458c86131c0a1f9c1058df7093201842988525084d00560048014831f1b7c28184a521320e0cae18d91031e0b24279861324b209bc38583bf1e821dec1cf82d920f22e621dfc6df0a06129484c95c3070636440c784f30c2609bc385925904de1b7c1df8f5f0a4e1f9c637960717150efe247853a84df09bc7b543b18a060e0c6c8803b2132129421c9035025e48cc00d807f00aa17bc946947706b60e2c42487f901e65d9c309818526ca0b141df418f9e463c6c97491868173015c0c78f0f0be615b426980850dbe140c252909907063c242848d9108be02e4a3e96f71e263c5c260946e81733c2436f95c301710cfe2b9848910f2165a073c4991ab9036605680af1cd1035630993e280f3059c5504005800a0bc40da801701aa011406c80792ede128c92394450672590cb76846b0c3a142407380ad032f3a3474883971d11039e25184f30be2590c923804508d63644b8c96ed2ede02b422f8045094611ac28483390c3a511426180850dbe065c19f803109660ec407385270fce54e463744b388be142426184d3010a1c0c6708eab0a4e22bc0af818311d61a543da93f881cf117c02284a308d60ce4a2286df0762149c3f38c1318de151ca1880e729121ed452e43b18a12130c26980851d56335435187ad2a3253b415186952cd90cfe72c83ef1cb9065e027845f0986134c0428eb91cc23abc35182970ada149cb1d88a9123a233447c90f280f3036436f80792c86065cb19824f0aca60d419f81ab015a1b7c7488e531d121dec38387e7115e328473a82bb04690cfe19f8077015a117c26184d3010a3ad466c8ea90bf215b429387e7115e173473e88f9057622a429b86a108321ed219fc0ad067e1dec38385fd28b10cfe09688d111f6233442c848f09a6398475781410be6604cb7a800d067e3932127c6370a424f4a0cbd643008a065c1279835031606ac05681d38986134c04281d3023e3a3474485f10ef61c1c35187ad0ada1f9c4c28333915225bc411424f810a1b7c30981f12c660a140568e8b09863a347298e890d46188c38084370be624744be856e83cb20fc21f8840832f590c2618045010a1b7c239824f306a065c17381e508d611b427985211b2240d43f887d901fe0ec40e384910a8e1c0c75841e589861234199419788e61b7c321848f0a86065c05680c1023e1dec38381e51929093e26186df0c26116cb7681f1049e0c6c2468285058e0ccc328981500521b6a209ceb11d520fbe351850c8763130c19942c388e60b0c3bd80ad023d0cce056831f809e134c0428eb106663aa2173ceb524060b9c8fc41e58452195208fceaf0ada047a0eac56d2635065e01884c3025a190c46688d310b2210c05687b5011e0a5c0ea8eb880f3011409787531abe12941c180792e6e01fcb768d9124b20154029825b03ca065c1d883ef082622bc1cf91691b46113c3a5831f3035104e6d6829a87df46bc1cf91b4876301dc87b839f8ef61c1c2a38c30832f12946af87530706364409796ed24b221242f8807f04b601e40298509008a426449997370986134c042845f05960e7c2b68527032e151c0af88eb0b2e4fe43d5815710fe0aec3ac41978a4e0e0c6c884a5032e1f943b7439f9b9e0a6a165c643091e461c616854b135907962528d5f0ea60e0c6c8812f2dda496442485f10a42011484c89330986134c36f8865206a0db422287f12aea0c4c07f81e5237646fc4bc90f7236a429c35182970e0205840cc93c10761079642485f10986134c042845f03ca00c4165876f0a4e151c247815f2406432442b829702c257c2165d0c323fa47e42b9931a83cb444435f876e81b3011406c976f0946)) (q (ReplayFast.packedGroup 6 0x70407c93250182091c188929f2a4211f206dc12903b245ec03185b301b607344e3980f085211f206fc463120a21243f7812900c6037a076c9f10c1e14740c391670da206ec486836d089e072a070c1d9053e011c9bd93c71416085424c82470a32038407680ef004a018c1b9811128da2292128d2b90fe21e942d84211842250ec10a422d83b20a7c10788e3008e1b7c11685fb2c860dbc41781e504ae11ac136810505ae569c128932484db1b7c424860f2516090c3f8873a84af076402386df11c60dbc417829f0bf618f44f8848d08c609b422796eb04a20b5c486860f2d02095a136c6df053e17ec0f297bd03b220bc136825105ae2434307833789d222f419b42d7820a04da0f2c61308b60794ba1426d853e40dc9924257815a0e14750422d83b20a7c47180470dbe4dec9e38a0b042a126413692632876113c22b8d932c861fe4ba380ad05ae183c1c6420f808e357c25290990706082c0edc63d04a601fc4d8850b089e46046cb872f04464b6c307953d0397271c0e641bb830e0a7ca8384330b6e1844a4d969a80f3130c03c40d389861a8c380829926e501ce00286df00e6238c06981a3940e0f82069c07311c6015c36f81a301a606ec1b78f1b1e863cfc38286a30ada17cc2a484c1094a0e0c097850900360e944608f2a8377357c0d1805700e6034c073854881a7238c36f847301a6076c47180d308e602140dd83970bda1294095c8c1003e48ca069d4e91abe072c069822d098204ac98d41a380e6238c02b858b008e134c36f820f03460dfc1b78d011e863cfc68184c10d461524252909907064cbc31e852309fa0ee40ba81512b6a095a1dccedf0a22162c4088ef527f20664bcc41a3841e01cc47180570dbe11cc0d181db08be11cc47184d3010a130435183971ebe3b9c2f6856d0be6149c28884a521320c84a76932f0c7a23e43d587ad0f1e17347b587e50c2610421cbc6a30982013c2698085091e605423082c91e41083e03988e300ae162c36f820f06fe0dbc78d8f431dbe3cfc795870509821a8c288856d0be60e921bfc6df1abe1524199c8e3008e1264030958d26f614b431e8522841f015c36f8473034606ec0edcf251ece3d8424786430a4e0d5c1dc41bb809e021426081bb1e463c8424784248377130422f847309a602141648639132615b4b548f328347182c26b8d5f03960f540278057010a130435180d3045a39fc38081bb0ad6103c0d196888377015c260804f010a39fc095c0b10f31034e6f983b91bfd01ce4f8807300ae162c069812b031f0acc22781852ce65e0407887a10fb21c84393875f166d04ae02b80d3041601cc471858b09a6021436f812b2c860dbc2f68f3f1e863cac2b685f309821a8c38087b3031e05c40dd8613306a1f7c7a387e70ef6262c19941bb9e86015c79587b31e7e162c36f919303761f7c7a387f7116d06ee14f80f0831f1304795858b1dea20640c7412b80ae04ac069820b11c6021423984912c8617b40dd8f610ada17cc4259813283a184c22d8eff032605c40e641bb892211cc025808509821a8c0dd98151cfe35ec0b882c70ad6344494188a52956191a095c0d30416238c36f812b1c020dbc0ed8df68417129412996f883b7013c269808509821a8c0dd81db0ada118498d848d07aa345418941db9a2237f4252831283771a8c260804f0b16134c04281bb1e663bf440288e483771a8c260804f09a60214247931b08c22772095d4e91abe35746f78dff1c0212642b984c1263637da069c07311c61b7c0dd806501a6590c1b7861b092e076c032861b0566021436f84c10d4604ac79f8edf0be606842888ef502ea03c410785a1118e144a078c61301e104ae35184c1010a35ec0959731098204b498d899311aa15cc16388551dae4bc411986e681a706ec03288e30dbe590c1b7861b092e034c0edcf611dd23d0c08e859a81a7019426980850d46076c79f8edf1e564d1c2b68511023a034a0edc6a3098202146bd812d13263b9415188cd058e23b414f8a2d2e86028a087c1a30b06043a0ddc8e30dbe06ecb21836f03b6113c15993388377238c36f964306de06ec0edcdff1bfa38046fb856d09824c6a0ddc4a504a6142c03f41a18332252a0c7c1992f321e5a069c4c10f6605a42cf88eb11de21ec43a801301a503663589459054a287205cc4c30b29005e2b584be800b001400b9643017202bc06c8017000a590c05c81b5031e082c55692d32c660684a228045015a1b7c7328e25231e133441d81db1c7506862b684a3010a02b42618e651cde0a5c73d891d2e460b620c7c0850dbe140c84c838328fa5bdc30e850904c2063c0d081bb115e01bc1bf839722650dfe2b684c304c21f9c2fb84d3010a149c2e688f911da0c849fc85971aee059c2298a1f206106ee89691490d46131414b87030d8e247446e88df037506860188509228a35bc8a884c30d460a5c38187ad13665464050902d00de058434a9084831f435c86c90d321ba130c2f9845f07dd036600b80052c8602e405780d8822b04544fb40d9802e0014b2180b9036a03640c79633034109360568e6c83430684556820b049a09ee0568e64849b17cc2698527049a04b46c68e6c849b15b446688d110b223ec0a085cd00de1f943f382610c261f34b6e420b815a393a0d0d557155a082c0d08491091e39b2105c0ad0329) (q (ReplayFast.packedGroup 6 0x138c2e642a992061c4c3454259830a551a10ac2af0831052635b804105524cac0ec9361265a0b8c0a4825907d64c3c10a83f5113a18b431e80630656009207ec57f119901ee03a84992c9e1d8c03d85230e7a03f2200c499243d0fbe3d6870d0d850f96247865e87ab15f425f43bf8d56492c20086d4877313f41ba43a5855e1cca1cbc4fd26510e360fa87bb0f350e1624a849123710dfe057914a86eb562445f852286e742641c186370a450db61d694d686bb0bc43db828f1be905fe3018577269205fa1a7c52705ad0d2e26c877e866f0b5435b97850c3226a203dc04100ea01ecac643338a460c7e27e916a862303e464f42ef808a128c19c922d08d50b9e13c8eb1091e3a3216bc47711a2239c2b342b9920a0ae2166c041288a01d4081958d0c6e1cf429142c3808a511215cc4d724850a6e260922684ff126481f427b89460ce423586270c66088c29184ff2de109e62488495236d09b6150827e849b486421b4247acc61c72109c2bb0f89037624c958d01ba11b2101d465069e1d9cac241d3a79e4dea04fc8812b6e027a035c25300860a7c0ec969500d654ccb42884480db0adc177401389ae111c036400b91c60ccc1b740058026026c002927b00150016009809b056200120cbd5a328b222c44184127815e44ca009c0130136084c04480571236049cb21804126460934b19819703a602c4136913283a702c48a841979d1a392475584cd1c65036e0c482b88027026c109808900ae246c093964300820ab493f92712646055c14280db09460ce4b27861d0a12491cb7684c10d46134c0428247296a4fe422f801311e623ac4778197124a220443a97231252074c80b40db842649c4142927f02ae010499182ad0136022402b84c10d46246c0939643010a58cc12680db04f235ec058806f04061c048984279854602c48a787010405036e260966d01b6399498d8e6c849b4f9c109408b81165c8a09fc44f0c265d0cb7582d1137904d636f82cc824f084c126813526de00d4ace96f70fbe095425494fb03064e540ab97d90136022402b891b2c861b7c84c838324824c2c319946504463644945804900aa148c3f8873d040e0d6c3c681270ada17cc13c9047214604fc8df42798be609b416482792026207483842798a4e133483d90cd066a1ec45d8426da06213348444127ac86026c36f906322a244348fe82c9066a17e421a87b1024e07145d1424d842656ec142939502ae00d4ace97d90136022402b9643026a5bdc12a824c84af1444096424d89821a8c84c83830c3a142412393f911e62494b91922704c1091e26082a30f661b2c49188f1042e167c2fc8573218504d610995bb272a4dbc48d9099094a10e40ff8134825b1304bf787b31af9036e16480db1cfa264c73a40db810a5fbc3d9891d1246232c47880db0ae638fc0968e4681b7130473d80db0b3d080e02584d3010a1a8c26087b30d92247449088cb10ea091c101812d210d091e813848920fd08b6288833e8427026c0054203898223920fcc4c10749077613c849a83b7123c49a41d588be0d2a008c2930021074e01594da83975f1414d41c1afba16b20ddc70f0c9106ae246854683471324b7a407382ce01ca02fc43500bd00562568014832b12642984131827a1c7a094c4bd1005047e0ee87ee818f1614063411186ba07e2082c5852b150046017801081df146c31840e789921182039c4c306e9017e0b483e48017001436f807311c6017c082800b034602bc36f88e306de06d407780e7023e011c471836f03b220bc2529099246604bc997801f00fe1e3c460820303fe212407994870c26071435d87a30fb6261a073c60f262a1b440568cc28017041447186df1abe0f8407394e92fea357c30580af11c609340058495091e3992005c27b09a602b47378e691c761314380800a820b238c36f964303461b7c471836f008e041427c80af0222047e12680ad032a39bc7358e69098a0752088c24d022212542478194822302b40ca8e6f19863894735812d098a0c044668e3b10b21e9c442806e820b011c47181d9094a42641c1932f0c7a1e3cb0282232516148c39e84ff004a4e7405786df09e6184caba82610fe213bc07f84bb0842107c97b405f80e6001417881b500bd03e6a9887d881df1c8439387230a422cda070d25924b6282a06dc5111c51017e06d88e3008e1b7c4f8829f01f2082c07096430bf60dbc0f2805f0be20414235848d01dd041630e89f10a1202b426180850252044207cc29f13e2036c47180470dbe590c1b780ed01f2282c23585fb091a0794077c0ad098603bc18f81aa81df03bc2d481d281f303b402381d90dbe238c1b7882f053e27c4261858b010a14249458223231222b439384ff004a03e430e85fb08c6079408285f1023e04a42488495035504a60cb845f091e104c173411f815a04462618197063e0b0c383811e820b241442487ef020a018a07cc04703b2162c94586df11c60dbc14f89f10422084c2278d9303ca1fdc3ec80ff015a03be08f8eb481db011c252909903b60e0a06fd42d09e1036e116820f11c6011c36f829f03b2038431e85fb2c860dbc41781e52f7a03b4121805f01b60cdc23540db853e011c2fd86df08c6146406d87f70e75036e1b682d11149017e0ec8047105e238c14f80e10bf6037c48681310252036c227844500be) (ReplayFast.packedGroup 6 0x83c05185031abe3644002815102de238ca3282c5069a11920b7c151070642643b19605041e028c2818d5f1b22129400283b1265e1e3c0b7834d8f6e028c00283a5231e0daa0a8c38321321d8cb0280cb0a4613f439e928b0446083c30e84a51abe028c281803b000a0fac1d896f7040e1f641ad844302a20d3420f84c5074e1014142848310be249425691e522a6500c8ff44ad814600148c7947f2171107e05180051e8a3d8c7ad84cd1e010faeb02838321321d8c252932f0196148c27f873d044600ec27784bb03b256bc1538025300e4e72107d605094a357c0518503000a026c256820f1bca47bc8de91fb20de0c4c2f9976f2196107c900420f81360014051960505e206d425296ed0a06357c1c18d91213212cc3ef820f01025dbc097926510ca40d442484450fe217c407f8f7123e647fc88c800d0ada0faa259c09b0146581417881b5094a083c040976f025e2194b9b8d92841f0bc40da820e895b0bc40da8d5f019611fe076808088ef02bc81944659e8a3d8c78a8f37137e27aa1fec48f07f90e36002838c82df570c7a28f631ed23cdc7938527091e0a3c60a8b4f182219ac0b744479e8a3d8c7b48f71091e104221dc0a3000a3d1488b8f62884f357c07643fd815e45621fbc233047a3dc4a6c829f1e290efe058915c874b02bc8a9438d815e44d21bfc0a3000a02bc0568e7086d7028c002837e864708a436a40a39b0e028c04d84270213042490f422989b21aac31782d68213184c30586ab09b212fc094860f0932128c1c68109077e1ccc2e7865306d21e6a084c6ab09b2183c3058613097e1264251838d249608a40948619094a54c4084836a84530c8c1fb843a82130ee4a0b938708ca030c1fe8807045203cc084806286d7184c30584d909321aac251838d2496129430793d306d60e92212c61309b2182c24c86ab09460e3492584a50c1e487421282bb0f3610ee39985ce884f361c05186130c161aac36a97cf09b258cc16b423b84e24a9411d436b8f3622441b5441389b249421d2c3a50b9d0dae1b5835b026e07221a7c4d926b10d063bd871316510b5e0fa87bb093d09e6938927f21321294c1381ff114109d692c925b2b09028eb2180a304ea246c9408041264609e4ac2847f270e45aa13cd281224a010499183a9206a16248b54275a4f2028a132c51111861222100c511145505be0ff8af0824f144448940a3ac86028a07ac7b305321df4050885d096a23c42e140a3814603d44aa912501ea02b407a80a32c6609e47b38f4301ea363446888e70a4e028cb23892f1eb23dbcc09867107ca3bfc08c811d0a121d3c77440f5814603d4b168eaa81eb449405180f504020994093816f0a4e42642528383125e496c6c880af22ae465c1304265a1ce05ba100ce011ece4264252838321ce24bc92d8d911e8646647b740f589a21364b169647125e13bc2788e011d464494b198eb9091a17c42b68eb11d1a1dec88b81ef0876013c1a788cd1c92064c08c88ed0e6e060c227974881474494b1980a305ae03d4057912f229e123c55684d9229e129433f892f02364514130877b0f5a12b207ac0a3015e03d208dc03b094a19fc21c97f10b2204bc919807f00aa099425f838b2ece3efa07ad63301460b5c05681b509a224bc13085f72c5a555c7328e6d1986149c386877b091e55ec1a781ef119a234c46881191c7623b447b88fb01ea39a43d683c3034620a40ab8193068103d626c860f0825028e89282d701463c84b1684268147080416b82752c5a24bc051811b05ae080413a962d125e028c24b80f5016237dc7028df1222e4b2422940f585ae080413a962d125e028c24b80b10be637dc6558ca91c0a445c0f788cd1bde23b48b583d70a124e2a051d56b092e17cc2688df31e46098478d80a30ef6445c0f78edb069e23347788045023223b40b880c10d2203d213ac20109b20b5c24c918b21ce111c058858b1e46098413a84950ef612b4133847715fa582c57d44ad81c24dec61b863d01f1111e2f9856d0982162c6ff8df31c0a1c3c3d6877b088e165c479892511ee20a421a916b1bea114c6f880470dba115c24dd3872b19114e14589c4888f1424288982b1bd9080689284d905ae08047aa8f210cfe109a100c2d7088e114c24d8201092e136416b860f125e02c40da8cfd04c23c6c20985f703de3bc224dc44708a65c0c100447da4b2496cacc4477847e075a229c4d91bf632ac654860f082637bc22984971bee07bc2fb8461925e3812229c4d92809111e26c84a5070624bc93293351eba342c7ab877b01ba3cf46c886ac81bb00ec3a980dd247d0b5e16b858b086724bc11744298c460a0e3868532845f58cc89284d90d6e0b5421489a926b218641178282885358cc89284d922d60b544d48fbf0f724afc18d4425a50e4e7a051c0a30196144408e861b084227fc7a3442187ae10669f6965a85af106426c962d2c8e13bc49791252c6613c424685f1015a3a7c7508ea71d0e13443bd804f0a4e445c0f782d7119a2344721811910b2239c1f2850908421d3c716442191fe314c73c441f891e07ba20cc4d92c5a591c277892f1eaa37ec892963309e212347ae84d100963d5c79e85f103de1dec6c68ef9069e234408c811d11ce3b8c1f280452e01104ea7983d50d6603ba208c5f727250fae0a0832ba4aa170a171c8d111f6)))) (q (q (ReplayFast.packedGroup 6 0x4994b198d910a12426430e80d1000a05fc261818b01ae41ac0a191f681af0e0c284893f098e06842939065221e035c40441a1870636442528357041a304a0c5c4c3049621f20bfd1e5235647ac41c91f282df27c400540d1814600140bf816f1236086c0bf80a3000a05bc48d800b05863da424a8d1b1a3a011406880652c8658cc0368f6308763d142b28527302623447b88f0111ce19c413983e482df03442c5817f0096002c051800502de0af4a00804124f60ab41669323070a02c4819915921be01bc2a7908a82df034400280a31dd614440bf811d2c8658cc7b18f450be6149c6c684910539034600580a3000a034448d8d1d1a363d6c307851d25ce4b8c0c393b10d9d03460bf800b02de0af494080d082df002c05180051eb63bacb81860f0b1e3d147b4816f1cb63d8a0b7c17f0096028c002816f043505fe00580a3000a062c48d82c31c06140c25283831abe5bb46c8925902fd062e00280a30016062c1588e028317062c2c580050146002c28184a50706357ca3e96ed1b22496494587f102fe0ab493f97d909e6505c0e280ff23fe41cc8e084cd219d05fe7a2817f1ec5062e00280a30316246c70193151eb5062e05180050316357c70192811d49062e00280a30016062c0e88ea51eb64174a3e927f2fb2055c0d041d18c1e163c9408e03094a0e0cb769259088d062e28197031d4905fe7b48527232e3dc2068c0a3000a034204ac24f2fea147497181870cca147a005c0a3000a002c020809502fe3adc91883be82ff028c04a800500164a048f780412646432c48d906f0a06357c8de84cd23f50256b21809481a302c48a54095801601040518005012a034448d932301e605fc8329049202a0f8c82e417f8146002c06880f300824c8c04a92310162062a068d28100150256005804101460014980891b2b3a4c8c0e888e30672187404a8e3520ca405482e903d20425bdc12a85f320e640cc3888562812b0014051800b01e60744251964f1b22142402083390c3a567448d88e304060254142809302ae4c8c980817f0316034426081ef221e0a8c8608033066a1ecc46d41ef814600141e581ef099a392cb7b90ce83df3a3cb7b91c081a3028c00291e5235642e48c191090a4e03444dc41d180160104991891b000a028c079930103a24194824906b202a20ac82e41d18016010404981572646567448d8005014603cc980817f0316068493c82f31cbe3a040dd8eb28343028c00291e523d646ac85c848f13d1062e051800522a6452c89a84cd211505fe9f3800a81e70104923817e8017028c00280f300163db40568eb682a34d041ea400b8016128c6ae8151015a0544079837f02a2002c47180f3000a028c72f82971d5a128cb7694bf248e3aec7528e8f115e463c2938e811c6a06143b082a1008a1ed45078d9108d5002e0a880f306fe590c0a880ad01e6054400580a3000a33a47598ead1c6a01140bf8e8f091e445c46688ed0dc63a942b685f33026170c725819d1d01002e05684c5014600147598ead00163a3c24791170a4e0c0446688d11c96216447388ff1d02062c0a18ea48317183c97e8749023219c475d400b81965c0c0058ea512ba397a0a8c0f302a2028c002821c822b011424c84d530560184ae6811482a3001405181511dd601140798e030dc63d6c0c584a32dda11ac6ae92471ee214247b18f4507ae124449e418b814600140a88eeb0dc63d6c260818b1e6e1eccb2180a301e600147018f69092a011468d8d1d1ec605fc2b685f31e8a10ec1ee81ef119a064c78088ed27c203040b885970a124f4c9c597bf0725062eb2180a301e600147018f69092a054477586e31eb6011468e8f6302fe3d14c09819d1e0105fe1b7818a82a3028c07980051c06086c05180f3000a380c0a88f3702fe128c6ae94bf248e3d8c7ad8f45098214440b483e682ff028c00281511e6e03cc701804b1ed212540d08f5b02d205fc26080a3000a2084b198f448343380c7b497031e8a05bcb228f6282df1254015811d1b1a149c46888d511ce215433883f700d10546079815109463574b7694bf248e1d8420f41518196028c002809b1ed205447ad816f02ff590c7b1416f8a22028c0028e031ed2125408e8d1b034210847808f7102ea0a840784151889e380cb81860f031a3d140e881cd020e04dc1cd81511ec615dc8c284d707a207ac28a817e82a30d6c30785bb1b1a4b64ba388d129e63dc4473812b8a120f92079c0a3000a083c3498151041e581405185031abe0e0c6c885092132129400280f302560e9410780f3000a028c6af9099094a0e0c28485031b2258140a8812b0c3a026c1d388e32dee0b141b5812f00fe5cdc0b743a7841e03cc00280a31abe426425283830a12140c6c8960502a204ac04d83b1069a04bc03f973703fe05be27784bb290d04ae30e8f631dd63cdc7938f5b025e0a3c1e5807f1ee24a34309884881e7054410796050146357c002816f074a00140519605041e05440b7812b2dee0e0c28490990c3a129401d809b06d604bc0c2807f00365cdc07984ef0976521c1f483f107b50dae82e903320e60a441e5412b82a2083cb0280a31abe12941d8812b069b028c002847682df0e0c28490990c3a12946af8f631dd63c9c7ad812f00361e7c1d88f152dee0a2c1e58f7082a3083c05180050d260e0c84c96050196) (ReplayFast.packedGroup 6 0x1e425294bf0a0602bc1809139225658ec0b3856d009e215caf88e7f050a081410c825880f312941944053891a014c03c821f06531b7c6af82f1036a032c04d80ed297e0202107c21f0dbe0bc40da96ed0196001404d8db923ba42646af83830a0600ec8e791a11b2e1f9c1ad84452fce03b404096391266475410790350c86364c3f88bfb19364e4440a8c9c843f001410f82d9ac5a476a10fc1a1098a087c3079639120a00146de82f1036a00ec6cb83830a12426430e8d5f0196026c07682d121fe083cbc289e722f1087e0d08d5f05e206d4065809b08fd01e6002821f00f20684091421f891a014ca5f80050016123410f87050e060b6210fc6a3098a00bc0658005015e44e4180951921320e0c873821f011a1d8c291817506d90c066af913a83a7115c0e9421f800a44ac840845f043d048e057914080a71234002805302460bd600280af1cce028c35180af098a183c00296ed1aba13b426a8ccd1d3a3a54742834708be023410f83791c81014e246805301eb001474996ed000a03d417a8e99000a1a8c74e8e9711c61c0c1a882971ca90bd600281238146068474d40f585ea059cb76802f0246028c0d08ebb078617d438688eb01ea220474094630ec2392a091c0051d321b7c32c82f51aba059c26196ed005e001412686a31d3a3954091836f08be3a1217acd5d000a3a5216ac0051d350b3638287011cd902de28884c3010615cc13188eb016e220443d886921b64ed435488ab082e0e8215ec7bf0f150aae018824c854f234447d9608853b05ac13c424d852e188c126808e852b15d40ea427d823a12441f68d8c84f30cac3be42738686011422b95832d2a0a9c31a863d0c5a1ef444e873f27ae5eea131c4c329dd0846270805d09ea50f44ad8fbf05ea122a021d4390c76011c1d582ab03b20844021832900b20b820d0c1d1034205fc6af826c834307440d086bd03d6046c136420da2d607bc107820c840b0a4414b90d483d7591c219417f89b21adc16a86f90df61764c1784eb09320cdc30c85c126090076077916b09b24d643d2938f18a60cdc00e849a81df13649ac89a90d6e0b54aa99755069605fc10293312eda4c140778653003a56320bfc4d90d6e0cdc0bf84990ed90746b21962d03420014b2381d1008207ac48d959d125e02c47498e551c5639dc74e84c1106a3a5210dc6bd17361bd48e541eb86c601040d080052272435489d959d01264494497829502ae44f4214826083a3591cb1680051bf210cc1fd41a1834202bc00281a103d61e4c0e841eb91c6136435b90e72132357c49782d683431e4c002809b034205242c641a1a2d613640ec879304f2098c84c83831abe34246838f1d1e9218f431684fd0436598c0f581a0829345ac47184d90f26011c35b97cb26c205243d484990cd2563427e81d284db02b4029426389b219fa12cc005015e44f210ec51908d5046e26c8d5f2eba046a10dd0990706357c497861d0a123d2c1e58f52841b1adc106420fa446077c9f9420d84fa4c1416283af075a4e1a0f7d16b0d6e11ac234801d206a0ea413e93052daa16220f5c4570dba1622091c5f50f5a15b426880850246225ca7641dd8d5655643f641d7816237e20e8c0ad1ccd072e3b280f683430a14302418b8846075a0c0c75d135505fe9ac82d50cc209b43fa4123865e048a0b7d0e7203e3cea091c91d07dd035e0028f1c81a306041d681228147001474c4079800a002a029c0050815002e057913e800b034405680d100a60dfc0b780d700a6002c03c82c3008a03440518005094a0e0c6af812f0a1201fc00d85ef04b202bc8a990df229602e4037416f80a601e4068931506fd035e029800b01a2028c0028a07015e39c2029d63302de014c03c800b058658cc37182f1036a05bcb21824f01a2028c0028ce91d663a3c75685651cbe3a9424785f30ada604ca0e8ebb1c96064c457817113e64a0c7408629057653d2029c07900160b0c37182f1036a590c06880a3000a24fc84c8383097618a4284805303a2035c2478ddf00ee47dc9eb80b904264642029c4a500f204bc03f825b00160b0cb7698352466014cb9b96430706364484c8629127e12ec37182f1036a0344051800502fe035c0c58dd70395062e00280a300f2002c16186e3094a5bb4b2183831b2260d40bf8527302606848638ddf0625035e2848da9236643d49eb80b9042645b203cc0d1015a0344005807901ae51f41bf4143a88a006447184a30a8251f426a9093090e121499a860b284e192c13181dc81af01e4068837f01ae028c068800507fa028c281838d01a1035e6af80a301a200141d28005014603440058a070a06357c25296ed0706364493280d702fe062c26181430699062e89a904921ea27248d940d7894a5bb49328d5f01460344002860f015e45648a9841104c101e600580790c5e1504251858f0d8101e60b7800b2c66590c06880a3000a035c71a8ead1d1e3acc293848f2af60c044668e4b11da062c03c8ea48317397c71a860f0d9a05dc2be96411d020ef40f587d12c16059419a8ebb078228ca06bc00b2c660bc40da964301a2028c002893f213212941c1803b09761874a5f850904460dd46cb84ff01ae07440c5848f20d601dc8fb84cd0172431c741919083a346ac24791ea81af129401d82f1036a002ca5f83830446365cb2180a32dda)) (q (ReplayFast.packedGroup 6 0x48e08780130082068400293232b3a024c938963302ae0a148d1909b22c61c042b987b302424f9c19380b10245043e009810f24f20014009891b0cb2162c21c8e9901624f9c89f410f8562004a06bc2ad00250276321856d09821a8c38087b31cf60c8447588cd12561674462847a80ab15b49e2404b91d624748ca852b07ad008e4c092b912fd004e00580050026008c7a88f4f0d461304042804b1bf212946af807d21323d2c79d861d2c7624748ca96ed1ea5012e002800b00263d3c26080231ea202140258f4b0ada015427984a309323d34b1b8f3a80ab00140058f4b1ea2134c35185f10c263d4c38187e700aa3d340928f3b00c20654292864111750156002800b1e963d447a987e709a602149238f3b064223e449585d1013a092a025cd5d0c16135c025800b000a004c0118f511e9e1a8c2608085091a128c24c8f4d1e761c04c0a8e7f081e0b1c16485730fca3c7477b8a0d021d008e005800503a23d3a009c0132c5a001400580230b19004e002800b00463c740eb86b1000a002c02a8f4b1a12341c009909880ab002c00280231e3a05bc02a865901ae16ec1578145046a3d4c0588df921ce00ec84c84a51e7624ccad0416f800a002c0118f1d0d1e075a06bc0230016001478e80050016035c7a9849d03ad035e2b68055001600143f385f501ae0b243858f2d0f6220944b7896d11da237446f80b11e221bbc6fc8ef70962222c2cb93091dc1035e011800b01ad051635882af2be9015600580051ea1008e011800b000a3d442c5817f0865008e3c594590eba0a9435897c50dbe162c00580052c8607947a5816f00460b1c0f6874b1161008e2b6800500163d4c2fa8d0909a6162c0a282810046077c40e8ef7048e5bc479d819300aa19e20b7c00b000a012c027816f1bf10516002800b1ea60e743d087dd075a3bdc0cc8f11103a051447c41e5ac860a943c594590eba5bb40f2869729b1092e351824a813f05d404f423183321f1c3a6421d8e0e1a1a029c1730f221c62005c00b2c86014a078c045043a0baa02ad5eb00f1002e02a82f1036a002c00280f12c5a41546de806b21fe00c412d91db052e08c212dc00500aa03c4b168dbd05e206d40f842319b7a0e0c25293150a120c4c27991c9216217c441b40f181e20154002976f0ea608c425296ed0dbe4264ae18d5f0ee636c46df8db52b42366a118d76f21320e0c290820b025e129403f825b2dda1e2400d97372466357c98a80370dbe0bc40da8d9725f207c46c990350fbe519c3f8815701fe476488091dd098a0aaa078c05509a6002c00280f1203600ec36f90990bca410430e84a51a9e0bc40da8d5f03e25bb482790530102415c3f384c50d460a5c38196390d8e414448e86432d1903c602a82f1036a026c21340c7871e5854b2a94a0815f0014063405580aa0014057830080ab002c00285bb015e40a4252909907064c5430e91390ada439c09792332256364408b807f00aa0894b16914101e244fca3e96ed227a13cc16c826081e30014b1691410986002c8148d67036a021473d891d232a0964130808d0c264bb44ac40c7a0aa068482940ad8aea08c204fca21075a1f2406384092682509203cc56d2b61014e0058005015a38ac74a805305aa3a4c2b684c3010a09b403c8e992c663a1473d891d10ae23ac04f8e770282034c72a88e31d2d027e6668ccb030a067415087b501e20f0c74e407984da00140568ccd1996002c7158e9500a60b0c0368079000a0b54749856d1996002c71584d31cee05aca2c82a50f161d7417a8e410882066404f8e5510ae050217ac0c102e20edc07887dc85ab00146668ccb001638ac97192e73052187424683271d2e02bc73382d5012a3a6216ad5d7119a247c027800b000a38ac04284c5302a39fc21b82c70aea0a1414c8e412e9e39da029c0ad00a5081602293d3305613e4a5c40a385861504ac497ce80a70bd405182d5000a09b490f8d87084a014ca8a82bb04090bd60d082d485b31c1c32195a12aba581c55e809d1725096626186a3053248f2125c7030ddd06de16881b6801702b40054007866a001a10fd14f2c6244ba10cca2f0545083e2b990aa824b1a8c380867c824712648954011847e08f486a400b8022129400540d583260352005c12300160044b1680cb000a5bb487384f30c1e02bc0da947d024a42641c186372b86088c10781f1060208ac130420f81960044279860f000a002c057947d0706088c0da81f122790496005801109de12ec36c80cb2c5a3574b7684f30c1e02bc1079265140e0e0c01d837309fe049407f82a504c104960e3807f024a0e442f7420f8fe21cd41b9412380160044b1680051b7636f409181f1894a5bb484c863700760e0c503947d054a365c43f94bf04960824a0b4053ac863a5474d921d2c8e24bc72a8e93115e3a72008c00b000a1ac413682a52c86504c4f8811f03d658cc3c58e9501b23a5c0f896511d0a014c74d4007802214ac0034205800a39da07ac6af2be501e6b198e852c863a543a582bb089e3a5cb7e878b1d3603640f88053887e568474e400b80a6068400580051d36129410f812280a7002c00282d90145002e00280531d321294107800a80a7014c0028079015e399c07a84a3064e3a5c02781af302a2334163885911fe5ba404640f585ea03d203cc6a3098a1b7c0178005010a) (q (ReplayFast.packedGroup 6 0xdb60028ffa86d700147d84367800a3f5a1adc0051fb90d360029002869700147034343800a3f8a19bc0051ffd0cbe0028e18865700148004329800a3b02180c0051f550bee0028fa885ef00147d642f5800a3e7a175c0051f450b660028fe485ab001480242c9800a3ff2140c0051c3d09ee0028e1284db00147d2425b800a34aa129c0051a45091e0028fe8848700146574231800a34e2108c0051a91083e0028d3c83db001469a41e3800a35320efc0051a6d075e0028cee83a3001469f41ad800a351a0d5c0051a6506a60028cac834306844d18b630aae2d5a0d0c1a11342152c5ad41a18a7e14f44d2419b8e12076a0ccc8ff10ae232c42f8931124a00bc0b28299098a123c04186a30dda132c32186250e0239ecb17947b08ea0284375879509ee187c310841b27c90536998814d2eda06b20cac083098205fc04740ab85d21adc26485270be6139c2b688cb11ba068c2e681930fca02ac37f8049279105fe2648527098217cc2b6885710ba2374b1d88f10346173435286a727f20f0c2ce841d0892547a089c113032a05fc4a641958ab2156c4eb417f82aa05bc3058d90824727643fe89d6822705540b78d910b764b0c0898c31135e2a941c3855d129a1774091841d02fe1d0439287630ebe309440b8c330fd6259c4a4840d0f0230ac32c92bf0ce505fe6c885db0bae4b0c1b38d9109f61ddc38a416f83561a74609410b8a6a042c2978d9106be1c9c3c68155937605546188557135d05562a9855513ad048e6508c350abe276a087c8bd18dd03ae002947d1fe901ae002815480bb0014a3e8fd6802752fc005c005001601440098fb509b613bc25080051f6a55b436f96bf263e5b4c89691392786136c0fe947504c203ac8a287c126a9004e00280510ed2004c02e403984a600e415b831d264a01ac95b878a80270014a5486df0a063f4c009848f01d1004e00294a9094a004c7f686bd11c60206b88808081d300147e99099094a0e0c36f86590c86570c07486090a523faa074c0050cb23fcc06bd25912010176c198051800a0144abe8e1480a3001470a908d000a0144743860b1d3e002c73487690a4e385426d87c100ba3a8c08886df0e361954321870118cd0176002800b1cd2385402e802128910176002800b1cd248d470a4051800a385400593bf1cd1002e00280511c2a002c4c88e86801700140288e9300ba3a8c70a80d700924854a7182c71d3e1a640058ea081af001423980511d26017475187050d46385426d8ccf19a21b7c0058ea10486190c0d780fb11a60b1c17d82f7108648540d480a90d120064010805b1d3e20bc972877b0caa149c5f584591d4d002e028800a813723e4495979b2b36092a02ec05100ba590c74f405d800a014470a84db0d6212fc2b5805d1d0e132c0fe8ea70fce026c02480d7091a3a4c06ec5f701b7149cbda945a81af001402892451c29026e00280511c2a136c052800500a2385436f84db03fa16ec45e8ea70fce0174743870b1d2652ac459405d800a014470a86df00ba491caa88211294d0146342800500a23fbc00286df1fbe51f47f687092132281c2818d5f0c3a3e8c7e98feb0472076a028c0050d461c1404d84a900a255b469b8d391d960a4426296f71fbe3fcc01d8383213203746af82070ec618743138fd31fd61b1c48e88dd22ee5e6c7c8819313e60ecc13d4051811200d402880568137001436f86851a6e3fb47ef8383094a426406e8d5f2b863f4c40d8fea811b195c8c6819a8027001401d86851fde51147f6400b800a423470a4005800a4a04046400581ae0684009800b000a026c02b91c881af023415880130016001404d91c72c8e015c8ed40b18e165d92046c0130016001404d80571ea2361c00580050026183c7a440859d52190c744404f8d461c04207403fa882567c0c14013807e004c002891b009e0104a0082ad11c6128c9919053030643f46ae964f215e0cd401991cf0a1208c2027c013007e013c00280538562475201fc04f002600140d0803f23ae02142b9856d2162014c8e8408580260684002808527ce4502042c1a1000a02140588e9a810b004c0d0858b000a56ec9ca96f709520a140ab818923be086c3888120807f004c156803f01ae023405884d30982013c009858b000a021473b91752b76439cb7b828522c6086c074408d807e004c02780050ae615b4058808c81af00fc009804f000a02c406b85730ada023604697d900a63a5206bd7ef123a02c400984c1000a021473d80d70a124fec09640d787063a14057c0412b1902368568e4103c642aa01fc6a309a6004c48d84c1009e001404280af007e02343d980db24d601dc80d924702d243b4b21845f21f215b4b9a850901ad036e93c90d4807f036c01f90d4815f004c00280af055a0232057c1e10d46134c009891b09821af4027858b000a02141dd87b3015e043c284928b24fe080c09d815702465cd42b9856d215a145c855412388be25d419a9051248e4102087c013009e0014b2784a327ce44f206bc4a32c9d02be2b88012809f043c0918013015e013c2468d5d0d4613040028085008249c42369323050a1874b17891d1cf658ec10740af8026246c0d086bd000a02bc156917927ce49e48a081bb21fd013e009804f098200140d79815119a0b2448f816f0f66035c046416f8e021a8c364828524e1) (ReplayFast.packedGroup 6 0x17e41c7433f8ec20e1a198c0b3070d0bce010838908ba09ac9ab83f129210ae677f8f611c023dbc7b68f430d363d3a15bcf5f1e9a1a6c7a042b59a3e34446818d15024a32aa12dc3011cf60bd212ac61d21320692112c48706ce253c17a4217ae06121a06dc4c901b505e62e781f50e721c947df958502f2148a0ebc42f093d058ea8187f9085e02a2091c12900ce048c4ed4129965a2ca43fe8b2a8243002c75241038ca604a2057c91b07a100f62b8803d015e040c15693e700dd040e01a87b30ae6130400986a3123649c414280b702061b2436587010c3a590c19783db2b0a0d0c1c285090be60cfa081c03502c61ecc0208573010e130448e89231cf623c42cf85092b1a4f9c1b540b7a4e20a1402084a30672593c30e85092eae02da057d3e708ed00f601a858b00261b7c01e80af08ca1124222891b055a11fcbf7891d119658c40818458815f00f40908035002602bc19782ad083a06ec93c840c815f00d40ae8573010e075c05782ad072502be01a84c12fde04b448e85091cf602bc1b341d7806a057448d8573010e13042c586df2c6e0ab40eb812d0a121444020958d084d075e12d81030735048601e891b006a15cc04384c100260d2c1ed96372c6610ca01ec705006a49e4156803d0516075c3d98121042e15cc0b18056842f246c24d4121806a49e41568705007a075cbf78921112621d4009812108ca010411b873083af0a2c38280350026107411b804109460ce430e801503ad048601a815d0ae60a2c38287b300af128c090403d888e10440b185730946185201ac08900ad004e044801304aa015c01e95bb056a1af42c584388027567c25292750c3a593c284939502ae56ec14280650d4600d4009806f09821ecc365892311e2167c10b85730ada17c423b82b9070d00d693c808900ae1c1425292750c3a56ec142829b124623c401a42198e021c0c1954035a72a055cadd8285006a1af404482ad1236357498097d905e6015cb7b82190f6604842b9856d0885075e26086a308220a2c9918d5d053611fc50182a281030adcbc183ef03ae10ec11284090a8e133401c83bf098202041de856d0a4e011c47184050e02190ca3d88cd0642260c4bd861909010ade1f782250812075c21d84cb00720efc2a384cd07f617e415b83bd0ada149c3f381f70b9a0ff446e84a500950ade04088e309ae0fec01c83bf044a102438182b683af0204112833103ae011cac6849926f618b447184dd06dd0cc64718060865323744b642258102238c20284d900720efc11283f70e1e24bc15bc3ef080a0fec3bd8547099a17e401c83bf0f5a020407080df0c7a0c4206fca0b1902327c036d5312ae900e601c84091026020201cc0810072011c31d832880730204198803901020adc31d80de807310141a0848d0dbe075c1f6808100720ff415b83ef0be20fcc023806d287218ec21d97bd0a2e1424b18811d11a2235447388550ad21b9c11989688683512c04043298dbe0f7c04042e38a5e14d4393835f0f1d08963c98081810213342a59647081102062a5840909b258cc21d83ef2c860ef429384c90be615b404083f72c5a0ff41718d8c810358cc21d83ef010210142479643077a149c194823906820e0c25292e1007636445789529044a3054608866318250d060408405065208e4178854b0812590c1de83ef2c6610ec1fe82671b1a233448f892f07f60d04229454bac6610ec1f78081080a123cb2183bd0a4e0ca436f80570c860d5c2f9856d07fa542c11e81f7077e0fec309856507ee099c2a4c7091631020625191250812015c2c5854907fa51f42a5808107ed152e2a483fd28fa0efc25192e10c3a58ccb2183831b220ef4892840900ae15b421d83ef0a4e132422f832905161c144bd97508a93590c1de91250812015c2b684a32c6610ec1f781f72dda0fea229c453077d151eb23854686830fbc20283fb0b260d022a3c58b00ae102205bc4c12706165a002c005016d069600281a48a870014423453b800a1d6a298c0050ee914b60028580819f001406741e9800a07a2295c0051a6114a60028d428a3f00146a24517800a3af2289c0051a7514360028f8e8a17001470d44fb800a387227cc0051fdd13de0028d26816b001405a44f5800a3f62275c0051f75138e0028fb489c3001470644d3800a3eca268c0051a5113360028eca896f00147c244b3800a3e02256c0051ef512860028f7c893700147b9448b800a3dd2243c0051fb512160028fcc88ff00147c5447b800a3e6223bc0051f1111960028e0888b300147c64449800a3482223c0051f0d11160028f94888700147c94441800a3ee221fc0051a8110ee0028ec6886700147bb4429800a3842213c0051fa1108e0028fd2884300147cd441f800a385220ec0051c1d106e0028cb0882f00146594411800a3e72206c0051c15102e0028fa0881300147694405800a3b3a1fec0051bd50fee0028ed487ef001476143ef800a3b221f6c00519e10fae0028f9687d300147ef43e7800a3fb21f1c0051fe50f6e0028f7e87a300147c143c1800a3de21dfc0051da10ef60028ecc876700147fc43b1800a3ef21d7c005200d0e9e0028fe6874b00147f843a1800a3f0a1cdc0051f810e4e0028fc8871f00147f0438d800a3f521c3c0051f6d0e160028ff486ff001470b4379800a3faa1b9c0051fed))))) (q (q (q (ReplayFast.packedGroup 6 0x4e009944105a9031e063803d09f5038eb498df0818f0ac428540a78e0225aa051c45f099252d201cd28b270d001605181fd1322590c0029137020611347df9551003200e2002c005014607f426d9643306e264475680c7068a39ac7228ea91d5e3ab438380851d2a1dec744848f056237f41cc925304ce39642b582390d12245c48a8883119606bc02480a5014e064cb699407164e60d471740c7800a028c0fe84db2c8660dc7548eaf0e0e26440428e951d12123c6698cd5056237f4aa8819f0fc601240548e9f035e0b1c26188cd01f6216435087ed28b2010c3a281c11cd6396433a896281470014b21837e800b16ec00280c7014612e426c84d509f610a4071841f0c1e05dcb2094f304f651c495c8d910a4e555414040e3818e09ec06383f30986028c26a842909b213ec25d80e30696059c8c78511050a51cca09832e81c7031c05184d50852149c1a084d909f612e4263800505864f841978193054e51ea051c0c707e6105c12180050b76494c25e856b0afa1614a5c841f0986038c92580a30daa0a1413d832f0f5604248c785f324920d2c2468499040a10a46c885090a4e165c62e8c5911de19bc17f40e3818e0014929857d082e090ca5c84bd01c60d2c20f83f304f610548c740e389f60fcc2be841f098612f420b82430b760b0c1278115040a0cbc13d84290a1251cc0b582150839031e26d925303fa136cc1b89910b7600140cf83f90fc6554400c803900b6195406380a903ae12f42c293d1017e11c434f8ccb036a104c66b40c799b233b46648ce9199a1c1c4b540bf897a136c0cf80a90fc649141dc8463105a09c436b40398d5644dc11494f50b0a11c41ba823b105900162dd8039017e0c7405f803909b62644c1b81fd000a102409087b50986031cabe85f101c6039475a8e911d7651cca3d8509119a50e442c81411cc103962b687b10e6e22bc47988eb11de23dc46e88e101ca397c7598e8f025650e2072c4cf0fce173429394531d15038e6668ccb1d3a22bc0218e54818f39dc73e8e75001a10bc74040bf889a00e600285bb0562090c20b83f308ca107405f803901c6107c30780f5305e128c2a088e3058618bc0a180c70d5e103413d834b0dae0f342148d9112820cd43e180e5106503d6071841f0c1e1194002841d07e602fc01c84e10aea03d416ec7cb0c1e5bb427884b92242118c51340f584f60cbc14084350bee1dec38980f509f6133c3f3882712da232c46e947b0b9a10a4292806081eb164c64040e387e6001420e8465017e00e427080e309f609ec89285f3065e24bc14087b10e6e10d43bd871308f223ca071c3f3000a107423280bf007213841468399081a22bc140861301c60cbc13387090472101458c40e387e60b0c13d918f069500e6b19827b085200e420f80f509f6038ca21832e81eb0fcc90e892f081a22bc14040e38be60fcc26184c908be15d4041947b0f06233201cc3f3082e16ec30796472a46163c3c384bb081a0a4c44482a5050208d49e88152800b00e40da800501c6138420b841f01ea1992071c4db306e2644071844d0015038e071844d1cd1001601c85bb0b16001416e84db306e26440718e71063b0ff489b40e38b76136c3e081fd01c60aec227853b063a13bc75d88bd1d663a3c93785270ef62fb4636880d18e50b7627084fb2c6618fc15d892f05ba492c35587f529ca07ea002c56d00720eec26783f709c20fcc23282bb0106130c3da963304f610a42f9845f0a6e0014466834b28f60b0c19743f78072136c0fe83fb306e0fdc73382611cda10be2f983f18fce0fc21fdc9911cca0fde169874a80730fdc1fd8411024200e426d92528823183c963403987ee119413d82b1007213ec2dd84c30f6a104420688e328720dbc197850928e610a2208c27b0be60ac401c84c30b7600c41448963106e463c42e8509069623c415781450a820614c1a9675046a0a0450d87fd142d0fee2088417097a0fdc2dd83fb0b163efc217854105860ee2217c4b904f613ec2dd832f0e1213bc24c85010852193c4b54411897a12e41fb85bb03fa22f4922844d2c66128c7df87c127a2193c20884131d3a3a6cad08e848827104c75d8e8f0e261782209c70912d64edc74844118b763acc75a8e8b1d2e1c2c3f3810e88130ac470181fd056238146fc85f70fce4914b1984a31bee0fc46ff43f787ee104a202c5f304f50fde26c86ab2ab216ec1fb83fb089a0ff67df810287f7090c20f87d70c990fde2dd858b1f7e040c191c6ab1b0e24bcb1981090645040e0fe92ff224a58cc081410f8a4e043a1f9c2b107f90fc626785270c8651ec46988d1126223ec2e685d3096a064ca6f86f286231fec3d6870d0ef61e2418843ef89b6214a1dfc56d098239ec02543bda62e0d061a084db09b20ef42f983bf07de079412343ef89b6091c26982b1010202cc24e827a87db0ac40598080877f0d0426d84d909aa0ef42f983be87bf0ffc13d43bf874e091c2b696ed077e020404184c3094a128c1a182d9084e58dc13d43bf807a0b621dec4d509b2136c26b834109760db41c683b30712020404184c32dda0ef41b984a509460dfc1c280292c6e542c46c857304da0a8cacb8442877b136c26b834106da0ef426c81e4877b136c26b84d907660d041b683870712020424e80b306fd0e26158803d06e50d0626b85f509b6) (ReplayFast.packedGroup 6 0x496c0708bb5164a32340f38e5881df032426d84f102224914bf59643211a26443e080d307de1954053926f24ba4b2a053c0a71d0a3a44747830f1d15029e0538e9b1d760bf475940a781de3ad40538e9c81df56843f38703021e3a5a069c4db09e2264417881b502224914bf582df25f6172c0548019072a178c57a8470819303bc1de841f01a624bc064842909aa09fa064c0ef0be20324197803301021314041964306fe13ec095840d034a0a5c21b891d09e6232c73d848d0b7a11d2095c4fb01920cbcb21837f04f61a64163974d2a4503be09580ef083e1ecc20e82a101a611443d580c92c860074309883d02aa2102077c14b02561eac06980c9065e00cc04084c50106590c1bf860d01de13ec35184cf0e0225f4453892502b6107414c843716d20a7c12a415b8192590c06980ef0c1a114415096b3107a0556afc8676829704ac3d580d32c860dfc2b68575083e119430696408257034c064832f2c860dfc0198081025612d42b5856d0aea45ac20f846509f618343a4817d0e0210741a58299005e5c32095c0330102105c095814b083e05ac3da8167083a06741a5414b81a60324197803301021314041964306fe183407784fb0d46133c3808c8312fa1f3c453841d124a0a64364412b81a60324197803301021314041964306fe090c20b812b083e183407784fb0d46133c38082ab1906299c4be840d0b5e53fc453412b8066020426280832c860dfc2ce88eb0256002401896af0a5a1032095c033010213142ce88eb0192020cb218279083a0074b19823881a709ec140964306fe034c20f85f50f5a15b4064832f0066020426280050ef604ac47987370b3a10743b087b482570a04b21837f01a6107c2fa87ad01920cbc38688f710461f941a7810881a70a04064832f0e1a590c1bf96470c1e13ec09a827a8193128c06494bf083d033e8c7827a819300cc04080832c860dfc2519247243e5bb421484fb077e0a02063c311192e1d5464a40b789b60b7c05495d32c861d1c497843102561bea04ec4db097d024e0b78d9102a9017e22684e0806700cc02f80c7056239ba02fc05f240e4a0404e81210982010404981570d7a00cc73886a32c8639ac2b6888712361ecc7128e6701e602dc2888e6528e639b2063d20700bd0276394805f806613841b180c680670ac493c805f00661ca4206405f9236590c01980c72b5649e41568e5d1caa388c72f8e591c7239442ba815b04ae4a0402840579d263a6404e8e7680674a04019805f00ae0ab420e40578562015c156818280af590cad5966d09b6246c0f0828b055a389c71e82a302ba4c7400687110f5a14cc02b8a1880bf00cc1568e7880670eec019841f305a0482019c3bb1236590c15880cf00663aac719982d1d6e07f475c805f0bea1f9c38588b512de2092019d643019e56acb3682870776246c26087b3006638bc710982d010e38d426794f708be032471440338f661304b2195ab2cda05a40198729013a1444100812d1c95033e48d96430562142c063837f0696130449788350501027613d814b1cce096c6fc816b01060eec26084db245e4efc16980491d0a02a40c9908d019e60b474d86a301a6132c48e93c1013a39040d88e948297096c6fc83bb04f6136c125814b097d0996a1b897084b70eec13d825b11e624941328e672fde60b474d4265a40e09ea12dc27b09b64c5c13d87972b563902125c4c10d4209ec041824b006239544718e970e1e0cec48e89911d0a590cb1d8e94849705ac3d9828f0d42028438286b71d35052e13d84bd0496096c0a5936a84b7096c125ce77000a3a6413d82c705d23a6cbf7891d11be590c74a824b03fa3a7212dc6fd04f508ee11e823f21a508e62148e7b09f5085625983eb09ea0b64244934f0dcd081604188eb11ea096c430963e835315cc132419191fe217c44a830d081a2494262841b0352066491384290c3a12649bd4177816613aa0a1d5631cde51e43ea410985020dfc3f384fa81cb09841d887e7070d01a62618910805700ac83380e51d5e474c08e836d021209840bb91f90286444426d8991236a4ebc8ff926702560b7c034410982123d940bb91f902864444015906705620ab494091fd001a06ec8f34177a11a0db20a1c14324f23d920a1c0e51d5e0c0c1b68ddb026100ae1b6802b0d0a3aba034c4310df500ae034817723ce00ac1b684db236a050c8fe891b1eca12fc2b584c50106376c0598261038204448468fbf23f2194cb1b93a723fd05de0a191fd00d246d4c1491f902ee4444a85964723fd05de48d8f6523a6050c8fe982923f24b8c30e806906da136c3e084c5236a01346ed8dd927720644316857b001a47fc14c83a282870db40a1834504c1050e48d8f65021303940598eae81cb1a141b6406993220db2015c1090d420394130937106da474c8da8491009a117c0a195ab123603d4833857300560474244887110ee21ec42884cb00d247fc11f912523f1050e26084c323fa0ac47b2410986da020c0438f652b56430a072d1d3236a12441b6908d23f204ac8ff86b123fa542c88880e524d63d92072c04d0d42020c2618109097602cc130908d23f204ac07296370c861c042b980fb13f603d2095c4bb02220bb416f86b50d661fd432986f68213091c1ad8d7b06d903d685990a71af6430a072c4c30106477c8ff8d7b2381)) (q (ReplayFast.packedGroup 6 0x128c231948b01a31954b69805b242902f604886a1096a590c08784730136364428e812b0b16016405b850905221a8c35386a509f63ab46738ce31d3638d426d809d0a4e00bc0b483d50b46169c2d2885710b621740808e4b14b629844408875017a57ec9d185f706fa0ed2048c09b0a3a043c0958059016e001404880d11d6e13ec71a829102d2215c8bb87e31c950346087815509460244264809b0a2a146c22f812b01060014068850b19ba338474c8eb109b651ec4669341002e22a2068c1550946024404d85150a361474087845f025601641488151082e090c13d834b065e04cc34c819108ca0b1c20e857d268203420a8c05902560a440aa80910136145428d851d021e117c26d817519963334715813302a239020bac4db0256016414884a30122026c28a851b0a3a043c041817502d232d465b8e3128f623349a08017064105d625180910136145428d810f0256020c42b88cb1cf651ec2b58cd919ae4d0404e41698256026c3f184828123026c28a851b0a3a043c095808300b202dcb21800506fe3aac6698cd51d5a38bc26d829126820f5425f84830ad602420adc005248a142a0aad4bf0135043e0aa810f08510556b81809a825700cc040810f889a026a077c4c100060024b57409b806602dc0878e032c8637f426781210ada01640028e010e0a1a8c26080810a1237e42f981f91bea026c6f680ef1bde05d409e40efac8600cc6fe85f30ada001470084c10102021c0ae8599014623ac0778df6813700cc0408df909b6380cb218dfd000a38040a589911bde37dc043832101362334702947b04de37fa087c0b70242590c00280830986043c09587b502d6017c0a5841704860dfc13d841d0ada05ec177832f022a10a4a3d88cd0642142a0a5c82d03820eb4662405f82421ed40ab805f0cea04f6aa8819f003e5792095c10f016e048426180590a12590c002812b1d563a649fc88eb11ea232c43089631cba238c1b78eb128f63a32095c0590522043c35180b70242130c04185090256023c42b885d11e204f42b6963b27f21664193939704f504f614884c3011e217c49887050d4602843d688572a32020cb21837f05463abc26d826f13223aa4744824d0dda39ec72c82c72d0e59b2095c0590522043c05b81210986020cb218001001200c4017812b06fe33547178e591d2a07044c888e32cda3a24754848f1cfd04ae35180590a1215b4267812d296a531473b8e552db638aa087c0b70242130c02c85092c86001475b84fb1d5a0a440878e9b27f223ac47a88cb10c2264404789631d1e000472f945b11c6123c759410f89f633a40198e030242059c0a587b480bf00cc04081670695016605b85092c8601240028e6b1cde39c435184cf00be0484095804909c2136c03880331be6330c0878157044e05ac060804500de55440cf8e8300b20dec253410fac860124735856d006637cc0028e6f098a020c08784e08257590c0248e6b0ada133c0028e6f0d4600cc6f984c5010613843da810f9cce17cc9fc80a311d63994077c8dd0932578202fc04900bd038e0cc806e816f590c02480b700e213846618fc706be509c73380051cde39ac892892f24b239b44c882610e1a1dec17c8e64816f24bcb2180b705da139c06fc49f119102de26c80b72a46107a05bc4d9016e0014285964306fe034c284892f05021c441e591250c3a001428582810f5a590c1bf827b0be6496419781a50ef6037a069c049000a0a14069850b1cde4c341448e5c81a70a140248291052e13849868e4e816f00cc6fc84610066001470080d31bf60124b218dfd010214241eb80b711d6187417480ab1bee137c24c937b0419034e019808109b632a46558395006655f404040b7806601246f996431bfa001470083cb06ba00cc0248df32c8637f40028e0101020e7c0714079a41e0902024c00500f2142c024908d1d610126002807900923a8cb22800500f2142c0248ea3016e034c75b8e8d2fd63ae426d8eab1d3217dc1f84049800a01e402496431d550126002807901de3adc00280790a16136c16f80a903264bec02495d31d1a487c278848d0be23a6428781a281df001403c80b71d1a117c267856d00663804261850b0106032435088a9119a51ec74c40c989b648bc01082d301520274bc2968e816f001403c93bf0a1501e606493bf019203bc03c85e7024101e60958079027a02dc087815519ce338c7478531052e00c40ca8e9a821f01e408780c90066069c70140b7806602dc70181558192043c0d340b781920bc40da87b502ce02dc674814b838238d209ec0790192136c1698793053e04f46748316825701e406496430bce3ab203cc10f019203bc26d81112c861b7c005865500f23aa404287010296031e74a8ea9000a3abc3d6877b018d01e608780c909b6044436f86552c86001401980791bfe37dc16787c112d637e203cc12b1d0a032426d93db01de002c2f9810f02563a2c38084cf0326052c74887ad0fce1dec03c83291045052e0fe80c88257020c077800b0ada1304351810f0192136c19088f90256052c2468e970be6068ca4f80e682974914064412b810603bc005856d09820c8449588cd01921bb41639215009256040d7410fa11a0322077c0c92c86136cbf59245022203bc74a8eaf211a26440698ea91d123ab432a870d0ef6190c64a893b24de) (q (ReplayFast.packedGroup 6 0x14427d84cf02120a040198081000a142c02484e10522020c2628057001e107c2b687ad004653da007c0572c8600041bf805109f6133c002850b0d460424007841d009213841408711006602041488083098a01641288981031a53e202bd64300020dfc02b828080a30004140964306fe014402bc5f704f501460008281224a0cbc8b580050a160124270871100660204148964306fe01640288057069609ec8c7877b083e15e402f852f19ea10a202fc49908fa3074623854d0aaa09744e5405780a200041409125065e45acb21837f00b260ac214850104f660d4bd2405180020a04892916b0ad61adc0198081000a142c02484e105220164b21860f083e1eb41a4834b09b20142007c0050002142c02484e105021c440198081052201641dd84350f5e003c35184fb00ae0cbc010982f11c60d2c2f882c502ca07ca02bc65900020a0400780050a161ebc02484e10e2200cc040829100b2015c1a588ff10be2494362861d1416095202bc001000a142c35184fb0cb21364350964300b20146c1582d727a5003e00280010a161ebc02484e1086a1c44019808105221314b21837f0d92248c474800f065e09ec2fb846e801f0004b21837f00660204002850b098a1ebc02484e105221c44364892311e21cdc20f835530520d2a001c00100660204002850b2c860dfc02484e10522033a000c059006600040078ded00060086251804508d5003e0078157006611340008dfb00a2057409e8dee800700cc02480011be600147008dff0e1e11346fd96431bfa01646fc80210006099c0c58e0305d207bc8b584990a0237dc02ac527162100860078157006611340008dfb195232ac02880592c860124b4981d908ae09cc0238b3706de37b4417815d020a37ba007c033000a0004700844d1bf6130402496431bfa01440108e031bf2003c4718dff00aa0dbc6f689ed1bed003e01980051c0213040248df32c8637f402c8df10516000c251846908d61874022829b1bda139449140038066001470080491be637c414596431bfa133c382856d1bfe062c311801505365d44490800f00065332013c70f162100861748033089a00046fd96431bfa15b426d967f262602a46fb80211bf2064c0cf94570be6068c6f7839d2d4a23e2000c057098a020c028844d00b2590c024809102420214163805f0522026c0008ead19ce338c01380791d1e3a6c0bf918f12c638d472f8055830a09ca013d6431d5a0a4402c84a308d6011471a918f1d35000614884c500b20004251846908d6187401394ad0535000638286a305220b1c262808300b2590c03c80ab00aa282c30e829b123a249c43095f1000203bc0534055ac86394c72c807708be1324321805481571a8c26280832c86258c15588571d1658ec754409b889a02dc090407980f2566202fc4c500b20124738809b1cda02ac72782970556188c122805f30563992055c0492c8639ac02c80472b1a399c34c8e6481370124b218e6b02420164a7084a31c9e11ac14b80451c4a463c733408580b20214251982508d5021602c8085304a11c2042c44d0122015c26d80592c86026c04e86bb1322485405481632b86007ca55850701564c7404240a782023a52042c1212c8601240538e6b1d5a021438280c681571dc43ab878f06b24d0204dc44d00a2590c00284bd2b5e0ea481a8589075a4daa048c4db00b2590c174967f2626449497f8019004224bc2389277057d015e0028e99000a590c75580571d6e034c2268ea3231e38cc02896931cba00c417486b70986338466e805922d64f4cc1580451d1a11ac05584a310ae0ea481a808f0b12030c0ab83ad0299015e00296431d560124737805100b2015c9e9982b008a18747468e9908d6128c758870903b608ccb4a814280af001471986df089a017c75184c32c863aac0248e6f00b2015c1448e5d11c6011c758958d1d1a27b474c4057800a38cc2268ea32c863aac8c78e9880a31134b2180050136014405e8091021e3aac0c180cd00ae38ca066d643000a3aac0248e6f0dbe01649e9982b008a18747468e9908d6149c2f984a3019a3ac4384947b0c86076c466814311da076439b882f1d72184c62d410f8122020c02880592c860124087806f2e2a0a8c267812727a660ac30e8e7508be5d42093d6430546024400280571c4d043e048805100920014087812702561c147128057a31e015a095c7b30d46130ca8c86c901de2472093d643009239ac71787051f5d043e048805109860164b218049000a4f4cc1580450c3a015c2358259094624741669519000203bc080cea907463a2205ec0512c86012400280331c0232ac6fe8df31bea5fbc49188f100ae049c2f98ded0f2e07046f740b78f6a05ac0a5805e813701240028033016e026c75b40b7889a0164b218033305a04847568e811c0615b405b846b004e4e5c14e40b78066380c0b580491ce20a3cb218ead0ada338c673848d09323a3c74d81950be600044a8409b85d2136c1324091809200144f187b71cdd016604d810f08e604ac02c80b72c86001428e851b0a2a364404884ab095e12c4262850b19ba33847558eb71d3238cc26d815b0a4e128c758870928f6190c46688d32682220c498809d07aa1bac2d185a71c92040452d85c5280d024604d851b021e11cc05b800501221a8405e850b19ba338404e815b270a) (ReplayFast.packedGroup 6 0xcfc2214059804602040038049002a00142618001005201e446c82ab02c20144b21805880f30054030406389460d0a030d64306da0e041c24059836a083c1b68443070e0a8404f4051ac860a8a00ac0230102000405980050ada001c35180230102130c0008083002a134c0ea963306d5012e284883708ed0056261808300a2012c205829700b201841a18623047a005421b40618986020c25180852dda091a02cc7030e02091c1c08342809715b435184c30106075402587030e0201e4b1983668097020c351856d098607542f98051099e018c3f3808500b21264030888d009502163f387ad0ff616ec35184a3009617ac2b7406381061a8c2b684c303aa01440318079894658ccb76835a80c7020c351856d09860754b1980598986020c17a8367052e188c11e8225002b0054b57891c80a315b42dd86a3098600a404188e306de01642f981d5053a0e6c1598051027e0d6a028c8e301061a8c2b684c300b207541b3870100a101661a19637084d01463f385f50f5a15b435184c3010607541b3877b104625bc476891f01160f0a003c06300020014011808100a2016403c80072c6602140a282af0d624f442dd82350dae05b404780b32b420982047c427061e0d6a031c001000a014402c8079000e02142dd82bb011e1ac40a297cd01b251643c5823504261d7424c84630c52018c1d69161020a52dc29595a103c5018e047805100b216ec03c800707561ac415d811f089e5924134810d00c64b640e784e924a5018e02880070d62084c2c580590b761624282808f00f2516424c84b908c6119c1d5878b0f560aec08f8001000a008c04080850ada130c134810d06be112c1c5806301ee009418c827709e2100c2f881570b3a23ac465963103d2109c0348458811f01440038001000a008c040805900f2021435881452f9a0364a2c878b04261d7411581e3010a16ec2618247092a03c425b81670a2251cc15d82350576113cb2484ef24e6135412f835a810b58cc1b3856d028a0cac0fb8342800f58cc011808100f2001c1c9805100b200041b3808500ee050442b88cb1b1a0d0a003c0510002008c0408007011e0794053408f804602040b59633012a0d040008005004602040288007012201e426180290c2607941338543011e215c4659631047615241b54095a63a001e03c80590b76014401180810b1600140008095001a001c17b81970605001e11e81410526217c42b885b112a232c43a963106b6126408a8007096d025604880010046020402c80050fce1c1c04a80790ada026a053c0b300dd026e3f385bb074212540fb877b0736135424c847d117a30e204ac5f5115e1cdc3d888f311ee208c3bd840a812301e4028808593e20f8203cc05100b216ec01180810986000404180050946150403c84731b220214059944309a50216026856d0be6149c2488d7b18261b8406d4079858618bc2518079248e13bc21989ef285901e6923842680b30144011808100020164b21858b094618bc1618541251602cc1c384ef2dda4484336942c80b3008c04080012c8602cc1c389f10002001401180812c660164b21838501660e1c1c79631119a2164107826d275e050408c811d0546128415d844f0e960614b24822105a20724134819d2acd017e383878480b3590c1c64057ac8609b2028c001000a0124275805105f6015cb21837280af238c2b685bb05920b641b784950be613d402681f701b60b543f2829f08b6184c3a84051809213ac00280012c86014416483730ada0b642f980572c6613d202bd3af03ee0f7408c80d505a901461b9856d05b2128cb1984f503ee5bb416a4049804600ce0018080804749fc1588005007a05cc48d96430002010491884eb24f20bec11b82b101e60852002c001000a020401183a5074e00cc024805103121212028c15705620d3426087b3035205cc23d4049800a49fc0404033800a02bc0404023800a4a04040400f92360202002c005074a000c1d88001001e590c1d983a70c1e13c426a84871b1a235442a8211035a02543c3858f07a20c041e98336801f00141d2800f0dc60f42007d643076600041d38003000a0e941d882171b1a233442c834d0c1e084406588ff090a113c97e818d039a041c3008136800b0e9c00183b1000200a40418211035a130c002834d2c860ecc2b685f3053a12142279633090e12442938d8d1af60f7446886a10326239c15081b7023e594c1e8811d21c900161d38001000a12140b584c30052020cb2183b32c6615b42f9848708be13246c689771199001600183b1000a510c19b400580060ec415d84c3074e020c00086592c861d2c2279649076658cc110856d0be6121c0ea83dd08be13246c686a10326233438b8537021a5b7a001c0b300030004028834b001e000c306800100b253cc011803300020204002850b098a012427082910906217c49288572c860dfc2328575010601649138e7b0c3a56642144051801e000c3068059030e4ec498e40038002107c01980010102000cb21837f0ada003c002850b00921384148808300b260ac9e984290c3a117c2649751004724bc27d40038002000c1a5400f80020a0402884fb001e008c307841e8047590c000837f099e001428586a300921384388803301020a4404184c500b215b43d6835129ee0d2c22f982b0851003eb21800106fe)))) (q (q (ReplayFast.packedGroup 6 0x96009800109b201ac0428025094215b42f984010866124402680db0fca45ac35b803b010244940bc403b804a004c00080b303d6122a012c08522d600ec0408041004a01d4ac68763079d009601d808100d6004c000802504fa13d41b1836b02920bd4892836703760ab41cd403b80d6004c000802504fa02ccb1981eb06d500960098001004a020405981eb070d0096009800100d601040a4836300f609b41c3838d046e1b9c42788731002122404b8442802702141c190990ec60cca004c085002a01f41c1803b231200244b980570cad002600483b30712020400a84a1007a01f41c690990c3a1294035801306e61a8c012838511c609b414b89430e065bb4015402586e612940358643091e1c0461540138712020484c861d094a0e0ca25947d01d609b4321848f00e60a8c0a280d706d9002600a807d00d60e0c6c8803b094a02140048025002610cc259852728fa25cc8c383da80270094004806b0be600541c1808521321d8c29184ff00fa462401d805101021e7415884f50a4e0ac400a807d09ea01ac1c18d91094a461c16488e305f6021484c8763251600fc156833504061f845d68bb10f62184c0094051802a00f484c861d00fa0e0c6c885090076129404184c3231e0a14046802f09ea0174a25947d05ea01cc1cd887f028a08d4b05808e805f4fe447588dd099e17cc2b6845f0a4e028c0af85cd0dd2319a012c00900d600541c1808521321d8c291873d044612941e8834d0562512c0408301231e0a240f883b0801315b400a8383010a01ac84c87630a4613fc39e807d1b224a2c11185090076130400483d1090e149c01e93f911ea21840288081010600bc8c788ff014608141428291090a1a840ec95af2bd20ec49d2802480a30f4435e801507064e5415692790276080c24283010f66242a01ec15702ce4e540404009898201ac2f9856d002a0e0c04290990ec6148c27f84fd00fa00f404080830012055c0b381610866126c190814f11f2064c0d14009807a020404186a3099e13042b680150706021403590990ec6148c39e861d0a1201f49fc94b5014623cc0048925040a0244076836a806b002c01a805080d701ac1c7409185220a6a03dc085056201ea035c06b2c66109a035c06b09b20244042928b0136000404f84d3016602040209323270e4ca204fc06b125e0214117409b810a01ac26c809121321d8c1cb852280d70244284845f08e602141f483a70782005484c84a50c3a1d8c04d82d9056218ec31780810816570c26189e7074201ac2528145055e091c115887e813715b4260803d0102020c0b396af11d6166404ac5f1068213b201ac035074902460428383012200541f44091810a024404082b12b0a49c493f9125125e187414281570686091c1f4828305b102461c1800103d60ffa045c513041e1cfa042c60f1b0e01e69408081297e129401140638562008c0404061856202046c3802280670ac4019405f939a198c4e84059893e03fa02bc4a906d20d941b8803b040d002e00583a480a30204032802380925c0c0248023000202ccb21800500a20e1c1b584d3099e363446989310b1e0b74220826101ca190c0fb87072bb9014601180492c8600142c78051071a109c1b3860f2a4652fc16e84bb00ae0d6c9e892b9061d014601180492a4612ec18a96430092008c16e860f2a4652fc02b92b90f86163c25d93d1097210443718001000a5e9ca2c82a501b2047c231965129e6507c028815300b201dc149839280b3190cad0870717a60a8c1e28bb480a301441954057897216c4231912080a3091c17b8a01096d0126011800101660054271963308460124161877880930054b21837900020fa46c688d31086124400283e70c8627c4175823d0aca017c1f14023ac660004b218015000a008c024860f00a22ce41b340518092183c0288b390591014602887fb271a5bb4030895700c63634466885909461b8c1c988ff07b501463078607070a0d0c1958219026901261bc83e709f20fa421185270922128cb7683e30e06042c6094023800202ccb218015000a1964011837909f2138c1f48423024a1a6402783e3058e1f9405d40238cb2000405980292c860014307802309ea0e341b584270d461c04024813506b50126307845b02b21b8c1cd84330532059405087ab0791008e0008005016658c446a8855004613ac16c80490e0e1b8c16a84b3023a1b9c9d782332dc60bea024d64306e60b642938005000258c446888fb11a624c432184cb0c1e1964024840f0de212d435082c703ee175416a81932776116c0e786e3140a0c6a024c2d906e619643f287e705aa116c41f8b2305c65b4c4b5402388be00040148083009a0014b1888d5064a234c49884930996183c05996430d461314380804f1cfe1dac2b5802301ca134c94283d901c6122a011c005000258c446989310dda0b1c26280830926013473f856b0d46132c380876b009e542c22f802911aa0c9442a860f2c864a14011838f00ae12840cc86e7085a0142011c5c90b7e171c2154015802a001c00080230102001402480592c8609b401488d905461c0432c86a30986020c1c7836f092a0e340268e7f0c8615cc07d97310885016600a964304da238c1c240498092005400280070d461af40008023010200a414b80590ff61eb43819519014201440b0858b2c86) (ReplayFast.packedGroup 6 0x3ca5489912c8600d415c4017800a52a40009643004a26449f38035006200ec00b8005007652a4b218025211a26449f380370c1e003c0008497005e3bec79f8f631eaa021c02684c1132900be002803b006a00c43bd803d295200944c893e7006e183c0078001005e3d147808f5b010e257a01ec023000900be0028035006200ec38694a92c860094846899127ce00cc3fb80370c1e17c400086a3099e1f9c092802f1e7a13043d6882312de1a344c7960b131900ee002803500624f9c012908d1322590c00794a900023da415b8efc802f3d2c00b8f50806f55f4002403583fa0012018c00527ce009426d8111211a264432a96430f8200cc17881b52952000401a8f711e8e3d947b58f532852013c321852706ee11543f48beb006210f201ac2b51a3900ce00284db05b500c643680b4805f001400794a900023bd4780804f1df90076380801c80471a840644021a3f658c48d8401d8926596200dcdb51b72366c6d881251b79005e0928f3a802b196c33789d480270d14002400faa1a0012005c63b0c5e099a004c5391335001e938964f2b0a128c9be8275130e001c4d38307133d001e1858309132d0016005800505860022002c00500f21364a918005800a002cb218322800b003c002983300290016002847300160ac404080072b86426401140078be2002c15880810d7a002400981ab03da0fa400384a50706281c0788509081600c400b84d3051220dc28680c102e20eda00bc00b140e00240f681ab094a03c41c19099049e0014239893f09ae364408b82090cf5004e002847300160ac4040848f00260e940748022802700142478009008a11cc00586bd000e12941c180130b76149c6c883571826199c3318af12a523052009c00b0d7a001c002848f0026357c1d94013894a00143218c2b0e0e1c2400982610c120e1a009c0090706146400590990c52093c49f84d701160af4015400f80160ac404083e70986074421f8343000a11cc04186bd0012003c19b8007213212941c18a072b8603c42848077127e135c1c28d91017200bc1c9816102f61112007c00b056202041f384c306860014239800909b21aac90f848d094a00040269643002e0e142f98d8d01b623343f288ed03ea1d0a002d6330016002400282c306cd001600284d92a46004c005800509b20ac4040962d0002590c90f8499071a003c1b5892f09e24874212835b05ea545445782bb0735003e1f6800a800b003c0028503090d0056031800a801f021436f865900161af400496330846109c003849d094a04bcc1a835b0e0e044a005c009001e002c98a80232c8e002e00a801b000258b4005401b80360194024800e80370054b21800f016607ac271400f801e002200ac009001e020c01082d9002a58b41d3801d084e1294b2196ed071e0efc123401580360054012d64303d5008600d9643004207ac00a402180121d4c097801b2ede00dc03280252c8612941c1820b2c5a0254b7685090b2260d439683130042086404940258036590c0048045004a5dbc25283832132439cb16812f05925bb46c8893309ea0d34c1a82ca804b590c1b985f30ada130c04180090002005426c892f2c66449416a82e709ea0b240268d8d03aa036c46886a10fca239c0fa93ef07c90086298847b00620a5c41b401d8ea6002200dc009006a006cb218373003a00042528383213204bc3a9851900fe13d46c885270042009447181ff0592123c5a740258036007400084a500120e0c28c8021025e01fc1198045006a00ec16a875309ea426430e85092c860dcc2f984eb0a3e14a417d811b006202e41a6883703061c2c0ed83eb0d2a0b22010c4eb051a00cc012401d82ee006e01a800900360004014964301660e1c2b685f3053a01bc0c2802104e60072010c0350036000400a80b30052590c1c3856d0be60a74037825309ee1b7c0048045004256341b583dd032a064c0b0948308ed008600d8001006a005405980292c860e1c2f9856d053a01bc0108441092a00240228509106e11dc01e846d09320dac1ee8193290500f6220858b0012118c8c58261306a0604426402189a201c4004804511c6008419c8695003a012a00dc03500360e0c2849099094a020c0049643025e1d4c03f8d91007a0e1c1b583d7077e23bc1d888e12eba0f94220403da51a1c440b7401ba132187400483830a42129401a84c30106162c01e82610522590c0978753005601fc00d835b1b2215b422f84c90a4e53141d784d9023603e43cf81ff0fa62d9201ec383094a00d4004804500770024b21812f0ea65bdc309807f003636440a38848806b130c041800905b2134cb218291071e15b41ef8753094a0e0c84c84270a12187422f84c907965314123918b074d00ce294851f03a6060a012d80109d50076148829708410026b218085001200d404280090462077c00e80010706426494591890ec60c7c39f401d810a00241bc84ad00d60474b1984230922149c6c688d1224a24bc47383e70ce20f8a009d63308450026004802500d6004c00080330562020400e924b28b20a1401d401d90260ac40409125003a00ec2a185ff2c6608a201dd18f0661007626c97c5003900ce012806b002600cc250401da6b20a9400e81dd0bbd00ce89283db000200cc24584950be615b435596330866013406d80610fca487c21281fb0da9)) (q (ReplayFast.packedGroup 6 0x7c4c88037091a4264000860f0c2602cc7a08f691eae3dac7af804d099215b43f380dc805f0014007861309b606fc06280a51a5a0bca016d2790031008600780212c86453a010c005001e35cc4c8913100060064505850926f6123401b85f1213200042938d8d13fe2334468811d11da239c817856125c6184c48d81c111363c8c1319086803300dc3098005001e00bc84c8267003e264401d803709b6008417282752bf2496492e87892c1611c43918019014a4854aa881b9080e507c1e683c68043001400784db09de12340178991006e00b48ab8033001e007c8ac86a321320004898804d00063c8c0108083098a4b8c8a3964301ce453a016c005001e42640008077005a35cc03885f105623c8c01092e327a6146429091470a1251a4a358285013a20dc05f90868043003c8988003000240bc30796430042451a017c00f000a136c84c8267005e007c01b8991006600f4052921500760b94afc8613306a4974b05860f2aa206e420388a3065900f6002801f132200ec1728037003211c4309925880770344002402f801e4264000947904ce00bc002801f132246e401b84db2c86184c45e91af016246ea017c0052132000401b801f09b600bc01980b3007300147b4870b03fa3daa019d5850063001493f85ab24e2590cad5891b037200e44a380a8805f003c002803709b64264000826728f2000c4c880b30062561493f802f1622149c002801f09b6590c30981c5117a00ac13a880a8063001400196430f8201547af402f800a4b0c0d98d90801300244ce40298aa21514580400980122662012c00500b6088490a401d86ca0072011c0050862075c054401f800a136c00f84f0804309f48a7401f8c26007a00ac01513a6275c32e89ce802b005402f401d801e007200fc00509b6590c17680de803b0d64135969e8037003c4b282608007001422680052c8647340018f4d2b5642b400d80528007003c00280032279006e0078005238a15cc2608087227a0ab48ba828f0f6626448cf845f09921ca4a7b91d6802f003c249804d010602cc840913b015a44fa001c6850005003e0028345001d004e9228004801f001426d803305e206d4b2196330f82003c0098111258a001402284db245e032435d86b9003e12f40114013800a4234007804509b60444a54836105a648bc054801f002609a4abe8005037e06e40de954f28cd004e002800f00620bc40da818f2751003e0028031211a590c26d800f00261c84395872f0446162404e922f003211c4bf9802f2751004e0028017006e00c4012964309b600d445e9633211a004c01084c50106003ca548001007a1a8c00d802b003a35ec020401d800a52a4000801d001e004c0448139005646b401f904a803b125424891ba8037001417881b509b60444019942906be17c4b19908d2c86004c26294a9000200a4041800f0d461c0c00d80492a321eb4151804b007658dca85801d0ae60b1cbbe9076807700140098089001e52a402780008037001438186a309b658cc3e0908d002613140448083001e1f9c4da881100360f0c47589890add006e002800f0026022440884c52952000401491a7208609341a390ef06a6459200bc005006200d4b19908d2c8600840098089001e52a400080990036005c01d401b800a00d4b19908d004a590ca548001003636fa00bc01700ae01448e281252395015e0028021211a58cc01880130112003c04c84c529520004014919f049a04c48764051800a15b43518013098a020ca5480012c7658dc47583c323b1005e0028013098a020c00794a90002467485591cd002e470a027d045102206a484f404b800a003ca548001217a08b48304049800a1a8c17881b52c86004ca54800123c241648d2950b003a0d1c88182c72efa0a8a020c295217500fe00294a90002004c0418d7b001e01a42888aa1023a428420c80f4807b00140189633004a590c01080130112003ca548001113e00ec01e90a5235646cc0349048807b004c262800509b6003ca54800105a6032405486a1032600f486091e51296419201ec0050026020c00794a9000235ec14a90b8807700140188035004a590c0108013001e42c48e891df20aa47242ba85f50f5a04c41a4829721fd00c6226800480474f5cbfc81cb27a5008600293bf004a001426d81110062008ca54800105e2590c0da80332362374c8fd94290922423422a80350caa00848fa802b117a234c46886430e0e1dec42188e70d061a2430e823d221a03845058bf919361424033880f0ad1008601091f48063008cb2191ce80470014a5480010062468484684c923aa00948ed96310c86234c498803523ba1c1c3f380230dd500c60128005006215d400994a9000200ec6f18de5237a423426d84911b1a149c9008111119a234447688e7006600d4a14920508aa17dc33883dd023204740c981c920de06140c381830e6e47ba01dc0050b7600c400994a90002136c01d908d236e00cc01a849f237e1f9ca919221235260d40b08069208d00ee00280332952000400980310aea07dc2938491009a16ec26d87c1022200d424f908d0caa480c3218c6b000a136c041952312d647c437084c301cd00c6002800f2146136c8468111218a590c85f8033004a00d43fb90cb0caa5684866402f800a0b4cb7440178ae658da009c025000a481c0028013002e) (q (ReplayFast.packedGroup 5 0x9438980151e76007c7a840259ea63d1c015819b1ee10086002800d003a000400884a3002e006424c848d2c8618747a78f431ec236344698843055207f47b74019801e00040c5863b2d463c9200bc005001e003400e84a30002004400b818b0c7a08cc35e964309b600d492d80230032008401b860f01f203fc0e381228033003c130823f1ed5005e002800f0d7a590c26d84990f82003423184a3003a00040088017004e009413385b925be49f400c826b0c7a24341c8860f0c2603e402c826100563d1c1828936804f001400780172c86136c24c87c1001a118c251801d00020044004861324b6008c014826100563d1c7b58527004d00a601080150eba04a2010c00f0e221c347914017800a003c006849909461234b21801d0002004430e84db00063cec78e870f003e005c7a8401faa2258c200acb07162214fc29e899f15de2ca2004d2610eae2bbc0048029002a2c0a00ec6850009004605980108033003c012937d251a49f40d04011803e004400284db003260dc00dc00509b64c74002800f2c86136c4c887c10076006c006925b04c200748a79795225d0076002800f09b6590c01182610fce00749109130803b001400785f709b607dcbb883f10ada183c8a3401b800a003cb218065001a136c8ae91530c76002c317899103fa437c8ac91350f82496c12482608033001426d9837000a003cb21801922a6003426d9159132244d43e08527006e184c92d868104c10066002844d000a590c26d801913221314041800d0c3a4c7400782610046006c8ca891d1196087c38188992d5d006e0079147225a04948a24011800a00448468002802302cc00e800f000a590c32c8473001a136c0089141002f24bc97f802324ee5a840024011800a003c2498089001a187426d86432c62234c42180170c7607f4008821d0035005e00780052c62234c4989643002e44fc0cf94df0dd900760078005016626448954019a11a001200ac53f1619003600284db306e00140078037003e426426d8991007600640238a0b003a008400a82e50b722274012826b0722003401696430c1e184c945826100b2010caba402d800a003c0069099006e0064010801f132200ec26d804714160054172802524fa09ac1c885b925c6590c309826100b254c4aba82c1282d0036b21800c802b57e49319344801b003c002802d004200645058509006e4264023801d003e264401d800109b6183c309802f01c222f417283f5113a009493e826b002a0b8419e806d01fe006c006811d0066146429081c126821ffc04e856b01660ae47b8812d1eb900ce0598eec8043006493c80052c860084001801926f6) (ReplayFast.packedGroup 4 0x1426d800b0002128c7d380312c9d0006002800f001649c494082ad123649fc1589643003a000400684db13224df43e0801308c6000c00880090c26070c0e2827500461f7c57480ff000e0984015811d061624dc8254011800a003c00880031322002c93f815724e20a1494095ab055a246cb21801d0002003430e801500de005c93c9096802f003c26087b3002e06a481690271b1a17cc07e4017801e41fc842827d20110056005801d000249e4a3c4011801e0014001800d0026118cb2184db13221f0400e800b24e24df4940891b056200040088009002a08fc8f491f5236e09f48344015801e45248a8913304fa40c2008c005001e000c006801308c6002c94082ad123649fc1589643003a000426d86130386071413a80230fbe03fc50880068007001426d931d000a003c001964309b6003400e800b24e24df493f9281055a0ac40008275004655f400787df038a03fc8ee82610e1e086c11f8b2a80170014922800f2c8600740008011001a128c00b800b1e3a3c9400d8629000a040c89b400b801e0014006801d0002004425180170032590c26d84990f82118c00f8f670006002c31b81fd002a08a401c401f801e0014006801d0002004425180170032590c26d84990f82118c246861d0042002c31b81fd0452)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37169 : (runProg 6 (evenMask 217) (s37169,get4 s37169 0) p37169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h80 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u104 (R u101 (R u98 Z1932 98) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,Z7169,(R u1 Z3 1)⟩,⟨Z923,Z5085,Z7849,Z923⟩,⟨Z1546,(R Z5749 u120 120),Z1546,Z1546⟩,⟨(R (R Z2461 u16 16) u40 40),Z6728,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨(R Z193 u72 72),Z3441,(R Z7336 u108 108),(R Z193 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5187 u120 120),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1811,(R Z5847 u120 120),Z1811,Z1811⟩,⟨Z2667,Z6837,Z2667,Z2667⟩⟩,⟨⟨(R u27 Z531 27),Z3757,(R Z7551 u108 108),(R u27 Z531 27)⟩,⟨(R u8 Z1215 8),Z5382,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2102 121),Z6066,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2860,Z6930,Z2860,Z2860⟩⟩,⟨⟨Z707,Z4671,Z7720,Z707⟩,⟨(R u27 Z1400 27),Z5519,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),(R Z6508 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,Z7050,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3283,Z7213,(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z5108,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1584 91),Z5773,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2552,Z6748,Z2552,Z2552⟩⟩,⟨⟨Z343,Z3566,Z7366,Z343⟩,⟨(R u85 Z1123 85),Z5266,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z1851 104),(R Z5870 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2700,Z6870,Z2700,Z2700⟩⟩,⟨⟨(R Z587 u16 16),Z3813,Z7638,(R Z587 u16 16)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5404 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u98 Z2163 98),Z6106,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2930 121),Z6977,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4957,(R Z7779 u108 108),(R u80 Z753 80)⟩,⟨(R Z1469 u21 21),(R Z5604 u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2355,Z6586,Z2355,Z2355⟩,⟨(R u121 Z3138 121),(R Z7088 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z3316 u120 120),(R Z7258 u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1010,Z5135,Z1010,Z1010⟩,⟨Z1634,Z5793,Z1634,Z1634⟩,⟨Z2594,(R Z6772 u108 108),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z437 65),Z3616,Z7390,(R u65 Z437 65)⟩,⟨Z1139,(R Z5307 u120 120),Z1139,Z1139⟩,⟨(R u37 Z1913 37),Z5983,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2771,Z6887,Z2771,Z2771⟩⟩,⟨⟨Z642,Z3841,(R Z7671 u108 108),Z642⟩,⟨Z1347,Z5443,Z1347,Z1347⟩,⟨Z2228,Z6156,Z2228,Z2228⟩,⟨Z2946,Z7005,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z815 80),Z5030,Z7796,(R u80 Z815 80)⟩,⟨Z1503,Z5673,Z1503,Z1503⟩,⟨Z2388,Z6656,Z2388,Z2388⟩,⟨Z3188,Z7119,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,Z7283,(R u65 Z130 65)⟩,⟨Z1035,Z5170,Z1035,Z1035⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5821,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2651,Z6805,Z2651,Z2651⟩⟩,⟨⟨Z495,Z3668,Z7511,Z495⟩,⟨(R u85 Z1186 85),Z5358,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1997 101),Z6020,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2808,(R Z6910 u108 108),Z2808,Z2808⟩⟩,⟨⟨Z680,Z3880,Z7687,Z680⟩,⟨(R u91 Z1382 91),(R Z5484 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2244,Z6458,Z2244,Z2244⟩,⟨(R u121 Z2979 121),Z7028,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z883,Z5059,Z7833,Z883⟩,⟨Z1520,Z5712,Z1520,Z1520⟩,⟨Z2416,Z6698,Z2416,Z2416⟩,⟨Z3209,(R Z7153 u108 108),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3271,Z7176,(R u1 Z7 1)⟩,⟨Z927,Z5090,Z927,Z927⟩,⟨Z1550,(R Z5757 u120 120),Z1550,Z1550⟩,⟨(R u104 Z2469 104),Z6732,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z247,Z3449,Z7340,Z247⟩,⟨Z1107,Z5191,Z1107,Z1107⟩,⟨(R Z1815 u97 97),Z5851,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2672,Z6851,Z2672,Z2672⟩⟩,⟨⟨(R u91 Z546 91),Z3764,Z7555,(R u91 Z546 91)⟩,⟨(R u8 Z1220 8),Z5387,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2117,(R Z6076 u108 108),Z2117,Z2117⟩,⟨Z2866,Z6950,Z2866,Z2866⟩⟩,⟨⟨(R u80 Z711 80),(R Z4719 u120 120),Z7724,(R u80 Z711 80)⟩,⟨(R u91 Z1421 91),Z5559,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,Z6520,Z2325,Z2325⟩,⟨(R Z3099 u108 108),Z7056,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3290,(R Z7231 u108 108),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),Z5113,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1591 91),Z5778,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2573 98),Z6755,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3575,(R Z7377 u108 108),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1127 85),Z5278,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 Z1863 104),Z5954,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u37 Z2714 37),Z6874,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u80 Z592 80),Z3818,Z7642,(R u80 Z592 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5412 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2188,Z6124,Z2188,Z2188⟩,⟨(R u121 Z2934 121),Z6981,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z759 80),Z5013,Z7784,(R u80 Z759 80)⟩,⟨Z1476,(R Z5613 u120 120),Z1476,Z1476⟩,⟨Z2367,Z6596,Z2367,Z2367⟩,⟨(R u121 Z3150 121),Z7092,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7263,Z88⟩,⟨Z1018,Z5149,Z1018,Z1018⟩,⟨(R u80 Z1642 80),Z5800,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2626,Z6776,Z2626,Z2626⟩⟩,⟨⟨Z455,Z3620,Z7394,Z455⟩,⟨Z1158,Z5321,Z1158,Z1158⟩,⟨(R u37 Z1969 37),Z5996,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2777,(R Z6894 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z654,Z3860,Z7675,Z654⟩,⟨Z1355,Z5452,Z1355,Z1355⟩,⟨Z2232,Z6164,Z2232,Z2232⟩,⟨(R u57 Z2950 57),(R Z7016 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z5038 u120 120),(R Z7821 u108 108),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1507,Z5677,Z1507,Z1507⟩,⟨Z2398,Z6666,Z2398,Z2398⟩,⟨Z3197,Z7124,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z165,Z3392,Z7287,Z165⟩,⟨Z1039,Z5175,Z1039,Z1039⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5829,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2655,Z6823,Z2655,Z2655⟩⟩,⟨⟨Z499,Z3729,Z7519,Z499⟩,⟨(R u85 Z1190 85),Z5364,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 Z2042 104),Z6024,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2817,Z6914,Z2817,Z2817⟩⟩,⟨⟨Z690,Z3884,Z7701,Z690⟩,⟨(R u91 Z1387 91),(R Z5490 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2249,Z6470,Z2249,Z2249⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7032,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z901,Z5067,Z7837,Z901⟩,⟨Z1531,Z5725,Z1531,Z1531⟩,⟨Z2430,Z6710,Z2430,Z2430⟩,⟨Z3231,(R Z7157 u108 108),Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3275,Z7182,(R u1 Z15 1)⟩,⟨Z932,Z5095,Z932,Z932⟩,⟨(R u27 Z1559 27),Z5763,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u80 Z2477 80),Z6739,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3489,Z7347,(R (R Z294 u69 69) u72 72)⟩,⟨Z1111,Z5205,Z1111,Z1111⟩,⟨Z1827,(R Z5857 u120 120),Z1827,Z1827⟩,⟨Z2682,Z6855,Z2682,Z2682⟩⟩,⟨⟨(R u91 Z555 91),Z3786,Z7560,(R u91 Z555 91)⟩,⟨Z1232,(R Z5393 u120 120),Z1232,Z1232⟩,⟨Z2130,Z6084,Z2130,Z2130⟩,⟨Z2874,Z6955,Z2874,Z2874⟩⟩,⟨⟨Z716,Z4912,Z7728,Z716⟩,⟨(R u91 Z1425 91),Z5571,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,Z6529,Z2345,Z2345⟩,⟨(R Z3103 u108 108),Z7062,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3302,Z7235,(R u1 Z41 1)⟩,⟨Z985,Z5119,Z985,Z985⟩,⟨(R u91 Z1598 91),(R Z5783 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2580,Z6760,Z2580,Z2580⟩⟩,⟨⟨(R u8 Z359 8),Z3596,(R Z7381 u108 108),(R u8 Z359 8)⟩,⟨(R u85 Z1131 85),(R Z5288 u120 120),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1876 37),Z5959,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6878,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u80 Z603 80),Z3824,Z7656,(R u80 Z603 80)⟩,⟨Z1307,Z5424,Z1307,Z1307⟩,⟨(R Z2219 u108 108),Z6136,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2938 121),Z6987,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z765,Z5018,Z7788,Z765⟩,⟨Z1483,Z5630,Z1483,Z1483⟩,⟨(R Z2376 u102 102),(R Z6636 u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3174,Z7109,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3355,(R Z7274 u108 108),(R u65 Z115 65)⟩,⟨Z1026,Z5159,Z1026,Z1026⟩,⟨Z1647,Z5808,Z1647,Z1647⟩,⟨Z2642,Z6795,Z2642,Z2642⟩⟩,⟨⟨Z480,Z3647,Z7501,Z480⟩,⟨(R u85 Z1176 85),Z5325,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1973 37),Z6008,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2786,Z6898,Z2786,Z2786⟩⟩,⟨⟨(R Z668 u69 69),Z3864,Z7679,(R Z668 u69 69)⟩,⟨(R u27 Z1363 27),Z5467,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2236,Z6252,Z2236,Z2236⟩,⟨(R u57 Z2954 57),(R Z7020 u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5044,(R Z7825 u108 108),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1511,Z5695,Z1511,Z1511⟩,⟨Z2406,Z6678,Z2406,Z2406⟩,⟨Z3201,(R Z7138 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z181,Z3412,Z7291,Z181⟩,⟨(R u85 Z1070 85),(R Z5179 u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5835,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2659,Z6827,Z2659,Z2659⟩⟩,⟨⟨Z505,Z3746,Z7534,Z505⟩,⟨Z1201,Z5374,Z1201,Z1201⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),Z6032,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,⟨Z2831,Z6920,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z698 80),Z3890,(R Z7712 u108 108),(R u80 Z698 80)⟩,⟨(R u91 Z1391 91),(R Z5495 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2284 37),Z6478,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7036,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z908,Z5072,Z7841,Z908⟩,⟨Z1537,(R Z5734 u120 120),Z1537,Z1537⟩,⟨Z2435,Z6717,Z2435,Z2435⟩,⟨Z3258,Z7161,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3279,Z7206,(R u65 Z19 65)⟩,⟨Z936,Z5100,Z936,Z936⟩,⟨(R u27 Z1566 27),Z5769,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z6744,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3508,Z7352,(R (R Z298 u69 69) u102 102)⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨(R u104 (R u98 Z1845 98) 104),(R Z5865 u120 120),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R Z2695 u120 120),(R Z6866 u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z565,Z3795,Z7566,Z565⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5399 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u98 Z2152 98),Z6092,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R Z2885 u40 40),Z6971,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z739,Z4943,Z7732,Z739⟩,⟨(R u91 Z1429 91),(R Z5581 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2351,(R Z6574 u108 108),Z2351,Z2351⟩,⟨(R u57 Z3118 57),Z7066,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3312 u120 120),Z7243,(R u65 Z64 65)⟩,⟨Z1002,Z5131,Z1002,Z1002⟩,⟨(R Z1629 u16 16),Z5787,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2585,Z6765,Z2585,Z2585⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3604,Z7386,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1135,Z5296,Z1135,Z1135⟩,⟨(R u101 Z1895 101),Z5966,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6882,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z618,Z3830,(R Z7667 u108 108),Z618⟩,⟨Z1329,Z5432,Z1329,Z1329⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z6991,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z807 80),Z5022,Z7792,(R u80 Z807 80)⟩,⟨Z1496,(R Z5659 u120 120),Z1496,Z1496⟩,⟨(R Z2381 u102 102),(R Z6644 u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3181,Z7114,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,Z7278,(R u65 Z125 65)⟩,⟨Z1031,Z5164,Z1031,Z1031⟩,⟨(R u80 Z1651 80),Z5817,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2647,Z6801,Z2647,Z2647⟩⟩,⟨⟨Z485,Z3661,Z7507,Z485⟩,⟨Z1181,(R Z5348 u120 120),Z1181,Z1181⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6016,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6903,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z676,Z3874,Z7683,Z676⟩,⟨(R u91 Z1378 91),Z5474,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,Z6280,Z2240,Z2240⟩,⟨(R u121 Z2975 121),Z7024,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5052 u120 120),(R Z7829 u108 108),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1515,(R Z5703 u120 120),Z1515,Z1515⟩,⟨Z2411,Z6686,Z2411,Z2411⟩,⟨Z3205,Z7142,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3420,Z7316,(R Z189 u72 72)⟩,⟨(R u85 Z1083 85),(R Z5183 u120 120),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1788,Z5841,Z1788,Z1788⟩,⟨Z2663,Z6833,Z2663,Z2663⟩⟩,⟨⟨Z510,Z3752,(R Z7547 u108 108),Z510⟩,⟨Z1208,(R Z5378 u120 120),Z1208,Z1208⟩,⟨Z2086,Z6054,Z2086,Z2086⟩,⟨(R Z2855 u120 120),Z6926,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z702,Z4621,(R Z7716 u108 108),Z702⟩,⟨(R u27 Z1395 27),(R Z5504 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),Z6486,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,(R Z7046 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z914,Z5081,Z7845,Z914⟩,⟨Z1542,Z5744,Z1542,Z1542⟩,⟨Z2447,(R Z6724 u108 108),Z2447,Z2447⟩,⟨Z3263,Z7165,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3268,Z7170,(R u1 Z4 1)⟩,⟨Z924,Z5086,Z7850,Z924⟩,⟨Z1547,Z5750,Z1547,Z1547⟩,⟨(R u104 Z2463 104),Z6729,(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3443,Z7337,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5188 u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1812 u97 97),(R Z5848 u120 120),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2668,Z6838,Z2668,Z2668⟩⟩,⟨⟨Z534,Z3760,Z7552,Z534⟩,⟨Z1216,Z5383,Z1216,Z1216⟩,⟨(R u121 Z2106 121),Z6068,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2861,Z6931,Z2861,Z2861⟩⟩,⟨⟨(R u80 Z708 80),(R Z4693 u120 120),Z7721,(R u80 Z708 80)⟩,⟨(R u27 Z1401 27),Z5537,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z6510,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3075,Z7051,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3285,Z7214,(R u65 Z31 65)⟩,⟨(R u91 Z970 91),Z5109,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1585 91),Z5774,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2554,Z6750,Z2554,Z2554⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3570,Z7367,(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),Z5269,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R u98 Z1856 98) 104),(R Z5871 u120 120),(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨(R u37 Z2703 37),Z6871,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z588 u16 16),Z3814,Z7639,(R Z588 u16 16)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5405,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2166 u108 108),Z6121,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2931 121),Z6978,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4958,(R Z7780 u108 108),(R u80 Z754 80)⟩,⟨Z1470,Z5606,Z1470,Z1470⟩,⟨Z2356,Z6588,Z2356,Z2356⟩,⟨(R u121 Z3142 121),Z7089,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,Z7259,(R u65 Z69 65)⟩,⟨Z1011,Z5136,Z1011,Z1011⟩,⟨(R u80 Z1635 80),Z5795,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2600,Z6773,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z441 65),Z3617,Z7391,(R u65 Z441 65)⟩,⟨Z1140,Z5310,Z1140,Z1140⟩,⟨(R u37 Z1914 37),Z5984,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2774,Z6889,Z2774,Z2774⟩⟩,⟨⟨Z643,Z3854,(R Z7672 u108 108),Z643⟩,⟨Z1350,Z5445,Z1350,Z1350⟩,⟨Z2229,Z6158,Z2229,Z2229⟩,⟨(R u57 Z2947 57),Z7006,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z816 80),Z5031,(R Z7818 u108 108),(R u80 Z816 80)⟩,⟨Z1504,Z5674,Z1504,Z1504⟩,⟨Z2389,Z6658,Z2389,Z2389⟩,⟨Z3192,(R Z7121 u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z139,Z3382,Z7284,Z139⟩,⟨Z1036,Z5171,Z1036,Z1036⟩,⟨(R u98 Z1752 98),Z5822,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2652,Z6818,Z2652,Z2652⟩⟩,⟨⟨Z496,Z3703,(R Z7515 u108 108),Z496⟩,⟨(R u85 Z1187 85),(R Z5359 u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1998 101),Z6021,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2811,Z6911,Z2811,Z2811⟩⟩,⟨⟨Z681,Z3881,(R Z7698 u108 108),Z681⟩,⟨(R u91 Z1383 91),Z5485,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2245,Z6460,Z2245,Z2245⟩,⟨(R u121 Z2980 121),Z7029,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z885,Z5064,Z7834,Z885⟩,⟨Z1521,(R Z5713 u120 120),Z1521,Z1521⟩,⟨Z2418,Z6702,Z2418,Z2418⟩,⟨Z3210,(R Z7154 u108 108),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3272,Z7177,(R u1 Z9 1)⟩,⟨Z929,Z5091,Z929,Z929⟩,⟨Z1552,Z5760,Z1552,Z1552⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6734,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨(R u8 Z261 8),Z3452,Z7341,(R u8 Z261 8)⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨(R Z1817 u97 97),Z5852,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2673,Z6852,Z2673,Z2673⟩⟩,⟨⟨(R u91 Z548 91),Z3776,Z7557,(R u91 Z548 91)⟩,⟨(R u8 Z1221 8),Z5388,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2118,Z6078,Z2118,Z2118⟩,⟨Z2868,(R Z6952 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z712 80),Z4723,Z7725,(R u80 Z712 80)⟩,⟨(R u91 Z1422 91),(R Z5562 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,Z6522,Z2329,Z2329⟩,⟨Z3100,Z7057,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3293,Z7232,(R u1 Z37 1)⟩,⟨(R u91 Z979 91),Z5114,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1592 91),(R Z5779 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R Z6757 u108 108),Z2574,Z2574⟩⟩,⟨⟨(R Z352 u69 69),Z3589,(R Z7378 u108 108),(R Z352 u69 69)⟩,⟨(R u85 Z1128 85),Z5282,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1873 37),Z5956,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u101 Z2729 101),Z6875,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z593,Z3820,(R Z7653 u108 108),Z593⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5413 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2193,Z6126,Z2193,Z2193⟩,⟨(R u121 Z2935 121),Z6983,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z760 80),Z5014,Z7785,(R u80 Z760 80)⟩,⟨Z1477,Z5616,Z1477,Z1477⟩,⟨Z2368,Z6598,Z2368,Z2368⟩,⟨Z3158,Z7093,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,Z7264,(R u1 Z89 1)⟩,⟨Z1021,Z5156,Z1021,Z1021⟩,⟨Z1643,(R Z5803 u120 120),Z1643,Z1643⟩,⟨Z2630,Z6777,Z2630,Z2630⟩⟩,⟨⟨Z459,Z3642,Z7395,Z459⟩,⟨Z1167,Z5322,Z1167,Z1167⟩,⟨(R u37 Z1970 37),(R Z6002 u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2778,Z6895,Z2778,Z2778⟩⟩,⟨⟨Z660,Z3861,Z7676,Z660⟩,⟨Z1356,(R Z5460 u120 120),Z1356,Z1356⟩,⟨Z2233,Z6166,Z2233,Z2233⟩,⟨(R u57 Z2951 57),(R Z7017 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5039,(R Z7822 u108 108),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1508,Z5678,Z1508,Z1508⟩,⟨Z2401,Z6670,Z2401,Z2401⟩,⟨Z3198,Z7125,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z175,Z3394,Z7288,Z175⟩,⟨Z1040,Z5176,Z1040,Z1040⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5831,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2656,Z6824,Z2656,Z2656⟩⟩,⟨⟨Z500,Z3742,Z7521,Z500⟩,⟨Z1193,Z5365,Z1193,Z1193⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6026,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨Z2827,Z6915,Z2827,Z2827⟩⟩,⟨⟨Z691,Z3885,Z7702,Z691⟩,⟨(R u91 Z1388 91),Z5491,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z6472,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7033,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z904,(R Z5069 u120 120),Z7838,Z904⟩,⟨Z1532,Z5727,Z1532,Z1532⟩,⟨Z2431,Z6713,Z2431,Z2431⟩,⟨Z3233,Z7158,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3276,Z7185,(R u1 Z16 1)⟩,⟨Z933,Z5096,Z933,Z933⟩,⟨(R u27 Z1560 27),(R Z5764 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6741 u108 108),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3491,Z7348,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1112,Z5206,Z1112,Z1112⟩,⟨Z1828,Z5860,Z1828,Z1828⟩,⟨Z2687,(R Z6863 u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z557 91),Z3787,Z7561,(R u91 Z557 91)⟩,⟨Z1238,Z5394,Z1238,Z1238⟩,⟨Z2133,Z6086,Z2133,Z2133⟩,⟨Z2877,Z6956,Z2877,Z2877⟩⟩,⟨⟨Z724,Z4913,Z7729,Z724⟩,⟨(R u91 Z1426 91),(R Z5577 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2347,Z6530,Z2347,Z2347⟩,⟨(R u57 Z3106 57),Z7063,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3303,Z7236,(R u1 Z43 1)⟩,⟨Z989,(R Z5123 u120 120),Z989,Z989⟩,⟨Z1606,(R Z5784 u120 120),Z1606,Z1606⟩,⟨(R u98 Z2581 98),Z6761,(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨(R u8 Z365 8),Z3598,(R Z7382 u108 108),(R u8 Z365 8)⟩,⟨Z1132,Z5291,Z1132,Z1132⟩,⟨(R u37 Z1883 37),Z5960,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2738 101),Z6879,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z605,Z3827,Z7657,Z605⟩,⟨Z1321,Z5428,Z1321,Z1321⟩,⟨(R Z2220 u108 108),(R Z6142 u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2939 121),Z6988,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z768,Z5019,Z7789,Z768⟩,⟨(R u85 Z1487 85),Z5637,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2377 u102 102),(R Z6638 u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3178,(R Z7111 u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,(R Z7275 u108 108),(R u65 Z116 65)⟩,⟨Z1027,(R Z5161 u120 120),Z1027,Z1027⟩,⟨(R u80 Z1648 80),(R Z5811 u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2644,Z6797,Z2644,Z2644⟩⟩,⟨⟨Z481,Z3649,Z7503,Z481⟩,⟨(R u85 Z1177 85),Z5328,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1974 37),Z6010,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2797,Z6899,Z2797,Z2797⟩⟩,⟨⟨(R Z669 u69 69),Z3866,Z7680,(R Z669 u69 69)⟩,⟨(R u27 Z1365 27),Z5468,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u57 Z2955 57),(R Z7021 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z833 1),(R Z5047 u120 120),(R Z7826 u108 108),(R u1 Z833 1)⟩,⟨Z1512,(R Z5698 u120 120),Z1512,Z1512⟩,⟨Z2407,Z6680,Z2407,Z2407⟩,⟨Z3202,Z7139,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z182,Z3413,Z7292,Z182⟩,⟨(R u85 Z1072 85),Z5180,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨Z2660,Z6828,Z2660,Z2660⟩⟩,⟨⟨Z506,Z3747,Z7535,Z506⟩,⟨(R u8 Z1204 8),Z5375,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z6038,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨Z2832,Z6921,Z2832,Z2832⟩⟩,⟨⟨(R u80 Z699 80),Z3891,(R Z7713 u108 108),(R u80 Z699 80)⟩,⟨(R u91 Z1392 91),(R Z5499 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),Z6480,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7037,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z909,Z5074,Z7842,Z909⟩,⟨Z1538,Z5735,Z1538,Z1538⟩,⟨Z2436,Z6719,Z2436,Z2436⟩,⟨Z3259,Z7162,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3280,(R Z7208 u108 108),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z5101,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1571 27),(R Z5770 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2537 u97 97),Z6745,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z300,Z3512,(R Z7363 u108 108),Z300⟩,⟨(R Z1116 u21 21),Z5219,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u98 Z1847 98),Z5867,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2696 u120 120),(R Z6867 u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z569,Z3799,Z7634,Z569⟩,⟨(R (R Z1252 u72 72) u120 120),Z5400,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u98 Z2160 98),Z6094,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2915 57),Z6973,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z748 u16 16),Z4944,(R Z7776 u108 108),(R Z748 u16 16)⟩,⟨(R u91 Z1430 91),Z5587,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2352,(R Z6576 u108 108),Z2352,Z2352⟩,⟨(R u121 Z3132 121),Z7083,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3313,Z7245,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1003,Z5132,Z1003,Z1003⟩,⟨(R Z1630 u16 16),Z5788,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u98 Z2586 98),Z6767,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u1 Z408 1),Z3613,Z7387,(R u1 Z408 1)⟩,⟨Z1136,(R Z5299 u120 120),Z1136,Z1136⟩,⟨(R u101 Z1896 101),Z5968,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6883,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z621,Z3833,(R Z7668 u108 108),Z621⟩,⟨Z1330,Z5435,Z1330,Z1330⟩,⟨Z2225,Z6150,Z2225,Z2225⟩,⟨(R u121 Z2943 121),(R Z7002 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z809 80),(R Z5025 u120 120),Z7793,(R u80 Z809 80)⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨Z2382,(R Z6646 u108 108),Z2382,Z2382⟩,⟨Z3182,Z7115,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,Z7279,(R u65 Z126 65)⟩,⟨Z1032,Z5165,Z1032,Z1032⟩,⟨(R u80 Z1652 80),Z5818,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2648,Z6802,Z2648,Z2648⟩⟩,⟨⟨Z486,Z3663,Z7508,Z486⟩,⟨Z1182,Z5353,Z1182,Z1182⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6017,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2804 u102 102),Z6905,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z677,Z3875,Z7684,Z677⟩,⟨(R u91 Z1379 91),Z5478,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,Z6354,Z2241,Z2241⟩,⟨(R u121 Z2976 121),Z7025,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z5053 u120 120),(R Z7830 u108 108),(R u65 Z866 65)⟩,⟨Z1516,Z5705,Z1516,Z1516⟩,⟨Z2413,Z6688,Z2413,Z2413⟩,⟨Z3206,Z7143,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3430,Z7317,(R Z190 u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5184,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1791,(R Z5843 u120 120),Z1791,Z1791⟩,⟨Z2664,Z6834,Z2664,Z2664⟩⟩,⟨⟨(R u27 Z518 27),Z3754,(R Z7548 u108 108),(R u27 Z518 27)⟩,⟨(R u8 Z1209 8),Z5379,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2093 121),Z6055,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2856 u120 120),Z6927,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z703,(R Z4633 u120 120),(R Z7717 u108 108),Z703⟩,⟨(R u27 Z1397 27),(R Z5505 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),Z6490,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3069,Z7047,Z3069,Z3069⟩⟩,⟨⟨Z918,Z5082,Z7846,Z918⟩,⟨Z1543,Z5746,Z1543,Z1543⟩,⟨(R (R Z2457 u16 16) u40 40),Z6725,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3264,Z7166,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3269,Z7171,(R u1 Z5 1)⟩,⟨Z925,Z5088,Z7852,Z925⟩,⟨Z1548,Z5751,Z1548,Z1548⟩,⟨Z2464,Z6730,Z2464,Z2464⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3445,Z7338,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,(R Z5189 u120 120),Z1095,Z1095⟩,⟨(R Z1813 u97 97),(R Z5849 u120 120),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2669,(R Z6849 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u91 Z541 91),Z3762,Z7553,(R u91 Z541 91)⟩,⟨(R u8 Z1217 8),Z5384,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u121 Z2109 121),(R Z6073 u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2863,Z6947,Z2863,Z2863⟩⟩,⟨⟨(R u80 Z709 80),(R Z4711 u120 120),Z7722,(R u80 Z709 80)⟩,⟨(R u27 Z1403 27),Z5543,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),Z6512,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3076,Z7052,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3288,Z7227,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z971 91),(R Z5111 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1586 91),(R Z5775 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2563,Z6752,Z2563,Z2563⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3572,Z7368,(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),(R Z5273 u120 120),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5872,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u37 Z2706 37),Z6872,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z590 u16 16),Z3816,Z7640,(R Z590 u16 16)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5408 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,Z6122,Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z6979,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4963,Z7782,(R u80 Z755 80)⟩,⟨(R Z1473 u21 21),Z5609,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2361,Z6590,Z2361,Z2361⟩,⟨(R u121 Z3143 121),Z7090,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3327,Z7260,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1013,Z5137,Z1013,Z1013⟩,⟨(R u80 Z1640 80),Z5796,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2616,Z6774,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z443 65),Z3618,Z7392,(R u65 Z443 65)⟩,⟨Z1147,Z5315,Z1147,Z1147⟩,⟨(R u37 Z1915 37),Z5988,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2775,Z6890,Z2775,Z2775⟩⟩,⟨⟨Z644,Z3858,Z7673,Z644⟩,⟨Z1353,Z5447,Z1353,Z1353⟩,⟨Z2230,Z6160,Z2230,Z2230⟩,⟨(R u57 Z2948 57),Z7007,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z819 80),(R Z5032 u120 120),(R Z7819 u108 108),(R u80 Z819 80)⟩,⟨Z1505,Z5675,Z1505,Z1505⟩,⟨Z2392,Z6660,Z2392,Z2392⟩,⟨Z3193,Z7122,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z141,Z3384,Z7285,Z141⟩,⟨Z1037,Z5172,Z1037,Z1037⟩,⟨(R u98 Z1753 98),(R Z5824 u120 120),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2653,Z6820,Z2653,Z2653⟩⟩,⟨⟨Z497,Z3716,Z7517,Z497⟩,⟨(R u85 Z1188 85),Z5360,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1999 101),Z6022,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2813,Z6912,Z2813,Z2813⟩⟩,⟨⟨Z688,Z3882,Z7699,Z688⟩,⟨(R u91 Z1384 91),Z5486,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2247,(R Z6466 u108 108),Z2247,Z2247⟩,⟨(R u121 Z2981 121),Z7030,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z896,Z5065,Z7835,Z896⟩,⟨Z1526,Z5714,Z1526,Z1526⟩,⟨Z2421,Z6704,Z2421,Z2421⟩,⟨Z3211,(R Z7155 u108 108),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3273,Z7179,(R u1 Z10 1)⟩,⟨Z930,Z5093,Z930,Z930⟩,⟨(R u27 Z1554 27),Z5761,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2475 104),Z6736,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u8 Z263 8),Z3458,Z7342,(R u8 Z263 8)⟩,⟨Z1109,Z5199,Z1109,Z1109⟩,⟨Z1818,(R Z5853 u120 120),Z1818,Z1818⟩,⟨Z2676,Z6853,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z550 91),Z3778,Z7558,(R u91 Z550 91)⟩,⟨Z1228,Z5390,Z1228,Z1228⟩,⟨Z2121,Z6080,Z2121,Z2121⟩,⟨Z2870,Z6953,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z713 80),Z4727,Z7726,(R u80 Z713 80)⟩,⟨(R u91 Z1423 91),Z5569,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,Z6524,Z2341,Z2341⟩,⟨(R Z3101 u108 108),Z7059,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3294,Z7233,(R u1 Z38 1)⟩,⟨(R u91 Z980 91),Z5115,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1596 91),Z5780,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2577 98),Z6758,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u8 Z354 8),Z3591,(R Z7379 u108 108),(R u8 Z354 8)⟩,⟨(R u85 Z1129 85),Z5285,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1874 37),Z5957,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u101 Z2732 101),Z6876,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u80 Z596 80),Z3822,Z7654,(R u80 Z596 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5414 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,Z6128,Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R Z6985 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z761,Z5016,Z7786,Z761⟩,⟨(R u85 Z1481 85),Z5625,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2371,Z6600,Z2371,Z2371⟩,⟨Z3172,Z7094,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,(R Z7272 u108 108),(R u1 Z92 1)⟩,⟨Z1022,Z5157,Z1022,Z1022⟩,⟨(R u80 Z1644 80),Z5805,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2639,Z6778,Z2639,Z2639⟩⟩,⟨⟨Z475,Z3644,Z7396,Z475⟩,⟨Z1168,(R Z5323 u120 120),Z1168,Z1168⟩,⟨(R u37 Z1971 37),(R Z6004 u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2779,Z6896,Z2779,Z2779⟩⟩,⟨⟨(R Z665 u69 69),Z3862,Z7677,(R Z665 u69 69)⟩,⟨Z1357,Z5462,Z1357,Z1357⟩,⟨Z2234,Z6168,Z2234,Z2234⟩,⟨(R u57 Z2952 57),(R Z7018 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5042,(R Z7823 u108 108),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1509,(R Z5689 u120 120),Z1509,Z1509⟩,⟨Z2403,Z6674,Z2403,Z2403⟩,⟨Z3199,Z7126,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z176,Z3397,Z7289,Z176⟩,⟨Z1041,Z5177,Z1041,Z1041⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5832 u120 120),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2657,Z6825,Z2657,Z2657⟩⟩,⟨⟨Z501,Z3743,(R Z7532 u108 108),Z501⟩,⟨Z1194,(R Z5369 u120 120),Z1194,Z1194⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6028,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨Z2829,Z6916,Z2829,Z2829⟩⟩,⟨⟨(R Z692 u16 16),Z3887,Z7703,(R Z692 u16 16)⟩,⟨(R u91 Z1389 91),Z5492,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z6474,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7034,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z905,Z5070,Z7839,Z905⟩,⟨Z1533,Z5729,Z1533,Z1533⟩,⟨Z2432,Z6714,Z2432,Z2432⟩,⟨Z3234,Z7159,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3277,Z7186,(R u1 Z17 1)⟩,⟨Z934,(R Z5098 u120 120),Z934,Z934⟩,⟨(R u27 Z1564 27),Z5765,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),Z6742,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3495,Z7349,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1113,Z5213,Z1113,Z1113⟩,⟨Z1838,(R Z5863 u120 120),Z1838,Z1838⟩,⟨Z2688,(R Z6864 u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z558 91),Z3793,Z7562,(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),Z5397,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u98 Z2148 98),Z6088,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z2883 u40 40),Z6957,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z735,Z4929,Z7730,Z735⟩,⟨(R u91 Z1427 91),Z5578,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,Z6531,Z2348,Z2348⟩,⟨(R u57 Z3111 57),Z7064,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3306,Z7237,(R u65 Z62 65)⟩,⟨Z992,Z5127,Z992,Z992⟩,⟨Z1621,(R Z5785 u120 120),Z1621,Z1621⟩,⟨(R u98 Z2583 98),Z6762,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3599,Z7383,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1133,Z5292,Z1133,Z1133⟩,⟨(R u37 Z1885 37),Z5962,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),Z6880,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u80 Z608 80),Z3828,Z7658,(R u80 Z608 80)⟩,⟨Z1324,Z5429,Z1324,Z1324⟩,⟨(R Z2221 u108 108),(R Z6144 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2940 121),Z6989,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z776,Z5020,Z7790,Z776⟩,⟨(R u85 Z1488 85),(R Z5643 u120 120),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2379 u102 102),(R Z6640 u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3179,Z7112,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,(R Z7276 u108 108),(R u65 Z117 65)⟩,⟨Z1028,Z5162,Z1028,Z1028⟩,⟨(R u80 Z1649 80),(R Z5812 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2645,(R Z6799 u108 108),Z2645,Z2645⟩⟩,⟨⟨Z482,Z3651,(R Z7505 u108 108),Z482⟩,⟨(R u85 Z1178 85),Z5333,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6012,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6900,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3868,Z7681,(R Z670 u69 69)⟩,⟨(R u27 Z1372 27),Z5472,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨(R u121 Z2973 121),Z7022,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z840 1),Z5048,(R Z7827 u108 108),(R u1 Z840 1)⟩,⟨Z1513,Z5699,Z1513,Z1513⟩,⟨Z2408,Z6682,Z2408,Z2408⟩,⟨Z3203,Z7140,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z187,Z3415,Z7314,Z187⟩,⟨(R u85 Z1077 85),Z5181,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1786,Z5837,Z1786,Z1786⟩,⟨Z2661,Z6830,Z2661,Z2661⟩⟩,⟨⟨Z507,Z3749,Z7537,Z507⟩,⟨Z1206,Z5376,Z1206,Z1206⟩,⟨(R u57 Z2067 57),Z6040,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2853 u120 120),Z6923,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u80 Z700 80),Z4463,(R Z7714 u108 108),(R u80 Z700 80)⟩,⟨(R u91 Z1393 91),Z5500,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),Z6482,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7041,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z911,Z5077,Z7843,Z911⟩,⟨Z1539,Z5736,Z1539,Z1539⟩,⟨Z2438,Z6720,Z2438,Z2438⟩,⟨Z3260,Z7163,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3281,Z7209,(R u65 Z22 65)⟩,⟨(R u27 Z954 27),Z5103,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1572 27),Z5771,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,Z6746,Z2541,Z2541⟩⟩,⟨⟨(R u8 Z308 8),Z3531,Z7364,(R u8 Z308 8)⟩,⟨(R Z1119 u21 21),Z5220,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u98 Z1848 98),Z5868,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2698 u120 120),(R Z6868 u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z580,Z3810,(R Z7636 u108 108),Z580⟩,⟨(R (R Z1253 u72 72) u120 120),Z5401,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u98 Z2161 98),Z6096,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2916 57),(R Z6975 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4945,(R Z7777 u108 108),(R u80 Z751 80)⟩,⟨Z1447,(R Z5594 u120 120),Z1447,Z1447⟩,⟨Z2353,Z6578,Z2353,Z2353⟩,⟨(R u121 Z3136 121),Z7084,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3314 u120 120),Z7246,(R u65 Z66 65)⟩,⟨Z1005,Z5133,Z1005,Z1005⟩,⟨(R Z1631 u16 16),Z5789,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u98 Z2587 98),Z6768,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u1 Z411 1),Z3614,Z7388,(R u1 Z411 1)⟩,⟨Z1137,(R Z5303 u120 120),Z1137,Z1137⟩,⟨(R u101 Z1901 101),Z5981,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z6884,Z2753,Z2753⟩⟩,⟨⟨Z630,Z3835,(R Z7669 u108 108),Z630⟩,⟨Z1344,Z5438,Z1344,Z1344⟩,⟨Z2226,Z6152,Z2226,Z2226⟩,⟨(R u121 Z2944 121),Z7003,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z810 80),Z5026,Z7794,(R u80 Z810 80)⟩,⟨Z1501,Z5664,Z1501,Z1501⟩,⟨Z2383,(R Z6648 u108 108),Z2383,Z2383⟩,⟨Z3184,Z7116,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3376,Z7281,(R u65 Z127 65)⟩,⟨Z1033,(R Z5168 u120 120),Z1033,Z1033⟩,⟨Z1654,(R Z5819 u120 120),Z1654,Z1654⟩,⟨Z2649,Z6803,Z2649,Z2649⟩⟩,⟨⟨Z488,Z3665,Z7509,Z488⟩,⟨Z1183,Z5354,Z1183,Z1183⟩,⟨(R u101 Z1995 101),Z6018,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6906,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z678,Z3876,Z7685,Z678⟩,⟨(R u91 Z1380 91),Z5479,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,⟨(R u121 Z2977 121),Z7026,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5057,(R Z7831 u108 108),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1517,Z5709,Z1517,Z1517⟩,⟨Z2414,Z6694,Z2414,Z2414⟩,⟨Z3207,Z7144,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z191,Z3434,Z7332,Z191⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5185,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1799,Z5844,Z1799,Z1799⟩,⟨Z2665,Z6835,Z2665,Z2665⟩⟩,⟨⟨(R u27 Z522 27),Z3755,(R Z7549 u108 108),(R u27 Z522 27)⟩,⟨(R u8 Z1211 8),Z5380,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2096 121),Z6056,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2857 u120 120),Z6928,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z704,(R Z4659 u120 120),Z7718,Z704⟩,⟨(R u27 Z1398 27),Z5506,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z6492,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3070,Z7048,Z3070,Z3070⟩⟩,⟨⟨Z920,Z5083,Z7847,Z920⟩,⟨Z1544,(R Z5747 u120 120),Z1544,Z1544⟩,⟨(R Z2458 u16 16),Z6726,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3265,Z7167,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3270,Z7172,(R u1 Z6 1)⟩,⟨Z926,Z5089,Z926,Z926⟩,⟨Z1549,Z5752,Z1549,Z1549⟩,⟨(R u80 Z2465 80),Z6731,(R u80 Z2465 80),(R u80 Z2465 80)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3446,Z7339,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1106,Z5190,Z1106,Z1106⟩,⟨(R Z1814 u97 97),Z5850,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2670,Z6850,Z2670,Z2670⟩⟩,⟨⟨(R u91 Z544 91),Z3763,Z7554,(R u91 Z544 91)⟩,⟨(R u8 Z1218 8),(R Z5386 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2112 u97 97),(R Z6074 u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2864,Z6948,Z2864,Z2864⟩⟩,⟨⟨(R u80 Z710 80),(R Z4715 u120 120),Z7723,(R u80 Z710 80)⟩,⟨(R u27 Z1404 27),Z5550,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),Z6516,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3077,Z7054,Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z35,Z3289,Z7229,Z35⟩,⟨(R u91 Z973 91),Z5112,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1590 91),Z5776,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2570 98),Z6753,(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3574,Z7369,(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1126 85),Z5276,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 Z1860 98),Z5907,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u37 Z2708 37),Z6873,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z591 u16 16),Z3817,Z7641,(R Z591 u16 16)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5409,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2175,Z6123,Z2175,Z2175⟩,⟨(R u121 Z2933 121),Z6980,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z758 80),(R Z5008 u120 120),Z7783,(R u80 Z758 80)⟩,⟨(R u85 Z1475 85),Z5612,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2362,Z6594,Z2362,Z2362⟩,⟨(R u121 Z3144 121),Z7091,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3337,Z7262,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1016,(R Z5144 u120 120),Z1016,Z1016⟩,⟨Z1641,Z5799,Z1641,Z1641⟩,⟨Z2618,Z6775,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z450 65),Z3619,Z7393,(R u65 Z450 65)⟩,⟨Z1148,Z5320,Z1148,Z1148⟩,⟨Z1958,Z5994,Z1958,Z1958⟩,⟨Z2776,Z6892,Z2776,Z2776⟩⟩,⟨⟨Z647,Z3859,Z7674,Z647⟩,⟨Z1354,Z5451,Z1354,Z1354⟩,⟨Z2231,Z6162,Z2231,Z2231⟩,⟨(R u57 Z2949 57),Z7008,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z822 80),Z5033,(R Z7820 u108 108),(R u80 Z822 80)⟩,⟨Z1506,(R Z5676 u120 120),Z1506,Z1506⟩,⟨Z2394,Z6662,Z2394,Z2394⟩,⟨Z3194,Z7123,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3390,Z7286,(R u8 Z158 8)⟩,⟨Z1038,(R Z5174 u120 120),Z1038,Z1038⟩,⟨(R u98 Z1754 98),(R Z5828 u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2654,(R Z6822 u108 108),Z2654,Z2654⟩⟩,⟨⟨Z498,Z3727,Z7518,Z498⟩,⟨(R u85 Z1189 85),Z5361,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2000 101),Z6023,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2815,Z6913,Z2815,Z2815⟩⟩,⟨⟨Z689,Z3883,Z7700,Z689⟩,⟨(R u91 Z1385 91),Z5487,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2248,(R Z6468 u108 108),Z2248,Z2248⟩,⟨(R u121 Z2982 121),Z7031,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z898,Z5066,Z7836,Z898⟩,⟨Z1527,Z5716,Z1527,Z1527⟩,⟨Z2429,Z6706,Z2429,Z2429⟩,⟨Z3219,(R Z7156 u108 108),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3274,(R Z7181 u108 108),(R u1 Z13 1)⟩,⟨Z931,Z5094,Z931,Z931⟩,⟨(R u27 Z1558 27),Z5762,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6737,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨Z272,Z3460,Z7344,Z272⟩,⟨Z1110,Z5201,Z1110,Z1110⟩,⟨Z1826,Z5854,Z1826,Z1826⟩,⟨Z2677,Z6854,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z554 91),Z3784,Z7559,(R u91 Z554 91)⟩,⟨Z1229,Z5392,Z1229,Z1229⟩,⟨Z2129,Z6082,Z2129,Z2129⟩,⟨Z2872,Z6954,Z2872,Z2872⟩⟩,⟨⟨Z715,Z4731,Z7727,Z715⟩,⟨(R u91 Z1424 91),Z5570,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,Z6528,Z2342,Z2342⟩,⟨(R Z3102 u108 108),(R Z7061 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3297,Z7234,(R u1 Z40 1)⟩,⟨(R u91 Z982 91),Z5116,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1597 91),Z5782,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2579 98),Z6759,(R u98 Z2579 98),(R u98 Z2579 98)⟩⟩,⟨⟨(R u8 Z356 8),Z3593,(R Z7380 u108 108),(R u8 Z356 8)⟩,⟨(R u85 Z1130 85),Z5287,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1875 37),Z5958,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2734 101),Z6877,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u80 Z602 80),Z3823,Z7655,(R u80 Z602 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5415,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),Z6134,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2937 121),Z6986,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z764,(R Z5017 u120 120),Z7787,Z764⟩,⟨(R u85 Z1482 85),(R Z5628 u120 120),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2374,(R Z6630 u108 108),Z2374,Z2374⟩,⟨Z3173,Z7107,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,(R Z7273 u108 108),(R u1 Z101 1)⟩,⟨Z1025,Z5158,Z1025,Z1025⟩,⟨(R u80 Z1646 80),(R Z5807 u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2641,Z6794,Z2641,Z2641⟩⟩,⟨⟨Z478,Z3645,Z7397,Z478⟩,⟨(R u85 Z1175 85),Z5324,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1972 37),Z6006,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2784,Z6897,Z2784,Z2784⟩⟩,⟨⟨(R Z666 u69 69),Z3863,Z7678,(R Z666 u69 69)⟩,⟨Z1358,Z5465,Z1358,Z1358⟩,⟨Z2235,(R Z6208 u108 108),Z2235,Z2235⟩,⟨(R u57 Z2953 57),(R Z7019 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z5043 u120 120),(R Z7824 u108 108),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1510,Z5691,Z1510,Z1510⟩,⟨Z2404,Z6676,Z2404,Z2404⟩,⟨Z3200,Z7127,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z177,Z3399,Z7290,Z177⟩,⟨(R u85 Z1069 85),Z5178,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5834 u120 120),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2658,Z6826,Z2658,Z2658⟩⟩,⟨⟨Z504,Z3745,Z7533,Z504⟩,⟨Z1199,Z5370,Z1199,Z1199⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),Z6030,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,⟨Z2830,Z6918,Z2830,Z2830⟩⟩,⟨⟨(R Z697 u16 16),Z3888,Z7704,(R Z697 u16 16)⟩,⟨(R u91 Z1390 91),Z5493,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),Z6476,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7035,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z906,Z5071,Z7840,Z906⟩,⟨Z1536,Z5731,Z1536,Z1536⟩,⟨Z2433,Z6715,Z2433,Z2433⟩,⟨Z3257,Z7160,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3278,Z7187,(R u1 Z18 1)⟩,⟨Z935,Z5099,Z935,Z935⟩,⟨(R u27 Z1565 27),Z5767,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),Z6743,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3496,Z7350,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R (R Z1844 u34 34) u40 40),(R Z5864 u120 120),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨Z2693,(R Z6865 u108 108),Z2693,Z2693⟩⟩,⟨⟨Z560,Z3794,Z7563,Z560⟩,⟨(R (R Z1250 u72 72) u120 120),Z5398,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2150,Z6090,Z2150,Z2150⟩,⟨(R Z2884 u40 40),Z6958,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z738,Z4941,Z7731,Z738⟩,⟨(R u91 Z1428 91),Z5580,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2350,Z6532,Z2350,Z2350⟩,⟨(R u57 Z3112 57),Z7065,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3311 u120 120),Z7242,(R u65 Z63 65)⟩,⟨Z1001,Z5129,Z1001,Z1001⟩,⟨(R Z1627 u16 16),Z5786,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u98 Z2584 98),Z6763,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3602,Z7384,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1134,(R Z5294 u120 120),Z1134,Z1134⟩,⟨(R u37 Z1888 37),Z5964,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6881,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z615 u108 108),Z3829,Z7659,(R Z615 u108 108)⟩,⟨Z1327,Z5431,Z1327,Z1327⟩,⟨Z2222,Z6146,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z6990,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z804 80),Z5021,Z7791,(R u80 Z804 80)⟩,⟨(R u85 Z1493 85),(R Z5648 u120 120),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2380 u102 102),(R Z6642 u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3180,Z7113,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R Z7277 u108 108),(R u65 Z118 65)⟩,⟨Z1029,Z5163,Z1029,Z1029⟩,⟨Z1650,Z5814,Z1650,Z1650⟩,⟨Z2646,Z6800,Z2646,Z2646⟩⟩,⟨⟨Z484,Z3654,Z7506,Z484⟩,⟨Z1180,Z5342,Z1180,Z1180⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6014,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6901,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z671,Z3873,Z7682,Z671⟩,⟨(R u27 Z1377 27),Z5473,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2239,Z6274,Z2239,Z2239⟩,⟨(R u121 Z2974 121),Z7023,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z5051 u120 120),(R Z7828 u108 108),(R u65 Z859 65)⟩,⟨Z1514,(R Z5702 u120 120),Z1514,Z1514⟩,⟨Z2409,Z6684,Z2409,Z2409⟩,⟨Z3204,Z7141,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3417,Z7315,(R Z188 u72 72)⟩,⟨(R u85 Z1079 85),Z5182,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1787,(R Z5839 u120 120),Z1787,Z1787⟩,⟨Z2662,(R Z6832 u108 108),Z2662,Z2662⟩⟩,⟨⟨Z509,Z3750,Z7538,Z509⟩,⟨(R u8 Z1207 8),Z5377,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u57 Z2076 57),Z6053,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2854 u120 120),(R Z6925 u108 108),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u80 Z701 80),Z4557,(R Z7715 u108 108),(R u80 Z701 80)⟩,⟨Z1394,(R Z5503 u120 120),Z1394,Z1394⟩,⟨(R u101 Z2304 101),Z6484,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7044,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z913,Z5079,Z7844,Z913⟩,⟨Z1541,Z5737,Z1541,Z1541⟩,⟨Z2441,Z6722,Z2441,Z2441⟩,⟨Z3262,Z7164,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3282,Z7211,(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z5106,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1580 91),Z5772,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2542,Z6747,Z2542,Z2542⟩⟩,⟨⟨Z326,Z3564,Z7365,Z326⟩,⟨(R u85 Z1122 85),Z5221,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 Z1850 104),(R Z5869 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2699 u120 120),Z6869,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z581,Z3811,Z7637,Z581⟩,⟨Z1254,Z5403,Z1254,Z1254⟩,⟨Z2162,Z6100,Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4948 u120 120),(R Z7778 u108 108),(R u80 Z752 80)⟩,⟨Z1457,Z5596,Z1457,Z1457⟩,⟨Z2354,Z6582,Z2354,Z2354⟩,⟨(R u121 Z3137 121),Z7086,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3315 u120 120),Z7247,(R u65 Z67 65)⟩,⟨Z1008,(R Z5134 u120 120),Z1008,Z1008⟩,⟨(R Z1632 u16 16),(R Z5792 u120 120),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2589,Z6770,Z2589,Z2589⟩⟩,⟨⟨(R u65 Z434 65),Z3615,Z7389,(R u65 Z434 65)⟩,⟨Z1138,Z5306,Z1138,Z1138⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z5982,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2764,Z6885,Z2764,Z2764⟩⟩,⟨⟨Z640,Z3837,(R Z7670 u108 108),Z640⟩,⟨Z1345,Z5441,Z1345,Z1345⟩,⟨Z2227,Z6154,Z2227,Z2227⟩,⟨(R u121 Z2945 121),Z7004,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z813 80),Z5029,Z7795,(R u80 Z813 80)⟩,⟨Z1502,Z5671,Z1502,Z1502⟩,⟨Z2385,(R Z6652 u108 108),Z2385,Z2385⟩,⟨Z3186,Z7117,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3378,Z7282,(R u65 Z129 65)⟩,⟨Z1034,Z5169,Z1034,Z1034⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5820,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2650,Z6804,Z2650,Z2650⟩⟩,⟨⟨Z489,Z3666,Z7510,Z489⟩,⟨Z1184,Z5356,Z1184,Z1184⟩,⟨(R u101 Z1996 101),Z6019,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2806,Z6908,Z2806,Z2806⟩⟩,⟨⟨Z679,Z3879,Z7686,Z679⟩,⟨(R u91 Z1381 91),Z5481,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2243,Z6388,Z2243,Z2243⟩,⟨(R u121 Z2978 121),Z7027,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5058,(R Z7832 u108 108),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1518,Z5710,Z1518,Z1518⟩,⟨Z2415,Z6696,Z2415,Z2415⟩,⟨Z3208,(R Z7152 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3437,Z7334,(R Z192 u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5186,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1801,Z5845,Z1801,Z1801⟩,⟨Z2666,Z6836,Z2666,Z2666⟩⟩,⟨⟨(R u27 Z524 27),Z3756,(R Z7550 u108 108),(R u27 Z524 27)⟩,⟨(R u8 Z1213 8),Z5381,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2100 121),Z6060,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2858,Z6929,Z2858,Z2858⟩⟩,⟨⟨Z705,Z4667,Z7719,Z705⟩,⟨(R u27 Z1399 27),Z5507,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z6500,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3073,Z7049,Z3073,Z3073⟩⟩,⟨⟨Z922,(R Z5084 u120 120),Z7848,Z922⟩,⟨Z1545,(R Z5748 u120 120),Z1545,Z1545⟩,⟨(R (R Z2460 u16 16) u40 40),Z6727,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3266,Z7168,Z3266,Z3266⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37169 ok37169)
