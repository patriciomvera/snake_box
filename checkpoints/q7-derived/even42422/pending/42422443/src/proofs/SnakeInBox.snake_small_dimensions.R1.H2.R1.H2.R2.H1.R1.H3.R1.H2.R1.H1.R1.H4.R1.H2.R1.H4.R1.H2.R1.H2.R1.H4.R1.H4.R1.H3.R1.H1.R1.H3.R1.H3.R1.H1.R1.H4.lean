import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298276040562678857908) (lf 990900775847395398) (lf 57349)) (node (lf 55528088969251) (lf 3449251) (lf 55528088969251) (lf 55528088969251)) (node (lf 7121298999747529801888) (lf 9371900862525073948744) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332690051153) (lf 129757271130206) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 3288604687) (lf 9408965512754617893054) (lf 3288604687) (lf 3288604687)) (node (lf 11879620749) (lf 878307491728326696) (lf 11879620749) (lf 11879620749)) (node (lf 745551) (lf 16577511494) (lf 745551) (lf 745551)) (node (lf 108203214782563847118798886) (lf 8707854071681992327180) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 87971199107220) (lf 3277089) (lf 87971199107220) (lf 87971199107220)) (node (lf 33538661720085) (lf 1144024264971190283) (lf 33538661720085) (lf 33538661720085)) (node (lf 8043744303020015894674) (lf 87970325725196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040960235) (lf 882786896731209748) (lf 16040960235) (lf 16040960235))) (node (node (lf 1302559) (lf 3293521) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 8855337961075482624028) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255168603) (lf 127554087092256) (lf 8255168603) (lf 8255168603)) (node (lf 7584211025) (lf 792723699739787300) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1335429) (lf 1121531563521933496) (lf 1071978764487606352) (lf 1335429)) (node (lf 6912548903) (lf 878288798956634136) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 9372026963314640552008) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288929) (lf 666609716570521612) (lf 6510288929) (lf 6510288929))) (node (node (lf 14161240211) (lf 8389402689) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567662002214) (lf 963877534318641198) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925339) (lf 1112473779751305228) (lf 1925339) (lf 1925339)) (node (lf 66527500755045) (lf 6936696425724523053070) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 981886983818403986) (lf 3506479) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 319511) (lf 1144031966183538774) (lf 319511) (lf 319511)) (node (lf 134704470204565) (lf 90169483231246) (lf 134704470204565) (lf 134704470204565)) (node (lf 13429734148749317144652) (lf 8707854076080038838292) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 87421577519247) (lf 3277145) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472891) (lf 9371846796239801221150) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555767837) (lf 108863462883376) (lf 53332555767837) (lf 53332555767837)) (node (lf 132507057856689) (lf 7305793455477668479024) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 10000375941) (lf 16846119099) (lf 10000375941) (lf 10000375941)) (node (lf 89464347826477860678582308) (lf 878294296783290396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 56630687948871) (lf 9298240003512342544486) (lf 56630687948871) (lf 56630687948871)) (node (lf 59930162520133) (lf 720652911562194956) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131404458745999) (lf 1080971125033140276) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738445) (lf 1112510064172433428) (lf 14832738445) (lf 14832738445)) (node (lf 62129453998121) (lf 891790797451083790) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 33537319477261) (lf 3506491) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515577) (lf 1117024662070427760) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 103364025614356) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826572574767) (lf 990876586591518746) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 4362346527) (lf 3375461) (lf 4362346527) (lf 4362346527)) (node (lf 1564735) (lf 9150666016837537234984) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 130854501072956) (lf 139103322218701) (lf 139103322218701)) (node (lf 2007251) (lf 8781695110963702595632) (lf 2007251) (lf 2007251)))) (node (node (node (lf 122891) (lf 139104664527037) (lf 122891) (lf 122891)) (node (lf 1433763) (lf 878294296917508126) (lf 1433763) (lf 1433763)) (node (lf 57730333745223) (lf 10737836064) (lf 57730333745223) (lf 57730333745223)) (node (lf 134705812644037) (lf 8117450174931155845132) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14429642899) (lf 3408153) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 963877535526600768) (lf 132503030849705) (lf 132503030849705)) (node (lf 13893165199) (lf 891820490371940420) (lf 13893165199) (lf 13893165199)) (node (lf 136904835899593) (lf 8559982885914686996500) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 121506572230805) (lf 3342661) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526425) (lf 9372026936926361485336) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769429) (lf 10335420442) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773452463) (lf 8117414157129253093408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106113677893785) (lf 3162479) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 9371846814931498893376) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664121374) (lf 720976) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389566565) (lf 8707755023276515573828) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 548869) (lf 974935) (lf 8707854103567829532742) (lf 548869)) (node (lf 10773132748219717271556) (lf 3187075) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 869299194036617376) (lf 9298167929425630068808) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510338137) (lf 130857722298476) (lf 6510338137) (lf 6510338137))) (node (node (lf 5436088333) (lf 8523849793) (lf 5436088333) (lf 5436088333)) (node (lf 15906250893) (lf 1008913530189774888) (lf 15906250893) (lf 15906250893)) (node (lf 876611) (lf 2023504) (lf 876611) (lf 876611)) (node (lf 128108608643271) (lf 8781713105571002810380) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 101165808427156) (lf 3227941) (lf 101165808427156) (lf 101165808427156)) (node (lf 93091568007182266614972436) (lf 1008922877850550356) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51133264076821) (lf 107761535320076) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040943843) (lf 8707745989688981749780) (lf 16040943843) (lf 16040943843))) (node (node (lf 52229017165839) (lf 3391829) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860085) (lf 9371909845535072895004) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967087323) (lf 103365099356196) (lf 14967087323) (lf 14967087323)) (node (lf 62129722695761) (lf 882795692824231972) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1597575) (lf 2056315) (lf 1062970465587003480) (lf 1597575)) (node (lf 11342766243) (lf 878304192119652376) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115943859833552900) (lf 9371954913417183887446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709958095008) (lf 8781316788803793485836) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 46731190542357) (lf 7584096321) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 1080971124630487086) (lf 11879702695) (lf 11879702695)) (node (lf 7315529805) (lf 846775145632071692) (lf 7315529805) (lf 7315529805)) (node (lf 62129454243913) (lf 7231862345302922264590) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 18143888236557) (lf 3473717) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515687) (lf 1117015865977405536) (lf 1515687) (lf 1515687)) (node (lf 1098995421161226388) (lf 108861181181966) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104127639781) (lf 720660608680460314) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 8191075032088930599054) (lf 3244381) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021021) (lf 7896017203845363302440) (lf 139100906021021) (lf 139100906021021)) (node (lf 105180088500219139439820828) (lf 122057602613296) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 132507124990128) (lf 8560172052492199690288) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 13221666949) (lf 8389566573) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786848227364) (lf 878307490923020316) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 98531217821735768159698950) (lf 9372081032898448162936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930430971941) (lf 7231862344203410636812) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7822230220957683957892) (lf 3260685) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 878307492936286266) (lf 3288719401) (lf 3288719401)) (node (lf 5436465223) (lf 1112510064575086618) (lf 5436465223) (lf 5436465223)) (node (lf 132506789404901) (lf 999877188910710798) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 51129237020685) (lf 3350935) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639541) (lf 1135043458626453624) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553853078) (lf 9932832788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 110620845065368920025317422) (lf 6493992592248802672672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4362346525) (lf 3359079) (lf 4362346525) (lf 4362346525)) (node (lf 8523358271) (lf 9298239972726016966702) (lf 8523358271) (lf 8523358271)) (node (lf 8265136760400524181660) (lf 120959433146436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2056419) (lf 8117450201319434911804) (lf 2056419) (lf 2056419)))) (node (node (node (lf 112160656171140) (lf 1139548161054703804) (lf 112160656171140) (lf 112160656171140)) (node (lf 128655344124066) (lf 878307491057238046) (lf 128655344124066) (lf 128655344124066)) (node (lf 57730333810761) (lf 12013830180) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307497435301) (lf 8117459182130410602508) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1253401) (lf 3162395) (lf 1253401) (lf 1253401)) (node (lf 16174817457) (lf 1080971125838446656) (lf 16174817457) (lf 16174817457)) (node (lf 6510223439) (lf 1112516664463523908) (lf 6510223439) (lf 6510223439)) (node (lf 136905372803241) (lf 8117288049742616723476) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 88521223348365) (lf 3260743) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622809) (lf 7084360458003596869660) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 127553684439066) (lf 66526426865689) (lf 66526426865689)) (node (lf 8855513644349823500462) (lf 8707745996286051516448) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 864779649745649816) (lf 3285391) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581121) (lf 8855446067257749012544) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 15838576720) (lf 123710025162911) (lf 123710025162911)) (node (lf 7852564533) (lf 1062957271447371844) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 548871) (lf 2023639) (lf 120952453791824) (lf 548871)) (node (lf 10773348927599102173188) (lf 3441021) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 581699) (lf 9150611991234194735176) (lf 581699) (lf 581699)) (node (lf 53332555800657) (lf 8117206980551277395980) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1812111379) (lf 8523751521) (lf 1812111379) (lf 1812111379)) (node (lf 15906349197) (lf 1116999921246863400) (lf 15906349197) (lf 15906349197)) (node (lf 1679555) (lf 14899634270) (lf 1679555) (lf 1679555)) (node (lf 131407143526599) (lf 666610815545278478) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 85232590957989897477251082) (lf 3408169) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702322458773) (lf 1117009268907638868) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 120955675049996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056427) (lf 81369766690836) (lf 2056427) (lf 2056427))) (node (node (lf 86441664369572614550798350) (lf 3359063) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723839311901) (lf 9371954881531346681884) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967070931) (lf 11006574628) (lf 14967070931) (lf 14967070931)) (node (lf 62129722499121) (lf 990882084149657636) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 873787397950718084) (lf 8523833403) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 963877532842246168) (lf 11745419427) (lf 11745419427)) (node (lf 117111478853765) (lf 9298240000213807661152) (lf 117111478853765) (lf 117111478853765)) (node (lf 106993846205060452603936802) (lf 693631313797922828) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 83418980732527781374738436) (lf 14167657960940944228416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403519221927) (lf 878304193998700596) (lf 131403519221927) (lf 131403519221927)) (node (lf 5167947789) (lf 135799081926668) (lf 5167947789) (lf 5167947789)) (node (lf 57731273269289) (lf 7231970431693979353102) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 33537051025429) (lf 3408183) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466519) (lf 1080989267981631588) (lf 1466519) (lf 1466519)) (node (lf 48934106587207) (lf 122055320911886) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175177933) (lf 7231916395095520575514) (lf 16175177933) (lf 16175177933))) (node (node (lf 8191210140077751713934) (lf 3162463) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 8855337967672552390696) (lf 12953559197) (lf 12953559197)) (node (lf 105181121531399715324264476) (lf 107764756545596) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 958563) (lf 891809489148756016) (lf 958563) (lf 958563)))) (node (node (node (lf 4764917767) (lf 8389369917) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160357) (lf 1008892084880957468) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 16577036300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162274341) (lf 8117360102938608271372) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5838675991) (lf 3522835) (lf 5838675991) (lf 5838675991)) (node (lf 4362477609) (lf 1008913531397734458) (lf 4362477609) (lf 4362477609)) (node (lf 6375989319) (lf 882795694904606756) (lf 6375989319) (lf 6375989319)) (node (lf 132506789404873) (lf 5903651739295679725588) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 85837127663781805736280084) (lf 3506497) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825541145) (lf 7379400274593406222360) (lf 3825541145) (lf 3825541145)) (node (lf 66526426882133) (lf 129752305074196) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203907735787) (lf 8707601881097975398432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 53330676293657) (lf 3228009) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243487) (lf 9371846808334429126708) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 130855037943876) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1859763) (lf 8191246184813662093372) (lf 1859763) (lf 1859763)))) (node (node (node (lf 95668115988614) (lf 1139544861982818492) (lf 95668115988614) (lf 95668115988614)) (node (lf 1941681) (lf 1008913529518686238) (lf 1941681) (lf 1941681)) (node (lf 127556839325892) (lf 12616958003) (lf 127556839325892) (lf 127556839325892)) (node (lf 8707908163813707907236) (lf 990868890010124300) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10330573015638421454868) (lf 3326235) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 483379) (lf 954873085252239432) (lf 483379) (lf 483379)) (node (lf 101553901350691461298487368) (lf 12013207632) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9150666052579048063144) (lf 792714903646765076) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 121506840682637) (lf 3244363) (lf 121506840682637) (lf 121506840682637)) (node (lf 94905178124558541550665754) (lf 7896071240443822080028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 96767761055776) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1974385) (lf 1071944679627030560) (lf 1974385) (lf 1974385))) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (node (lf 4362575921) (lf 8855473088855513284672) (lf 4362575921) (lf 4362575921)) (node (lf 9371954918371161194702) (lf 15570108504) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16712114389) (lf 8707854102468317904964) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 548899) (lf 8121032793) (lf 999920069864292432) (lf 548899)) (node (lf 15369412773) (lf 3277185) (lf 15369412773) (lf 15369412773)) (node (lf 1630403) (lf 9150620998433449492552) (lf 1630403) (lf 1630403)) (node (lf 53332555735073) (lf 5903624713299868942348) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10134659219) (lf 8389599329) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060943) (lf 878304193596047406) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794255) (lf 15839158380) (lf 1794255) (lf 1794255)) (node (lf 9076843046387410583718) (lf 7231817309306648477710) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 120409073901723) (lf 3522857) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002839869819446395028) (lf 1026938375871692886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 130851279847436) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727060930661) (lf 1071938082557263892) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 122606352326811) (lf 3490135) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658900734477227950108) (lf 9298275991627431346204) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16846119067) (lf 129753378816036) (lf 16846119067) (lf 16846119067)) (node (lf 111225344864161882050265136) (lf 1071946878650286116) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 4630618117) (lf 16980598971) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 1116999920173121560) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 8855473108646722584676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 8559982881516640485388) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 117108525703317) (lf 3326211) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745419407) (lf 963877534721294388) (lf 11745419407) (lf 11745419407)) (node (lf 14832738501) (lf 135799216144398) (lf 14832738501) (lf 14832738501)) (node (lf 66527500738601) (lf 8117450176030667472910) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 51131384569883) (lf 3522871) (lf 51131384569883) (lf 51131384569883)) (node (lf 1368215) (lf 1080990367493259366) (lf 1368215) (lf 1368215)) (node (lf 103367511432038939215151126) (lf 84672327663636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856929895) (lf 882790194729222170) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 35736342749213) (lf 3318163) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980091061) (lf 8855464068462118993960) (lf 16980091061) (lf 16980091061)) (node (lf 121510733455517) (lf 120958896275516) (lf 121510733455517) (lf 121510733455517)) (node (lf 111830139851395718072385586) (lf 1062946276331094064) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 13355835527) (lf 139105067180253) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881915957412) (lf 1080971123422527516) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 48933166964805) (lf 16577052686) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474425509) (lf 8117414146134136815628) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10671562903) (lf 3277077) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 1135014320964337722) (lf 11879702697) (lf 11879702697)) (node (lf 6375989263) (lf 135801497845808) (lf 6375989263) (lf 6375989263)) (node (lf 128108608430249) (lf 7305604288900155785236) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 103914654638235) (lf 3195205) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622761) (lf 7896071238244798824472) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882121) (lf 96767358402586) (lf 66526426882121) (lf 66526426882121)) (node (lf 140203907735759) (lf 8707655924293503942688) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 123705863954589) (lf 3244397) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575599) (lf 9371846811632964010042) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701855) (lf 122059079008326) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389599349) (lf 990895278289256508) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 927837191354310790) (lf 1148555360443678942) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1548429) (lf 1135014319085289502) (lf 1548429) (lf 1548429)) (node (lf 647245) (lf 13154803780) (lf 647245) (lf 647245)) (node (lf 1892455) (lf 990868890010189836) (lf 1892455) (lf 1892455))) (node (node (lf 10330573028833030774804) (lf 3440927) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1466531) (lf 1035937878545055816) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 1071986465699643500) (lf 14430150867) (lf 14430150867)) (node (lf 9150666052578913616040) (lf 8117414150532183326740) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 121508719730829) (lf 3178833) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325083) (lf 9298023790048298139676) (lf 12819325083) (lf 12819325083)) (node (lf 6241869907) (lf 10738073632) (lf 6241869907) (lf 6241869907)) (node (lf 62129856946225) (lf 8781650066171335786528) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15235063971) (lf 3539315) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421857) (lf 9372026958916594040896) (lf 106115691421857) (lf 106115691421857)) (node (lf 9371954918370892693662) (lf 127558113624156) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980549813) (lf 990900775847329862) (lf 16980549813) (lf 16980549813)))))) (node (node (node (node (node (lf 90117) (lf 991351) (lf 1044943972181147718) (lf 90117)) (node (lf 55528894275619) (lf 3473785) (lf 55528894275619) (lf 55528894275619)) (node (lf 869299194305118384) (lf 8855401035659521736776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338141) (lf 130856782774366) (lf 6510338141) (lf 6510338141))) (node (node (lf 5436088335) (lf 8523849849) (lf 5436088335) (lf 5436088335)) (node (lf 15906250917) (lf 900827139132686376) (lf 15906250917) (lf 15906250917)) (node (lf 876623) (lf 655411) (lf 876623) (lf 876623)) (node (lf 108203214755541699262988326) (lf 8781641047976964751372) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 828750302635278484) (lf 3326241) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93089501971846011145191444) (lf 1144024264971190339) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 90169349013516) (lf 1744981) (lf 1744981)) (node (lf 15906726115) (lf 8117450179329202356244) (lf 15906726115) (lf 15906726115))) (node (node (lf 18144022454287) (lf 3342673) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026781) (lf 9298059818845317169180) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087579) (lf 129753110380576) (lf 6376087579) (lf 6376087579)) (node (lf 7584210993) (lf 8707655926492527198244) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1597573) (lf 136905708437688) (lf 1062977062656868432) (lf 1597573)) (node (lf 6912532515) (lf 878294296514854936) (lf 6912532515) (lf 6912532515)) (node (lf 97926681115943860034904130) (lf 9372062992111659581512) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123710025212065) (lf 8117234002149041668108) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7748434236364146507923) (lf 8121098337) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11142328850567662002190) (lf 1008913530592428078) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1053962173398220994) (lf 1112477078286237708) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 57731273498697) (lf 720654011073822734) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 981886983952621714) (lf 3375413) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93696104730989123072213014) (lf 1026943873429831776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653364932) (lf 96766553096206) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13429788193594314408012) (lf 6936696432321592819738) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 122606218076303) (lf 3490139) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021045) (lf 9298239963929923944478) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 11811815472) (lf 68725987057693) (lf 68725987057693)) (node (lf 132507124990184) (lf 882802289357127728) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 11074117765) (lf 9372081034554964132026) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 878297595318222876) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 98531217821735768226848834) (lf 9298276037806919712880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930162520101) (lf 8117288045344570212364) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7822122132367603810436) (lf 3178765) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715618958) (lf 1116999922052169780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480269) (lf 1112492472388780058) (lf 15906480269) (lf 15906480269)) (node (lf 66527500509225) (lf 8191246159524894654478) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 51129505521677) (lf 3178813) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543157) (lf 1135039060579942512) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 107762072190996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826438324327) (lf 1071941381092147226) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6509830175) (lf 3391845) (lf 6509830175) (lf 6509830175)) (node (lf 4362592315) (lf 9372026945722454507560) (lf 4362592315) (lf 4362592315)) (node (lf 139103322218653) (lf 108864805060676) (lf 139103322218653) (lf 139103322218653)) (node (lf 2007219) (lf 8781713125362212110384) (lf 2007219) (lf 2007219)))) (node (node (node (lf 221195) (lf 139104664395965) (lf 221195) (lf 221195)) (node (lf 1532079) (lf 878297595452440606) (lf 1532079) (lf 1532079)) (node (lf 48933703852101) (lf 12013797408) (lf 48933703852101) (lf 48933703852101)) (node (lf 134705812644005) (lf 8560172032700990390284) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10671546503) (lf 3473689) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 1008913531800387648) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040845519) (lf 107764152729668) (lf 16040845519) (lf 16040845519)) (node (lf 136904835899561) (lf 6936696429023057936404) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 103914386186381) (lf 3162439) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 7895918118056491204636) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332377) (lf 10335485978) (lf 53332287332377) (lf 53332287332377)) (node (lf 140203773255855) (lf 8707709967489032486944) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 123705863938201) (lf 3211631) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 7896161332227578953792) (lf 12819226783) (lf 12819226783)) (node (lf 105785658228184424395685918) (lf 14764703824) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389566549) (lf 990899676335702084) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 90119) (lf 2040055) (lf 8707863110767084290118) (lf 90119)) (node (lf 10773348927599102173218) (lf 3219847) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 869298094524989600) (lf 9371954905720602493000) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 53332690018337) (lf 5682236762817187397644) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5436219405) (lf 8523817073) (lf 5436219405) (lf 5436219405)) (node (lf 12684927117) (lf 1026927928699289640) (lf 12684927117) (lf 12684927117)) (node (lf 876635) (lf 1466456) (lf 876635) (lf 876635)) (node (lf 131407277777095) (lf 5682263785514463297550) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269787) (lf 3309861) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 1026937276360065108) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 108861046964236) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846282987) (lf 891794095449096212) (lf 16846282987) (lf 16846282987))) (node (node (lf 52228882915343) (lf 3473749) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860061) (lf 8855446047466539712540) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853203) (lf 107763145932836) (lf 14832853203) (lf 14832853203)) (node (lf 62129722695729) (lf 8117450188125295378468) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1335443) (lf 8523849851) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 878307490654584856) (lf 11745435815) (lf 11745435815)) (node (lf 125907840344261) (lf 9150621006130030886998) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101313184) (lf 5903651734897633214476) (lf 15101313184) (lf 15101313184))) (node (node (lf 46732801155093) (lf 14167666970339759226976) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702671) (lf 1116999921649516590) (lf 11879702671) (lf 11879702671)) (node (lf 5436448781) (lf 1112492471449255948) (lf 5436448781) (lf 5436448781)) (node (lf 62129454243881) (lf 738668409583337486) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 33537319477275) (lf 3506485) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515671) (lf 1135030264486920288) (lf 1515671) (lf 1515671)) (node (lf 9003002017000365523092) (lf 9530114062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104396091621) (lf 8117288053041151606810) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559221) (lf 8486313014205142695976) (lf 12953559221) (lf 12953559221)) (node (lf 105181121531399715726983196) (lf 127555160834096) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 132507124957360) (lf 8707746005082144538672) (lf 132507124957360) (lf 132507124957360)))) (node (node (node (lf 13221798021) (lf 8389566557) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 900827138327379996) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 9395658764) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 738667310071709708) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7822230220957885309060) (lf 3293453) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 900827140340645946) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376005711) (lf 1112485875721568288) (lf 6376005711) (lf 6376005711)) (node (lf 136904835916005) (lf 1062927584633421838) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 51131384569877) (lf 3375425) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362543145) (lf 1144050657881211000) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 120956211920916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 110621361578709332567638062) (lf 6936714450018637217824) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6509830173) (lf 3408231) (lf 6509830173) (lf 6509830173)) (node (lf 4228341807) (lf 9372026949020989390894) (lf 4228341807) (lf 4228341807)) (node (lf 9298167940976811344028) (lf 122058944790596) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056403) (lf 8560172059089269456956) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1171471) (lf 1139548161054572732) (lf 1171471) (lf 1171471)) (node (lf 1450149) (lf 900827138461597726) (lf 1450149) (lf 1450149)) (node (lf 128106595147973) (lf 16577232932) (lf 128106595147973) (lf 128106595147973)) (node (lf 134705543946405) (lf 8191246158425383026700) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 48930482233365) (lf 3195163) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607913) (lf 1116999922857476160) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223433) (lf 1062957276212330564) (lf 6510223433) (lf 6510223433)) (node (lf 132506789159081) (lf 7231862348601457147924) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 103914654638229) (lf 3293511) (lf 103914654638229) (lf 103914654638229)) (node (lf 1531963) (lf 7379508363183486566428) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 129752707727386) (lf 66526963769369) (lf 66526963769369)) (node (lf 9372026984762365821102) (lf 891800693055733792) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1008894837821505688) (lf 3309935) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592305) (lf 9150593972437638709312) (lf 4362592305) (lf 4362592305)) (node (lf 140202833862815) (lf 15972810832) (lf 140202833862815) (lf 140202833862815)) (node (lf 7852433461) (lf 1071964470836330564) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 155659) (lf 2039929) (lf 122052099637328) (lf 155659)) (node (lf 15369281699) (lf 3539325) (lf 15369281699) (lf 15369281699)) (node (lf 680003) (lf 9298185943824139583560) (lf 680003) (lf 680003)) (node (lf 6510321753) (lf 8190993956846249820172) (lf 6510321753) (lf 6510321753))) (node (node (lf 5570207763) (lf 8523751489) (lf 5570207763) (lf 5570207763)) (node (lf 1062952877964951692) (lf 1135014319756378152) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1794253) (lf 16577708126) (lf 1794253) (lf 1794253)) (node (lf 131407143297191) (lf 8117234003248553295886) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 85232590957988797898440714) (lf 3424553) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 6936804533563976614036) (lf 1135023667417153620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 122055186694156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941613) (lf 990873288056635412) (lf 1941613) (lf 1941613))) (node (node (lf 86441664369572614550765582) (lf 3408215) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570810909) (lf 9298185919634883772444) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846151899) (lf 120957285662756) (lf 16846151899) (lf 16846151899)) (node (lf 7584161873) (lf 999889283538616356) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1089541) (lf 17114833147) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 1008913529116033048) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 9372026976508780085344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 693631314334793740) (lf 15504023779) (lf 15504023779))) (node (node (lf 83418980840616371454885892) (lf 3162371) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015240155279) (lf 878307492533633076) (lf 105015240155279) (lf 105015240155279)) (node (lf 7315628109) (lf 1112510063635562508) (lf 7315628109) (lf 7315628109)) (node (lf 66528037642341) (lf 7305757407988951777294) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 51129237069845) (lf 3424567) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564839) (lf 1117018065000661092) (lf 1564839) (lf 1564839)) (node (lf 52232775721031) (lf 127552879132686) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980484325) (lf 8117360110635189665818) (lf 16980484325) (lf 16980484325))) (node (node (lf 1318945) (lf 3211615) (lf 1318945) (lf 1318945)) (node (lf 16980123837) (lf 9150485872852442087464) (lf 16980123837) (lf 16980123837)) (node (lf 123709890978005) (lf 108864268189756) (lf 123709890978005) (lf 123709890978005)) (node (lf 958547) (lf 96762929479728) (lf 958547) (lf 958547)))) (node (node (node (lf 4765048839) (lf 68727329366077) (lf 4765048839) (lf 4765048839)) (node (lf 128105521225897) (lf 1008913529384468508) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466157489704943750) (lf 9529876494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 8707655913298387664908) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5838659603) (lf 3178773) (lf 5838659603) (lf 5838659603)) (node (lf 62126769446953) (lf 1026927929907249210) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731143) (lf 891811143516471332) (lf 7449731143) (lf 7449731143)) (node (lf 132506789404841) (lf 6493947549655459119124) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 85837127663781805736280076) (lf 3522881) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8120639529) (lf 7895909108658213191704) (lf 8120639529) (lf 8120639529)) (node (lf 48934106603545) (lf 130851816718356) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507192090799) (lf 7231916398394055458848) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6510092321) (lf 3309929) (lf 6510092321) (lf 6510092321)) (node (lf 8523341871) (lf 9371954894725486215220) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 13288210502) (lf 1826911) (lf 1826911)) (node (lf 1728691) (lf 8560181066288524214332) (lf 1728691) (lf 1728691)))) (node (node (node (lf 113260302033030) (lf 2089087) (lf 113260302033030) (lf 113260302033030)) (node (lf 1548453) (lf 1026927928028200990) (lf 1548453) (lf 1548453)) (node (lf 127556839325892) (lf 12617932860) (lf 127556839325892) (lf 127556839325892)) (node (lf 9003056068993060733092) (lf 999876089399083020) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 84628054252200188107210772) (lf 3490077) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 417811) (lf 963880284506996808) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 16576610384) (lf 5839167571) (lf 5839167571)) (node (lf 8855486620552901755048) (lf 792714904183635988) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 121508719763613) (lf 3260747) (lf 121508719763613) (lf 121508719763613)) (node (lf 105016045559963) (lf 8486367050803601473564) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297584074776) (lf 103364830920736) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 62129856946281) (lf 990879885126467616) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (node (lf 4362575905) (lf 9298194946625347829824) (lf 4362575905) (lf 4362575905)) (node (lf 8265145767599913156766) (lf 15838576728) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16712114357) (lf 8560289157077627813956) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 66527500640313) (lf 1044956066809086032) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 3309953) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 9371981927318366765128) (lf 1728707) (lf 1728707)) (node (lf 6510321697) (lf 6936642381429482881036) (lf 6510321697) (lf 6510321697))) (node (node (lf 10403094675) (lf 8389599297) (lf 10403094675) (lf 10403094675)) (node (lf 61026049777679) (lf 878307492130979886) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925327) (lf 16577822828) (lf 1925327) (lf 1925327)) (node (lf 9076870067985174806694) (lf 693632413309550606) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 837756402579759250) (lf 3359023) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857884217955877012) (lf 1080981571400237142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 81373390077966) (lf 134705007206597) (lf 134705007206597)) (node (lf 68726792429645) (lf 990873288056700948) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 88521357582479) (lf 3539287) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187765) (lf 9372062967922403770396) (lf 106115557187765) (lf 106115557187765)) (node (lf 9224371956933029675162) (lf 130852890460196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 132507192107241) (lf 1071946878650351652) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483200005) (lf 17114816747) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1135014318682636312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 9150621013826612281444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 6493974566855176880140) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226767) (lf 1008913530995081268) (lf 12819226767) (lf 12819226767)) (node (lf 15906480325) (lf 882803943187972116) (lf 15906480325) (lf 15906480325)) (node (lf 57731139051561) (lf 8560172033800502018062) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 18143888187405) (lf 3359035) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023591) (lf 1117019164512288870) (lf 2023591) (lf 2023591)) (node (lf 103367511405016791359471638) (lf 87970862596116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826572574827) (lf 8117450182627737239578) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214846489) (lf 3342687) (lf 2214846489) (lf 2214846489)) (node (lf 139100905971869) (lf 9150611973642008690728) (lf 139100905971869) (lf 139100905971869)) (node (lf 123709890928845) (lf 122058407919676) (lf 123709890928845) (lf 123709890928845)) (node (lf 2023669) (lf 1071953475720052784) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13355901063) (lf 139105067180221) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 1116999920441557020) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 12013699092) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497681093) (lf 8560136003903971360780) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10268893319) (lf 3326229) (lf 10268893319) (lf 10268893319)) (node (lf 12953460911) (lf 1144021520219095098) (lf 12953460911) (lf 12953460911)) (node (lf 7449731087) (lf 882808885621522483) (lf 7449731087) (lf 7449731087)) (node (lf 136905372803301) (lf 693635711844433940) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 121506840682651) (lf 3227973) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622745) (lf 8855301930079440338968) (lf 12416622745) (lf 12416622745)) (node (lf 48934106505241) (lf 103364428267546) (lf 48934106505241) (lf 48934106505241)) (node (lf 140203907735727) (lf 8781442900588476366880) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 106113677910169) (lf 3260781) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 9372026955618059157562) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418591) (lf 127556637229126) (lf 69825364418591) (lf 69825364418591)) (node (lf 8121131109) (lf 891820483728162884) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2214715405) (lf 1148555360443678910) (lf 2214715405) (lf 2214715405)) (node (lf 1941693) (lf 1144021518340046878) (lf 1941693) (lf 1941693)) (node (lf 630851) (lf 16577495108) (lf 630851) (lf 630851)) (node (lf 57731273482279) (lf 999876089399148556) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 88520954929301) (lf 3473695) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466515) (lf 1080973874818842696) (lf 1466515) (lf 1466515)) (node (lf 14698602707) (lf 78074720927756) (lf 14698602707) (lf 14698602707)) (node (lf 1925227) (lf 8560136008302017871892) (lf 1925227) (lf 1925227))) (node (node (lf 6936696433977169445004) (lf 3211601) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16845856923) (lf 7822320292945868685340) (lf 16845856923) (lf 16845856923)) (node (lf 8255152219) (lf 10738139168) (lf 8255152219) (lf 8255152219)) (node (lf 7584211049) (lf 8707908125872637149216) (lf 7584211049) (lf 7584211049))) (node (node (lf 1368227) (lf 3252619) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 9298276011418640646208) (lf 106115691323553) (lf 106115691323553)) (node (lf 9371950412022486253726) (lf 129757136912476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16443547861) (lf 999907975236288582) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 155653) (lf 1040503) (lf 1071965570348023878) (lf 155653)) (node (lf 55528894308389) (lf 3506553) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194305118368) (lf 9298122893429356281928) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332690051105) (lf 129757942218856) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 5436219407) (lf 8523849841) (lf 5436219407) (lf 5436219407)) (node (lf 12685025421) (lf 954870334661230632) (lf 12685025421) (lf 12685025421)) (node (lf 647179) (lf 1466448) (lf 647179) (lf 647179)) (node (lf 108203214782563847118569510) (lf 8707863078881247084556) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 101165338640532) (lf 3178789) (lf 101165338640532) (lf 101165338640532)) (node (lf 93091568025198314593337380) (lf 1144024269602144328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 96766418878476) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846266603) (lf 8191237155624174780436) (lf 16846266603) (lf 16846266603))) (node (node (lf 34636831121435) (lf 3342675) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311931) (lf 9371846795140289593372) (lf 68723839311931) (lf 68723839311931)) (node (lf 6107586587) (lf 130852622024736) (lf 6107586587) (lf 6107586587)) (node (lf 62129856716849) (lf 7231970443788607258660) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1204359) (lf 1121531563521933496) (lf 1071986461069115472) (lf 1204359)) (node (lf 6912598055) (lf 878297595049787416) (lf 6912598055) (lf 6912598055)) (node (lf 97926090784102505085681668) (lf 9372081006510169096264) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101313244) (lf 8559955859918876213260) (lf 15101313244) (lf 15101313244))) (node (node (lf 1220629) (lf 8121098305) (lf 1220629) (lf 1220629)) (node (lf 91277957943850287122137102) (lf 1026927929101942830) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448837) (lf 806234502648332300) (lf 5436448837) (lf 5436448837)) (node (lf 57731273498665) (lf 720654011610693646) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1286173) (lf 3391797) (lf 1286173) (lf 1286173)) (node (lf 1515699) (lf 1035951072684589152) (lf 1515699) (lf 1515699)) (node (lf 990909030104334484) (lf 103363622961166) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13429788191944845590604) (lf 7231844337501482516506) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 122606218043535) (lf 3178845) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107357) (lf 9372026940224896368670) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556701) (lf 11811881008) (lf 68725718556701) (lf 68725718556701)) (node (lf 1085498367919587504) (lf 882802289893998640) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 13221601413) (lf 2072701) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378440740) (lf 878300893853155356) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 98530627489893313900199942) (lf 9372063014101892137072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 55531981545509) (lf 8707583855704349605900) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7822230220957885309074) (lf 3195149) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 1135014320561684532) (lf 1450033) (lf 1450033)) (node (lf 1062970472097415308) (lf 882803943590625306) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 108807751488355205487820872) (lf 78071231807502) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 51131384602653) (lf 3277117) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825639465) (lf 1144046255204073539) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951382) (lf 108861583835156) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826438291503) (lf 999883785980543002) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214830105) (lf 3457381) (lf 2214830105) (lf 2214830105)) (node (lf 4362592303) (lf 9150422825756193669166) (lf 4362592303) (lf 4362592303)) (node (lf 139103053717661) (lf 13153992772) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 7305793462074738245692) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1155085) (lf 139104127525053) (lf 1155085) (lf 1155085)) (node (lf 1925295) (lf 878300893987373086) (lf 1925295) (lf 1925295)) (node (lf 57729796874309) (lf 10738393120) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474179749) (lf 8707745985290935238668) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14429708439) (lf 3490073) (lf 14429708439) (lf 14429708439)) (node (lf 12953460905) (lf 1026927930309902400) (lf 12953460905) (lf 12953460905)) (node (lf 14966972559) (lf 135802840088644) (lf 14966972559) (lf 14966972559)) (node (lf 128108474212521) (lf 7231844334202947633172) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 121506572230797) (lf 3211591) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416524441) (lf 8264852999531353325596) (lf 12416524441) (lf 12416524441)) (node (lf 66526426865737) (lf 120956614574106) (lf 66526426865737) (lf 66526426865737)) (node (lf 9372026984762366017742) (lf 8117450185926272122912) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 123708011454621) (lf 3244399) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 9150548936441364922432) (lf 17114325167) (lf 17114325167)) (node (lf 123710025162959) (lf 14898937936) (lf 123710025162959) (lf 123710025162959)) (node (lf 8389566517) (lf 999906875724660804) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 155655) (lf 2089207) (lf 8781650087062056714310) (lf 155655)) (node (lf 10773348921001831055364) (lf 3375485) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1597507) (lf 8486529204579442917448) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 6936615359831718608908) (lf 6510338129) (lf 6510338129))) (node (node (lf 5436219425) (lf 8523817057) (lf 5436219425) (lf 5436219425)) (node (lf 15906349221) (lf 1035935127954047016) (lf 15906349221) (lf 15906349221)) (node (lf 99740291233317385855844362) (lf 14765416540) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 131407277777063) (lf 6936642382528994508814) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 32437673631771) (lf 3326245) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996881045) (lf 1035944475614822484) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 9395896332) (lf 51132995510293) (lf 51132995510293)) (node (lf 1958123) (lf 8117459186528457113620) (lf 1958123) (lf 1958123))) (node (node (lf 86440483642843358226989070) (lf 3490133) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35738221977629) (lf 9150593952646429409308) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846135515) (lf 108862657576996) (lf 16846135515) (lf 16846135515)) (node (lf 7584194641) (lf 8707745998485074772004) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1597587) (lf 8389615707) (lf 1597587) (lf 1597587)) (node (lf 11342766215) (lf 900827138058944536) (lf 11342766215) (lf 11342766215)) (node (lf 112713432342661) (lf 9372026971011221946454) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101296800) (lf 6936669403027247153164) (lf 15101296800) (lf 15101296800))) (node (node (lf 46732801187861) (lf 14167666970339222224960) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 1135014320159031342) (lf 16040468655) (lf 16040468655)) (node (lf 6241755205) (lf 1112496869495832588) (lf 6241755205) (lf 6241755205)) (node (lf 66527500755017) (lf 7231916388498450808846) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 51129505521691) (lf 3522869) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564851) (lf 1144037463741677664) (lf 1564851) (lf 1564851)) (node (lf 1098999269653250196) (lf 9530179598) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16175177957) (lf 7305649328194964455450) (lf 16175177957) (lf 16175177957))) (node (node (lf 8191210140627843104910) (lf 3293533) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138589) (lf 8412616109902717845544) (lf 106115557138589) (lf 106115557138589)) (node (lf 105181121531399715726917660) (lf 129754184122416) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 132506990739632) (lf 8781532981377116962864) (lf 132506990739632) (lf 132506990739632)))) (node (node (node (lf 1105927) (lf 8389501021) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 954870333855924252) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489772093634) (lf 12013633548) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 64328745918533) (lf 7231916387398939181068) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1237015) (lf 3326221) (lf 1237015) (lf 1237015)) (node (lf 4362477615) (lf 954870335869190202) (lf 4362477615) (lf 4362477615)) (node (lf 7449747535) (lf 98417028759584) (lf 7449747535) (lf 7449747535)) (node (lf 128108608659657) (lf 1071934784022380558) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 51131384569869) (lf 3408193) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543129) (lf 1144052856904466556) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348821) (lf 122055723565076) (lf 53332287348821) (lf 53332287348821)) (node (lf 110621361578709332299202606) (lf 7231862355198526914592) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 4362346521) (lf 3457383) (lf 4362346521) (lf 4362346521)) (node (lf 4228341791) (lf 8855301945472603127860) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976811278492) (lf 127556503011396) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056371) (lf 891816085681651772) (lf 2056371) (lf 2056371)))) (node (node (node (lf 3154370575) (lf 1139548160517701820) (lf 3154370575) (lf 3154370575)) (node (lf 1548465) (lf 954870333990141982) (lf 1548465) (lf 1548465)) (node (lf 127556839325892) (lf 12013928496) (lf 127556839325892) (lf 127556839325892)) (node (lf 9003074085041039229124) (lf 8707754992490189996044) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 48932092846101) (lf 3244315) (lf 48932092846101) (lf 48932092846101)) (node (lf 1080969475564880040) (lf 1135014321366990912) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 7583965257) (lf 108863664291910) (lf 7583965257) (lf 7583965257)) (node (lf 136904835670185) (lf 738671708118220820) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 121506840682645) (lf 3162443) (lf 121506840682645) (lf 121506840682645)) (node (lf 11584834534455804051482) (lf 9371756723147742019612) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426767385) (lf 130852219371546) (lf 66526426767385) (lf 66526426767385)) (node (lf 9372026984762097385646) (lf 990879885126402080) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1008911880453079196) (lf 3342703) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592289) (lf 9298167925027583557696) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099679) (lf 14764703832) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980582645) (lf 1062957271447437380) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 286739) (lf 8121131097) (lf 129749620555856) (lf 286739)) (node (lf 12148088997) (lf 3383707) (lf 12148088997) (lf 12148088997)) (node (lf 811075) (lf 9371972920119112007752) (lf 811075) (lf 811075)) (node (lf 53332555800609) (lf 8707502790911056789516) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 5570256915) (lf 8523620417) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 1144021519011135528) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 15570722920) (lf 1925325) (lf 1925325)) (node (lf 9076870068535266394310) (lf 6493947546356924235790) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 85232590957989897410068490) (lf 3457321) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857885867424759972) (lf 1144030866671910996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 127552744914956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722712165) (lf 999880487445594132) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 88521357615255) (lf 3424599) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658630518499585720348) (lf 9150666010240467468316) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 14967070875) (lf 122056797306916) (lf 14967070875) (lf 14967070875)) (node (lf 7584161841) (lf 1044925280483409956) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1409392645) (lf 16980599019) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 1026927927625547800) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 9298276029010826690656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 8117261023746805940236) (lf 15772475619) (lf 15772475619))) (node (node (lf 99516071190675) (lf 3227907) (lf 99516071190675) (lf 99516071190675)) (node (lf 131404458762415) (lf 900827139937992756) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241755149) (lf 1112511163147206668) (lf 6241755149) (lf 6241755149)) (node (lf 62129454227497) (lf 8117414147233648443406) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 33537051025421) (lf 3473719) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 1135032463510175844) (lf 1564823) (lf 1564823)) (node (lf 52232775720983) (lf 129751902421006) (lf 52232775720983) (lf 52232775720983)) (node (lf 9298240007368016167116) (lf 7231970438291049119770) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 18144022470681) (lf 3244383) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472861) (lf 9371846801737359360040) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218715) (lf 12617121852) (lf 139103322218715) (lf 139103322218715)) (node (lf 811091) (lf 990888681219424304) (lf 811091) (lf 811091)))) (node (node (node (lf 10134610055) (lf 68726792364093) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802173604) (lf 1026927927893983260) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 12013649934) (lf 1646665) (lf 1646665)) (node (lf 107598678058756990325784612) (lf 7231970430594467725324) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5838725143) (lf 3195157) (lf 5838725143) (lf 5838725143)) (node (lf 7583703081) (lf 1080971125435793466) (lf 7583703081) (lf 7583703081)) (node (lf 5302181903) (lf 882803945067020336) (lf 5302181903) (lf 5302181903)) (node (lf 136904835915977) (lf 6936669407425293664276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 88521223397525) (lf 3547567) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639513) (lf 7084360455804573614104) (lf 8120639513) (lf 8120639513)) (node (lf 66526963769431) (lf 87971265249306) (lf 66526963769431) (lf 66526963769431)) (node (lf 140203907735783) (lf 792721500716531744) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87046201075363972919820312) (lf 3178861) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523341855) (lf 9372026952319524274228) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701911) (lf 13288276038) (lf 69825498701911) (lf 69825498701911)) (node (lf 9224480056518695862450) (lf 8707755018878469062716) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 113261375774854) (lf 8523735135) (lf 113261375774854) (lf 113261375774854)) (node (lf 1351821) (lf 1080971123556745246) (lf 1351821) (lf 1351821)) (node (lf 15570903238) (lf 12617441340) (lf 15570903238) (lf 15570903238)) (node (lf 9003074083391570215076) (lf 1062926485121794060) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10330573028832560988180) (lf 3359007) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1482931) (lf 1008916280780783688) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 129754385449040) (lf 6107603027) (lf 6107603027)) (node (lf 9150634525732254580904) (lf 8117360107336654782484) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 121506572181645) (lf 3293515) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107355) (lf 8855301932278463594524) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 107762877497376) (lf 1794139) (lf 1794139)) (node (lf 7584211053) (lf 999887084515426336) (lf 7584211053) (lf 7584211053))) (node (node (lf 11208532131) (lf 3391859) (lf 11208532131) (lf 11208532131)) (node (lf 4362477601) (lf 9150666030031676768320) (lf 4362477601) (lf 4362477601)) (node (lf 9371954918371161194654) (lf 15972810840) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980549861) (lf 8707908145663846449220) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1106053) (lf 113643491687329514818043960) (lf 1071977664975962192) (lf 1106053)) (node (lf 1368103) (lf 107215269134347) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 9150666034429723279432) (lf 1859779) (lf 1859779)) (node (lf 6510288977) (lf 7231790286609372577804) (lf 6510288977) (lf 6510288977))) (node (node (lf 14161191059) (lf 8389533793) (lf 14161191059) (lf 14161191059)) (node (lf 61027123585039) (lf 900827139535339566) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794243) (lf 15973376110) (lf 1794243) (lf 1794243)) (node (lf 1908841) (lf 693632413846421518) (lf 1908841) (lf 1908841))) (node (node (lf 981871590655615122) (lf 3440943) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 466983) (lf 1117010368419266646) (lf 466983) (lf 466983)) (node (lf 121510330671253) (lf 84671925010446) (lf 121510330671253) (lf 121510330671253)) (node (lf 110016824881924623630630988) (lf 8191345242015231868948) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 105014166282383) (lf 3211609) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953559227) (lf 9372080982320913285148) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 103365904662576) (lf 1810525) (lf 1810525)) (node (lf 132507192107185) (lf 7231970450385677025328) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4630683653) (lf 17114816731) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 1144021517937393688) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9150666049822886068324) (lf 1630279) (lf 1630279)) (node (lf 59930430972003) (lf 6936696424625011425292) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452239) (lf 1026927929504596020) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 1112496870032703508) (lf 13758931085) (lf 13758931085)) (node (lf 66528037642313) (lf 8707745986390446866446) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 33537319477269) (lf 3391803) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023575) (lf 1135033563021803622) (lf 2023575) (lf 2023575)) (node (lf 103367511432038939215052822) (lf 90169885884436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826572574823) (lf 8560172040397571784730) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 35736342749209) (lf 3514795) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980091037) (lf 8855473075661373751336) (lf 16980091037) (lf 16980091037)) (node (lf 139103322218709) (lf 127555966140476) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056437) (lf 990888681219489840) (lf 2056437) (lf 2056437)))) (node (node (node (lf 13356032135) (lf 139105067049149) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432255142) (lf 1135014318951071772) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 48933703852103) (lf 12013748250) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 8781496932788888633356) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14429659287) (lf 3293463) (lf 14429659287) (lf 14429659287)) (node (lf 16174686383) (lf 900827140743299136) (lf 16174686383) (lf 16174686383)) (node (lf 14966972615) (lf 882808889044140092) (lf 14966972615) (lf 14966972615)) (node (lf 132506789388489) (lf 693635712381304852) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86322065875085) (lf 3260741) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 9298023787849274884120) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882073) (lf 107762474844186) (lf 66526426882073) (lf 66526426882073)) (node (lf 131407411994799) (lf 7231970441589584003104) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 123705863954585) (lf 3309933) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 8412616123096857378880) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424664186958) (lf 129755660517446) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8121131093) (lf 891820484265033796) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 3288457229) (lf 1148555360443547838) (lf 3288457229) (lf 3288457229)) (node (lf 1941645) (lf 878297596123529256) (lf 1941645) (lf 1941645)) (node (lf 745549) (lf 13288128563) (lf 745549) (lf 745549)) (node (lf 61029942616135) (lf 8191345237617185357836) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 101715631349909) (lf 3490079) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 1117002671837872200) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 81373255860236) (lf 14430134419) (lf 14430134419)) (node (lf 7449976939) (lf 7305793440084505690132) (lf 7449976939) (lf 7449976939))) (node (node (lf 8117414157133615939724) (lf 3244369) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 7896107269240841109532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869851) (lf 120957017227296) (lf 6241869851) (lf 6241869851)) (node (lf 62129856913489) (lf 8781713116566119088160) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1859747) (lf 3375481) (lf 1859747) (lf 1859747)) (node (lf 106115557105825) (lf 9372062987713613070400) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843297) (lf 130856648556636) (lf 1843297) (lf 1843297)) (node (lf 16443547829) (lf 1062958370958999622) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 286725) (lf 974951) (lf 8191345269503022563398) (lf 286725)) (node (lf 55528894275589) (lf 3539321) (lf 55528894275589) (lf 55528894275589)) (node (lf 869299194305052832) (lf 9371909869724328706120) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 53332690018385) (lf 130857453863016) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 3288604685) (lf 8523849825) (lf 3288604685) (lf 3288604685)) (node (lf 15906349233) (lf 963877533915988008) (lf 15906349233) (lf 15906349233)) (node (lf 745539) (lf 974928) (lf 745539) (lf 745539)) (node (lf 131407277777123) (lf 8781695091172493295628) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 101165808427158) (lf 3195173) (lf 101165808427158) (lf 101165808427158)) (node (lf 93091568025198314593337364) (lf 963886881576763476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076869) (lf 103363488743436) (lf 51133264076869) (lf 51133264076869)) (node (lf 1941739) (lf 8560172037099036901396) (lf 1941739) (lf 1941739))) (node (node (lf 52229017165851) (lf 3375445) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504349) (lf 8265105201110486532124) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608357357961242) (lf 96768029491236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7584194665) (lf 882795692287361060) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1335431) (lf 136905708339384) (lf 999920069864292440) (lf 1335431)) (node (lf 6912532487) (lf 878300893584719896) (lf 6912532487) (lf 6912532487)) (node (lf 97926681079912863791333380) (lf 9372026969911710318676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095008) (lf 8707529812508821061644) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 29139004497941) (lf 8120967233) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142328850567594819598) (lf 1035935128356700206) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241787981) (lf 1112485874379390988) (lf 6241787981) (lf 6241787981)) (node (lf 66528037642343) (lf 6493992582353198022670) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 18143888236565) (lf 3424565) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564857) (lf 1080987068958376032) (lf 1564857) (lf 1564857)) (node (lf 1098999269653364884) (lf 107761669537806) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13429788193594314358860) (lf 720660608143589402) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 122608365592719) (lf 3195229) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091067) (lf 7379508369780556333096) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715726983244) (lf 120958090969136) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1085498367919587504) (lf 8117450194722365145136) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 11074183301) (lf 8389615725) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786848227366) (lf 878304192388087836) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 98531217785703672605851654) (lf 9372081028500401651824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971973) (lf 6936714439023520940044) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 7822230218758660702340) (lf 3244301) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 1144021519816441908) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 1112496870435356698) (lf 1695823) (lf 1695823)) (node (lf 108807456308923179341512744) (lf 990869989521752078) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 33537050976269) (lf 3309885) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825639449) (lf 1144046259834699888) (lf 3825639449) (lf 3825639449)) (node (lf 1108003719927611542) (lf 9932767252) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 110621361578709332567834702) (lf 8191345245313766752282) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 35736342732825) (lf 3539301) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592287) (lf 9371846805035894243374) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976811344076) (lf 13154058308) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023603) (lf 882808886963765308) (lf 2023603) (lf 2023603)))) (node (node (node (lf 9887797112474035109892) (lf 1139548161054703836) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12550791331) (lf 878304192522305566) (lf 12550791331) (lf 12550791331)) (node (lf 57730333745221) (lf 16577200160) (lf 57730333745221) (lf 57730333745221)) (node (lf 134706081079493) (lf 891789697402585100) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7895918115861830975622) (lf 3522841) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686377) (lf 1035935129564659776) (lf 16174686377) (lf 16174686377)) (node (lf 16040714383) (lf 1044942877702815812) (lf 16040714383) (lf 16040714383)) (node (lf 136905372803273) (lf 720657309608706068) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 121508719730843) (lf 3227975) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622825) (lf 9371657643955939688476) (lf 16711622825) (lf 16711622825)) (node (lf 48933972287513) (lf 122056126218266) (lf 48933972287513) (lf 48933972287513)) (node (lf 9372026984762366017710) (lf 8560172043696106668064) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 123708011454617) (lf 3260783) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 9298122889031309770816) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862871) (lf 15570108496) (lf 140202833862871) (lf 140202833862871)) (node (lf 7852564565) (lf 1044942872669454404) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 286727) (lf 2023655) (lf 8707908146763358076998) (lf 286727)) (node (lf 10773348927598900822020) (lf 3416479) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 8855464086054305038408) (lf 565315) (lf 565315)) (node (lf 53332689952801) (lf 7231763265011608305676) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1204243) (lf 8523817025) (lf 1204243) (lf 1204243)) (node (lf 15906152589) (lf 1080971124227833896) (lf 15906152589) (lf 15906152589)) (node (lf 1695949) (lf 16577691740) (lf 1695949) (lf 1695949)) (node (lf 128108608413863) (lf 7231790287708884205582) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 85232590831888008332066826) (lf 3375401) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134702859460757) (lf 1080980471888609364) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 9395961868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1925347) (lf 8191246162823429537812) (lf 1925347) (lf 1925347))) (node (node (lf 86441664369572614550798358) (lf 3539285) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311925) (lf 9298167905236374257692) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853147) (lf 11006509092) (lf 14832853147) (lf 14832853147)) (node (lf 7584194609) (lf 90165859713060) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1597603) (lf 8389615675) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 954870333587488792) (lf 15503532199) (lf 15503532199)) (node (lf 125908377215173) (lf 9150666047623862812768) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 7231817308207136849932) (lf 6913040483) (lf 6913040483))) (node (node (lf 83417800140907063963435012) (lf 14167666968140198969408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524477583) (lf 1144021519413788718) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315497029) (lf 98415686582284) (lf 7315497029) (lf 7315497029)) (node (lf 66527500754985) (lf 8707655914397899292686) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 15944730714125) (lf 3359031) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466535) (lf 1035953271707844708) (lf 1466535) (lf 1466535)) (node (lf 1761367) (lf 120955809267726) (lf 1761367) (lf 1761367)) (node (lf 16980517101) (lf 738675006653104154) (lf 16980517101) (lf 16980517101))) (node (node (lf 8191210140627843072142) (lf 3342685) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472885) (lf 8486403086197690269736) (lf 139101174472885) (lf 139101174472885)) (node (lf 105181121517887267174711324) (lf 130853695766576) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1007733) (lf 891809488611885104) (lf 1007733) (lf 1007733)))) (node (node (node (lf 4764852231) (lf 8389500989) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289445) (lf 963877533110681628) (lf 128104984289445) (lf 128104984289445)) (node (lf 7896134315035445444742) (lf 9396215820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 64328745918501) (lf 792710505600253964) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 2080579607) (lf 3162383) (lf 2080579607) (lf 2080579607)) (node (lf 7583703087) (lf 963877535123947578) (lf 7583703087) (lf 7583703087)) (node (lf 5436465167) (lf 135800424103968) (lf 5436465167) (lf 5436465167)) (node (lf 136905372803303) (lf 999877188910776334) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 85835946946058649289785356) (lf 3440961) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8120705081) (lf 7084252369413516525592) (lf 8120705081) (lf 8120705081)) (node (lf 48934106603593) (lf 127553281785876) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507192090855) (lf 8560027928508030550048) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6509830169) (lf 3539303) (lf 6509830169) (lf 6509830169)) (node (lf 8523341883) (lf 9371810779537410097204) (lf 8523341883) (lf 8523341883)) (node (lf 9298154428528259072156) (lf 129755526299716) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1859795) (lf 8117459208518689669180) (lf 1859795) (lf 1859795)))) (node (node (node (lf 81605370723245044522893318) (lf 9335178535360133824700) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450125) (lf 963877533244899358) (lf 1450125) (lf 1450125)) (node (lf 13490503876) (lf 16577331248) (lf 13490503876) (lf 13490503876)) (node (lf 9003074085041039229092) (lf 76971720179724) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10330428900450345598996) (lf 3277083) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 434227) (lf 1144021520621748288) (lf 434227) (lf 434227)) (node (lf 7584096337) (lf 1071965574978715718) (lf 7584096337) (lf 7584096337)) (node (lf 9150666052579048063176) (lf 8117306064141126238228) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 103914654638221) (lf 3195211) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104751533025091634) (lf 7822284264148849655836) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 103972048137830297584173128) (lf 90170691190816) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9372022478413690945710) (lf 999887084515360800) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1008911880453062808) (lf 3441009) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 9371954901322555981888) (lf 35738221944865) (lf 35738221944865)) (node (lf 140202699579551) (lf 14898937944) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712114405) (lf 8560280149878373056580) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 548883) (lf 66528306077785) (lf 130849266401360) (lf 548883)) (node (lf 15369314469) (lf 3211649) (lf 15369314469) (lf 15369314469)) (node (lf 1614019) (lf 8855473093253559795784) (lf 1614019) (lf 1614019)) (node (lf 6510321745) (lf 5682263784414951669772) (lf 6510321745) (lf 6510321745))) (node (node (lf 82814444134824463330082835) (lf 8389599345) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189316623) (lf 878300895061114926) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695939) (lf 16577790056) (lf 1695939) (lf 1695939)) (node (lf 9076870068535266394278) (lf 6936669404126758780942) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 102815008792731) (lf 3506473) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759956) (lf 1008923977362178134) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785989) (lf 129751768203276) (lf 121510330785989) (lf 121510330785989)) (node (lf 68726792478821) (lf 1062930883168305172) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 88521357615247) (lf 3473751) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658900736126696767516) (lf 9372026939125384740892) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 14698569883) (lf 127554355527716) (lf 14698569883) (lf 14698569883)) (node (lf 7583965233) (lf 1062939679261327396) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 2483134469) (lf 16980599003) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1080971123154092056) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 9372063005305799114848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 8191048000041778364428) (lf 15504007331) (lf 15504007331))) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221903) (lf 954870335466537012) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315496973) (lf 98415820800014) (lf 7315496973) (lf 7315496973)) (node (lf 66527500738633) (lf 882783597659455502) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 51129237069837) (lf 3506487) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023615) (lf 1144039662764933220) (lf 2023615) (lf 2023615)) (node (lf 52232641470535) (lf 130851414065166) (lf 52232641470535) (lf 52232641470535)) (node (lf 1957999) (lf 8117414153830718210074) (lf 1957999) (lf 1957999))) (node (node (lf 2214846493) (lf 3277151) (lf 2214846493) (lf 2214846493)) (node (lf 12685058205) (lf 8486529186987256873000) (lf 12685058205) (lf 12685058205)) (node (lf 139103053766869) (lf 12617187388) (lf 139103053766869) (lf 139103053766869)) (node (lf 679987) (lf 999895880608383024) (lf 679987) (lf 679987)))) (node (node (node (lf 11208351879) (lf 114852565098911132447113276) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 1080949679992627228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 9530433550) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425541) (lf 7305757406889440149516) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 84023517438318590189256710) (lf 3227925) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583834161) (lf 1116999922454822970) (lf 7583834161) (lf 7583834161)) (node (lf 7449862223) (lf 98418102501424) (lf 7449862223) (lf 7449862223)) (node (lf 136904835915945) (lf 7231817312605183361044) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88521223397517) (lf 3178821) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 7379508360984463310872) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 90170288537626) (lf 53332287348761) (lf 53332287348761)) (node (lf 132507192058031) (lf 8117360113933724549152) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 106113677910173) (lf 3195245) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 8855301948771138011194) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001951) (lf 120959567364166) (lf 53332690001951) (lf 53332690001951)) (node (lf 2007157) (lf 8781541995173441486908) (lf 2007157) (lf 2007157)))) (node (node (node (lf 113261375897743) (lf 140204578824415) (lf 113261375897743) (lf 113261375897743)) (node (lf 1941669) (lf 1116999920575774750) (lf 1941669) (lf 1941669)) (node (lf 15570903236) (lf 16577429564) (lf 15570903236) (lf 15570903236)) (node (lf 9003074085041038983332) (lf 1071933684510752780) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10330573028833030774806) (lf 3408159) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1532083) (lf 1026930679290298440) (lf 1532083) (lf 1532083)) (node (lf 102157552558725185994768402) (lf 130853897093200) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150666052579047833768) (lf 7231970434992514236436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 121508719730837) (lf 3342667) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001394393243) (lf 9150449837458353291292) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376104027) (lf 108862389141536) (lf 6376104027) (lf 6376104027)) (node (lf 62129856946257) (lf 8191345248612301635616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1351843) (lf 3506547) (lf 1351843) (lf 1351843)) (node (lf 96716463925156082222497824) (lf 9298239982621621616704) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9371954918371161129118) (lf 122060555403356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980549845) (lf 8781713136357328388164) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1204357) (lf 136905708437736) (lf 1062971565098647632) (lf 1204357)) (node (lf 3154452519) (lf 878287699444989976) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 9298239987019668127816) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 666609716033650700) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403111059) (lf 8389533761) (lf 10403111059) (lf 10403111059)) (node (lf 11142112670088899641358) (lf 954870335063883822) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1925315) (lf 806229005090111500) (lf 1925315) (lf 1925315)) (node (lf 62129454243941) (lf 8117261024846317568014) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 981886983952629915) (lf 3457327) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466967) (lf 1135024766928781398) (lf 466967) (lf 466967)) (node (lf 134705007206549) (lf 87970459942926) (lf 134705007206549) (lf 134705007206549)) (node (lf 13429788193594314408036) (lf 8560280123490093989908) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 122606352326799) (lf 3227993) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 9298023791147809767454) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057749) (lf 107763951239216) (lf 68725987057749) (lf 68725987057749)) (node (lf 132507192074417) (lf 8707709976285125509168) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4630814725) (lf 17114816699) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 878288799225069596) (lf 57727649128485) (lf 57727649128485)) (node (lf 56630687899719) (lf 9150666050922397696102) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139264581) (lf 7231844329804901122060) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 117110136348821) (lf 3547567) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403384938639) (lf 1035935128759353396) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 990890334245060628) (lf 15906611405) (lf 15906611405)) (node (lf 66528037642281) (lf 891790796914212878) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 51129505521685) (lf 3440955) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361316282518) (lf 1144040762276560998) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122609976631495) (lf 96766955749396) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856897071) (lf 8191246166121964421146) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 53328528793625) (lf 3195235) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697948) (lf 9150620980841263448104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709890928797) (lf 129754989428796) (lf 123709890928797) (lf 123709890928797)) (node (lf 2007267) (lf 8707908134668730171440) (lf 2007267) (lf 2007267)))) (node (node (node (lf 106507) (lf 139104664527069) (lf 106507) (lf 106507)) (node (lf 1044936280432255140) (lf 1144021518205829148) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 57729796874311) (lf 16577151002) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132933) (lf 882782498147827724) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10671546515) (lf 3375385) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 954870336271843392) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714439) (lf 1112510066856788028) (lf 16040714439) (lf 16040714439)) (node (lf 132506789388457) (lf 8117261028144852451348) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 103914386186389) (lf 3293509) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526441) (lf 9371846792941266337816) (lf 12953526441) (lf 12953526441)) (node (lf 53332287332425) (lf 108861986488346) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203773485231) (lf 7305757417884556427296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 123708011454623) (lf 3342701) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 8855337980866691924032) (lf 12819325087) (lf 12819325087)) (node (lf 105784551419033653416149022) (lf 130855172161606) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8121131061) (lf 8560181070686570725444) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 5435940877) (lf 1148553160883421374) (lf 5435940877) (lf 5435940877)) (node (lf 12685025445) (lf 878300894658461736) (lf 12685025445) (lf 12685025445)) (node (lf 876621) (lf 13289021510) (lf 876621) (lf 876621)) (node (lf 108203214782563847118798918) (lf 8560280119092047478796) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 828750302635278484) (lf 3211553) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 31339638464533) (lf 1135017070347386952) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 84671790792716) (lf 14698569875) (lf 14698569875)) (node (lf 8255299691) (lf 882786896194338836) (lf 8255299691) (lf 8255299691))) (node (node (lf 8117414157133615890572) (lf 3260753) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548349) (lf 8265042150715703230492) (lf 1548349) (lf 1548349)) (node (lf 6376087635) (lf 122056528871456) (lf 6376087635) (lf 6376087635)) (node (lf 62129856913457) (lf 7231916400593078714404) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1351717) (lf 3408249) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 9372081002112122585152) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690051161) (lf 127558247841886) (lf 53332690051161) (lf 53332690051161)) (node (lf 16443416757) (lf 1071965570347958342) (lf 16443416757) (lf 16443416757)))))))
set_option maxRecDepth 524288 in
private def p36646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425a8bac41d0fa945ce38684a2a017055c8058068a2e3180c2d6511f804e456a274c4e91ba5402e249811ca00f1214240911e9fa345c40884f3f803a45b2787c5030b5d39ae4f48944919b252446644e9899e34a42748181099613348b7819f032e40347e8900b1e7e275450488e91e1e022c7354f0f898e12142409171022204e4098900720fe3c3a8b8c36b057a1c34134802700e945be0468d76a2db0af403a490193d224024d3ca0b134d45ae3868269005e128a8b4d157003a01ca8b3c9db22cb41942d651638b1217da274c4cd099e120c23c8ddd0e46276c4f489ab09d2022c0468d771a52131c240847900e601dc012801d00ae01546858ddf18fe36cc64091570582375c19f85a70b5a052c28181251a8a03f406151618fee21a28afc1450b59457604d8870a2b71c3413451598136165408e500b890611e4391900aa2af13040b88068a2ab1d443d45153902220342fd51518926123c408880d0be1453e19787d10d2d453615b807491df27a4477514b83ee09a28a4c723228f17e44d6504585f60be40185027a08a1c8a7bbd0270c22187c7bb5027a04e18647ba51458c2237ba8a1c68b08d611428a0c19f0be544fe02484b90a3a10d2830c4bf20c144f60cd819d067d2776110902a8eb312dc01a8067208a1c822fcc9b913b917d62fc84990be91d463ac8751094544ee0708544a18f20341f090c690fb203443e4f5785ea02dc1ad83169c7738ec09b8f56a273188c2e6497792ee123289bc95912f544d64668949130544ce1ee84029047202c411452d901614b2898c80b0dce41f2413c80b104d44be50589d6a0b3202c82c512d86d24162895c6e9104944a61ee840886e30bc40868370a24f0bc41b8482590162092892c5830316043a891c335081144860f28406a23f024408749599416256288ec96313a9446e0879119a08e230a296c6ed0a59445e27c8546a22b23344a48960a22726c45048978924f2804493511181560c1a49dca151275443e684910d80fe349a885c1371dad44263699107845e1a62882c94d07ed03fe19a80fe924b3b9470e81291dad22ee45d8925060d431640583672189440e05390d1a1a20c1a812c7970f1e1e0c81250bd90060d2485e510190160d9c3f686e9104143fe37490d4a1fb0f943b450df8fea437a879c35f07ba0bac201499190061f74820881d21e6264287dc3c507ed412e191904b121d24b60a58e34917f22fc496430785de0c1a87cc80d106621e287bca0f131143d617a83af06ae1fe418b50f3942a27f2872c35310064392878d0e3048d24564f88914a1df17ac0d450ed8e5e21b283dc06d20f543ae07b90e9917a281218dc2f50635439e4198868a1cb091c40e90e3922a27c450150e185ea0d5c18b50df8e5621a285ec81d060a43244ff41ad811242f20d4c1a9066a06b286ec1331c553b5676a81371df1436e3fc886a92a722fc4a950d980fe351a4e6c9f11399435e40587ef219a0ca441050d590161fcc1ae8820a1a3434407949f3941e2382460c8c113e61ee2869d0a711bd434686488e0a19f02ac1028d3ca19b18cc34c5073864641cc1fb50cb929a43265078924a18f20fc43e492f918224bc19149139402244a4e4ca15139143163f688209da3050c76850c38f9a0cfa860c351048e03dc48a89f111c542fe41987d4a17b01fc68f494b92960fda85dc2b1067d42e622b8c7ea16f368c6d084571b3d42d6073833e91cb04dc0948ee8917b22f447250b385ee203441f87d4862b0bd418a431985ea0c627d3cfab109a3e9a858c82f06df0bc41b750af80fe3412856cd1300fe34c2855cd0d00fa368a854c9c9142a243a853ca1513214296419887aa147374c850c07f1a51427e6868d0908ae342a46cc95d13d22362438c58f02390c4e17a831290db21c43de886ca13b202c3f78824a1371f243375073a096252a33bc80b20e519c640782330c6e1a5a205c7bd0f96149a084c6710f7e19da080c10906560402203c40b064e101a84ccbef1866229461b4c4397ea310c4448c44a12f05b428e85c8a12b026c08e509382e242460228068a11f1fec336508d87ba21f2845c107020a42260b49087808201a2842c36113a7076c08348b7916e274a841c9d912b727ec4ad50818666100a29ec8090a7941fe260804102ea01a283ec363104d26764ac8a0b133940e60229038a0f70a9448ec323123a280449944518832114283cc80b0a5b0d9c41345258a4a1f04296491f8f7a1f2c291425f93e2247a12cc2590652097a412c367104941de05e8528a0eb0da4413507386d22092838c2370c661a5a837c7ef103d41b61568768a0d70d5c20250698b5a419e464906593d226aa831c40f095e194401f8426a0c31c1c251505f8e02128a82ec95f121726e4485505b8b2a128a82cc7ed1045415e01f823f0c96083282ac2ab00e9414e1b08408a0a3283c4fa49639412258a827c7790e414136191892320972854497504987ce20cc81f48cf9412233a823ca0911d141164ee89b9119524264fd8908a0871924390504189e614e281fc80d0bd621f281ec3e1107e0df281dc4e700f140e625e8436a06f20343b09035846e1a6a819d033187e1ad45df50338d3e1a945e050318d3e1a8c60e502f8d3e18bc329502d81ba1512129c253049a0cfa615c807101230aa5e2c3c3078a2f12815c62f0d01) (ReplayFast.packedGroup 6 0x463e19f80fd061603028c6c04b0972146c335843aa317137c2514f6f8b1a3dba8bfc1f7006145ae299848d088a25bc5058964a2cf123c24c85c8a2b30abc19f49eb937227aa8aac6570cc21f528a9c41708ea10da8a6c8750e95450627285890c464502854c4e7056e1da2849c4e7229941d61fd82b505d9414637e874aa07b42a4120503b884e407e8418720a01b12e4849500780fe36d27fdc7f510d13f5642a85ac9fa30c8c3dc905112613f3e128833e857f015c15f80749ee30d5c1b080c09edf162c3ea4f279ff6134426990209dcf1104793878f1dcd3db68a387249e8f0d841ab80c692730c8c4aa893891d7282c4754f43857a131a793c78f0f2e3ff2791c197116138de2ca81a31c6d3b367668e3d1c5a04b472c4ecd9d9a04a40a18f369d9b3d8409b8f22918b282c4624ec98836128a763c417009610da74fc84d1f913a6e74d813902963a2a74dce9302623a7a748c2f72079395e5718aef111a2baa4d5c9ab13d2257271bcb5d023938ae7158e7d027238da715c135029a3d1a65cc19722b932de1b5915a97e720f443e4be790aa1c8a5cfc2bb067d0df617b83df06f9120624081410256051471a4945857a40ea240c481029a04e471544819c8604d479544798906120423c885512892de6405907491fb1f2438586990edd13a617b837c888313a426a84c9088234aa2a3c8110a8d110622084e909a2132447e819f1bc92dd60f681eb06c2100a5b9c62303d923f627488fd09a613246f549f589f21f52220c4e9099211046da4945a2ce1c8a47fc293057a23a6386914a890b27d43dc444189d213442648483090211e422084852032407c7b78855028a1c8c4ed89e9135616b430a9012890b13a426484851bd1131e386876a890b110427484d50992120c2408479090a131c7638855028a2512263c4c70992068c474812b028a3d02474c4c90906120423c88e90e46276c4f489ab1bc6186e30d85ac898f13542648483090211e447f84c71d8e21544a2c72313b627a44d585ad0c2a3b1247fc125025604f40a28f4122b23c4a263c4c707de134c264848308f237ac47f872313b627a44a28b7291ff1324474c8551bc5121622084e909a6135426484c7090a120c24084791eda3a8c7b888550e46275450488e911fe06040d18f2702723f425b9c39706d6275a5aec02500e5275e15e870d201923fe27484c9098e135475184d311623dc247ec4c711630af403b4753937a23f2220cb790c5613a477384e916f23f3c162840719720fbc2c485fd09a6135426484c7090611e42208ecd1d8a213c39189d7141623fc50b88b116ba17a43a9813d20fe3a423a9cb5d030217f40ea875316e315745b84b5d96ba0494095813d1d3645747484b5d89821d4c52491728ea713042e18aed22e511062748b791f9e32e42fe84c908821d4c0d1918a8ea704941f7858909d21324263848308f2454c427872313ae282c50b88ad10e617ec83f8fd510e2028404f8546888313a45bc8fcf058a101c65c83ef0b1213042638cb70ea617a45ae8a4916ea2dc425184410e9e2dca5aec4c1098e170c4278bf715da2f9c25184410e9e2fca3a9c3ef0b120b1420384c122a62d745248b75094645543a9870b0bf601e402a85470f8213e443485ce96bb0fbc0ba85c30202213c5cf81bb16b932e62648d78996f1ea44278b750b862fda5bcc4e909a6135426884c9058a131c2418479080e3f3c2608e571d923b347658ea30b120fbc427872313aa276c50489e911d225147a1818116f20494095813d0b9a172474d8e910fee026c434883902412de626884c909aa3b242c484d31d9a32dc65c84c1098e0e5c1b5900716f23a6a803c4d109921354764858909a63b3426084c7200e3a4438681751492128a7a1c589098217dc7a18397024a17342e487f722fd3d0e260836b0e1a45ac251875b15d1395e26884c91cae37925bcc16516f2292409085c9094602843fb91809caf395c773c4c91bd1395e2c48fcf0982134c26484c7090611e4773884f0e4627544ed8a0913d223a44a28e570302068c7a1918ba0fe3f527a1c3ef0982131c1cb836b20fe462c26984c91e86401c78c4e578bee01dc0398e571bd53b9e7e784d30992131c24184791ee2213c39189d5141223a48c6818103463c9c83f8ee6a31b162426085f700ee01cc72bc75f1cad3f3e2648d7909923f3a804d0090fa9462e15e916a9fab04ac09e8eda9dcf3b9c09890069f9f021c6864e6d8c2a16a272bc029094513a67368fd509d2395c4268fce9faf16a47e6c9a712f53cfe0d191589d67275c505897a9caf39b47e684cf1d6613347eb84c71cae3cfc0468f5e9caf39b47e6808b1cad461e25c918691ab282c46a5187882e461c2e351898a36145c8c0508581b242128c3c51b0a2e460a46bc9fb11ad46164748a0912ad26565008994a2df07dc10d5009883a1c3c2514ec38e221c3c3ea4e6d9ba613a480484cb099e39b42748845098e13048b7817122723fec7618f3f9e7e455a89cc5892271240e4a48902a307460425151179022445a8c0c70b0e121f52804c84f10a24022806c269004e01e2736cdd3201a022c736500d909e13a27ffc21b06160cfa7fdc9f31ffe135c7fd49f3899a132c806498993e626228bfc58921ce17da8bec6130b4d45ee01684a2a2f3165408f51778f7e1f2443750978972)) (q (ReplayFast.packedGroup 6 0x1fc6835229883248a291ec4dd08a140ee20786470f1640ea82dc70d20b548ae3fe922aa3b71c348ed502b81320cfa499d02b126548ee41c84e8a47318ec81c5057807e415a91bc6fd2462484a91ad159034b069403947118b261c4425152338b26164490c52318bf224ca917c03f0ca210a2916c967126d48ae10c8314a453137c8c1505d898205940345057a386417482b52278c8e40ea912c69708a5488e2578424a44317342e487f7106a1f52902c0912409487e41f921d87c221ea90dc3e905d946f601e91bca433196c33387d4a42f157c2a68444a42b199410d4e6d8a0e39b2909c651209d48464668066a41f03942a4504f8dfa413a4cec425133a15c2906c4d7126126d60948583030e177c4d989b511d6259c087800d08894566039915900e947e61ad831691b3142c8fc88d9084947968f28066a417236c4d74b9f85722e7a8acc3e322b1482627e8546a40f058404d8120834303240d091f2813b0274280c53f0a0148160c392038b06043a900c04b092616642cb907708753c9e2698f26931726c44c5503d844240f44ee51ff925e243c12351fd8ed61b243b751f98a1647e2505c161141547ee02e833ea3f303ac05851f7897e217c28f85ce83fb07f431c40cb81961f528fac0490a3a030c06480d923e70d6c08349f989be27e28f8c6030b4d474e3f991d2a3df062c4f951ed8a66479a8f5c0c10ffe030a8f4c83906f9479e269867d0885479688a8426a3c7030406187ff062947863fe831aa3bf14cc2224729882e1ca471b51dd919a25da8edc2bd04d1476631d8426a3af24d44d951d5882e12ec251437b8b320dec09051d386ba208a065c09d0a010316065801f01891ca625d865b0cce10bc7b785cf0e52128a8e8c5970fa9473e50c82b7057e06740cd913d04a60ffc17651cd9396268c3294ec990be21647b78ec90fa9472e0cb9196a393065c8c79196a34704bc8d151bd895a46f28e3c4e100e947162858424a387116c8df51c189ce45b28dfc64b084d46f62868424a377012c334843a91030f8441f8880a37318cc34b51b780e6015419f51b589f215128d9c8ef091946c62be8112a33b15dc8ce51af92c6255a8d6c963088d46ae2ef89b712d146a63fb886aa34f162426e9060a34b0244099810e81c721041be40df81be038c01851a38122043a8d0c68b0899467e27388b0a33b17fc2d4505b89c6416a8cdc7fb0cdd466601d8211016618ec281843aa12312f4848465983f219628cbc155212946563e58546a31f12641558076a31b07d401851438a321f52892c149006a019a88dc049087542f60aa8a0aa0ef197433587d4a08319e42245031808e463a815c9eb0e913d0e823857d021e005c4984f278cfa111a71bc4b90092147421d4cb988d644fa50dc58313e51a1e07d80fd067d196632c86870c71286615b84e700ed2856270805900f1283e01382689417026c0614a098b16163432e87d494031a3411d49fb8dfa0a643a549f98d1611424fbc4e100b201ca4ebc36b09ce275a47ec7c511f91d6602f875893e700d488d49f18fbe42f24c8c551132127a6031912493bb201c4ee48e5825e23924f0c7ff20ed2746403902a8d07201c3414685900e1a1233fc8070cfd1a064038680884b103c2124429881e10a2211c40f0845109e207842686db0bc41b64539901214e24e2c80920812076401881c8a77202429d44498822112208ac0630229044e03181128223018c08844438822110a223c411088d270e3509030821f018c087430385de0c0a182c2ef06090c26177830880df0184037444588221112033c05f00cd26fe0aa8cb892ab255479349bd89ce3d0a4dcc4e51c6d255626489f29293137c8a1409792aa025a48cc9551231239e4aa88e691a32804468401b9292006a486c949121923c64a488f091b7252446d4631941618c249aca0b1269241e50589068b0f26f42c34999937a26624c6c9bd131923ce4de88f2936327c44e24485941e12124d1ca0f138524f6507893c9237285448d48f5942a23d24d0c9b91435251e4dc8946933f27a450c498593d2268245ac9fb116925d64fd89d092e727ec4cf496793f6259a498ca09126122ce50488b292e328244f0496f941226c23dcc9f90f7125b64fb87b88c6326fc31845879346161a27bc98509ed12364b9848c926f25c4246493592de1232499c975091924c64b6848c864724dc19148dd926a0c8a468c933064522e6498832281af237406b409791a2025a00dc8b9003522d645a801a916722cc00d503b895e40ea896c80b2259441e4079106a213203c884513b89fa44ea852c80d2149435e36590d6a19b203c866508d901a4232837c80b20dd41f6405907ca0e3203c83844538832114a226c419089921e6406887891032034440487b901a21ea280c41b0a0120864058820903f202c40f4435882e10d243fc80d10fd028e17d80a2862f0bd418b4699901e1a6281ac80f20691a6e407869a8d2b203c34a4697901e1a5a227c419089d18e620e86388867105c219443b882e10ea21cc417087110de20b8436a05b204481645439022150a2a5c8110a95151640885448a9320442a4514f882e463215fc4e7057d1f1e3e3914ea27f105c89f509d8dc64272615c803185540e620b9038a32701642709054a3231d2c2f089e7136f27a44db511b80be04bc048911b00cd) (q (ReplayFast.packedGroup 6 0x106c8ba53698ff20d6c13a8314a40b049c9024b57815a2d5a9b3c15d1e7d4d963f8881ea307105c28b85b323054d8e386879f20d94d86208857709a224c29afc7690ece0f9c385903ea2a701248a952578b2a495a9aec65f086d46ee2bb85ae823312ec8dd40e38232038a9adc4f90a8548362bb920ca44f103c913535988be3c9a47ec8fd09d11db60ed92ee8ecf1db424d8766a607180495e89a52605463604d811a80bb106402e918ca3bf13448ef47638292051c6dc475f8ebe1d8c2514ecd8fd20c1a240c4811d994d5e3ff80bd23f14d5606880f2a6a724ec49153518fca0c1a45dc7df11754d3e3749078a69b1f7c182534b86ae4d263fc8314a68f0d8c82c5345905e449a9a1c3e510fd432e1fb90cb06094d0620592e09e8b474c83c821a82270054089418983123d1299fc3db080943861ae83169eeb0d743f983149d9f39ac4644ea58ffe02fc87041878f9621ea0c1c1831d4a061c76741838316060c7ba533d896e019a719c1331c654cee4ad8936a67301fc69653378832106c976513386c644ca99ac19702ae402c0348025091e01ca33bc7f10ced4cce1d88406a6630fc442888aca65f218c3ea53298b1e059c994532d9d2217d2950c15f25414cae02c8030a6530dd408f5327893e1dba8b4c4e5033e45a2992c35b06254c8e27c80c6a62701644c0931313d6122c3a352b7894e4ada7e6cfcd0b594c8624f8030a63f0adc8e35249a49213c298ec09b232e165c43891eb0a46030a98dc9eb0e9518ce013867108a106563198694813f027c0ca811ca6330d64189531780b227e298ac15f1e7d4646039807503020a548c8531389c226044bc89eb12de17842ee81810a5e01e422982950cf21d32988c1d913ed4c3e1a48308a61b215437e9026a61737a40418d34a6130bc41e68938861b088498341f5808e0c3410d802b05f207d481853078c5e1a0a982c3b310d945ee2cc837722f518160a28605260715dc2598fd4a60312c401c8424a5ff211438e410f934a26a4823895b021e001421252fd81ca15128fdc19713ed3b1e3fb8526981b067c4fb47b39352256c211451588d63b1a288c58920c10c7e28a87b30a2103e61a38c0c81e303e418f80f080b7016c8fd4f63897a10d27accf591ec54bee503881ca5f3011421d52f784824bc6871881ca02b45bc1494f5987e63d62289c4f30a253e7e93283089eb30fc47ac4f639ec60fd47cf4fed9fda37a42318dce9fdb40549788feca31710648c552f58c5e3f42979c05909c2113a8d0c4df23414bc62318df2a5df0d8420252ed81ba151a975c335064e041a8bdd17b024103fe07f8404a5d312e421d52e78dd60962956c4d525594b9625c8432a5c72194431866ca5c316f43fb8866a5bf17ac1f3887ea47b151c91e8544a5bb200c1aa80cf11a14b6e3758474976741dc5d7c04b08751af635e8bb30d4e2eba88cc091006a044c88c8066a5b3151422952d781aa264296ac0d903614b2e6a38de925963582393c43f20051c7e38f847f0e4d4b4e0b6851d0092032295fd2bf1b894a3611f8bb8a15f23bc4bf50aba1560b146868085251942ae162807d25193ee672f80851c1d3b2e9468eafa15e42aa729ceaf1ca638540428e749d5f3b2c7dc807f1d5d3b2e045807d1d954b4669380851b3d4b3e1f183df22b54b3645f87b8a59712dc4f950af810a42ba75bc07d1d6d4b2609a8d58975b11dc5d652bf88d24afa60cc4cb0c0e13c25dfc03d25451af635f86ab18311aa635486bd0d822efa963c80f101a1d925d6d2c317594b1602d8450a5874b0c96284611bc14b166e992c388be11a46ea52c18d9a4332815c047018a030c17a902aa57f119422f8fdca57b1bf42668930a577060429785e2a5731de439152b78aee132c49a45d1809e111a2e5c5cb0926174295ad0650b614ace43a85e093db23344f65027896e409c03352b182b621c2957c533255b013c22251a58afa4692955c50923394aa64d585aea54f23c44d752a59186019a951c4a508494a8604d929f86ea048294ec2210d4a091294dc87f10f20c9c3de8822a533115c6f052978eae4a5611b8696a5271b0c2b690e4a52320cc2f3908c846300c48228231067d20d641a883709454a3e35089d0a51b33ec691808b1a550b06160819d00ed4a2e20b84b909454a2626081710b914a1e4198866a50b1f7c40e528387ae13a2940c1e5075a10128e3c059238d49fe3f1834d071e444293ec3e50eb6429293dc7f9107213a41938277062949e63de87c10bce151419a887ca4ef1d5443f52758aa22712608c3bb1ead303605580f2975b30345d98baf0d422eb2606cc110d721abc6064c1198321a94608527380fe03dc0c988f511bd49c6419887ca2e315dc8b8526f8b12138c251522d882248b2936c60109e149ae30b878109e149a62e485d10aea2114933c93113aa1c8a932c9151251498612092610ca5473e3cf91ce8f6f1edc29c526382b6163c2e452619346244292fc4a10b91450e2909142a4bb057484a525b8b1e0482927c96511a6493a246c48d24b341942d3525782aa066484a525590161bc2929c65f1c6d4946026924ca49f111490b855701614936272819f00e5492e14a80768e071c14381851b0a2e1f52924c93112f1243648689dea45b3c9c37e922ca48f259c4be52458afa24d2921c19f143149064be84f0a47f) (ReplayFast.packedGroup 6 0x24d20bacde91b4605d46f586fd0ef24fec13a8d8e82eb139c6bc841f02ea379413a8d8f20c6255c4ae904720ca39b46f18605282139b63868de11bca1304736858f273645cc6e9846f083614cc2a18af29cdb41fc9d5417589ce3784257841f04ea363c831895d20ca4f9c6b088d91a8e05d47368de282eb1c34260858904f205d48c584a31b6a11bc0958a4aa36737946b091b32755508642a9266a8331d44686516d87ba21fa4b6c4e7009a45b23a8c16528321d44a1094252855161e2c3896ca85736bc3bb86fd27f650a613a8d86a84f09e47485425a7a21d446b894211b42132413a8d8720c6256c4be84a51b4a187ca11c78d09e14ad695a895ca8431d446d6541f889e114c345847683f307e431c4751811a360c3c882751ade418c32893fb12be255c24186fb0dfa17e44b18d850e3e0af427391c700ea01dc6bb802700520134223915b0cf209e43b4876f1ae6038c3a88855098235f2a05c0632815507637e87228847122c4ac89a708461c5c2d351cd8c5e47343405419a8323412a0dc9cd14054ea603193a8a83302346805417890a272c4ee54158bfa13c2a09c4e7101a203c15e870d0edd504613c8db4a81f1bf482bc77927f532de015808f196d40ee0d189f691b3024409388d883e3418c4ab9047007e12bc81d9057091607c2a06c3b70435502e2be9280a813018c308857d1f9f3f3c27854078dfa4feaa02c95f0bf21c7aa01c3db076210027a7c6510c8e3d3aa00c65127d94ffe2be928113a94ff60e784f0a7f700fc328901ea7f30bd417c821aa7ef08541ac83b7062540a65df91bd20514fd601f91bea7e7057c09053f18dfa4e9a9f7d13720c54fb637e901ea7d7306489b8bbe9cdb15f40968e6ca7d3183c7bb53bf83464ca20b2c165240e322422b8c80a40f13849df4165a40e05949ee53e7857a139c9ecc1a300ed4f2e89d803082cb481c0b2895f0bf2368c6f493cb27a24f4e6c784151bd54f2e13a92071a1907c600a81f1196f32dc08a520788ae481c231816512be27ac22a805909c2114433c93cb262e4f4c6c1808d1b594f4e9ec8daf0eee133437e93d282cb05946428c6d1ed70234631416582ca3dac9eec6bd1ba5499e37e877924cd46ce0318583236548de03185832443103c91b4fcfa50225e2125c24b1f9d481e9d7808d1b413dae22b846302ca3ec40468f6a82cb481c9ee8d0d00b2059422a841f1fda138422784510d1209d46f092211b1e378c283922ea44314fc27084190982162425182751b1e48bc795817504ca48842f48a1482cb37a40b28da2a7cb17e439241659bca138422a8059089e4c5c6f5816504ea4f8a0b2cd790dfa1de425782791b6a452403980e50a8a13ec27c8de30982059431585c8a40b018c2c191b324094f8e26b86fd095e103c6c78d61082a4e9c4ea51498c0a21548a453e1a24e24f445c53df8b1e047a9d3c063274d4c762ca931ca7bb118c6d2846327b14f6e0468d82a7b302346bd53d78ca21c829ead22109454f4e3a48295238d481e20f93cf2796343413a810904b2379c9038da31b1e191c3c5823f17721e9c9e8c2bd238d4f2e23293caa79f4f3c6f3845b1ba54f3e23284571bb54f2e9e5808d1b554e6e260939aa79b25c44ea53cb9af211946c052079bd211947024f2b9a8e142c6f04ed18b1e481a472c8e51da204ec0a48f2a9da323947688edea79305fc98e817ca78f12c401c813727864f168338066834b01540d253c38afa04dc2d653c1901a20440cf85faa2b3015c8ac53bf901e204402c84529ec3065c08f4ee39ec205340a48ee29ec33d840a38ee8a77b04d40a38d38a77713343c091158c3a13c2212c067222a10929dcc57d0aee359a8c2d1bd230a46929dbc4cd0992377a9dac4c9099637629d9d1bd222a44929d8c6171af94ebe22b8d769ef318347bc53ad899a1df427853ab9a8e35849028de4a753132c9d3c58312614e966f084671bcd4e8e17d82f702414e86487891b05494e7e27281a300e53b3e0338ecf07292d760ad819716ba21c29cec4e5033e01da9a6c5470bf54c7604d8122a57b1ff418a51b7a27a46da92ac80f24a94ae60b5868703d1453626b914c977f142c5df52af82aa4c7246cc03d11b126d626889b49e87018c7a15299896e4ae28f7c58323dd44660979118a50312a495e526b899a49aa4fdc77913f5484e26a92ae8d7b116494c46a98d521af28e1c357250118c601f91c2882b12bc90942f3882a18c204bc2f3012d13de20984f693e30bbc4f8476d87b61db29a5c3492699174626a85d0861b1a94186530f8fbe4c3a917c4af245d49ee1d1927aa50b0d2494242c189ce0b02892c4b52249277635289dca03f12bc80f84269d4b0eb475252f9875e4d2a7b1c0451ec51c3e25e92f883fb1c3c0fe4c118ff23042384c0dd222d19663848658a277204489d539b8b1e462a9ccd137084d469e20c91a6a72f163c0ad85cca72b0f64161539390ca4e1a9c8c5770bbd4e3e1ba918ca71b141c22c9300a1fb43f43b2538b8b124e2631185c891b7236c4c1515d82c245729c3c58f02ce173a9c2c4a5099a1df48e19383a26e13c29c0c1990b2a056408e537f806e019a9bec369104539b62568e6ca6f714242d4537989ba128a9bbc45720c54dd608e849900e54dce26b8932a6e301348ef536f897e17229b6c0b500614dae8e986f8a2eb)))) (q (q (ReplayFast.packedGroup 6 0x106402c9207208a092c1184c03a0ae066c0cf81f1083e11bc2a48de5180614cc6e94c038ef21ea46015185825e45bc952505783e23e3c0204cb788aa32da810c3751da140660ad93dea027051c808c2731b693fe60b685ca9f6f056c2c78f609f2b4e747ca80769f6b49340398f959bca06040cb92cb0b0635827c8c4d1274d3e3e0438d788dff19443238f948b031bfc2c089309e2b1fd433a4587899a50d2049c0930122161a788c12f1ab13c3e0448d70931303cc4c4851299e70d5c19f49f38f12489a0f8c08b008105960c089f28083107c207816503e2010422a9409021e33cc7f693dd1bd612bc02c84e1181a11448e386fd0cf20a546f28d6112661de46d14cf3808211540f88cb7a7ba01644fc93a49267018c2c19372857737ac9f18de4808301040f8816528123584087d375266901060f8816500c65024087801d00860104926940f095e32dc15d893319e63c548e2895f0bf24f4a679c48b0b063e4c82b90209267018c4998583202532de8fe810f82ca502403181f1081e455ca0784af021e27dca19919f1f6a15f47db82791b6a3b9c09c885524ce405c7cc85072552418a087d40f095e0594a04915700c607c40c0819f286632dc15d8fb50afa09e46da813910aa24cc283810f0b5d24ce2578f8f202624cc80b4cb7a86605940cf819d0302503c257940922ae07c465b8cf30afa141c13c8db50272215495490631b1d33ce80c8f9120c6255c4b182bd2382471c02691df1ff132de15f84af22ae33cc7c78cf12022418c2be918512ae2574788904720ca05a43438279057a36d465b813910aa3c3c061543384ea5022a07c1f11bd145be26b93a6846345bc1858230a38b00f48e2540983e2343291bc5f9209d3ede257840f1f023eec7d7906327ce255a7dacf91203a503c7da42bb895e103c7db8f811f76135c15d4f15895e3c547768f191267135c91047618ef21bf48de908317cd108e3ad87610de107c60b2842303e2118c6d2845708c6129420f9433281224cc02193751fda358ca1d8df51bde48dc6c8493388c6115ca04943308aa129420f840f266a3fb43c88dd51ac650ec6fa8def00b213848e3845100c6160c37e82950cf224ca953d2a7234950d637e8748a867115c232846308aa37c498b8dd4a81330346ea5407a28e1c7aa00c77728010aee03185830dfa0aea4d5d1bd1356304a9f7c18113ed4dd600e801f032e055c9ba4c9b80e60094060835703d1304e2be850d026616a20f8c1650846129420781f1193650ec9f78daf1b4a1ddca03801d008649346c38c131b51501e3bb933522ae3564a048da6a7df07c464d84a50f224fbc00e804300824934a1c9407183225ec4ac9063177e34f2a03cdf5280e36429f7d157266a326c3c881f12876129413c9434993707c42528e09287636b46f9878519360074020924d1aa24fac7004c9b894a455c6fd86110a0e13c44bd8959254600fc13a8d98980b44dc95141f183e236b48fe82c1057e139c6378c6d236e0cac6d2841f266a455c6d391c1004e01646d0846f057a09e49ce915b1b3a36a42a484e910aa14cc41c8c0483e3326c0f891fd803a4702609d3ef183107c63c884a5083e455c8e0804d00b211bc0f88c13285e49b44bd895920c609d46c84c139bda375c60c924723bd07c68e08059004e4cd416084e7286607c413a82bd0e1a09e49ce915b1b76365474884e910aa19448fe8839182550f675984f083e3139c13a82bd273a01dc6ec8d671bfe36540c081f0a867455c6fb9029857a4e7264dc4e7083e37cc64d801d008249340398d511c0206040cb8bbf0996181c6b589570b0625bca1f85de99370b0415f84e71932326c8db832b1be64cd48ab8d6b1bf615f4a1e8e01286600940268059205237744b291dea86750f470084cb1be6455c6fd8611266a35ac16082bf09ce326464d841f00e606048c28d510d0e50cc4d99391287f14bca0f85331bb950f66f991571bf6184499a8d6b0afa0b0415f84e71932326c8db832b094a30349268ddd004a1324814897b0f2e13c2814cdf31bf6141c3088c9b193212944d389590b5240a495181251aa200fc8188d98a877133426593b7181a380aa1ccd95280e380aa1ac40f04ea50e4a1d90630ca24fec4af86fd0bf250d46e0543b9b36355c6c480630afa5082a1ccdfd280e364aa1bc811101a17d2a1ac8550e3d50ce4ac91bd1aa201040b4827523823664012803f0186140c951442388464cee2318d0e8847108c68246c78cfa1b1a994c19726510aee99d906281330aec15c803101320cfc125830b22dd50c642a81390b5944564d886528847059468b8d0f0846445468844238f22129420786110a0e50bc689924d00b2342c26484f112f625e44ac8423177e4a8c67e800324ae24c42be8cfea85f141c30884a5081e30644bd895908464a8c00192b6a22b343c3c884a5285e013402c8d0b099250c44b3897d222950c68ef84451a2614bc8a0542f9a1e1e44252840f285e33f44df8cff00c649346898c190b0625e494091c11a3150be2528bbf12b625f460c924d1a254e3e0ac938ea4db132c936542d832e4ac2a15c97d183150669ab83170ff2172a118c41909c2471c4fb819d227a08c411b913b08a51d46115825682eb0f64201416582ca1d440ba9418a84b12bc2139411a1061c929f3c6fd09a624c2736c6fd09a6) (ReplayFast.packedGroup 6 0x279c6b089b70c1a178a35ecdeb08c637d2326c6bd27ba118c6ea46419bca118c6f74187981a061c0fa40998dfa107c2e8863b26d612c42668099276611bc43a938d238e260414a931a860709ac4aa40998dfa1904326863b049e07fc01c84b100be103c9d98875271a18344bd898112f223148978959126a27ac4d0858100ce428c911857f01321d1c42786790dea204c8e9929b115e2f445da834b05de02b49668302a76737bc9dd897b225e428c427827f1b754dae127924d181a4e7400e802708de0b749b5821a98070adc9ce82c1258e4ecc3b549558ba225548498027056e504c60191cea767473c3e6887ca53331ac63491cea2df4eec89b91c492ab174425892990ba200e437e90310eea19449e993b312aa36546c784b1081e18342788d911b2625ec4bc895922de47146ab89bf1a794a666cd865120c6257c4ad85f912fa4f7c7018deb0f1a183494c53df85564e729e9d1930ba14ece0c38d92a71b183427841878c4649348a0819f0b1213949ce80550a8e17dc1598186a20b432488253759b2211646c653738d164684962876521fa15143e5887c8e3b135c38e5371909a428a795d0d5043517469918f2b274a1742346c6f30df2495434688230f860cfa795c5d11e564c8c18593dc9e5709ac9918deb04da4c8c6da93711b1e1dd437e85d1007212c439089d913b6277c4ad899f119a48bc0338135109e3caa9b8c6511b1d4ce63288d969e5737847958d610aca157c92b88ab10ea379299ac29522994c8e2e8846326711c7642686fd0962017c20786030aee483424689d508421c72986c4631be1325e34481fc992b325c64a833ea60315a440e45d184d6174238ec6fd0eea1c72964c6fd0ee61c72815c80d0ecd17462e8902b007212c403f826d255e109c4af85f92592174481592cb80fe379a964c787254a1c7a957c6510c8e365a952c84f1b694a66390848309e149062bb8dbaa46f1dd437e919ea44f474c10d51fd8ca25014831519f909e051c813517f8ca2213c3c6871ea26b1874a1150bba26a13c2851c7752839415e03f8d8e8ba309ac82b807f007237846c7865120c640c44ab8deb12c60c2c85192130ba2379433c84e326c5415e135902ba05634aa818c77527d940ae01c84b10f1a3484696865120c6187480f895b0906490280ec14700cd404e4bd912f16e540464be93ba9f6b1a3c3784f95833205641ba91789d833b040f74f1184fe36d2762d07521753b0606c81ec9d7f09b46da4cb78a664e42601c2f722b52dce37e87770e45267637e87770e4125b62318d2c91d323a476284591d7d23a623184571d8122c60a6930c8c374074283901688531a1c815430b89be1a2c9b1424b8cf24d8a118c059089d07d66f684591bad07c6426861a813320144038746808307c46d681f11b4a08c404c81f503e201041258463096200e42738d3f177e4ecc4b08da7119a2d747888066849707d402081f10132118c25880391a7e36bc5df877712c2256c466897d00ce3064092812f1b5226e46ac4099808207c40fa80991e1e118c25880391b0e194483182bb12ae25846d78963119a019c09293d118de31b416082bf0d0e139c8db8da1238200740268c9b23be092a15dc77727d9092e0cf8da8813307c420f823118da31bc0fa8463008200e403282bb1b5e092c3bb86fd00b2407c4f9863b013236aa15dc4e7057e0b048e082bd11d209cc012802900aa01dc071903122e605b4262424b83ea07c41188da109920104258803900be103c6d786fd04e63674125895712c224c4466857500ce472c964424b83e236bc0fa8777083e11bc6d0846300824e346d3816d137e356409a87a9170108c60fa804103e23c3a04cc4190132471a0facda303e307c46f4905703e201040fa8de104623cac6c7922f12be17e49e982bd09ce3e52118c23100b247046c78651096200e49e989d912b610a42838de3181a26fc15d4231a7ba374c6c7865120c6092c4ab8963057a47049ce804d23be37920fac1f11bc207c4118804120ae22c40fa830b00b2139c7da430b996e139c2588de51a8e374c8e2895712c64dc47da41f5808e22c411884e720ae07c420f8c8519120afc16091b70d0e0cac18581f500b2507c89d93230a8907d6118804103e2415c45882bf190a322427382c1236e379465b84b1007201946e981f5084e255c128c96312da477a0fac30b06563224023863b0c8e379c128901502d607d2458c23109ce415c0cf88b0846307c46f0804120ae07c42588039081e08c412593dd1bd6138437e904f13aa27644ad84290a0e378c6068b5d1bca45bc6b0424b896200e4213895f246e37aa118c04120ae07c4118824b27ba01642708fb4849712c401c8d47238a2584466901300cd08c60f88047046211549ee841900b21384227824b227645fa125c1f127ba303482b423183e208c46f54099808e07dc04c42318082415c0f88231049627dc02384b10072107c2078de51ba614cc5b98d61137e4abc6f180e90a0e17fc4ce4b738dfa45bc4618067026a4042125c04120ae07c4606925709ca12c401c924d034a32146448d611ba6009402b824b00ce049409a8137206236d46f183f916e5092e92b8d610dfa12c402f840f1196230c46385f927ce256c94c857d260221146f185030c463fe2118c6470c7607c46f390570336067c0ce80471806)) (q (ReplayFast.packedGroup 6 0x3acc9b840518e0e4752009cd1310e633fc27281a30bf50036a0480b104e200340098d0119fa345c6888d0f0c3204fc254877709a6117428484f112f6269c42685b08027188425584d30eee022469d8d7b1afa117430890bb2249003625c80ed1a0233f468b800d1a1e134c254877708ba187c278897d12e625ec89780eb1a0e313c6258b73108a004c67f93870a0615c429993bf1a25004e25484d30eee117430f84f112f644bc4ce864f0c862dcc4c1890311aa25e4075803b0822018c0938091250202bc416858505fe080c24288b300a601440c288b8801b313c625859d1a1e12a43bb84d30822117430f88db09e20034009897b12f244bc736896316e6267441691df10a6190c04940ed897218842828777095600dc02f84d308220b140448d7b18ca318422e88710a061d64092812f1aaa26e46bf86070a6630644bd897912fa44bc4838e6d12c616044b9899d0afe477c2b886430c9e1ee4007805301da029c48c820923da091a3acc45d0eb121c625580891af611743bb86fd00be134c2088759024a04bc9348d55137218aa3acc4ab006e019c462897b277518860448d828a0b022469d40b1a81202c4a0243ed86d6048a0eac65f086502c66bc8d0d1a8e04ec01b805f1906321c26984110dfa12dc4f988cb1186231c46485f927ce235c48091b30b3a12e40808de101d6503c6da88710ba61dd485186210eb22114424882d0c86024c05780b105fe080c281850511664e1c3dc805300a2358449c818587da06140ea540f806e48da8d9cd471a1a35e425b89f31196251c46186fd0276017c6f1920d0afa37946b081a304da36d40bf8855060245e41b5839890e3351c6f080eb082210f48d98de502ce14cc5a9920f227621c2a04cdc51aea02246845401a80250161388de8a63b068c98e54019b8a09bc21e864d04963432908d21113bd4dc62599370a7db0d4c12053e382964f7642a85b0a7a7206436249f3806a27ca486c90d0e41236e30f80eb09e2236c9d9451189ca1442955c149224a419c95545e389a621d430485330bc5468e09a937ea15f30642c190af23451ce6221873918314f1e01b9184937723c44dd53c588be1df49e291ed88c247b29e2c96728554ef60079358a76700ec09e8301015d083e180820ea01f1d1c8f385d527593ff6807902308b63ff2807c45708ca403a0d2c4e50349328601f9400993f328464f833ea71321d4616536b894a12b47384f37825e3cda99cc79327191a360cb868ca65f1f4c3e392d89dab3b5409a814d1dbd4c8e10286b913e1430e2f4854490bb217499747c58f8a430a5d8c6a9183a305c3578bb0a6374ef46ad812f1a814c361db80c6a5ef15f42d752cda25a4d1c0f752b390664a663f6886aa4470dec3ea51f7826a3582065c4bf23ee173c42c80caa3b316240b69388a2fb12c401c814d278a41b64289170a04309c4788501f83f609a2788c24b1e5e3c4280bc3a30191401e8038d249fff01fc6bc4f2f80fe37a2788c24b1a693a8626d858303164aca703c61b1d664eea6f7c9630cf201342234c038112300a679d1d310461fbc10d4c0f87ba1daa601c07f1d410ad615882b493e704ec03349618f86208a4aac70d20d90ad615a833e8d7b416441187f10b9d011e02393f9004e01547ff430385ea33ca15dc2ad22b5092e04c82bb04d6092c04c87130072107c08489550c8e27cc1818789011206b42418d852126016423886bc92ab02246c044c7855a131a125c24b01320aee6bc82bb007212c48318961119a019c0a08129028604ec6da8d611bc640846a342bb84d6363a125c08912aa300c04c8d770576132413584e7013235bc83189572126258c026824b088d0aee04c8d8500720aec3288c0984d635ba601d19312a92f764ac91d892ab4c8c04c89359a5601ec6bc471d80fe348237fc19702451a360ac81e88c830adc8ad89bd04da20fc1be45d1829a04d47a043038dfa191c3b9901e8133174418180992749174604c830304d600e425886ff084e257c2fc85d10f0e379a2e8c6ff0e3e213c75f43038ba2026432083030f1a1c4c20f84770d1a0adc8e3939d276a09ac08492af0d7b303c01c84b10f1a1c4c20f8109255e109c4af895b05d217e44be8bdd0e3e2284278468d883e11dc38987a31c0e37d43238819181e41bc60e464188ca4c32181c0990dfa00e4258830313e637c49dd827f12f636f4897861b909e428a181c0990dfa00e481889f32671061e1a992f6813302640c385d106061c743268455262e1af2181c64d181a190204cc187109a174401c841f0606093c04c861b08de24d415b84e714321e7c1608c0305da066c37d83ff284a18ec3464935883e061c04c861b08de0c0c426859d0e2624d43128e030c06302413f886c926b4f7c2e8461b909a174460689f7238e065c15b8e030c064f1c6b64099830e0c0c01c873720621dd445880991e210c0e0c3884d0ba200e4181861b09ce1e7c60192990df624ce32894248c3721342ce80390962366c328906323fa50944ae878d0916419430d917d202d0c0e42680390962017c20786fd20621dd48518651204e27542fc8125026e48344c08d9524d626e47974187860611542e88187262e19320c3c30308aa1744258840f030e190432686bd10ea13844fb91c700b208c422886fd0eea135c0c08197052a14bc33c914d1266) (q (ReplayFast.packedGroup 6 0x1144c140e389ce038a9ddc1572121413e37e9231209d19be3e7866ea763126c39a53af8f9e1efc29352c5a0de4d9488d40e3a3821c3415e80270052128c03b80e322b546d696291b4a73f07ac0f6836102094e162f491b4a0d305248349124a6f34de47fa87951f554de63c787871f514dc603e8e8ea6d7474c0605361829a4dfa26cc18b09b14d763ad83e510f54cae03e8ef4a62b3ef46218c499f7a31225fdcbfb18863ef498a4bfb9116224c4428bfa9893227c6244fbd914a223c7de53159116220c5fb4fbd9136311a779cfa51f7a143477952ff85be0d7c0ba475185c21d4297dc07300ee007411a8687193646da3aec75d046e15e21bbc59906ed47d604d91f49da33b449c352b1a48e484a950c59508324de2381c703251549ae28e91d8a4971bf4259877917cd49060cc92b0a3570ef44365189a31242ea80bc4b5278518de11986370d313b460bb809b202e3b4226cc4d90a6646ac9565235819e15b498492faa42b0c1c0a888f3125547b6053930ea3cf0d8c3f78822a3670c14932824499870d1c0558308986f201c3179416972b04dc6614b8b972e2e544468b8a97df2fbc8d98beb112630da8eac4a527d546ce44888a917f92fbe45288a311162fba06dc0d901b601ca716ce591c3604cc71650bb882e12e493750b980ea0f8c03950a390620dba27ec4fd01c2028a809c7f110453dae1ee8f3f87ae210a45cc04b049e22e2793c07f18a93afe24b80749be30164270845099df00748494c99897a4222643c2f705f6065c0aa811a98cb31940458c83993209c46364c65993209f46264c638f861f4c17a82fb0a460322261c4c3211131862668cee94170be417d841926551d1e0ad8746930712ec32f846b086d25d617c82f723b525ae399867492033dac636826f18c6022462648d9882e0114822420f8076083a15dc2f905ee0aea45cc2f905ea4852459c24f0435075625d846b03a91d6685c8c788e93118c46c47478b1e4e8a327c0c306b6032231ac4b509623f8a318c63108c611a46e646319b8e11946f8423180b2138420c82308c4349046dc4231846218cc9e545a9896627544d287210b5218ec281843886ef026c1bb93f28c3f05149ee4581896e186a058c00d0162464c2b8450588d614122bcc6350d2d141633285048ae302246854447827e3982058c00d2326374a04bd26506090036137800c80271844278400d801635e468080131b0200346b780b108be1df433e84ab09a619244ce89d513b217e44b189751302479c362857109e1003613f8097001635e40098d8108be1df468084ab001a134c6b984471ade15e46be814d26fe23144bd93b109e1111e6bc8d8108be1df433e843d0af235f422388b91b05111e25584d3116221540008b73223a111a04bc00b087a35e46808d75012e360c00980391b02117c3be867d095609dc6b793850c62192c4af8957116e258c36291e70ae315546bd401384da004a159c45d1af506863088d7a8027002c6b980b1001634046bc84ab001a10f43bb80971aea01240d0863b0cca26746b789df006e233445891a31afa355428e801283431ddc2698e371afa35ec42a845d0c22188204bd3af0495004e04d915d02c20684505400b84de0034480800b002611740448d0e8027115421e8d0d0026011e9618de6802701240098de909764d72009c6fd227e378c0a184b500be1044009863b0cca363c01b80671196230c2fc93e726c21c942be8de510aa358498a8db480271bf489f8de3028612d402f804909a6104421b84391bc2123c24985030c2a004c6da827f1b1e00dc03388c3254216049f34013896a017c6448855091a16c42bb857d135e37946b088cd03464dfc6c78077273e093c15782b3008d002e480800d012e15c40448d150cfa1df42bc8d110c32129c9d6897b130225e44f589631e4e479c005852f01a6129c26984110dfa39b4a058747256e15d40094571811215c4069457b8aea13948ea457189a615c4688826d0eb2341a2b8ce370c76197c0448d0f1a2e187c37e8777095213c44bd912f0e41025e480800d1a1a025c6f385791bc650143b984b500be15c437e81430cfa134c03380011e4e48b44b585770afa27ac6f28d610e9213940d1924a8af310f4101c475227d025e686800d1306378c0a1826b1b1e501401b84b500be320c64380a509a6104437e80671196230c2fc894712c64f9c9b085750af215ec2be8de51ac2139404d8f3f0346057c0918db506d621541558725073201e43278643040601343dc88b3012e11124c1cd0d1202003471b865f0cca37a46c78ebf096e05049bf88cb0bf2186a4b9c64d1b89034e1388d16812f034c04b4901a80209c448080891a2d240621e826b120202246848ca11a05240e22b824a9203022484f48db8932173a45cc6690976454a438c361020d214e258936a801b09bc006482d894e4adc4bd926c8eb312a43bb861910aa188680984f08b0315f46b0457f86b650622b8c6fd0822230c2b8920d09ca37922b8c7730dfa19f426984111196230c4f5896327ce48343a48f270afa379414a804d1ac2068c03c4505809612e421b42ff89ca48d20c2c45d1a1d03b63bb877d1c090036135800d083e5004076800d08ae129467e916f1a1d03b6044800d08ae092c058c2711b0500360068d8f1ade022468140938c764bfa029c4a924d6) (ReplayFast.packedGroup 6 0x30f612986f8970337e46b481391b792dfe31893a496f72dfc5bd8b8109de406a61dc1e723e504160828bb986b62e2e1358314970f2e1c74f8dbe970f21444278ff097072e2c5c1889d110a2e425c1cb9911462e3a5bdcb7b1706167c5bf46a9970e2ec435486ad0d862ef25dbc5cf0c592eb620b872b0cd90c4640683dd060504161ad831102092e1e5d886a9187e1ac45e0422d83ce041a0fec63b045a07f25b2ce7501063852496cb65125a385c09c8e22925b04c44964b65828e3b52114c26b04511a5e18b87c101451a4e0a681471e0508ee0a58e291c3e014c71342338d2611c2114c35b062a1eec114830306b61a7412d83dd06b60c543df8f75257a1a745b286990d2e137c17484c684530d6c99280b501763dd495e8005047608a45b2805d8466017211dc02f093e08ec5b1c2df04d1270e20b84190d3a11cc9618af713862be211dc02f00522e1c11d82e316c52e1e11b8b67893e250e0178268845b1ae43598a8e83fb2a445a086b5166500161ad83d7000a4c9495e83151eea02dc3dd87bd06064a0c0fd81fd128608b424e876d212908b60fd80b5017608b4114823916cb0ba45b1cbb7206630f45dc8c3a92871a74992835b062a1eec42080b71eea4af49ab840103b6425412c849d092608b488d8239175907f61eb8005264a0d6c18a87bb06061ef40fd9283016e02d405d81fd0802076c8059095093a08b402b8eca90830d6c17a841900b608b20fec3d706b6001418a87bb0f7a4a0c9928f75257a07f21cac5a50b462c220fec30303f60aa405b80b5017647cc0ed900b212a50ac24e822d045208e417486f11bce34cc03f8d1480bb08e41164005a3e60f5c0fb81e703b60784a1180bb016a001402e8b63218e21042eb81fd060609d465a41fd9b764d5c0f381db286a07840fe9283107209d473d8e7d072a18447394395971e215413b8e8480bb0f5ca1b839500ba0c0a420c00503b6508c05a80bb06b60f5c42083030f8a4a0c8058c50908300149ab81e703b6508ca1a81e103ee07f413a8d1119fe165e09c8d0683fb0cec18882f5212a12744208597045a1f5410c823903f900169ab81e703b6508ca1a80b5017607840fb806518ee2d9c5c3805d072a00140a681351c56425424e8b6504590e5692b8395232a4a0a002d42326ae079c0ed943516ce00146fb4395a4ae4cb2002c4b526ae079c0ed81e1284631dc5b38b8706760dac1f482fd05ea0e547678943000a00e48238dcb2362359c9009094970f0f5c181943719252d9e63b935703ce076ca11943503c20f5c0fb85d316c6431c2eb814d16ce323c1814b678bae04d40a68b6716cb0c4417a821916c92d9e116849d16cd2d9619d823916ca21045b3d0951ac92d96941909503fa47425b1d42303c2076c1eb881126da0c0a2ebcb630bae2e1c2ed8b908baf17642eb8b8896c72d945b185d516cd31de6da83d7200e31dc181500783b6022c6ce9007055f015c1578070a86b45747fc932b90724a0a7dcd32b1d253adea1a8fb901163adaa1ace4d1f4601fc7564fada8663eb43bb8fa2a8671e443bc8feaa857015c0385425896612dc730444b8896151aa11c35b02094db605d80b500ba152c3e584fb212a4a0a116c0bb26d908a61168228a14724ec8514fcf89523f3a4ddc52f1375507ea0589d513392d5e26a818b0bfe2d5aa0ec613109a405a8b8c84d22e1506640f906f0fda1cd29aad0c70ecd3f4e6d88db51fa64d541258d069c1b38f40418e0ca6ab117c2328fc49fa73f2c7e989031cb549ee41c927b10d14a5e10a9296a4bf15749aa4229845200c282fd20f2276150c27d8122907720ec43c456f8a6618242b7491d84560b0a14fc91d053d3ca6273905e9d3b02146924189892a497a0c1c1831e52062474e421186c61af2105c5c3076a21b2003c211000e082a84dd213235e418a7bdc419082e11ca7a8c7bd21351f262f4920e8b371f3c3e4859a9e9f107c7a78f511ef5459625685070f6616c2499c4af20c624cc4ae848b22c924ce01f893297931ef43e4867497472f240368ba2a82f03647b4c5eb035530e63ee856921c92ee63558bba976f2edc61c8bb90d422ef261cc6b90d5e30e25dbc6bf0d4e1acc5db4f51a82e3d443258f68a82f191c3248f4ca81f1b5c8835409a79e3732a02c6bb280708146cb521986660c9c12a51a58092486421b49838092260a5b5c16d0e512d5e29989bba34a26ec9c84b5196a202a45ab4b5196a202ac5b5540188b2484a2ccc5990b2e45522fac5f30bea164c9ae53f3843e0b24123529786b24d227dec6cf252d310e5fd8c431f7a2fe2935c4b924d54fae0a1813b1df12fee4398bfa8e9312943a4400b8366002a955c4b52555475623191d49f2310447c84c13895a304a4cec4a913392dce2548b72935712b44d54f8f81163e3a787c08b1e1d49b6253926ca7d3075ca0153e783664fa29eec901190927ee26d89faa783188c9ee4cc38fd6330a851c3cf214502762c8809c8c6b12ac31a4bbf88c62efa9c2c4e527814826072938481c303849044ccd9202333267acc6519e9464626b9190a30716ec8c15303894e4c0a939c0cf24e54c4e26b9312a45b134c916537b894e18449bd50bd8b1e012428e915d212e077485e53dd8b124a229e5c5d71b752f2e5e5806d174946de27382bf058246da2c3c7770b0d4f0e20893e6a77f))))) (q (q (q (ReplayFast.packedGroup 6 0x323425489010dfa0bd417d900d0e8e4b4c6528c4d18d2316c64893c718b932962728623033e458a3acccb511b2328c6498ccb0eb231e40068ca508ae3212652cc85013232841378ca48eb333b46708cd30eb23282665c8d92326328a65ac8d9196a0a0445c8c93194632ac63c8cc98132313265ac71300861e8a659c45f18fd32ae0588ccc995318ec4ce4c73866201642708c72994f1a94a014ca3990a23641378caa993f013c9ac4c9380863272639cc0d265d315611091b291b3321463688d9010a315246cc043190a31943898c6d0082327464984cd18ca12a4480810f18ba31e4031900d11b2323413c80590afa31cc63f88550822499a5ddc08b19510aee01a902680870aec0218c4d00fa327a021c04318ca3212021cca305760c9419782c504ba32cc0218cb50f8620841968331192a31a43248ca7177505be0b79090996b0cbc19683250662325411f8c6899670b1439687ac994f206464542bb994e0aec66b404380864fe2655cc5500fe3132653cca318ca1c4c15d87ac99471e7c6368c85010a327e4ba8c54992731b4642808b1899323e22e84f08bdf17bc1f380e510fa1f2c2a544959292007423591a1092a1c2c21a843709f245525b1c3d1019e24ba46dcb6311b52fce20d8417092217342954bcb908645d25dcc3d905c610225d7c3530aca1b0c40e4b9d8d8643925c7c6bf21e12e360d68bb8888f2e3471f84471c3923964728b8f1c6a388c0938e42973738bc73081331c392e560208eca96c72d8c665808b199d2e46a0493cf257d2e3e5c790dd1c312e3e09f812d1c2d2e365c68f0302763d925c6c14302923b925c5c9ff10391ed650189ff136243dc32a87b50a1d2e0e7878f8f1b4524d65c18da6835b06b449a4b838116378a5b1c087011233624e9c0811c1d24b67b3813b1e0d236e6518ca7011a32c219dc33b22b100161d580049083388c789808b1de91a5e7108e331cf1175e25d843a86e3079c204405b879a0dc2002c35b00b64204002430394aa00c2150ca4b0061041624b93268177097c15040b59a023e3c7878f54800b016c0828303016a0f6c05d800506b64d2476580770936452a2e5c4bb223515fe10a921888e7438c188c353043e0912181d369020b0414188805b080e07840f391d306062e645ce888d171d0c0e8e983031722220c5c643039132221c5cd422d83ce101a082c35b045a04120c4c48f11b5047e7bb93e70c0e3dca082c0b507b602ec02d8005020a04942bf93250312010c034848f092601dc08f82a985520c0c2e58e9b08e6021478945cb9d6a02146da44739d3604c40428f408607367477a81311e650aa611c82a9010a36740a581391da50aa674d8e8d02663a5a11ccdb5029604e476d4189824a24b408d811f005612841344105816a04941ed80bb00b600141ad918d020a062411c823b9aca344409a8db88473422c24780771b4e08d669780851bc506260c4908b091e01dc0fb81391ab207ee6b080851a3907de6ce8e9d1b6906260c48baf1a0d06260a685ca82f738ac6dd4105824a4d5c8b3807720fe3b2a05ac0bb0622016c002935706b6100418181e703b607843dd8315062e46340fb827504d202d40c4823a8177016c1ad8174816b50dc40885d680bb0f6411a830280b707ec24a8005016a009c5b1810500ba02d4174835b020e474c1fd826b05ea4af418a87bb0606016c11c8472816b0d6c5c594230f760d6c4e980b501760014154405d93a602d402e8840816b0d6c05a869680bb07ec24a817b18760174002835b004e421408383fb17060c0c11a82689707204440691510baf175c649484186b621043dd8b8a85530aa40834841800a07ec082842d23e60aa61fd82a9060507ee135935706b60414a1183150f764af488d810708de0fec42081fb06050aa615481fb264209a2239c6f108e505ee4e981e1016e05ec140932493a700141ad8b83016e274c8c64b8386b6040c1ad83170fe61ef487a805d000a079c1fd81db03c245e443e82e9170524b6092857f0d251a3e0a081351e49172e09c8cfe847708ec2e58b9519bd172e0a68135199108ee19d83371966327c09c8caa8453124424e85c880bb0494082935706b60b9417491f303ce0fec915823b00ba15fc2e58e3708ee4d1c92a822884770fec082835b0502424418a8f750f7611dc114c46f1f6a0c0a02ec35b24560014114810508aa0b6c17491f307f6076c11d82e50d26474c4968bcb00ba04e4659868f1cfd01761ad8e3900ba327a5e5c105045232ac72d868f86060176378805d0d1e105c237492da3e60014082845505b60ba41fd81db047624b40a68baf826e356a496d1f3000a041422a82db05d20fec0ed823b1b7204d46b24693925a1a4c76a81491e6d1a4e4968e2c847704949ab9019023e46348bc8499092612845f9932500ee323c3b5821905062ebc349823b1796052c6da8dbf00a639725e5ce711c223a0c73e8e810f1a21d45e5423b9c3608ec7114693a0421a4c3184c8f8502421c9924c77843e061a61ec21f27da0d4c3ee92f0980700346bb4bb999f634340418d009703300c7064b7b9fa636fa318cfc91caa052477b410585d24d5c1ad8bb90ff2041499280b70c6208b42e5463197721ff49ab8105264a02ec21c80b70fe61fe43dd8229000a0bd461d91f307f6076c8c68c3d17022dec3188b7f1fcd) (ReplayFast.packedGroup 6 0x2e1445388a5181630842e190ec8df32f441028c230d720d4c7928bc7043e090448890c9261e4d2c1bf8e7d1846081435c863b047a0ba461086f9112e228c6cb8c2518160a0c436820b0b7a2e140568c009cfb0dfc2038e7d16be0d840f08403170a0f5c1c38bd89e4b0b6c1ec8bd118463c9473e8b5f06c2079c2018c0b076622646124e7d840a1ae43ed83530492244448c90c9140e47b473e8b8503ca302a793c91504913c9661182db07b22f448298b5f1ae2081435c87db06a6092448889192192281c98780eb103910061ec83b308013c3e6108c0b09de36d2341c3d11741100616d840089a70d2c3178221040a1fa41828923125227244d8891513ba1a0c32a865319661bf426984af20a24f343914edf84421ac41224151a68a054476ec8f312813b6e4048323133214f271acedf1cba38d270bc1511cba054a34bc6971cba385a76ac3551da933260868cc89dab15ac8758e7c9da7081462a4ed1868e4d4275ac5a51dbd3ace05680a9144d29565378a770aba2882492ca41148a081452a4127924a39740938e3e9d3b1fa410291b2824f049c7174e9b900e08945b14e85a8361a02741c7df22053a0606793089cff4a1487480f29cfb15ac40e4e3986ae0eac20140fb81f60012719c6dd08d934e645088a705a230946119101176908de3b282370ed504fe09f81451c35317e388900898bb12ec8d246378c6e1a6420e803094130f1410f834b23fd23f62be8139280e16b2394d15b04da3a4447e4189831235822b9ce37212e453c50444778b1a20d42e74189831202246aa4189831235940a68e331ab506262558e5d1a7204942b98d69011635640c48d6b0f1202646ae8e37227e49ac31d84551ace132c9c6897b225e1c7c4278e391ab506266b4808b1ab2358c23484ab0f2620640c485030a3a4d946ae8477183a00e4951879d12b640446b641899ad2022c6ac8d630c3a1e4c23484bf0956317c62e91d91ace30644bd898112b2268473e81890e5244fc6ae93f50506355a394c72908ed39f66b48d63103212fc422885f1156207c43a8d6d0f3a1c0460e8c2f08ea16d48c545738ae609c42558c5f18ba397469c8d6b00fe022c68e8d59239e02646b68d631aba1ddc71b913f24d618ec22a8d67133a3acc60c4e7b985e30c444d8be89cbb04bc052931b1c733584719c26d0ae7022c6ac456f903215bc05485729c5b41bc9b292e89c5705240978d649c5311648e246918c921c7a344c5171ede4f52226c811101e11322b9c8190c1215ca250c0991b7d114625c858b0b1a4554219851b093212847b786890c72009c22841f98d2207e2713c04b229e199432c92e91c433dbc28b91812515385e78d81371db9384605683069c1b4c340614df9809212e428e8ed099ef11a430893ac987f10f433e8195187d33b61ab835f043533861eb8cdf87b209a2430c7f70a45216e42d886122e933662bb884d23e1335e41a91608bdb17b497e4cd388d6145c9724ccf844a1d144e84ccb816e4c92664c3cd224e063c65ac753128132ce10f82c7048132aea168197004a01c2651c57709ae12322ccc2dd00e9124e02491970926166421b4c9d905e016a64ac35f04560952649cb831a0932461d88404991b102c3874c8ba17206aa641c61118ff129c7eb84f098f3139c2dc46ef842e1bba639d25913b516e62df85b90b8a461a636c51b230531a617783c7209a2ffa4c4c55301a218ac31281b30b3a26221d0c3d707421012630c3631041316e1b1901297032e046da4c178fba13cc2424bff8fca0e3c1824bb18fe24df246cc55b1173034407b47d38fe643823e8c7f306ba0c623e3c7db0ada20723a3c2e526651d0e4d88928837f158c06781bf01f103d606884f3015614ec86980f48e771fa41028f9f04890ea61d4923a8e7321545b9447f8a66122c23f848308ba181c39c89b70bba1cec3a18c19248e110a39cc45d0a6611fc241896912fe1ce237fc33104b631e22c3c5bd0a450cc61988c8288c31bf426d897686633214636826f18da332448042f9a35e500212dc25b065e0cb4192833105f2325217dc6790b0d0be663688d911721d1c2308c851202319425482f905ee1bfc62e82fb11860aac1349193273a1bec63f8f9119210bee63284a912020bd417d8067026e1f1c9698c8c8dff065c8c786fe88c3118463647c798ba04bc62d425b98da096c2304747806e31a2230c8d91e4e321212dc69d18da010c3e887cd065e0cb412d82b727ba490c8e3869910fa1d9a12dcc6d04b6240446c8065195633da12dcc6d04e231b412d869d18e6118446c845519ea321464687470f8e327463f86fd0f1212dc02f8411245a49240268601249a32423e3c4c918c11d1e2ba857d18ba1bfe17b82fb0dfd096e34e8c7304b60a0c67a8c850d3a1f1c02187891966305c63f867d1939096e34e87c700861f0c197832504b61d1a230cc6d191611843e98c0d27b91f4e3e983310a8e45049ee44618d3a105c5ff8c7f192211845d89045009a477c4b3897d190a3194254878918312ec63e8869d065e1a643e183251042010c025825b08ea2ec25ffc33100b21384849932e91b309bc626475997f64c545ff474790421aa2029c1df00e5010e46c804304e233d2021c043199631fa021c043190a117464540439946324c19687cd008621ec65a87591996321463f841100a6)) (q (ReplayFast.packedGroup 6 0x102200dc3630036208a0f4c4ef1af107461a380a70fca0e4c86841bf85be3252083c1c300da3a8a062c3050e8640ba00dc7d70fda1fcc3f78bd1182a006c1b480c517c206fc5da8b790d3a07a43678c1b100e088412a8bb9178e0744102834505de0c244918683020d09561a28c2503c22e141c98e9c83d303145f0801b0fda309461081e903ce227460541e9984206fc5da87d70fe62f443f78c1500360da40628be116f21a7416a8205068a07441848929122a090410f92eb178e0b6c20441bf8fda03145f0801b037e079c6058c25269e227461041bf837e2e1400d80c517c20da41728b79269e102436b8c2107b20f6c60d8767178e2e8439f81b7059e3d6a0e8c0a5020106fe0628be1003607843a340c580361fbc60a87f317a21fb461283e906860e3c0628ecd17fe02941028bb503d20402062c01b16f21fb461280c5176a1ba444f8c20818b248c4e480c51742006c5bc87ed184a1fcc5e883430fde30543e08205113e30843678c1b100e0c34110843d18d24bb406a8c06818b006c1f4836901b2041c0ee83a880371fcc5e887f118022d7c05587ed184a1f5c3e080c517c249fc491892b214e26340e881bf003507460d981d1037a302c27b8ba0837f0d9c5da832b0fe62f443f88c010fda309493f892b117a248c4e487ef182a1f0407c8c070a8e10f41868c1b04aa2e840df88a1181509563f98bd10fe230043f68c2524fe43244a6838f068e1efc1e383f7113e0b1c6108fbd178d006e0628be116be006c12a8ba1037a0faa12ac7f317a21fc460087ed184a49fc495898d1246429c05587d70f8209540e88c0b09ef06fc603855309e6034429c85130ba6167431442558fe62f443f88c010fda309493f892b117a1f0407c8c07037e095460540f98aa6034407c41bf81ca430a00dc7f30fe21fb406281b317a230045af8c2517c249fc864894d071e0d1c0df8bd90786006a1f5c7f317a21fc460087ed184a49fc49588bd068e02ac06780ee837f06cc5f08263178e0f1400dc01b07ed03163f98bd116be0d1c3f88c0101561fbc60a87ed184a1f5c1b1907d0d3a0fac7688929117e245450980c517421be41d8839d170a2f642d2882f10ae1c64610934f0d9e2ed460d8205253903165e88c0116be02ac768892b117a06fc60584f70762031227bcb5f019e2f4460080ab1da224ac45e8347170a06d407743eb868e0dfc1c48bd907ae1ebc1318bb5178e087c39d43df9ec64ebc8cd4255914209521d4cc0b17c222844538c25225a308a1b6c4cd1f9d081e08b83df075107a65f081e91842081c6118367113e095682c8c24840f07a461088a517c107a65f081e91816081c4538c22840f07a46058be12202228461241e997c207a41a1834f17a243fc61141e997c207a45e88095184a43fc44d8c2283d307a43f287df184a440461141e985ce006c5f081b303d2309444d934f184507a639781e906fe0ef41d38b8517b20f0c2f241e990da36742e1838d1709006e5f082c505a20b3416b8bb5178e30842e083f11a72302c00d835906ca0d9c5e88b5f1846226c3ef8c250e5e081c86489ff03d221b42de825483d32f841688bb5059a2f1c16b8c210b820fc469c8c0b00360d645e8836516be0d9c61187df113630943978207219227fc49588bd058a06cc1de8b8503d2029c92f8c07241209566009301044f1a743d64207a2220c1c60080a70b7a46ac5c2401b97c20b5c61082d1176a0b345e385c107e208ac162801b13fe4324103825703fe085c10a8c1517a2088e3f48304840f1ba436f8c23182a226c3ed8c25012a2f4418281ff04a9006e5f082d718420b445da82cd178e170469c8c0b07d60fc416287cb0dd21b7c3698c231836226c612826317b2006c5e8809587724a5a00dc2f10d3a30543ed881d0e5e18bc4018b0116060db460085bd25c220a448f840b083e029418387a9124624a439b89c9127623044d889d10cfe449c04a85850caa089c1118531040e006c27b436d8fb64c045af81e303ba2e145d0810d1c22248c49d836c8f972f8416b8c2105a22ed4162934f1846226c612872f0f5917061a085c08ea3085412a45c186860d3c5e88c23042a1ba43a8457f9d1a06ee03e8e1a831b085498c40c5818a2f440c681bb05ca15fa0ddc0c517a2063419a8c3b06ae1be45d08bb503760f645e383fb059236720c6c0c517a20d5c37c8ba12456305471c87af080a0b1416d82e9176a079c5e38c2116be0f4410f86b5019e0d441238c7518e2412a062c18d0f5e2ed40628345080e101416282db05d20d8c5e38c211846087c5c785c0818b0bf40d981df03ca079c5d08b8516be0d1c05380cf018a316c0778c23117623823d7c35f05ca100a0c6c3c107ae0f641ed87cb17b22f1c5d081b303ca079c5c28b5f00da04341a380a7019e063447c88f7124e24f418387af00b51f2e1ed8ba125d606ee5af81bb1ae5031660081e503ce03145a88d408df30f6c99f840303be0ba478745e587ee253c49383071c22029460085bd2681170640982fd058a1be460a8b050d7e225c9428c25114a228c39987f517c2302c1d9930510d217042de87cb106a300461c855116be301c2f2902c8d07033406c8683125d1be65e8820518461ae43ed83530df20dfc79246f98df22f845e8820518461ae43ed83531cfa3c961828f27125139f644d8c25071a) (q (ReplayFast.packedGroup 6 0x491c1ee90f30eb638e4726806902ae398e74882689c9b127c20e802f0046106c149901504d2198c8594ce7882e124401181e500a601a475b49d385d2092420b87a913a6014c6058eb693a70e741d9849f005e491c3c9c75b04d10dde124879306ee274c1fe87ac98eb297452d889914a5274e3c983b10f2609b44e9907d0f2612740168c75253e105c7d48f311ea604a452d88191f4931d620b80871ae9274e1bb87931816092420b8e3f04da1e947268417005247044e94c158bd6431a1bbd07d0f26302c1bf8249093a107420b8023005a0eac1d8839d076604847938f25182a029406080c906c2079c8478c7526f20b940fe83771cc531d67938ac116862d0456a8b3111060d247668b4712460f7449d8409193a3cdc8778a74982b302c20b812707fa2dee0298eb68f271e4c1748b7a9737107420c908a96f709243d687938492105c3c98c150492105c20c8c7517362dea63ac26f18292e6e60a8f3705b60b94124841721a22e6c5a1884f1cca3af403f8fe89737127c20e849708322e6c59c86950ed620cc37c88690fea07f260ac249082e4de42038c15083a1064840869916723adc75f92ff1736373260ac249082e008c8ab9305170e2d0a5cdd04518e22cc43f78c608f271e4c3c3878d1fcd1e4e7fa87931fd124b65498aff166a501456241fd83fa305209fc13f17350dde20b8f6719ce33a4496812902863cf47f7837718ea147c8ba5247a48e495459688831655495644688991699491e5a48b4b110e2ca2029c029092e014a124c27d0492105c684808b1b893cfe1b1849f093a44cc79f8402a477222c599522d8fee14aa915cac11586222c563522996222c3c4458b14a43329a42f78ae0a3e711bc37a4757883a10643ab9034a3e347448f68dc2863b043479a424984e2105c6cf424384920c7412151ed95da106c20c8e1b15d2435c44e888515ce2b8c577843f1f7a2b828e8cadd235e1b8470d51b1a35e386c3708afaa35f1b7436d8f5aa34b11747d251a1a3422d3444a8b2aa34322844448b2ca33722844538b48a1bb43745a488a71655465e2a88b16a31f105c6d8518b951222a444a8a8f24fa2a528c3c0ab1ded460e2c38b0ea2f30d543e345878fee161a8b3cb4b11122d228b1c80b093e124420e849710723b2494c516187ce42928acd0dd1136222496f8b4aa2a32bb4575888311322bbc96f8ae2a297127c24886e90dc61cd2891c36720b1442e54d82d715513ab60368eaca20b440c7ce83f51eb9440e1f883f31ea543fe03a8ecaa1e32a3c44590eba68e2a42874d0e3212a2a4a871ca8f06be2ba2870c89915c5437644d88a11651434e51c889b1455434620b8dcca187127c01781752186100a75fc0291d7d430e1eb8268a12b225c548508b8eaa1a52840c3292101421620e841915ce441c540504b9526222454a4fbd8bce150a359cb3b0d662cba47bc49f083a125c20c88f684af085c12b4c7198e23ef45a050458d3e1a945475033901a40be4199174a0372bac3508ae497ff0d0c5ff5019a5fe43cc0825011966a1a8c57f500b95e21a8c585500788da401a804c0ab1dd5401e35786b115f93fc657e8aff11062c127ebc58515353f4e7b98a929f9f1fbc3394fc988da2a0a7e1cb3b11162cfa7dec6af151d3ed65548aab112e2ab27cfc2db1c353e3e19287c310413dae7b58b3c9ee72a0444d8a909ed72cec44d8ae69eb72b7457e889b15fd3d5624f849d06c63dac2024f41971a3cdc70dce1b16862d0444d8ae89e6f00a424b82db00e93cce20b8dc89e4f3c745948b2b112e2c9a792ca5d14b2225c52d4f1d9e3a2d0c4518b489e3b227444c8b409e1f2bd457f889d15f53b8e6e18dc708ba3712751cabb112a2b1a715ce2b112622945a54e7d91162aba72cce591126227c5a64e59968e22245a14e2b95de222c5754e1b9c322bb444b8aea9c33229444f8b489c1b22945944d399a72225c44f8a5b03ca2baa69cca5d169207944528aec992b0d7c12a4c758922107420d885d270d17ee24e8497266e17ea638c6a70d562a4262fc7f90435166601484970b3130ee248802300d20a249994c25959229245e88387252e2aca611c7ff0635306e2df80b90a4930565988a8b0d7e2cca605c49100460ec40344c07802a0822600c7ff0a512f868e980c697b32c24588856b883610642b58555145e4bb45834a318aa215a45184bd194922b241c58aec978f42c49a98ed0976b0cac8914ba1a56230625c7c78d0f023f0a5c2c14726fd2d7e2c484170a36145c62f4b518afa04cc9bd4729855a1ca2581c4cb27192c062659338927b183478e45bb9bfa34bc8498da6827f38ac8858f02827b16ec09f8141028a04f471148f99b6a051c6a348f786661a6487e48bb818e38347ba444b877a1b4a06ec0dd089500ae090802b04d11f2e1558caa8f7f12cc7b190390a0618eca0385ae8e8f1c1c39a474388d6468239dcd030496366237cc8330fda21a2369c5c523511a0e0558ed08cff0d7c17591288bcb38440dc91048b830ebc1ab82e302e916ee771813f1c32052c7214585955a226c555413f8b0a4fac09f8e588b0b3b8c71e4539808610bc3fd8e330a4616ec91445318b7e18b2289c0dd01b217ea27bc3470fd2081435d83090e7624ac19083eb917a03ba1d4c7dd26010c3606783c7125d0b7e1a8824524ca330a12ac3d905be) (ReplayFast.packedGroup 6 0x14b45898aff18b628ec06380ab0ace3c0262dc52d15fe1fa41a181ff082e106c20c81e316f21ba412786d725da2d0c8818b3d163e031421f878f1f412dee454934f168524963f78674922f0844318c249235508463188a5b0422474c52242118c62296c10880f11492092420b8023083600b417e8343122e287c060892514ba21b43f6837f0a56219c9438a4d1072297c3f59111148e428c491492585fa18c452d821101e22924124841d082e106c4228889170e297c1df8dcf216621343f88f030156293248bc63114b608440788a490492105c017802316f244b49be8a5d0fde227c52c8dcf0dd2213410d89251f1518c610880f11492092424e8417004600a424b802d1136229c44788a514ba294c52f8a59250e49f48248dcf0fee1fe403c8a43023a28fc06486308ed707040368d1e8c63124420b802300d250940368e0f1d323ae4747857d20d108460788a49093a107420b841b0052125c016815f0422296c453888f114a294c52f8a59101a49f48248833008601e4521811d147e21748ba8e910ff2291c52283811ecd08460788a4902be092420e841b1016084452988a9112a296452f82b18086217437c421181e229240af912d143e16f4526802d0046030c24e8491082e106c20c86bd23a60cac52285470156293c2a98f0082bf127424884170046106c0168a5d0b9e226c52d8bb123a61fc4082c0c10a5103c624e8491020a337c07881e502be0f7415886310c4608449388f248c630ac466f80f103ca3f9c124841710da2e1c52e42b1820a3f9c66f80f103be0794029802d093a04740af8e9105620f74248802300d2079c20b863108060d5c0608b7b027e188c938463199be03c40f2802d093a077c08e8fe702be3a4424f802f05b609a21bbc1891c5d0ac6016849d023a12440118069082e296453a8ad5021a38bc74c807d00da3cc416d8aa882bf337c07881e50922008c034805303ce077c7f381050492127420b841b005200b420c82b110da188c2de82110a86030c91480e721ea48ac3f5837702be296451b8b1b015a0d1c4c44377893e125c963876b25fe3b2c16283ff0dfe3b12158ccdf01e20794016849d03be0474248802300d2079c7f381050492105c1588b87168629745a686931116030c62d8b4885630794248802300d2014c24f849d082e125c2e78c5b049a057c3b582ad1d6d09365a08b4711062d0a078c10501e20ddc1268917056218c45938b470b8a221c5a1491786ee09347f381050492105c4368b8716862cac4488b4c8c63337c07881d7093a125c1bb824d0bee07847f38105082e05b43e982b1164e29d451b8b0f15822d1c05585d91e090ac61bb824d0492105c158815e86ef041466f80f103c2075c7f381b306ee1a741248f2710da05b42e290f51ea618c45948abb146629c45848349019e15a448b4631882e228c5618a390c622c427a9cb2714ea28dc5a08b0f1582033c1a48561122f02ac73f424d99be3f9c12486f906c6124408280f103c2127420b8023005a09347ba90130b8e031c5c38b43158a2cac51d8b130c6313bc0558efe849b3f9c8998377049e3d4a078ccdf020a092424f84170046125c016824d01e2057c963891705ea0d5c07d80c323d645d4318883320263c9a318c249082e03c40af891706ae18c248bc249020a105c078815f049a337c7f38023005a03040648fa506c21fdc43488330c6103c61268fe719be04141248023005a2c9c07880c101923e945d887f710d220cc7fb40f1820a2c9c12680a51fce337c0d983770d3a105c011802d06ae03ec8f181eb146e07fc1ed8403058a093c5478dc50486187448b88bd01e13fde5a38ff5911a2d02318cfe7020a303c3188402849b12741268fe70492124443685c914031fdc20b841b0a5118c624b84c685633f9c24b8105181e0d8c2638402849b3f9c66f810506ee092424e8491082e00bc01180291e4e173440583630fa601a43188ff502be4e8c04f8c0f067e100c12682b1140118c620b8a5916862b041c986309fcf337c082849d005a0ff47f383ab07620e741d981211f4a302c5bd4bf3893a1fc45f94b7b882e2dec7fac49d0922105c2e6813f14ba22745294fef997621727f3ccdf07fa041424e802d07560ec41ce83b302423e946058a59093a124420b813f16f617327d2c023005a030406481e717623c9a66fccdf1e6e09bc5c64f6780da3ac27a9c02f00460d8c6794c5f805e008c3fa8c5e9d7f0ebc8354c0f893e125c1ec8c0e82bf057c3c687751fd5057e7f487811fed05760ae815f02c2101499f83d727913af679b8b8c9c9b1244011806899bf041424e8417004600b4203933307560e741d9812119be10241b183611e4a0304605812699bf127c0178cde820b04144e98e4d020a092420b849d004600b475e84071d7e2ee41b0835726660e741d981210182049c52e8a5b1106297c79ec75b0f513afe0828ebd080e0e745b34ebd8052125c1718e6580ea2e32726c1050052125c1b18bb919cf01d45c689d3981623fe1748406820b0ddc12488ff06c61b3c17489d3181644cc0ba81050f51274e12488ff06c60ba4861839d093e00bc13484170f520af475b48ff93a60924673886d05d2008c3d48e4d1d7e455c13188fe9c9b0ba412489d319ce21b420b802322ae3ada673c9d305d20ddc124849f092200bc01187a919ce)))) (q (q (ReplayFast.packedGroup 6 0x92418f8925047a084444d8efc863f03c4124841d082e103418f86751792042449287f50ffa1fec34e91d115d62bb470d8ab315be159444186df06924a145778a8114064d7448a93f315350c7e20683670b3a0844078841d082e106c20c8ae50abe010c3148aed0b8617145718adf0fce198c540910922022b9c575901b111a1584577880d10ba1b5c559928513fe1ed487b831f06023f1a331c0f115ca18a45768211077a03c410883670c522bb42e28adf0fce170c571840d0b3a1b5c55982050e2e2bac2b086b90cc51c5e20b840d01e218a4576821106ce170c57186d7156608142af8249093e00bc3f68869107209a416e82931efe05c47a6808d1f0d1b5e07882490ff23dd44348aeb1066223457746298492105c2af8dcf081a0d9c10880f108321f8442788470dae2bac401888311322bbc57185bf15be1c5c5408f090d720d4c54d821f0c523e1466d8643040a2acc6658a2b260227f44ff8b63182e486238bc211093e00bc1738717074a09a4783871b87ca1d6c48e471785ce10341b382110492105c7ce82931e0e05c475880811eb91b5e0788249082e157c6e7884f081a0d9c10886d7269e2a0236bc629082e3e147ba8205156518a620b817302f23e247a68e4900f63aa42cc80871efd157e2068367042203c4124841708322ba42af8aed1c361c647f08f8d0c522a041028e0f156518a607886d720f1157e2e18ae31122228c5778aeb077a1be2206c211081a157c1de88488abf0844017862900461034a06837f01e22b941db8ab30fd23cac57584f59ea641e2206c0f10c522b940ff8a1d06ce16741088249082e103420c855f15da1f844248dcf109e211c38b871b1f8a336c66e898b15d6226457185bf15be3cac10a8a810d723f2c27a8ae70da22b742b287b5175d13d63b886790c5e1bd432a8455138236d446084c909ea4922795cae503fe1074017802308322acc10d934b221224a457389b10d42284e31786549317157c424862906ce1274248802f0046262c2e387f123a644ac10d498b882e1064078855f15da09246e7884f1f8a18a41b38211004600b42df8adf131643545bc8ab31456031c8c3498b805e008c36b9226909303c43148ae515da092420b841915d2386c44e88850e322b8c5778fe1157e2b8442491d31e65212601780231e89157e31483670b3a084407882490b8617145718adf0abe2ba444888a315de1be4575455f81e22b940ff802f0046157c4248aeb218a3caa424c7e701e20924446856115de20cc5cd886915ce1fe43508ab30cc71ed4942455f81e22b943f381ff04921a742af8aeb111a158457787b510664a1443487f91565157e34e8ae50fce07fc017802322021b3c373821b15ce2b743e9862f0abe029432a898b063d18a61b3821101e2092420e84170c52198c2e187f510d22b8c336883315de22444468ae90db62baa331c0f10492107420b84190cc6386c3f791f10cd9198e0788aed0492107420b841b0832373c42788491f8a3374509869d0cc6474436f86db0d922a045758ae7110622641a98221087e2bbc5718ae12166179c2f7902d1ece2b22509caed082e373c427841d1f9619b43f78aeb0c6320647e3462983fe0d9c2ce821101e209241bf83bd076e0e9413f821715da2acc5648a810fca20bc1a28305219222fc4ff8a1310ae18a43d68aed23a23d4c5758899175e2b8c2df8ade8c5303c4124841708322ba49bc878f23a247b47d0436784220d9c07886290c622bb236bc6e90dae1bb45748ae715ba2274442843f15c62bbc7c5cabf15c13e2610283b715653d9e534923514553d4e01780230db61ba4a064f33805e008c79991d115ba1bb410d4f33805e008c8f6843f04361b5c57343678c520d9a798c52d0dae2bec21f8b38957f106c20c8fbc922f106c20c8abb158e2afc55a843f1f7a2ae2314c4170492373c4268f3286cf245c1b382111692223c5a6919b165603c470d8029092e3bf4173862907ca1d6c11592df1d5b01cc161462981e2386c77e82e71692223c5a6919b1656105c01484970b0a18a40ec807514f20b3475646299e0e1dac53c85eb0c513bf65a4888f169a466c59580f11c36092477e8a3b03c63c1c78485850ed629e41f380d90bd606ba784c2dd1e793c1e014849700e601d43ad92de9dfb03c47628417039a35d2762ca9323362cac70d84170052125c77e418da3362cac70d84170052125c1db8ccb1476063454981cd1d8a3bf60ec8a7900e60b44693806d1b3e0b747eb4ec5882e35d20c6c3b7199628ec2488417031a0b9c1499089039a440c7ae43678422245c5bd83671c1f0edc7ba436796f62b141a18e0f06ce22ec4114c5b815610fc77e48bb8492249459a8417004600b43f88b131d7228ec62d88bb01563c243248f070dda3c042b38afe9d731fc45898367082e106c20c882725da14b436b8b1f15fe2cf42a7843f1fb9383e5628249124a2cd43f484170836106454982051f1a3e2c707836917622c4c41392ed1f122c7c2a7850915fe0c2437386d512462d0c59e8e9993921dd44ee4e0f882e106c62d8cdf8fe2148a62dca3b082e008c0168b1311764022492c41d082e24925bdc249083a105c20d8b7b043242743f78ac5152619b436d8e59168642cc1698ad9070236c413f8d9e96f7105c0178023005a2cd48e98ac504360d9c5bd8b2b2026) (ReplayFast.packedGroup 6 0x16162c2889b16262cd431787dd0ca916165998b490fc2284a2afc18d02f205dc0ff831f01e2092420e84170abe19b43de87f51c361aec5618b4922ce0d0c5ff8b9b26ba24a47b58585122a1c7c10b8fd28e3f105c20c900719651aee124841702f203c42af841d0cda1fd470d8dcf063e437470c87bd0fae423c31d817703fe106444d888f16262d3410b8b9b26ba1c7c7e98f071ed616144ea82d10d5e31dc4b18fdf1d7615942a892ac8abf06340bc8177063e0d9c10880f1049200bc011821b0d76157c45288a7083a106488384170b860ef43148b27164a0b9c350898f1f951aee0c68177005e008c10d8179063e0d9c108849f0922105c35d85c30b8a0ef445d8b29106628749ae82e70eeb44149318e628d7705dc011818d005e086c0bc80f10492157e70d82e70f5906360c6821502ed0636124841702f203c41088367063e0eec6e78177043200bc011940d082e36c41f9884f1d8a35d20bcc177049200bc0118179031a143e913840d883a105c3f786db0cd906360c6831f06ce0844124840d0b861be427ac7cd1152224c596440d82f205dc0ff831f0422092420e8417005e008c20c91d304362dec3f790d7113e19b459c8ac1151e1a741108343071e1f948d94179a3a64d3c18f823d0eea396484e817703fe0d9c2ce821116f6227c4508178831b0c7c35d840d031a4d3c72c440d863e084435d817723a62dec44f837f03fe092420e8417005e008c20c940d0fde435c336937d0d3a3d4c51b8ac1151e2ce41a687e518a906360bb821109ea427418f82110d7605dc8e98b7b1142227c0ff83670b3a05e65608b2716621fa45ff85bf157e14b44958b0f16362bec4c684f30a9e143a0bbc367042205e40c68f7502ee1f420c6c179063e0d9c10880f10492103444d818d0777170c1dd855e881b05e418f8367042209241db840d0b86157e3fc90e71175103612484171b9e2d24427918e82f30c7c1b3821101e2092420e84170836103431d855f130e386c86e8dcf0b7e20046688b491586459c42790b31e0e05e47c282050e363f4a0bcc41702e605e438d8f73040a3d34724807b1d511c6e24f802f0e3533462af840d0c76261c1088367063e43742df880101e2386c24f841d005e106c44d888f169a42cc77e8f070e370b9c38d8268930f157c18f83670422170c4c38c5b943a38345934a1d9152229c5a04987863e157c10883670b8622ec40685c5081a092420e84170836010c42e8987114e2b0c50e82050c860b9c14981712209287645d8491082e3e141f983811e9a2b5c9318e90930f010c45d880d106645d43eb927d15762c245948aa3130e2a2410286b9058e31dc2b4855114664cdc58b4987a4fa2a8c021880d106645d43eb8249083a10648848b25044a261a4c7c3f11f51262e1f08268930f107420c9109164a1a841a1898713fa2724947873705ce1ea24c3c419103a159496d8af4917722ec596888f165122ee45388951695190e54488a71521157e18f8367042209242af85c30fda190c35d86f90eea44ac424ca89112a2a523bac21106ce170c18f91230ee91f365a38895164d1dd654788a915111aee4058367083a106c42e832520b1190e2af87ed04220d9c2e1840d063e092432187cd077a21a2321c7ed1016107420b841b10ba45d437c88391d4608147c2838115a218f644a8ada8abf103431d831f01e2157c56283430fd218f457f8643152624b410286bb0eea1b3c59e82210c5e19544e388bf12320c141f882408eeb105c20c8a93040a18ec20e8e5916861bcc169903705da3dfa321c63d15fe1fa418f834306ce1674108841d0836190c2df8b13269e396455f8b1f09e6153c287898f117e22ec9be90b314762b641c091108c8712742488b2b0b8e22a43f8912b168518f631e852d152518f618f83430492105c1028f8d0c7a365c37386d516862cf41698775207918f63c386631685157e206831f06ce0844124849d0922105c45086430c7a373c427855f0b8e2aec424869d26c9157e20b840d0cc6157c55a82051b15157e12484171b9e213c206831f11120d9c10886bb109236c45638f070abd212620b82051f0a2ffc0b989291e9a2454424463d8fc2228444f84171cb22b045938abf05de0e3c10285bf16363e346688f8517fe2c3c279884702e6248c49488c11e9a245431e884987ea090a321c40d0fc20c7c450889f06ce167410884170832190c72c8ac1164e2a3c55f85bf0a5a2c6c5878afb09e6153c287898f117e49fc51b8b791e623f72321c40d0fc20c7c45083670b3a084412484171b9e211c9a78a7f1512412c17785bf0cc62afc5428a83150e153c40484f30a1e261c4c788c1117e190c5ff440d863e0d9c10880f10492107420b8023005a106436b840d0e2e249459a8abd1516227c450888916622c8c59b91090dd216fc3318abf165e2de45858af7163228d40638c5a8e2f105c70d8fd30e2e2cd444d8b328e2f1b7c08446d7883a105c2e182b11e2a18a659188a716650ac620e841b1016249459188a9112a2cc41588b36881b0c7c1b38211081a2cd444f889b114222245988b3316462cdc2df8abf0cc618a457b4663882e1064373846c8c532c6458584170a9e371a206c31f06ce08440788249093a124420e84170cea24943fd8e1b0b8e373c2068b4922ce213c7838db10abf05cc0bc8b8c881b)) (q (ReplayFast.packedGroup 6 0x5dc18f8ad716820e0c02186550b0a0ee4127c41708362184127458582ee049420e84170046106c01685850b7a217456180c9162202b465e465582ee04941248417004600b443685850b7a2b0c0648b11015a3bda18fc177024a03c41248417004600b438f88bb0f261a3c41c865525c203241088b11158602b41c6831f0eea3bda3c9c0f10e3e22ec0bb81250492008c0168aeb15de220c57688390caa4b8455980c902821e4a45dc8bb1cad1c7e078841d083642cc38f894521ba2bac8708aec928b05dc0928249093a12443fb85c90f270e9c436471f82ee049435d8e91074e05dc09286bb1d2209b410c80f104921eb470d421982ee049407884170052086438f8aeb15da220c44c8aef15c61aec3c983e1107e3a4460a887b04da2514a138eb68f2705dc09280f10e3e08645768aeb11322b8c4418aef0d76092420b8e1b1b9e2134423884f093e00bc3da8a690f2645423dacac9024a127424884170836043402d8f351e7625041df85cf11e6385c0da89e114551c7e0bb81250922008c0348177024a086486e868f0d7600a438f83e1107e3a4460a887b04da2514765471f8f6a08640bb812501e20efc38f47b582ee049410c90dd0d1e1aec0788e1b04923c24347855f061e2d9a38fc177024a086486e868f0d7603c470d8029092e0c7496f879f0eb643fa18ec4170e3e226c56b831d14ed1c7e20b8ad9063a29e2187c41d08363a4418790b28d7712740168121182a0472347d1671136223c5a6455f824a12742488417083604fc2aacc010b9d086634e8177024a092424e8417005a1c7c1be82f50ff2195409090330252086444788bb06ee04fc35d85bd147a2c542b480a91e010dde0928e4c84330bd43fc903301e20924577888d15c602541dc8a8110da0c6c8fc83530b3a16f40ff821914562b7c572856907521f743da412781e20bd43fc903315de2234571802d02ee049424e82490caa048420b841b083204fc09386bb0b7a188c5158adf0a860d543ee80a913122b82094c2490caa05dc078812902570ee4436412985ea1fe4819802d024a127409080230aaa2bbc564888d15c616f406183b915c604942489087082e04a41bb868f1c7e04ac7174377882e0774534810d06ed04a620b8f351caa04340948a6903ba3d722aac2f50ff240cc0168125093a048420b8023111e22ec56d85bd0706030c1ad83b91e6a0c7418a855f14f50df60bb812501e2008c016841906fa032406087f70e12284c2de8555114e229445d8b2716f72034419804322e9155620b8ae115c615544468ce319ca40bc5774a1382ee0494011802d0192263e3fb84170836148a1bec17701e2092420b841b04222acc1a487df028221b41bf837d13fe4324708922d15bd0df61a48417250a149456f83a90aa228ac99b8ae08283092407881771346049424884170046263c577888d15c616f456f80ad0eea3bdc1c38ac904c620e41be8a131dca05040348e1c942700b424e811d082e106c20c81dd013e151c5188f0086fb105c77b8029092e3b5c1be812b14d201e47728e8f0c46062c78249a3882e010c6758ae90f1e1bfa4c7c833101a049424e8491083a105c20d802d10ba45d43fb8adf0b9202b48248ef7023a0e1c7488ac88423105c20d888f114a0844400c7f70a5108464008210931b05dc092849d005a261c0909381218d08460bb81250922105c0118211049221b40bb8125093a00b494f4987882e04942488023042120060bb8125093a124420b85c91002261c77b83f3071a0e0c7728ac71562188c8634987824a127420b802d0f9a412408e8e9110c60c7455880ad15990c761c1831c90c729940568a6c9003127424881250b92107420b841b005a218c3ba87cd101a4124859885d023a010c6628a75021a2b523e6cb15015a2b1a3bac41d082e106c65e8fee8e3f05dc09280f1083a105c011841b005a2bac0c683670b7a2c442c28ac301920e340568cbd19761c7a2c2c17701e22bac0c685bd16220494124849d083a105c20d802d05ea19540908ad70706161435d8a39015232f438fc85d1ded1aee3fc82f5083a105c20d835b23f20c6442e828b198e32f40978cac8b0b0494011802d0b0a030a32ac7f910720e8c434458586b61fe40c68125093a105c016812115ae0e0c1dc83151e6a043453b855f83ba44147ae8281025239521b3c41708362184124886d02ee0c7c41c83b9049f0494011802d0192093a18fc24910da05dc0928023005a219c3fc80c9074e093e20b8125093a1244011802d02420846034813e831b049424e8491082e008c01688bb165220344198a1d008645d43fb87f90b9203245888ac30b4205e60568f0282ef03c4124849f0922107420b802f083608441b3831f02ee05e40c6855f0b0a170c2e288bb101a20cc32a8b29143a010c93e885d22ea317c12787748cab0924078821106ce0c7c0bb8179031a157c2c285c3117620cc40685c50d3a07fc2ce841d08360d3c45388a5164e2c2402187dd10ba45d486f8c5f0c521bac57a85650f6a20722c2c69d03fe105c01780231c3643746e785bf0b0a3f4c10d834b235e1b247b582210caa226c5898ac50fba15940c383f113e119565618b1116921f8c42791b28b0b386c34e841d08321b7c37591091eb63dac2c289c7134622fc4ff865515862ffc5a4465591362c4c56285652509) (q (ReplayFast.packedGroup 6 0x2c7406880ee842b049486e868f0d760fa470d8391113603c424e84910b9e2c442d28ef91c9a388c47282151dde0a3479080991dea01f47838e92842b388c1f48e1b1136085479087a1108108560ff868f07d2386c07884170e2602643288ef516661c5c1638bc926ba3f5a108c127042a0c7c34e91d3024a08440948391113e0efc36786e90db6111c426884b0b4a2adc5868a8516160d0c9a8862f040a445449444478922008c0348e22877f2c3c2d28d4a86fb03c409f8b090db60dde2108b2286cf03c484e86e906b72cc42108b0e863f085409391d3024a0844094839101e210647bd835b063e3c7c77d8e25109a0a447fe431f88b611947854215824e474c09282110252227c0788419042a0c7c7868f1f08b63dec1adc39111422bd455a8af1160a2de41a19351157e28b44958af3038e22f407c431f824a03c420c83950b4a04dc5878b150cc61aec5788ed908b63b8210ac127024a0844094889f083208541ca85a5026e2c3c58a86cf0dce1aec55f8b0d15e23b6421f8b06842b04941088d4a824f049c8e9812511360fa407884170832437434786bb1cba06341248b110a1a02a486982150ffa2ccc210846f1eb508561ad83e923f20c64145821504fe3f4c1688e508493105c20d82198ffe14aa0c6c125093a124420b841b0aa9049e1c8812511360fa4078849d0922107420b841b0832049c2ce85cd0b9e084470d868f15861aec17783430fca029c8698709163a14a440487bd0ff64d745998fd7078a05dc7e9910906ca3dac1128103125e24e44918a0d139e2ffc328864b10ae27444178737243a2b5a081c0cd01aa040c0ee8a7682ef0f14404834305de081410f82c717fe248c864892f129a033406a83f714ee06cc1f38f68824f0494450889f005e008c20c812702ee04a40a0814f06d207d435d8abf0cc64df45bc818d0fde4d3c67986cf0b4a04cc5838b0b156e2bc45428b0d040a10fc79641f5957602b4584418d829e03c420c866316f21b3c0c6850b015a245c800418d883207d457841779136105c56180ad0a4a2c420a7ceb3156e029c5174141961e02b45604129882e1492093c417029d03c620b824902ee049409381410252063410c82111b9e03c45a6884d1e06053e29287cc81e309240938141043203c472c840d082e05dc092818d042204a424e802d11120f245628b3506860e3418f8a3b038e029c7728ecd12564324479894d130e0fdc085811d032e4dc40a7431f8492049c0a0821901e239642068b3502522b140c68177082e00bc011836917624df45898eb919e602b482582051dd503c60bb8125024e08640c68211025203c4124841715da2acc6e7884d1e06029c0568a2b17622b7a18ed1a115de2bb44438ae2849f13d4577889115d108661b381270fda06344058177024a1274248841d082e008c20d802d0d7a01a4192917510ba20e409082191cba39540988e2e84333bdc76b81351c390636094812702ee0494011802d02f10506094812702ee0494011802d028205e60648bb101810506078818d02822acc576812702ee0494124841d082e106c1088b87077e42cc3f88adf0b4a05e20c6c12702ee0494124849d09221fb4419903310ce0c9435e4141824e05dc0928249093a124420b8023005a04a40a08bb10b9e03240c68177024a008c094802d024e05045d880c9092212742e78417158a2c4c0568f030b422cac35d8986828305040bb8125024e04a4011802d018208441248417031b06346e74211893a124420b841b0b9e1fc4294418d909a05dc1c88249082e3a7c4c684471eca0a141fa8fa6828305dc0928129004600b406080f10922105c51d8ac5038e029c1c68ef71dca0efc86393812272261a09fc13f168622a4595413f913e22845934129a3a6049e0bb812501e2092424e8417005a086418f8121024e04fc0948ad705e20f0c1c181411c3643745a48dcf17360ddc4268f6b100e06342af80a51e0e07240a8810d14ee0f9c96f85eb25aa06c43ad90d3019a3f5c1a68225059a41ca0c6d0dd15ae0e0c0168125093a048420b8419077e0c747e28fc70f9217ac58e85331b75050609f8177063e04a456b8383024e00b4092849d0242105c0c68655209229dc0868cc5206616143fc824e825304fc09381410252084417a87f92065050609f889b024e086407884170832386c5cd8f6b02821a843568b351c663d6a0a0c21921a104fe093802d02ee049424e831f024208640788249083a105c20c8aeb1592200c178813f1c362bb45e88dcf17361f64423884d11323dac57187b514d245441f385ef0bd61cdc3ad8ae110fa3f5c3de82250cda2b9480d862f13a23f7c7f989cb0a6e121209fc0f115d6049c10c8249134640cc3fa87f915ca0df435c86a1210904a60938177024a105c011802d02520df406488190fee338c8194127805a05dc092849d063e048407884170c622bac577888315da0ddc0938141142604fa0a0c0f10c62049c5598aeb15de220c57688bb02ee0494011802d0b7a03240a0412781e218c41bb8aeb15de220c5768129024d0dde1bb81768c6303c47158177063e086420b868f0e3e223c56d8b470706010c3ba87930c623f2a3c9c41d082e106c42e92e3101e33a459b86a1167d1dd63ba8a1304211dd60168177024a127418f8121082e0ddc094813e8e3f1a3c07888bb1c56) (ReplayFast.packedGroup 6 0x40c1c2834b04421a943738af506fa3a7455d81b986ba02fc18b8f530631057e05d80bd016e03c40af81b9037a198c3ab81c7157e0f943ad935d25be21fc3de8829107e174c9be912b042205dc1e38297150a2c345178b07159a0d2c11080d10ab6085214bc42115162cbc51a8b1915a60d2c11080d10aa6085621f82f11db508465418af115ee28b45798acb15f20d2c11087e301a2202427982f107864bd20dec1b9113e03c420e84191cb22c3c598835b157e40dc3f18afb16362ce4296880909e641143178a8f23a62b04177820517fe248c49488c11362211c32941b9913e0fa420e841b083242743f790d726fa064472c8b0f151e28dc59c8abf21661f8c1a5880704422c6c56a84f301a2154c17883c3070a24bc19189231332444429d8ac1087e46c486a40bb817a02dc44f80f1017606f40af8211037239643318191038d06e644f80f1093e125c20c8abf182a4b7c09387bd10524df410a81b921ae06443b44215892e3dec33186d526bd06e639b81b915f62a0c5788af715e62b2c3aa87e309e60bc461b8af883730d6c3aa821508422a945458b2f146a2c6456982c7100e1ac40dc4215953e2a145868a2f20162c1c56682c7100e06e606881b8842303c484e852d038e049c3de912b104a0d9c57d41c7960a2cdc2108b14837b228420c91a1027e2a8c2f78b17269e04fc8d08a8902060d2c10f82c70d3a1b3c36d86e7164a2c8c57a843f260e273c48c8246817702f405b88a10176468409f8aa314e24d3c54481bd0207040c0c88b22837b0b1c09f91a1083a106c34e86cf0dce2c9457a880706fa2ec43f88a332166033c56881b985e22822081c63b151200bc01190d51736086c55d8ca7164902ee05e80bb0205057e20b841b0fe2063c0af8522820702dc44f841d0836296472c8aa914ea063c55f83c5161e2c6c40480d502062cc484e87ef151e4df4859834b043e0b1c51b8ad5037a0bc41c2830d1295040e44f80f108422bec2968a8f23a60d2c10f8ac1040a31a205dc0bd016e03c420b802f0046106c014802d0cc602ec0af8a4b03220c0c2108cdf149902ee05e80b70cc602ec08141918e5a10320c7c417083616fc66f410381e210643268102831b2a942108a9e82ef29cc2108a6c820700a424b8079153a1dac53540bb817a02dc0f180bb0cc606cc20e841b155e2a745128a63157e4d3c1a683c71542236453e88bd05a225441fb838f070a2a5c54c87f3216502ee05e80b70cc600a40f181b3092e01e40788419078a02ec53d8a6b14422afc9a7834d059a29bc46c8a61101203442ad88df043e24bc860845b18f902ee05e80b70cc6078c0788419059a01b405d8a3d160a033c62b8d2318a634a4173845b1412412a05dc06d059a0f140d9849f005e09a441f90c707c20e942e9887b09d21cdc08582a303221d4c49040b791360fa4014849714b6386c86e868f020629dc1e380b715ae20fc86383e126ba174c2f3887b1fae01e458e87370eaa03547b58225074a13a4085876b0366063c47d82cd017502de08183e9113620bc1c2817721a606341a583431fa62b0c05b93f6831b071c86e82f107d21a3c0c68a77078e386c014849703720f949a185e7163a035416e836f127e234410e8eac837343740f18a7707d200a424b81b8838f43740f18a770d1e0fa470d8029092e1d6c0dccfd700f21daa0bbc385105e0bc41f4889b21ba1a3c0c6810314ee0f1c70d834d037a033c0bb88d1035f06a43aa875b1ed608947eb41a9843a386c20e84190d363dac11282211fae3f4c1f2934305c2174c161806b032632d41b7418d9c36107420c880710123dac58e87550d36179c199887e82ef226c0818a77070a0f1c49f90b082071a3c86e83e91c36226c20c83e703b2456460a85eb0bde49dc3ad8ad7163a3dac6158fd7178a0bc41c28225020628e41a680d111a224fc9a2810b02533c1c0d4410387d2386c86e868f0bd60f9c06c8f07035d02f644d83e9004600b40928391020602941088e1b21ba1a3c35d80bd018228e48f580c3061e071c56b83c302ee29dc1f385eb24ee04a20bbc417083604340a8859d0a4502f6092821121ba1a3c35d83e91c3602941c8889b083205dc53b81b9042a0f1c05e87091586063458e82ef06864d4456b880901aa248c864883f218e24bc47a894d26ba174c0c983f7052e3f5a10ac1b9014a0e440928023005a0324588830f0b4a2b5c1e1810d02a108460928023005a08445d891d3019108460928023005a4daa094cf6b0252201c09290dd0d1e1aec1f48e1b014a0e4444d841d0836167428f90b315ae0bc41e1818d017a28e41a681c702a2043453b915924121d6c58e8fd701a208941f58322831b02941c88125004600b456180c106864d44491893b193a29dc0bbc3e703ba505a094c8070d1e43741f48e1b1136105c20d8523123e1ffc93c935d15862c747eb82ef06864d441e28225124624bc06a8a77024f0f9c81f4103824a226c1f480f1093a124420b8419024e084408185cf162208542d28f0d1e3e116c2368f5a8207226c0948103031a2b0a081c12521ba1a3c35d83e91c360e4444d841d082e106c20c82ef06864d44491831f21a61c2458e852910121ef43fd935d16663f5c1e281771fa644241b28f6b02060894497431f87220d0c9a8892b117a226c86e868f082e106c0e3852924f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a434980f306fe0e6c46f8ad9127620c402d430f82ea21cc116824d248e02dc576818f061e0eb41749120861f05d4439924705be12742488bb6860f127424b81e7000a144c31542df82ea02dc5768873045a0934174887302ea08b41268043016e2bb40c787ff1c720a8e24f849d066e0f5c5e541bd882e106c4f0418f82ea2d2405b8aed10e608b41269247083a106456283490fbe06f458982df06be0bac8848b3d05461a7436f86eb166a3fc40c789fd13fe27248648ccf155a0f6497f825506e20dfc0f28a3b060e029c52e42a382ea21cc20c80f11ef60a8a16fc17510e603c416f8f7b1fe20c2620c93ce85bf06f45898175158a21cc116824d082e106416f846f15262cd434e8b4906923fc437a818f0eae280c556891527e50b7e0de8b1302ea2d2405b8aed10e608b41269247093e105c011841b092e00b420c86c90dba1fec59e8ff10a52148c2df80c106c2079c3848bb9163e2ab43b78559087e1d1480241bd82ea2d24439822d049a03c420b8419037a0b7c71986c905450b7e20e841922122a4c562802f00462cd410d84210d72081457f86d11b2d06f60ba8873045a09340788417083206f416f8b3508422bfc375846c85bf05d4439822d049a03c420b84191c661b7c151d3cf1fe106f659e8ac502ea21cc116824d082e106454981bd1c663fc40ba8b490fbe2ebc4ff90c9140624542b282210d5e0d2405b8aed10e608b412692470922008c76f90e503fe0b1439682a3060e0dfc149912100d10a8e05b8aed015a02ac52e8a3b03c64cca0decb3d082e10648f981bc845b222c4428b4882eb03c40178023054605d411681050612474c1878ac50fd641f48f3869d166a108416f8afe861f05d4116810506121f8c44282a301e200bc011907d23ce1a741ad8afb05bf14b436a821b05bd0c265898885161d0b7e4398497093e1d9407882df166a2d0c5628a93167a0d14102873d13ba3e6c4e5850b21920c2216fc805110a20ac5608b31151e2ce41778345040a18bc11082df266e2c6c27988c112462704182884f0ca50b7e56082df146d08b61168885110e2c9a116cb4311222caa0bac2a3226206440ba8b3505460d8c0788aff0842404c589417583220a8c1b18873093e125c20c888702ea2c8c082866323a62c2c57b822d03ce2de45dc93370d9e2a943b78b19165e1d142a7843f200908b60c88abd0cc62bdc0828b0b004600b451a80c70ace02ac6a44175854644c444382a306c605d4116830f20262c22187c2a323a604141b18ab7061b03c4017802308324d3c6798a85040a4dd2116caf5020a2bc20bac88705460d8c40280f1083610642108af520fa1a7436786e915f22a0c11091d3156a0bbc1a2820502ea2bcc2a393370f9203345168a6b19860f548264175840a0d14110888701e2108457a87e1105613cc0ba88bf12320c341828241145a0dfc162822c82eb18bc40289cf0f72333c17782f1153a2ad456582e3073605d2186c8bf11ce1a0c07c837f036623fa151c873016e03c4576831d110a04145748adf027f06443318ae5017b108456e40b781e20fa405b887311120c743478e590cc604140c88aff1626108459a40b7816e2d3405e90dd07d22d241a7813f166a0a8c7ad82e1882e106423742d39c36107420c821d03721a6c7e98f6b0dd608943d582e11fad0a8e5a480f10836106435b84211626063c4fe8a071392429c10892df14f2487c56c82a31f7a2c7a151c8030ab203549848297883a106410e869b1ed6089421f8fd70a7a174c9a142119c361cdc3ad87551fae3dac11289d0831f1adc3ed84190f8e207451d85590e122c7a09fc29707d202f405b8b4d1c3608447b590dd16920d3c09f818f1fa606e47ad83e50eb64d7443f92df107e174c2f38a7915b22c7c1e382f10ab210fc06a8eda852f0fa405e80b7169a386c1088f6b21ba2d241a7813f031e3f4c0dc8f5b0d8603c401484971fae0b1c12382a30e6e4b7c53c8079052d0a8e48c8a07121e272434086850f62116440e429781e2106410ac06d11d108463648b9a8373386c110821f1ed61d5c7eb418f9c36107420c86df22123dac0c782251fae1d6c170872d0f49063e5a48f5b1c36107420c91091ed61b7c0dc8211031e2c4a108c6ad0aca106499b821083732d247ad8e1b083a10648848f6b0d5a1b7c4018a3b0ada063c58983a9140e06e4108c727163d06e620c85e70bde431c53c8e8115b1063e36f841d082e1cb4847413f817a0fa470d8417083238ca05ec0b7169a107420d8419017a42743f790d703222a4c8598b3d027e2d0c1a582d304422b6440386ab157e4df417883c3163e28ec06891fe817b02dc0788b35017a04fc5a1810516261f9c2108aff1ef614b434e86d51526474c59e834b05a60884562862f040a09049308e99121d041620b8023083600b45d887f12026063c1ae8104817b02dc5a6815f167a2cd4078841d083606e437486e715262bfc2108b130fe242cc05e8ad8837302dc5a6815f167a43540dc8aff0a5a06f65628b35005e008c549821b194d06e686a8b3501e200bc011845508422c4c3f8912b043624b20afc6cf1735040e3739364817b2ec451d834d017a474c56240bd8d4a08841c08e9c81771fc40dc90d4816f107420c88a1017a02dc05d815f14a6468409f903726ba064459287bd107e2c8c8958ad11512) (ReplayFast.packedGroup 6 0x3a41fd83ff043a0ba4126880d067e2afc073419381de0d5406880cd07fa225c40180f7031e3c9c1268a7503ca1aec7488f2515aa0434178882f07160f349f0418f81a20ba406640f783be0542066c0d101de226440180f3016e107420b80291c362bbc571818f14560d540c98ac905e203dc8a881d907ce17ac09387370eb61d543cf879d21261aec0d887bd1fae3dac33680cd0796089457288dd0357273494740f7816e03bc44c8ae3031e28ac0c98ac91c3603440d98a6901ee06e40d440f7879a033c17883551c360b1440188dd0646245445e80f703530b9c54040f786aa091c40c80f6832703cc05b8aef1c3606cc41f90c7243e30549ae85d30bce1d545348fd715c23dac06783d1044a06a20c7c0ef113202dc57180f315de03440d981dd03c61aec0d7826d1d2103460778899036603cc05b818f1c362bbc57180d1107e431c90f8c1526ba174c2f387370eaa29a47eb8ae11ed60f4406a822500da064c47d825f054d06a640183550aba03dc46f90a70f6e24ba068c0ef113202dc0c78ae301e62bbc70d88030366106456482f1035245442f781dd0eb61d545708a2b1fae3dac068855d06aa0f2c1128323117a03da0d4c0b7031e2b2417880ef11322b8c0798aef100606cc53483cd035e078c5158355019e06a41c48ab30356237c497821d03722a041ac875083570d5414f80a501ee15a456f85bf049106a60678355079a20bc44c80b715c603cc5778e1b100606ac49f8a11224e06a446f89fd053e089c7ad856d01ed089e1aa889915c61f640788455157e26ac57088570aba1c4c113881c853f0d5492f8f8a8353033c1e682f101e602dc5778e1b125e06a43ad87551fae3a6c7b541af805a127409180b714d22b24417841714922f4402d810d127e250449388f31c2e16742d28adf035628ac0de8ab30a4a0d24052935083570f3417880f3016e2bbc70d80cf035e4b720c7c0ef113200a424b818f03560a7c9238f2714a60f740eb807316ce1d6c16183b121010a7e248802303ca0c3a0d5c0f3093a00b418381ab03be079408e8a5f073a3a420d5c803248e3c9c55d8a53107e487c177834903c2075c1cf935d0eaa28cc538901915462c940678a8900da0f4411282c9053d063e0778899024a06ac1eb8307062e491c55d8393031e0e745ba4317824a008c248830f80d207aa183c3d706ae0e6c201422d824a00b424e811d07ae0e7471c84030f5e3a441a08a95158e29ec51e8aaf043e0b2417780cf00da0f4414f41ab8922008c092806901de22640d58ad103d7014c76541ab805a049424e81210922008c03480ef1132127c017841b092e10641c5826907b238e40d592471e4e2aec3ad818f22da07ac97685f483570e2c09280ef112e06cc07984170046106c01681df03ce03040d58307021a3274116893f128228dc513892711e64d741a493511c2e1ef40a7859d0a550c1e0f381df024a124453a875b22da44e42f38a550d2d08b61c5882f082e106c0868c9d019e250466488f30ba6385c8b6908d0b3a16943ad87bd0a562c3a0d5c38b158e29ec51e80a7079a2f1a0c7c349036610640ed85ef14662c5c068855d1d0505d6086806d1c16397474540ef81e602dc5758b4b07ba03bc71c80b715d603bc24e84910052125c0ba81e51d4a075c5948f271622171c53b807305c6167c555806d1a5d05d605b8aeb07fa03cc5a58a5b05d23c9c0ef80530d7629dc7488ad7021a0e2c74b806d1f3e3ed2077c0b715d62b0c3f280ef07fa05d452d8e4d07260ba452d8ac301e62d2c05b8aeb03663c9c7d281df03ce1aec53b8a391d221a4c1a380a715ae1674086921482eb07940a8c2e91e4d03be56180b715d603cc5a583071e4e03bc1bf885107260e248798a5b15ae2a4441f8e9126ba056c55582c91b4d03be05b8aeb15860c1c014849701de054451c8ed1014e296c0eb8073076207da0a8cb29016e2bac0798b4b07ba06cc24e8491004600b41b081db03c2100c53b811d14b6173403485a3073a2b5c1e6810d1c6a02940a840ef816e2bac0798b4b07ba248c49d80ef14720d840ed81e1080629dc52d8c9d073a2b5a077c0f31696106407780cf01a229dc2f78b1c81df24ac45e80b715d603cc5a58ac3060e2ca41ee83470366105c20c80ef01ee029405580a70aae2c4452d8b1d0a4a445c0b9832b080503ce05b887302ea491c116824d01e6220c575818f158606ac183c1b303be079c0f28a771472296c0678347014e0e4c9a883eb125506ae17481ab073a101a0d5c883158620ac402849f093a00bc0168ad7079e0ba420383b114b604840d58a9106be2ee413441ab976a0e243f282ef08320d141838aab043e06ac20483db14ee016c086893f1aaa249c46881b51c22035451c8b110e122c720d5c2ef064e0d8451c80a726a2248c5b181ab125d0c1e1a2838905de0f643ab8bb916760d841108a39014e4d44491893b125e016c0d5c0d114ee2c742f481aa831f05d405b80f311062bac439822d049a491c24f802f06ae063c5dc826905bf0d5c1eb839b0809063e1ab88830366077c0f381e514ee28e452d80cf031e2b5c1eb839b05d2100a0c7c82b083610641c58cc90ba6176c2a18b1c81e705d44399247016e12742488023005a2bb45a4818f05be2c4c1838a3b06aa15a418781b303be07940348a79023a173c52e80c3019e)) (q (ReplayFast.packedGroup 6 0x2dc078841d08362bbc05e8ab3017e039c571889d15d206440af80f915ca2b9c515834701de10843518adf0fe242cc8958ac915020e241108e9c81df02dc05f80e715c6227457480f9145602f424e849115ba040c2e381cf01dd039e05f80b7017a2acc3f280d115d2039c56e8f7b0a5a1b8434e86d515022b945738345040a088438c862f24c21e0c8e640e7816e03440798aef157e2b840828adf01e210842a78ae5213a1fbc8f68a8126fa0d1407a8a2a81a3041456f813f01e102fe05b807d15d62264571862b016e2bac44c8ae3017a2acc1a487e505de03cc577807d0ba6179c2f58ae114d203540738ac9105e0e2405f80d1145615740938f5b025249d42988ade8253386c05b8aeb0692200c0798aef101a03c424e841b1326266c4cc90c9261228149a5911105a64a143258adf0a722b92093c0b715d61574177834901ce2b2406a8803024e266c4cc9309140a06e4942869d0d5a4212093c0b715d6157406a88031c3603cc57780f10a7a10fc22d8ae7246a1d5414b40e781aa02dc57588031c3603cc577841d083620fc859921f26ba1cdc3aa8fd71ed60f4411288dd064627344cc928f24ea2b943fd8ade81a302dc0798aef15d6226457185e715c217ac53480d50ba602f455983491006386c1778417017e306c56f92751322264c4cd869d182e4c245cd867b1ed502fe1b580b714d22bac0738a48817b03cc05b8aef101a107420d82f523a62bac3ec889915c602f452480bf22ea42cc4148ac917a2034457081270ba617ac53481af00b603540da893f145626540de927515bd049e05b80f315de01f48e98aeb0fb2226457180bd0d76386c093812914d1049e20d841d01e602dc57780bf2166474c57587d911322b8c05e8a490302039e0db81ae81a3106c20e80f3016e2bbc05f90b323a62bac3ec889915c602f452484190bce17bc8168a69035e06d451540bf816e01f48e98aeb0fb2226457180bd093a12443ff8bb6817b02dc0798aef082e106405f8adf017a3d6c55f8ae101a21ef43fe812715ca29a406a846d016e2bac2a88e1b01e62bbc34e86eb1fa60d4c40e899113fa174c4e4821110f103465758f5b157e2b842a888031c360bd4406841d083645d4859882915920bc47bd869d23a21bac3688ae51fa63dac3178353182e2e2a05ec0b7017e2b7c07880bd061102fe20b841b017e16fc10c40bd816e2bac70d82f501e62bbc40680f1083a106c2108ae50ffa1b7c8ba90b31fa62b245d78a03122a02f451583b71ead02f670d86df1fa606e405b8aeb06a61a744018417246a091453481ff22a21e6c5e440bba1aa03c40c886e7017602f457240cd88422b7a03ec0b7093a12440d980cd01a201f4571889d15d203e407385cd23a603ba073c0b701a2033403e8ae3113a2ba40c88ae501e2039c86a80bb0dce02f605e8ade81cf02dc06680d100fa2b8c44e8ae901f206cc55980e701dd03e60c88ae501e20da45d88adf08422b74373882681df2acc44e8ae9004600b451580ef15be031c07bc59f0ac602ac78d40ef83222b9420b841b0fe2040c295912b15ba029427b8a8081cf02dc06880cd00fa2b8c44e8ae903222b943f080f315de057c573849d0922171c0b9815b17621fc40818e91145644ac56e8ac9068e2a0435883891da501f607980b701a22bbc0668105157e2b7c57087e300fa078c51580e70c46474c559834701562622073c1e3020a008c0168be1020a2b7c0f18a2b0aa61f8c0d991d315660d1c07c80ab11c23c6c8648851222101f606880b7019a041456f80f315de2afc57080f1093a12440118029092e00b452485cf0b4a039c8e9937d03ba2acc06487ef00e601a40568ae51d26388c210807d20423bd2073ca4915be008c0168a2b018602a42a98f1a81a30334079849d0922008c016836301a204140f281e700a6173c06180ef07fa03dc4b080e681ef12440118069020a12742e780f323a62c5452f8ac70b4a02b40bc40e787fa0fe41bf81e5005a04140f381df00a60d8c4058029157e039c19f821d073a053c8e980f6829f04140d991d314ce28a45588acd148e2b3c067855303a103de01680230186127408e80f714ca289c5228ab7021a02a475a40f785e200b401180c3092201a40a8814f02f216945178a6d160e0d1c0678ed1079a03da0bccfb91c4505461788a4d147e287c52783cd068e033c34180f790124132077c1e5005a008c0f380c3092201a424e81df023a1a4c3e98a5f148a293450f8e910156291c1c48d4081a30334079849d0836125c20c80d1066a0cb41ee83db07ae0a8c1fc8b2d15b629ec2fb87f30a962b1c59083892795034606880cd06c6100c011802d01de0ec471c817918160ec40668bf3005a0e7424e8121032203dc06880f1005e008c0148151031e0c0c526842122620a820c7c4190b4638d489888411cba053c7388e6903b6115c431810d159505465f9819101e22c8c584842122622bd207bc49d092205cc2e640ef81e2105c20c864d08de3c3a068c49f05b6250c07982e901d20ff406680f1082e125c01684191d22431c90f924112aa09c40688f0f0daa11c2074cb47113a2cb2068c0d110a2213c6fd40d19b7e36d442684571bad033607780d1019a03a40a8889703ce0ba451b40e981a2033407882c5066203bc44b80f702a203a40c9818f019e29d2074c02d0052) (q (ReplayFast.packedGroup 6 0x105c20c846f04aa2a0a151c417083224942378a8b15061c647f6429f882e10645c88fc8852f105c20c8dcf1ffa3c4468b427f883a105c7e7425f8d3a090a12ac4ed12e5093e2378afe80fb127c017824f00fa03cc5a6921f04d1093e05b82db15d909362fe824e849315842b542478f2e2e3a119c4a719ed089e2598cd884331fac7084211883e2dfa0f8c4b322e1078e1d1927a827f224c09f410388c6040a0eec035246d076e3328514838b1f745d741bd8fda31820dcc4fb0bd906de1ee90a4836b0cc466a401b908a006a0d8c4df26e503f607e8c9a835f00d48c241938aee4c0a0c7c08924e5060e01a919e82f312a4703415f89661d820a8c4b32291053e2579220827f1dc46244129896a41a2093c4b30c3d02c60d980b0820712948b740f7896607c207ac4af27ad03be231942e818b12cc5f340bd882239b203ec01b152602dc576807d16861cdc24f8491082e125c20c80bd0e261cd416d8aad0ed2435c5a483530d7e03142768aff25821b3411940c5858a1e644f7891327e502f605e8de901e202f4137802921262e3404c8d0c817b006c1568aad0052424c05e80b715da03c403e8b430f1a13b478880c51c9a07949858d82818b38545b2806d1c8a077c53c40bd855a006c03e801b16563c7424f84970ed20304248841921ae1cd405e8b428183107420c940e817b006c277841921ae2cd40788a930d6a02f436a864d15fd02f6078802f00464354811821b255d01f620b84190f3e2e442388afe803702f400d80c5248e0f74793807d093a1244011802d05d24ccc71c9129080e31d42e689d306c20e74060812111c9031617080c481d3081459b40d985c6339a062c01b017a01f407980b701e2107420c80c501b20f740778afd168203dc204835f21d21b0407480f5155503a600d80bd01e603641ee807d08120d5c5618361147202dc1af90e90682101c1bf8b410596087c1238911266643240748a5a81ef031407780bd00362bf45a0807d1e8213b46058c3b254a37a2077c0c501dd03d681b86f7279d03be05e807d01e6006c06c83dd016e1f6444b8afb01de0b1407a826d080903d620e841906c2438c51b9293043e08847da9037167103be44b80bd01e6006c06c83dd00fa02dc203840906fe0d841ab90e3146e2b04361856d250a27fc1d890c91e4a03a60538ed081b32d2c44b8b46818b006c05e807d01e6127420d8029092e00b420c80c506be0bac33f8255176a10245a58ff107b60f5c53d807902464d342a58b210ab2060a062c0bd00fa031406c40e78832193206cc0d9003602f403e80f316963fc454a87d906a61b0c0738ac701d22abc1718bb9080e0d841bf8a3d0ada20744ff90c907623b440538a5e81d303cc06c801b1fe22a545a587d9008602f403e821f01d20d8407782e9081103be1a9880308360f6c1eb82a314f617ec56d87fb205a2c545908baf01aa4c2450340e9952a087c51e82c92525039e079801b16961f6402180bd00fa127c24e835705be1ff45dc884305462abc8ba8409043e0cf41628005252628f206cc043003602f403e80f301e203645a581c7166e3fc454a87d901ce2ee4557821f01d22b1c3ff81bd054628f420482c5252503a635b8417083208140748a3d0e12306c5908a5f0ab20e4c4f840e98d6e11cc8bc40e7966e2d2c35b8a95005e008c1b0835719da28f45639179280a081450186f5122a1d5c1888aae81b302f403e80c4817f071469d401b817a01f407980f10036041405f81910cc6071c062c9d31e0e2e3205fc01b020a02f41b1880b00fa03cc078841d083202fc7aa8405065a0ccc1ee83d7181e45d48e98ac715b61a6c3eb87ef0712071c29680c4817f02f41b1807d01e60dfc05f8f7b0a5a1b5437091d310461f5c062826d225103165a38a95167e2cdc5638719068a081406240bf8036041405e80f301e202fc8f381c6817f02f4605807d017a0d8c894880b01e20b1419880bf083a00a420c80d9206e039c3798c61171a1ef417f908c81cf479c05e40d98052125c73240bf86c600a424b825500ea302c5c6401b817a02fc03e836301e6006c07483dd01b232445f940d9803601f405e80f301d20d8c1ee8405017e2ec41d58023005a324406040bf803602fc787807d017a0d8c07980e922520f74202828701b209fc49240d981e20d6c44e8377161102fe078807d017a0d8c079801b01d244a4162833107ba202c24f849d0836125c20c80bf20fa4bb441186d50f7a423443d85f30ed2036415a40bf817a0d8c809807d01e6006c07483dd080a02fc1d58abb113a2b0205fc2fd00fa02f41b180f3003603a489483dd080a0a1c24e8491004600b42e380c7017e2c245198b270156039c1ca8c9114a5039e79087190f0e2c8c3708f1e817f0bf4011802d018e227458780f7146d006e05e807d01e602fc07391310035039e1b180e6817f02f41b1807d08aa02fc07381910086202c05e807d01e603c424f849d038e2b1c3f882df179502fe22a80bd06c601f40c880f301e202fc28180ee817f115405e836300fa064407980f1017e2ec4077c0e7038d02fe05e836300fa03cc07780bf01ce28f2077c19106c61fc41868b0a817f02f41b1807d17720644021880b01e6318489591750d3a1b3c7aa837f01de02fc0738b3681df2a54073c2e9225102fe1a38e9d043e088455340bd81e6) (ReplayFast.packedGroup 6 0x1fd493a8225151606ac4cb4097803643c414f801b012e2a240438a910a06008c016869d01ca06cc0f381df03ca288c0618a61148215a41aa80a9019e43d473f8a7e81cb274c5c680b793a6010c078801b0052125c03a82e3080e236c42d8040810f03c40c88663010e2a2a04bc0f1111a22445488a8f032206f454586e7010f1084541407d81ca1764530401b812e021c03e824f016e006c17e8a9305923cf455640e58ba617540728a86848b02346ba40b7849e1c4c04b808700fa006c05b82fd15260f741648aad1c721cb43ab8ac5166a2cf41a282050fd21a9431782210ca6271c48c8244849f01f420b84190622006c12742a385463682041c0831ae1025e04b80b684bf2d042a88b1a812f025c03e82fd07ba38e212acb2918ee2a8a04bc09700360c0a04bc097010e09545499095151d095604b841708320c6412a846f15f9095618c825f04aa025c03e869d1c363c9c00d82fd158a2bfc1ee8abf0fbe1b3458f8b3d04420c7451d855d21c90c760f39052863301f4188c417083242da151c4571b4509fe01c91e484bf021c03e802f0046086c6c3849f09221cd403e8dad00fa097c6ce849f09221cd40438023202a09fc151425f84be0ec405b425f80fa021c04b82550de2127c2488735004601a480a802f093e107420c8e1b05fa0e7481b826884ab025c043807d093e124420b802f0046095439a81fd0436365c12f8fbf1f5219445988b35112e2cca181c08715260b545a1425f810e0c0a12ac0870606097c03e8097010e095420e84190d321a5415f807d1d950bae5558aeb0ed629da161cc71151a2ce435f8b3a84bf105c13a827d021109567bd86a91b55025e03e809706fe097c3f7880b083a106c20b8255036a0bac3ea4255810e0c0c37082c304aa0b545414303882e10647bd829f17220b5457d42eb9e7e02da12fc09706fe021c03e849f092200bc01187350436097c149427f85d6081456087191589097e12f8087005e008c10d807d1b0e097c04b807d082e09fc15186511b3d0bae5498719151d0a8e03e8b35157a21541808da720fe34fa13fc25f093e124439a807d1b59097e043809706fe01f412e913305f9091e0428d34812f091c04b4237893e008c0148497005a106411b86370ec9097612e8a8f05a22ba212ec2d505ae2a0204bc08700fa127c24880970e6a09fc370801b15262d0c57f82d505d5025e043807d082e1064492809708e22e4414f892d04ba2bea04bc925010e01f420b8419012e11bc16182550546097657b8ab505aa081438c8f82812f021c5498b43158a2cd416a83450fd2081404b825e848f021c03e841d082e00bc011821b0fde006c5498b4305aa3674145828d0cda1b8457f83031d95021e00d80868183441c06041bf9b6a03ce6ce808b1a0d03060608b390d422cc2060c6b30d3e1a9c599408785c2106420e80c1010e40dc0798b4304ba0b5c576807d082e2bfc0788b91037e44cc8a58c0b00821e3c72941bf882e10645c886ef037d021e06080f31686125c24f808704561d94123825515fd097604380f316860304115807d093e105c24b841906221d94123825c862301f420b80f316861064188825d95fe13b412e8fae8623030403e8417036a03cc24b849f010e4b1c7bd86ed07ca3c9c55f8310848f107420c8246862308ac014802d016e32541af81e703be42d2043c0f31686030403e849f0922107420b8419206a2cf4043873d169a0f9448e83110e6a0c640208fad1f550c665a1807d082e1e143bc80411fd10c4606080f316860c4403e841901e62d0c20b82eb15fe1b9423642eb89da368a043c0c1083a106481a8b3d01e62d0c03e808705d62d2435383191f821b9457f84ed1f750c6604380f316860304188c2d715da085c0df408781e62d0c060822b00fa127c24880230052125c39a831105ae2bb41af939500e64fa403482fd092e00a40398417101a021c0209432810f33e4744913d010e3df2188c07d1b5d030606082fc85d71b8c17540c1818200bc24f898a8183006c06042cf85c22b7212ecfa308b23eca041c0831a4508be11782478db21a62116d10b059a0b3c57440c1816e0d7c55680f316860b3c24b802900ea01f424f8491081208b45a480c1213a1da459e8735048e1cfc7dd422d955a2d0c16788731026200c79381e503ce077c69c86bb14f208b40368ad9021a3a52079c311003603cc20e8419221201f457f831904ba2c7c2ad85590a9e28ec5a486771625097620d802904b90c6600d8aff083a10648848b3d01e601f420d8029063210fc58f825d84ba48f218ccaff0832400c80886ad213a2d2212ec32b0672097218bcae315461dac538424997b209242b485631651092651982491471039620d841901ca152a188c0f31ef50c3e18781cd039e2b8a187ca2b03a628ca079c0b701e60f5c1af807d01e20c3c201879b18162e52079c07d061e1e6c078801b01e6010438d8b4c861f02dc03e801b01e61ea45a6827b21e50c362318fb08607105c20c80411f4246947d140b7816e006c57642fd803603cc5a642eb842e09fa03ec07d016e006c1728aec85bf0b7c87280cf14ed0b7e8728b29147229dc0e190c080fb006c03e41e9882e106423782c304aa2bd451681cf03d20b0a169c73f167d0b2e4058b1084ab105c20c82548587105c20c8afb056b193477142a7951e)))) (q (q (ReplayFast.packedGroup 6 0x2c243fb85c5206621b45968c3b017210141b18b29171a222c05b8b2681b7014c00d83b5080d02e61da849f093a124420e8497066e0f5c1ed8ec92791025e05c809681b3006c02980d9076a3af420340d98036105c20d80db20fe218402980d881b7014c00d809701b3036400289d301f50366029801b076a001458a89d31876036445186f91621025e3fb809680a7006c0f2800500a62c242e2801b000a263c584405380a6006c00284170836036c06e80fb91222c3a06dc01b01b607840f2841708364d1c12480dd8fee171429140db803600141da80d9114613bc9a38cf116222d2c3fb903281b32c3c5a388330da5014e00d81d703c207941da800500a61f5c3fb87f50fda2c245178b0b04922c444468b1524fa43cc54f8a850592087c35c82de80a7006c02181e5000a40cc029809716122c5444680bfa68e2c4204bc41708361714295405380360ed40b690ec800b006c248809701ba014c05f82f50ff20ebc87a9033000a304406c908903ae05b4876849d092e17dc5938b47146e29d41a885630bb20f54689818f1bc9036605f801b25f209d401480bf0036125c06c85c11cc9036605f801b000a304402981e8800b006c05f90f50a0612440118497005a01a4061800501f6036c5c640bf803603642818053017e08a41d990ec81ff07d452940d98046140c01680bf0192014c114849100d203740148a5902822c9c0e585a11c463c4c4208ee9197e330403f893d07fe0bfc74940bf817e006c1da8029092e03fc06c840681ff02fc00d83b50046075c07f915721d903fe24b802900e602fc1748eca817f02fc02980dd004600a424b8ac1164e03fc51b81cf0156351c69d810703ae33f4039807f1a35041e6a38d3b0c2e455c6a540ff80360ed41b081e10eda10141ee85fb01fd02fe011802d0a06031c0f0836100360ed42028335017d03fe1ee83d90666125c014807300a6037420e8419155229d46078b47164e070c34d82a71ef2041a05fc023005a140c43880c680a7140c00d849d004600b402983b503ca170c10580e9187605f47a3815c80a7140c00d8023005a014c87a821d01860cd400240538922008c03480dd0a0600b406480e501fe03c405f8053082e1064765864d08de0ba457d40bf804600b4064840705d2296451b8141017d03fe1b081e701fd037600d934701b903a600d83b503ca170c1058c3b02fd03760de869d012e0b5400d80dd01e20cc43b88503093a1074011841b005a03a40c382db15860d1416982a514720d840f392ef04820e8460583b5101a412409182e4854b0a946614241812e006c06e81bd0d3a03a40c382db15862d2c1208aab06c2079c20042e594b60324171c85d11c90a964948915048509063f5834505aa087c1e987410482243c488891b21920a941828cc300da0dfc51c876d14ed0b4e20e841906660f041ec8c0f07b60f74555869b14ee087c169806d2742090216dc187012e0b5400d80dd01e20cc43b88503083a00a424b84190ff240cc10e833307b242e460783db15561a6c53b82d300da34da10ed0f5004600b48e18ebf03ce030a0c3c01b012e037416a80f1066206f434e80e90ee2140c1a987dd11160b6c17287f921ea4be41ab9033046e30f40c382e3043a08841ec8fc323863afc407842885cb2b1c1ee927120924a442e982fc85b7006c06e888b012e0b540de869d01d21dc417287f50d3a08f416d83dd036e49c494884230ba60c0c518836103ce0ecc20243038fba4a1461e818713fa2a8419090a713890b9644580f1066203a43b8903305b708dc9428c3d13fe0b8c86483d905b6330c18e8a3c846f15a417240e9883a105c0ff92f9058608dc07442c383fe107420b8ac3040a2ccc11bc7f512d506f604b82d50036037407883310ee208f40de81fd046e07fc97c82c30fea03a45618205166503a60ff92f90ee20d4c44580e907ba49c482492910ba60bf41028a7325ae2c6217eca6525ae2ae2074c0e924550b0e0ff8771083a105c81986732456081491d8b36846f006c04b823d0ee20b540788331037a07f417e823683fb107420d82c303fa203c0d587f5217d08de3b8801b01e20c240de83311b2e317c8198b4b046e06ac7e1873d1f820a0474380f11e6e408217ec2d50ee208f435f87dd1116365c62f903303563f0c1108c39030e0b9651e8551266e2c8206ec09705aa006c37f824f05ca037444588a3165903763ee86bf0ee208f4281841b036e40cc07887f50ff2317c4518b23157610841028af51b2e1bc421182550492154406e8b1685cb093c04b82d50ee21bfc11e801b0922008c0148b2909de0b940db903301e21fd43fc8c5f03fa2ccc5618421040a365c7c0842321262aac7559021076601b47258a7700d21db40eb81e885cb093c5948891169506ae20e8419046e1a5204bc09705ca06aa171ce7d15510b4e15382d3168d0a9e3a087451671093e9a3801a83570d7c86180e58766006a04bc01b083a106c04b8a95101a20cc0db80e51512093c021875503561f5454689c90fea1fb43fc89fd15162a4453f86a10ac24a12127ca8900362a3c45190ea83571cdc419880d083a106c021927d0eaa1f5453e8a8d0fea1fb41128a8b251e2a42072c01b012e2a541ee92710ba606dc39b8833101a107420d90492522298454380d5054e010c043927d0eaa1f545488a7d151a) (ReplayFast.packedGroup 6 0x194472d88b31c8d02e6002801b01720b3488088bb24fa2a8c4538aaa81bb014c00d85c5093a0cc4666928902e62eec6da4097800a006c04b80dd0086333496680e481bb006c029849d092217243fb8097000a01f420e841b10ba40cc45d8bb103de35ca04bc1c903a6294a029c0230922014c00d8069077a21b400280970036008c248805300d20ef406e8aef25661cbc07240dd800a006c43980dd0e5e02da06ec01b0046124402991ab00d1025e04b801b004612440298069077a105c06e886d01b62c9c14482d70369025e00d80230922014c03483bd112a229c45480dd168e4acc5a0405380a6006c074809701fe04843eb87f70fea1fb43fc82c5000a006c45d927d21da0dfc1d3812303a60d2c4538bc515860b0c865412395d62b9455980952645048607f809701d2010c3b88053000a006c81988bb03220484091869d0f421b3c436837f07720014095889515ce2acc11083451d3904ae002801b108a2bbc59f84d3158d048e002881f117504865728895166d03fe074804300a6001400d80ff20660b9c4248a8081ff03a402980050352006c3f6864301d20b9c029409781d2014c002801b15c603fc18781c914a6304404b8abb01f703ec1738a8881f7006c07d8b090fd61fd43f68b231652081404a812081ff03a4029801b01fe2aec08387d70fee1fd43f68b23165202541738a89040a048659482c50d720b7412a4107800a2b8c1a18043058a006c20e841b20662cb41e4807d0faa20e4568838107ee253c49388bb220206445448b23040a088a07fc0e90086014c002801b0ff240cc07f87a121aa22ea07fc12b003503a602982c50dfe036e002801b016e036c07240c3883a105c395867480a7014c002801b01860374072cc5b15c62bac4518ae88187014c002801b0fda030c88080b710660ef443540c38036014c00280c301ba0972061c01b0fda001420b81b5206602dc0c8801b000a014c0728ae315022b9412680c301762acc1028d8681cb13d406ec3bd21d9030e0c89101005e008ca0690ec81730b34168918b14f902de12684f515c502a64098005003622ec07290331146229c074409584922f6499b8561232d014e0028053061e07bc666801b093a107420d802d00fa02545718a530152039481987d509ea20e48808121151235541688e3a8153294c00281ef0036008c01687f70fda1fe48f580ff06fe04f204ac00500a607bc187801b004600b405480b9018602543f687f9020e22ea04ac895000a01f4666801b012a40cc06e8a5f162a1f3405b40dd893e124420e841b092e0bd43e990330faa45ec4728a5e8153001402981ef061e006c4c78a2b1492008c01680c315be16840548ee8816f16847744053800a006c011802d00a60dfc05b87f70fda1fe445d80c901fe041c5248adf15d62acc2d0856101b9041e011802d01922874453927d1622296c5618aab0b4202b41668ef481ff001445d801b15c6294c5848b29157607241a788a504322c9c864927d129a2a8c16690fa816f006c05b80fba25a03960028ae3003622ec5949033114a010c59340b7816e001400d80e511762bac81988a301d3010c57440e5a25a006a05bc01b225a0256002801b143a2dec45d407d9016203445d405380a600b400d837b266e436c00d898f005a12740908005082e008c064807d1492294c5268a4f0a9a3bcc1668263148501f6011801b131e00b4064849d023a0484002813d032e01f405b809515be2b842a685a101bb02b478d40b795722adc2a685a11e363f640a38e78812b0e346ce82cd0afe02b41318a9e80fb008c01680c915c62aec07f838d1d1a06ec6ce4053800a014c2408a4914a6074c05a4053803600140f691e9093a105c0118497005a014c3498c63266e263c06487f9206617c40bd807d15a22b3c2ea8ada80fb001400d807d15c60e0c6ce82d1012a2a2203ec005003602dc1c1807d1b3902de57085d515dd01f6168809500fa2a52029c01b000a07b48f48ec11492294c05b805305a20b3416b8a41148629641b2822b0e5e010c3e2833f0f7621ba05bc49f005e0f8c134405380364cdc4c78a4f149a15346d24005893e00bc67080e5016e1244011805300d200140f58406800b02dc20380b7000a037458480e9162a100c1b1888d162103a602980dd0452001452680b7003600a4938840316ea49340cc80e90551037606e80b700a6100c074c023005a3dc206eca01003502de17480b701ba093c074889111162ca2074cff5164d037605b82c501e20cc400d80dd0fee40cc5968b4711464d1c5a540dd816e0b140788331000a006c58482e9161e22444518b151622036e3f69032816f0b1407883310922008c0298069000a006c20e841b005200b417480b701b22c54526880d07ba06dc93886bb043a424c0648ab701b60ff417140dba6561a4c5668623070e2e0206cc01b017f105c20d8586816f006c05b888b0766006c05f80d910d902fe002801b0b7a02fa06cc2c501e20cc4002801b093e124420e849701b216f41658ec881b30b1407883310922008c0298069000a006c24e802d01722c44526912d22c6030c09086928173263c00d40b7800a006c20b841b2305014e00d84170046106c01683b500a6036c16280f1066202dc2e1820b01d230ec05c91c325de218406340b781b60b14078833101b2014c00d83b5000a)) (q (ReplayFast.packedGroup 6 0x230448a863f0c8a090a04bca2d084228d2002c0050036025c3fb8adf01e21fd45728421059d025e20b841908de02dc002807d00a603c400d8add012e2a0436f80aa812f001405b8add01722b9c03e805301a22bac00d823d06a61bd406181ff1dbe246450381c5012d02e6002807d00a603c400d86c9015702ac57240b79ef6001404a8ae501e2014c00d8add0157108404bc0bf15bd025603e801b083a2eb203ec005012e2ba400d807d012a025c5a080ab0d3a03c40028023005200b420c888f168e40cc192832f066218dc162825d04ae270a055c69d083a10643e187f5018207f204bc09500fa1a7407880050036107420c87951c560cc481981fd0fea441c4e1409580fa1a74078801b0fda3dec7c7882520660c2414f81ab15f61aac57c407d80fa03c40298005003602ac05b8ab315ca0254082912d15be28ac2108add0a5a097404b8a80812b001403e80b715660bbc0558ae5012a03c4029801b093e125c7158aeb106641244018349015229a456f842115ba2afc57080d5132215442e9928521f221f44fe83c107ca23dc87e892f15361b6410f8a80816f02ac04a807d01e2014c00d88a505ae0cc405b9049206602a43eb87ed16222b0c5998a7708420bbc1a183c715fa2afc58e880901aa02e405d8b3b018e2aac13182d915ae0e042f28d9d077a296a063c2250e7e41ea05dc41d083208ba05cc095114a006c029807d015602dc82480f105ae0cc481987ed14ee2ccc5618497005201cc002841d0832317c54882051b2e1bc481b8aab05da01b475340b785ae224c0788053000a006c7158b37158e04148968b15038e28f42968097152902ae04a807d01e2014c002801b093e107420b80230836125c01684190fea02dc19890331c56202c082912d21ae42743ea80c70eca20e405c8893158e2c5451e8a9515b602ac152838103fe34fc6a08287179102e6011802d018e2bbc5598adf14562b9c055873d1aa502de00d87f5000a107420b825d042e25aa04ac00515d2006c02980951682223c5a3904914ea0f1c0e0883300fa2b041a180a9161e2afc58d825f01aa264494285d3140e431c43e895315aa0f941c0822d07ed02a606c8052812b01f456080f100a6001400d8105225a2c3c51b809516620d6c57d852d04ba2a3c04bc2050549025600d8053225a28dc0828b0f0fda202c03e8ac101e2001420e84170836427412e8a8f06620a943ea81ff0e662f2203ec00500360bd43fc903300fa2ba45a3888f23a62d0203ec01b0ff20bd4819800523a638aa029c0b9000a025c029801b083a106c03e80f1016e010c42e80a911762bac419903324fa437c3fb87f915362b9456f80951566108456e80bb019a2a0435c82051879033604b800501e2006c05b8043015222ec81987f715be1074029807d0836217441990df15ca108456e87f915662bac04a927d153602e420c91090dd62b9c80d8225250a27f44e4928f0e6e1e8a05dcae515d6107420c82c505922a0488486eb15ce1e9480d862f044a1cdc7429284815302dc00d87ed017602a205bc0f10172025c0028ae901b633d43c78330815302dc002809701522bac03e80b915c6014c00d849d092210740178023083617245248bb1039607bc666885d01b6474c880840d1566086c5408ae5040a3d2a05bc005012e02a457580b900a6006c2488023005a0dfc43486f9107202dc07c830f017601a4524925b03de340409a8d548177001404b801b22022a0407c8a2b004602e42068ae500a600bc01685c501762b7c559821b018e433a05cc09700a6001400d849f0922107424b871310ca217c42c80f1015201f45758ec91f1e0bdc021833118ca09746da909d0dda2b9456e8c250896033204bc053000a006c24f849d09221074011849700fa025c1bf83f10dfe036c76480b900d217243fb90331176474c880840d01ca405205cc41d093e014c002807d092e124400d809707e60fc437f8ec901b60dfc07880230172455c074828105ba166436b80dd1e9e03943cf88bb22c203fa074c3f307e20dfc0788f5904ea1b5c3288f488173107424f8053000a01f424b84910036025c1f886ff1d92036c1bf802f005200b405c80e901f622ec93e807504d2081c8638e91248203fe17588a7062d03ee029801b005e008c880840d04361f4c0b68c9281d302e420e849f00a6001403e84970922006c04b83f10dfe3b241bf82928173107424f8053000a01f424b84910036025c1f886ff1d92036c1bf80b90dae037407288bb092e00a400d927d00ea03c424f802f04d2487c3cf92af052d039620e849f00a6001403e84970922006c04b83f307e21bfc76480db06fe106c3f686f90faa3a8c41c83810c7a041a06ecf75077502e620e849f00a6001403e84970922006c04b83f10dfe3b2406d802f004602e462f90330a1e22ea05cc09707e21bfc17380da812f03c4002807d00a6006c20e841b012e171405c830f07ea074c60883311576217406d80fb1b3902e604b80f1000a01f4029801b093e124420e841b092e106406e885d01b63b246df80b91b3a03947af80e91c7a0a047a586510dad03a64818db481cb36fc029801b0b8a03c424e802f00464a240b6809901ca1f4c880840d0df2212410d8ea30562081472340e59b7e03c404c8053093a006c2e29289000a00bc01183bb117620cc86f86290c8e) (q (ReplayFast.packedGroup 6 0xb6e3bb836c85b311ac22842d7895244d216ac06108c10b4e19c833a85a319346e142cf849e374a158c3f105610ace61782b318610b3601e803919f90b2e7f186031fc904760cb811c858730cc618888917d10ace4418c32853f0a7c6da42b197ae2f341c48bf6855313f401842a7969e2dc45bb42a59cf60a9461a88a517d90a9644f889d112e2faa150c0390849097e12f8d14840f081c6da429f853e39c40a58e1e853f05340a38f12840f17441038e70852f39c43018e7282ff12ac0bf429397de4264617888f17d104fe5fd8759188604fc44b8bfc851336740468d72849b369c6ce814b1a7d039e041808d01cd047e7bb8601023d036e25380da81bf037c1264283a7a23b2a13fc6111a59097e0458daa84bb14bc2ee42578116368212ac0890151093e8508d0a849b322c039422b88ce08aa124c1390afa141c641421d843a09c41104243a26e2c02120c577029631fa11ec57d18fd087613d821b09ce0af40718077032e1cc410e4237991231bc0458c50843709c410d422f829a4dfc833919c845b3b1c39a422b8c9612c413f4229a6b6150c2c585ce844b022c6844223a6fe419c06d422184fa02d65c180b519260234686421f9a7e022c67e421d84f60af44de91c11d22447a10dc27d1d95086604680a8842f368c0408d78842b12d48dd420b806e00d47764207827238c2102c4bf06361ffc42f85ce83fb065c04a41f58c26405a0c7c8d5120e063a0f7cde71b4608fc6c741eb806213fc051411b804a046a0dac4b9009606d20f4cd41029a352a0e9c189026e08ea0e7c1370311071636282f30389073625f9392839709ac0468d04839315f4a18417f894a129c730412d8e0a05fa07bc12d0afa03da0e3c4fb0a85071640d88171fa1015e27390931432009c02b8197033a1ca20e1c26d1a4907060488131016506f600e92e881771e7c15b80bb239d06ee22e8da4836f053483641b589ce033423a914f0cb21994710843a835746249e041a9a30204120c8c6190151063e01d814b0602301c1809198831b1ff43874187897a05bc071417d89c605f20bfc593020905f62c9870b020905ee22a923882ef0fd41f98d9c82bb13042c484e50209049e1368d06822f0d5c189410790aa011425e8f63086e140c31d8f6d024d03fe42a915e81f7140c284911b19f903460319244818f11948df40b9807203e2054cd7701fe01fc68f80fb015202e406384b90185031e07d8c0901f635f40549093004e139c15b807701a2360c15f81771b0203fc324826d259e031c8ad8d730e521a64866814d10aa045c8bb8b9281a302e407d80a901fe01fc06884c902ee12ac6c0845f1a3e1e74380828309761c4c854815d057e424c6b790cd003a0a1c2eb87350b6e041a0bbcc6701f602a4068890100aa2e32054c0fb015203445c64005800a11da0bac00519ad037e00280de82bb00147944153800a1d7a0a0c00522e504f6002905a8257001441a4123800a49ba090c0050e2104360029060820b00142514031800a00c205cc0b901fe35d4481808b1ae102e66c180b9050e03ea05cc0b901a202d41418d82817302e407d8d83097e03445c680c3015102e66ba80d1017203ec2648457020a35bc083cd831ae635f45c6814d01524dfc3ce8701212642a46f788c2820b09c472240ff81a2340207dc0d1016903e62838c05002503d60458d9c81e312a43c4904281a309bc06840e990aa03a2068c0d101cd03a649984ef23f9039e68f80851ae103962c184d881ab0064244890d0419034613780d101aa037625e80c081b715dc30085ac81a309e40688d851aee0acc6b981791af5036622a85a881ab034438980411ae9034613e8d828027129c0094055856e139c03b9093004e4b3c386826900aa1e7c12984c70c820bb441f81a321190336002914f0972139c21b84350cba31e46368688818f0adc273870d26c609a4967876f0e52068c86340c384da038a060c27901c502fe00285108177203c81540b9894e12ac72140b7829a3f52055c85509521c8c23c943c8153300c6c2409b82b20dd47b04097800a026c0248030812b05548c640878ff627d203ec85511f901a62c7936e80b704340a98edd00b5014e01a8e5d00cd010e0c089d6805f1c3485d402d882215dc8b5402980b2471c270829505f6114a011cf7502d61f4200dd22f210603d2002c41d0836106400d80f100fa010c00280a90046202c33187ed225a44040c890590faa40cc05d832b068220a441c81c7010e025c2a3880505a207340148af315ee154c055402981ce03c2011c0a9000a03c417080b70046071c44780b91621008e05482e10922008c00d8053012a170c034807d00861074017841b005200b4406904924fa3c1c81986bb10ba1fe474880c9017e29ac54e82a102ea2b2a05fc05300fa3c1c00d927d209202a407880c1016f0b8403e804301e2006c3fa903301ce02da04ac2e101e202540738afc812b02a4170800501e2223c05f81c7162a08dc04a40c1883205dc10a80a9031a03c205fc07d003649f424f802f21da0e9c13440bb815203c40738af0816f02dc002409580fa010c00d87f52066064404a40b995fa10845994095812a2c1205bcafd111e2c1204ac07d00361fd404a86c90dbe010c819800516962a5459f87dd05a208845ce40ab88421f9c5658af305e213cc45c88df11c6) (ReplayFast.packedGroup 6 0x866806821882f705ec16d42a3a0721c3c281845518fd07ae02c84e1008a12f40878c99238e27dc132819b04c207ac0824263a3ea457212fc455227e35242348d4e836312540d842578c0e18046f6424388aa111210dc7c10cdd084e25b84b31ce107e6324928c83cf326409f41e58aee12cc2ff88550b4d078e273814081d703ac6f041e1806a35320efd18103f1037e10980de837f141c3088bbf02964ad20dbc46b0d16137c8da8742827f01142358a0b20723d8c97986570816021a08cc08b1a25033e761928a815b072490b85ae814f02cc90585ae80b700e410e82710486016c87c80cf027e029c14b88750c4a2194929885f0b8616f410f8b970232309c056831b17a904fe01c80cf0cbe087402d90f9048609c43068c3310ea0a5c9df90910e1e0a4422585c5081605a40db80a881eb0b640ea84e10e05033e067862b04e2090c02d80cf01ea21d401c80a7043a43e412f8ecb027e21940df826308ea4b0c610413f8c4a033a07ac039014e0a8a067c21d00b643e41388039019e011484882910e66175c2e291a926ca0a4c2038c991919033e10e860d0486078443a8271052d029e39980450bae16f4312405b807212ec02d865f0e8d016e12182710c1a08740f1887503c2016c3158039201a189202dc21d03c218ac10e81e104f600e40d982570b3a086c09f916d03be07940f38c45188e2d845cb8ba5019e029c5ea830717b60e2c41780f500b5095e10e862503c104fe765825f043a04fc43f934306060ccc8e391b9040e0b7c33e8bf111363102103c2571a15078e12182710c1a087413d8207080e18ac0f142078c1a09c41218039043a0a8c8068625040d0a8e10e829785f636ba121c271043a1e5c3c08dae83a319a495e40a78726074405385691032309c28e8efa843700e425d821d26ca41bca0c8827103e38b4172843306560ca43e0801d08ea15142bc845283c330cc8b690f903c1081e0f1916d20fa0aca0f1c2c303c30b9c15241d79a3201fc69b410d821a346201cc27d04e200e405a41cd907621e441e8104836f101c0bb8be882ff138402c8875099618340bf419d811235d20bfc97904ba4c4c4b782950cf2285495d8452821b02246c240398072379401c810d0072022c1388da8821b09f46894039843a0bc4086819d0f0609ec6da827703c2043413d803903c609f472f4039843a0bc443a819d0f0604340bf81b7007209ec6da83f109623ce409a827703c23e1c6da8b9717f205b40eb8efe836f05fc178819d0f060b140868875043608740ad810f285a26fc7db80a1243e2e5c0db8db507e22fe418383d708062f541b088f916c2029c70f41b790ca073429487f1073a04fa01cc1b705e206743c1810d043a00e413d8db504ee07840f1c21b05e221d4086819d0f0636d413e8e6f0c1230cc13182ee83af0c0408b8bd4807306dc0bf82f1033a1e0c086821d007209ec6da827703ae078643f888122da21e487c832703c5075e6da83f10f06135c43a8bf923ee36d40d98067172e232c0b681e103ae07944f58b61174a30cc0678207064e0c4c6a382431b1d081e16287af080638e45e1836317aa0b2462287df0e9a1abc76a41b7821a37120bfc1b704fa05fa0dbc19d021a09ec6da83f1036e0bc43c1887504360874103810f052e189417a42078f0621d4103827d1ce1081e6da86032662285c4d3906d040e130c11c41b7821a06dc13d8db522fa378a0f1c7bd062a0ac20dbc2f1033a1e0c08688751fc60b2c13d8db5266206dc4d38a16833b04341388da2821b0bc410d821d0f02078c086887f22da43e49a1819d142a4a6c237864d183a307c44d8bde821b0bdc0f184a505e21e0443a821b05de1e0430684d700b2138403a829504ba13c422a89f7089e06e4086425d89c201643c0860d09ae21d44c08979262627ac4b78679229a114c245825c83c7078c045827d1a11078e17887810436087417f8309094a00fc17684bf04e2078c43f883b21f24d0c0ce8735142a18ec15182f283c712fc01f84a503fe1e043068875186609ec6ce8263061a2c0c4bd898112b22684213863b0e0e1cd442285b50b8622b45cb838d07062f545ed8205137e078a131d311238e27dc5cb81df17f20e0c1318bda861b115c18642f3a7322c0a177c64d08de3082176c2ff061200fc25282f10f02086c10e82ed05e621fc9a1819d142a0a8c581897b17ba0c0a176c60d04360874179916d21f24d0c18182ed213a0bba179c2f305e10c261388d9e860b00748ab430390fe43e49a1819d05ca01da17fc27704e2361a17ec9bf1ab10bce3c0860d10ea0bca17bc2f10f02183443a821d0c4a0bd461983e921f24a6c15242f185e20bdc10e827d05f7022c68c42f7843a09c46d742f5986645b45f442f38c4a30ca178c21d1bd5090e1808bd4818f119412180c685df1894152429397de0a4c17788a7112a3112177c29317de2fe44468bf485d7314403f8c5882ff18d4429817f1cbd0ba66da923f1a490b9e43f8879064e1ef441042e5891e4ec20e9c06503a507a63b181e885c711745d040b988c602e207fc4b301fd02de25980b681f3118c07c4055a8260152150c4b1054106de25a81b6839312cc0e44057a326015a063c4a5018d021e408808685a70cbc16942e18b2214020f1c7f903c50b7e39b8c3e85bb12e45af42c7858e282203ec4b300f9))))) (q (q (q (ReplayFast.packedGroup 6 0x3f410f924d003a139425d84cd18de167437f870700a2164491985d7086e11540b581331b4905ae25d8771045903f66ac8c0d1b4249340268027003a4e740cf81a509ca12ec0968c6f0e0e09dc0288b9f1b0e164491980fd18ba175c0b584552286367431c91a30cf246b446142a5805a367c7658d051b5e13346d482a51ab20ae41794233899a017c11942f3899a017c12a42b98c0202d42ce91c713ee06040cd82b9043e26ec19842b99306036a152c0b51a0a017c266819713ee09566d0823385fe3692111c7770621072e272833a836321546ce419d976641dc29081df228504fe09f846b1ec614646f890390d921b2c97986270a8a2ed415240db93ee471c270805900a20ae42cd81b9244900b60ce826f005a1bfc06d832304da02a40449093004e0adc2738077057e341c0d883430346069c02a87288363087468b8605135a17e40e580550465036e0d8802d01b6003408640db84da036a0f0c0372679074e03184c904a9036e0d8802d01b607842ce81d300be104401682ab04d64e749dc82231b82362401b82711b7e4a04179422385564e74135859d03a610442538271023a215419b8d9b0446380a19bc05f0642064c01b8d9483c334646838cff0272018c20882ab273a344c0c980d281b706c401680db0253017c0cb84c90822129c2ce82ab04e201dc9ce8499239607a408e81291b82350431086fd23ba4492094c85503c2380c6a985770c0204a20f0c05f03260784190411d80be13247048e0105fe37ca06dc1971a32341c155827100ee4e740388d170932344c012873910aa04744ed812501b5095617f8d0e836300b437f8d0b03620c8c12a41b19a16377c13681b081b31bf43bb857d2816036416d41b19b6609ac1388d8d1bba00dc190402d84de00b2083c455020d00b601681b1049e185c10e84a7066e01fc68e8d350afa0d3a19bccff04da087468b8cfb094e48fc0e4906512fe1e341a54233868e0d120d8c02d0466185c10e807f1a6a2e3425383511a62495c68d878d03620cdc245818286a3087403f8d35094e15dc1a7c1b1066f053405b89af119a09ac19b42339a16185c67d84cf171a08cc3cf821d1a2e1674156826d247e21541a78d13033221b43c68ba2869f087468b8cfb0f1a129c1718d0e8467345422f826b094e08741a384f112f644bc1a28126805b00b411981d704e20b3c03f8d1d1a6a09fc208940b12f21ddc03f84a7060e34b2119cd191a1633fc1388d17069a129c208940b12f21ddc1a5402d84662e34016925703ae01fc68d803504e234d41908f9505d108ce0168d1919f6342c5c6827104660d363088d0e8467345c3bb84a7046625ec1a5c3071a1d08ce68b912f1f2a1ce491f402da76e075c167802d00be01fc69882ff1a5900b60eb8cfb1a2601840278d0f094e117423f802c833b06748c982328687344c0448d7e846709bc11986ff04da0d0c0eb82e902fa0d2c1a4807f1a6a1e24699434b82fa0d2c0a6807f1a6a34cc696846906210d2e67d8d151a1e133c234801312f644bc1358344869334640be83479a2e1e2468a43459a2e340c68a88550d210d0e10e81d6846709bc1194341806e484407841a18c32068219ec601228908ce37f826d05d208cc19e807f1a3600d4190833f84e234d219ec2e90466129c67e814b04e2345c42a8d0f0c22142419f85b0867716540284233971a0ce43bb82e910aa08cc19d805f00fe22c468e8b7300124ffa19dccff1a1e184419f81c8864b09ac6814233a4ae0554119805f00fe053419e8d308467495c17587771a26343c19d897b136649b411984551a2a124c0c083250a9e079419fd1470e710cf6300859d03261894528433ba25e1ce219cc27106690cde9bf8d20866b34d403f8d1683a301242e5864f03a20322199d11306490cc6270805925e6114c23592950ce21d743e7859b020a028c2168030813b146404e432f88ea0f7c81c432d804e01c2192c4cb0c024e42191c0bb00ad05f619184df08d611340be43238f3e138c23587430d1611342a0853f092a1d9487e887704a6455437941b184da0ba20bec79f08d606c2043c46b2072195c7b184bd0e8606dc0be808683fb4fbc7a1419d84de342413586ff03fa36c46c58037033a374419082d0833b4434191819c83fb09ac37f808900fe35d46c58d2703fa0b461388dce83fb0c8c6e8803707fa31ec25382d1224a019c6a181371aba065c0fe868d055e0dcc34342d18eee133425388c512f6371c3088013060e464c168432398f6473c02b43218eee22c218fc87523210c7642a8319895a1944917831912be122c9f24319895a4aa491743178ac602ca18ac6010aee0a8a0fac85103e90c4642a86110611031642a8c7301890c3e3d6821d0f550c3626f8140861312a4055847909163f3427843078992323a181c4cf0996384a16ac4a90992115c9c1937682671844284857d026631fa068c8cd05a902b642a84110afa03444988965134a02b2120c601048100f601e80f885ff181c299845d08fe10442bb882d256e25944d984430e7a177217dc0c11b5d0be622a84ed0f7d0bde8ab8da685eb367c2318da485e7230c99e42f1806a4072177c77311610bb63c882e7a0fe346c8ea8d2c85cb355c9f88d9a85bf1bf400d42cb85f238a2161c0851a590ace22c909a83f31e2c0fc40dba0ca036a158c08b1a2d) (ReplayFast.packedGroup 6 0x32c00c8d1904d6366c3e58d6d05564e747018583095209b46e091a3118623147c8897b0df602ec6a98a1b223206041b58a0f00e102ee89f845505ae37d200cc0cb276e1bf406b801901760aac9ce84a904d6365c6ca93c51b2102ee155939d0f9609b407880ed017503c62548d6903120d02076c4a91f22275446180f1234636f205dc4a91ace36ec05d8dfe80331bf43bb841105564e743e584a904d609b40768c6b1b2a0b946c4801911860bc469e40ed806e1bf43bb80fd031203b46ad40fd8dfa104425480fd1f2206bc4ea88c3133a468c31d8e371a8103f601b86fd0eee36ec09a80ed909e409a06bc6fd0eee032c155939d0f9612a49db8cff1a26018c7c8858312f202f44b289e301ae345422f867d201d035e3e58cff00c6032c20886fd276e12a4155939d1a26160c4bb88f11f22234c4ea8c5104d6340c3bb801919fa049c048803b02620c0490180b3133a0604281863b037a01c2065c7cb09524edc6858ddf1abe1ddc37e80cb1bb609ac6c68341026a09b46d940cb8f96357c155939d1bb2160c64084a90032351450d911903020dac03b80710936283a037c06f171902ae67d8d0f05c6344a037c06f0671029603f8d3480df01bc13681d70dfa1ddc06590bd049e0ba405580a519f502ae13580aa8197075c12782e904d61bf425480ab19f634cc6908d1d017704d41a040ab8dfa01fc6818d1501e2447464f406f83ae1bf43bb93b70dfe0bac00c826d05d201bc03f80a58306346a037c2e9059e075c036cd0f08ba05e200cd13f08aa0362008c01104de1cdc37f8d1100fe022469785bb1afa139c50c82c1057e009c05d81970e510046137801104e237ea008cd111bfa375c1358d93006e01fc69780891afa0aac9ce8df70eee12ac02f84111bda095c22e830705b625ec2ba8583118a359403391cb04da07a2007c26f005a1bfc007931f171a05ac0088cfb02fa137c696826b1a6611a410e8d350f1212ac25c80191a3603f46988c1912f623140a0858f00a5006610e8d351a4234cc2348789095642f49358d1d1a6230644bd88c52346070a008c16b00fe08740be8d150e6e0d24687826b043a345c681864908d2087468b84cf09be12e43868141217615d42c78d130c3a0b5c67f898112f2062c45b896f0bc221cc26f82ad0e1a1dbc33c93d2801f1bfc016816b001e09c400891931a69005617881c28023006400891931a3609b469b81dd1a49003e007807f01a5003e035802d02d62e3403f86ff014a344c68c86fd0952003c68a8d0f0c0e11a49d6897b225e03c4192400f9a1e1414681869d0dfe02946898d190eee1bf40088cfd18a2312c6278607015633fc0ad826d1a0e01bc18080cb0c7626744ea89d913b617e44b88909133e083c003800f002a07cc4278875229a22ac456806d102a4a4c2ac80d7058d032e23584b919a64b9464b84370a36007c911406f80de3462055c5051a0602ac093809100760c0409889e911da235c0598567015d02ae3038777095230644bc896f1d41029668784dd1a32314425c80ab05ba34549c5846902e601be0bc8d06802301bc0089193067d01be0378093a3262e32037c011197205b4935919309521c4c052825f1c6e34dc62c8d331a5a34c407686fd183225ec897809301e216342c590771a4100668c98cfa802301ac5c6801100fe49ac0b68e370a3a314468b82870cce196c0e88f6f2276032a008c06b00222e3200bc16104c5004671b863b014a32e412f90bd24d601fc2548713099e01846278c4b1a2a343c67f8d19068e344c303818b0b061bf460c82db12f626044bc80190022005c209912f11d622dc467896f00de045496485e10bbe0a7414d882f0e8a14d40e2418d84ae37da0b5c16b232634ba0b5c07f1a21027604e819c82430c6c28d818c822305fc60c41078972163c0f140fd8b12050206cc4a91c6e036432b86610bf23dbc4c09415212d036671b816d0cae19847b78092814737c483892e48063016428b80a30a8a00c421892f2815711ac25c84dd05ba048421a92e5003e0b848aa40938972147471b80930b9d00b60168d9f0156036406e821d1b5a1e3410e8dad010642440ab8d5902de3674092857d10aa0be41888da481b300b40558ecb016a40a401680ab043a36b46d4878d099603f46d08ecb09ce341406c8d59026e15f48e082bd004e01dc8ed818106d60444477897f046503f601682830155036676584e71e4602d2055c02d1b3e129c6d780fd008a05ac848812501563564031857d04fa36b437e8777020e36a40b18da108224f0c06c89d503221c8c0b781b082c71ddc37e857d2122049426684a713ee30340c081a11e860a8c4ea8ca8820f129c266804504fa36b43bb86fd00c642440928601062a036431d8411133a36840fe89d481574244092816b1b5e129c08781631ae20a2430c827d1b5a1bf43bb8107015505ae6d78083212205bc09281571b3a35642be827d1b5a215417c82231b4903f60168daf099a129c682805f1d9603f46d6877702d635642be80b5045a30346d080bd12f608ce6d281bb002508b66828ecb1b5a05ac6ac8da91b5e36b402f84cd04aa18042be87770dfa0164270831e82d73b2c6828daf016a065c4fb8da102d636a44dc925702b2087c6ce8035064105ae1198d0481fb00b46cf8ecb1a0a36bc26684a70dfe02d415281cb1ab2)) (q (ReplayFast.packedGroup 6 0x4b443d402d80ba00d400780831ad6345c09a802d1aa203a41358d9881d3345c252937f118e256c5df8df2805b345c20f802d01d1036638e8d0281734c6c67f813119f9017601a826f010600d400780d90192017407e80b901da33ec689830300c24cec68b8d0f0aee180442a84a5081e141c07781e5091a1c543d940b9801e00d407e841f032e47ec50c81031a2e344c84f8d0b1a3218043bb82d50171040e01a8197143247ec00780990252377207ec0c9094a495c9ef80f11a2e33f442a81bf1a1d03c620f809901d33fb478840c98942341a02ec00f006a020c06c841f081e017407480c908ca03b468b8cff213e344c68a806300de064c1858d1881db026405240e9801e00d404180d900ba107c262840f01d2345c67f8d1300c601bc0c980c31a3103a6007803501061bfc06c805d013203a41918e0881d3003c01a80990e6e464c08e8ddc81b3344404c8dfa80bb4f7c02e40c99e2233fc0378f111a2e03a405cc26b0e75017620f805d1fda026499d405d9e22345c67f8cfb1a1e018c267805c810709c401a40398f4200e2037c23b026e165a029d0211a2900d6007803500a6020a01ac03500de02e46ac800f20fe417469f801f248236a413e8dad0f1a47546d240b9806a09e40378035001e02e46b8907f1a7e1d246d240838082020a05cc00f083e0bd40078d9d006a01bc83f8d3f04ea361c02980411a4636b409880911942418c6d789570052411c4f48da880df003c0378da900a636b46d3878d01de3692037c00f083e0bd400780530082020c6d3803500de356492b8d3f237a257483282791b4e003c69f850d00a636b42528d9d049a215430b85b080df369c00780531b5a00d40378d9d027203a4a14406f84f200d202ec5070c2215f4252840f10aa04e4124848d0e2a4592029c27d006b02d40078b95001e107c17a821d006a3b2c05f8da91b5e003c2528781160625e40bf8da11b4a003c252810308fe34fc7c882fc806b369c10e8daf099a003c682878101723692018c78104ba2c0a016c5892282067c6068623270a05b49ce81a5249a03840f69117003a01740644029898205c489c93c109c605d2007c03104ea00d4018800f1b3e00b46d384b905f6003c018802904fa36b2014c4cd001e361c0168da70062367c01a900d1ae2011463786ff09521bf43bb80291b42104483f905d04f234fc6ac8d9d240a02446d484e505ba3d8c38784550c7626744ec85f911ae26049fe93b28053003c0168da70062367c0228d87006a0164029899d13aa25c483f905d238e00a413082a880a718ec324903908d636aa01ac00f00de367a018c00f1b3e00b46d384b9016a00d401880a31b5208746d68d0500a636843c684ab1b4a06ec60c80ab84a225e2029c03127a200d2018c00f0062014c13b8dac80a7003c6d780351a0a367c0168da70eee014c6d480d90156368206cc00f005a369c6cf8d05006a36bc0298da90eee00c402584ab0972076c1188da508aa0442018c00f1b5e03640188da1001e00b46d380351b5a02fc6d487810157003c6d2860708fe06ec20884cd016a00d468284ab00be3064924898112f2160c4f589631ab2477c0cb804d266a01c2018c00f005a369c68284ab006a02d46d780d91b5a02fc6d48d9f18de1bfc27091c713ee03d45ae80ab0302066c6d580311b4a356410f877d08aa42ba06cc00f005a369c6cf8d05006a36bc6c380531b5212ac05a80ed1b42104437e8777099a017c63786ff1b4a06ec9e28607183236ac16d897b01b215d42c188c5043e35645c2809b1b39014e3bb84cd016a12ac2728ca5273a49ac5ae8873052a087c82889ed00a503b6389805909c2471c4fb8c0d16ba06040cd8da91ab2286c69f8cb91c6e086c83892d881af1e9c71681cd0c56101c14940cb880e05dc5ad40bb84024662051c589273a054c652403189c218cc01880a281572dac89f407f88d6138425c8437086a198428b805680df00d4022800f005a0bdc041405788d6113416c80ce806b003c7654019897225243a1846b003a204421a9189036d003e137802d001e372437f8d090032370c044807f1aea349c01a80571b8600d46e18dcd1ba201fc69380891aea12ac9ef8dcb278a371a01ac07f1a4e02246ba8c7b239e374416880891aea01fc69393df1b9600d43e58d5c806b1bf43bb841109564ea44bc80bb1b8d00660078019263e003c887401985a2374488784e100b202c43bb86fd1aea47ec6068d5d1b9600562c180118c1a0c7a007c26f005a003c00884b90dfe00640618b8d0646087419a8035049e080c037807f1a66346c22f802f1a6234cc25480150f1212a4462897b183234b2037c035049e087419a84a9068e00bc0554035843a0cd4127806f00fe032c68d806f006a01fc175879f09520ab4386826b1a4234b406b815b0b1e09b4015809f05d20dac1bc82530602051c90d8ece81af117426484a900a623144bd82d6819700bc175879f097244fc28e8e3702da1b9432b86610d9a41d47b785cf24e20ab43b3406f805e12a43c680aa803300b4007801100de0064054810d001a15c200cc00f005a006406582711c11032e016800f0032004403780cb01a6003c016801109560aac9ce87cb04e209ac1368d6b1c0236646df91a311863e4423f8df2819709c46ee4019802201bc37f80188177181c1834019a76e) (q (ReplayFast.packedGroup 6 0x47c81c8f6309f204fc095915480270114505802c8017002c001800f0116345c13a800b0062000c007808d0152373c0458d17097a42246a88247021e35ac04882191bf605bc6df9091024a36640c3803b060238243c280131ec6140c05988d713522d446f940138016000c00780311bba091c04680a90116345c0878d6b1b9e08646fd84bd211235442648455026637ca005c27d04ee09ec01a8003001e0b1401880130116342400f8203043e340c68a823f043a002c33e82591a0e0c04010819523c22eaa010c003001e00d40458d03058a00c40098d09003e080c10f8d070602345411f845f04b212ec23a8433174e146c18d401f806a000c007808b058a3b2c018808d0152087400980bf1a2634246878533001611fc303845d24a6087c32f8d0309761e149db870704f6341c180805b10ea00fc3a58295059201bc00f801d004250b403882690172483c7488b8903b230a2037c43725d24b9c28d935b06362ea201fc60713ce27ac4db89810bba11f460c40138006003c0458d03058a34440098259007e09ec683403f8006003c01a808b1a2a08fc018821d001619f43c2803f032a1cb45de403f8006003c01a808b1a2a08fc22f82c51a1212ec018821d00161e14765808d01524edc8a9821f00760c0401f801d249a344c936897b12f2241c4b193bd041100fe001800f047e117c3c282c51d96022c684843b031e140c4b2824126b2494408c401384f6000c007803501160614001800f0116342432f8d0f0006003c0458d070e0e34441628d09097600c410e800b0f0a08dc765808d01524edc63280fb002618444bd89a7007e032410f814b04824dec2bd8118807f344467f806f047900d613e8031000600d468540318006003c018824704fa00fa03fc00f058a4b4201fc0310073000c855800e806300e40018dcf0062003c0f593da807b354c5a88d6c807309f4018cc650006003c1588031043a481c001800f058a00e48d380f502321eac02d40398062087402c84e10006003c1628039016a01cc606819701b500e6270805108d64bcc0dc89f6806b022c007403180060894007402d808a01fa001c0a1000600d416280411a6a00e4697802d00620bb46984039800600d41628041006234c469a8791007900c6016803500060b140208d350f2200c469b80391a5e130409186fb007e34844b693fa807f00b40018035058a010401c8d2f006234dc145802901cd00e601a82c5000601040168d350f2225b401c828b1a4200fc9fd848301b100e60018035058a01044b680e71a4a34b40018035058a010469a88550f2212940df83111a3604e492b8d1c806300d40428039000600d416280410f0a00b4698803105ce08d2018c003006a0b1402080391a6200c43c2803d81de34b201cc003006a0b1402080e7006a021401a80310dfa1e14016803d2782140c00d8003058a010401c403d806a02140018035058a01043c284cd1a5e031c68e92570079036607c8d2c818f000c01a82c5008234bc018802d099a129420780630afa053ca108d2105163492018c03500060b140208246805b000c01a82c51729000e10e800304fa002e14b82c50069000e13e8003005a00c40058035058a1e140458ecb137e02fc67e80c71a2500b613e8003043a00c49db841f006a0b143c2808b1d96081c05f909f19fe344c03185831a1e1294207860708fe4922001c27d043a00c49db800b006a00b4162808b040e34440018d0e8193065c04a91cb02aa0de424c92fa800700d43c280f900060b3417f92570231002e05480b5171a002c2b8402d805a00d40458d111a1e00c401a808b0f0a08749db80f9007e0a34681402d843a00c49db841f005a0b143c2808b01e6427c6888cff0492343a050c0850069024e199926c806309f4018403d9a5a00f468d4031806a0b1405a8035058a087414b803501164cec01a82c501163b2c6068d13238e0a54252803081134c5c1084035805a09b401a4069867a0632029c0610dfa475c750402d806a003c37f802d00a609bc03480a901122e34685800d021a0adc273807703460d0c307821d1a2e09ac02a8d03068e0b52034c26f015202245c68d0b001a043415b84e700ee424c01382bf00aa0176967872880a700d4016826f012500e613a8d20805b00d4137800f006a0174034802d00a64cec01c87cb01d900e6029841f00720842029c7cb00a63c44689826b0f963c4468b8cfb01421cea029c7cb04ee014a063d1d51a1d014e02990ad01b2129401f80c680a7107c01c805280d300d41378068814b1bf4918899c80d300d4007806904e20322041c135031101a60168035001e1bfc03480992676020c13580a481a7181c68740a5813233ec6898d030143328468c8d0f20c6256c4be8713094a0acc60c8d0b06160d1a041c09904d6340c65083231a3101a60168035001e1bfc034933b001e1bfc01a802d00d2115c0418ddd23260292034c0d304d61294207902104e2464c6cc8d6b1bba38049da91a31be604d4461822b274e381423f80551c1100b602e8035001e03a4016841f04de4f7c03480f101fa040a034d2410142188c0ad9257097e01a44009396820703c468b40e9806a09bc02e8035001e032410e80e905d100b601a826f001e00d4016809901fb4cec192906312be17e48bf402d806a09bc01640e9897e32949ce84e507ca) (ReplayFast.packedGroup 6 0x2e2019c02104fa034c8ab8275007200cc03886512061000e0018212808f000c02340eb800603aa07ec003053d03ee00181ee81f3000c10540f58006085a079c003047103c600193aa81df000c64240ed80063222074c0031b69039e0018cae81c3000c73b40db800639d206cc0031c81035e0018e3081a7000c6f440c780063e5a060c0031e2d02fe0018fa28177000c73940b980063792057c0031fb502ae0018fe28153000c7f240a780063c62052c0031a8d028e0018ef08143000c7f5409b800637aa049c0031e7102360018d608117000c73340858006378203fc0031f2501ce0018f8080e3000c6c7406f8006392a036c0031f3101a60018e5e80b7000c7274053800632c2022c0031a55007626d8609003900fe0018dd2807b000c6f34039a01a00d60018dc48063000c6f1402d8006368a012c0031af100860018d0c803f000c738400b8602002a00ec58300a50056286814b0639004e28493e280230c042be800f8122029a005c09102620c5c05740038006003c162801101164b4468480151ba2002c6e484c10181002e0088003001e004c6e18245058a4b4400a8dd109ce002c3c890291b960af403b8181004a371a00ac0030022003c16280131b864b440458d09048a043c6ae8411001612a437e80151b9245a46e593a913aa09e430d8db0802b002c0018011001e0b140098dc325a2022c6848245021e357403184c9082212a42be942104f236c2009c0030022003c16292d127a2000c008800f058a4b4400180110026372c0058dd10dfa0074007879100b213841228b5d002a3572009c0030022003c162801325a10076001801100fe000c0088dc9003a18046e58619181a35d200ec0110006003c16292d10022000c6e4801327a2002c00180111ba21bf46e5857709c201640078791063d004e60680110006091400740118006003c0458003001e0b1400880131a163b2c00e8d13003e343c303800b0006003c3c884a9060e1174055401f8016004c00f8d071a3200440368d0a803f004c68c801d1a2600b40698013004234440088003001e0234054800b1a1610441628ecb265233fc031801e805b004c0108d110022000c007808d0152346400e8d13058a3b2c685800b0f221c4c2c18cff1a1e1ea47db942d0a6621d444080e1185900860098003001e0b14765801100423464273801d1a26342c0058791057a01dc0c08d0f004b117429980928043004c00e8d130c0200446858003001e002c3c884a90042009468340218026000c00782c51d96004404680a9004233fc04d819702b20dd424c811b00e5008600980111a1600740e98d12803b00440098d0b09923134001800f058a08dc765808d0152002c3c8924d273a139400e804d052a008468884b9194a450405188730a5e346482889e505ba259c12184348043004c1a680110006003c04680a9058a004c765939d1a16008468382bd0016000c007879109523464012d24b0bf226041a540218022000c007808d01520b140098ecb249a00949ce938119fe018c2be8021057a3462010c0110026342c208800b003f061416d40138022000c0078219002601a40088003001e086400f808d015208d481480110006003c04680a90432007c11a939d249a0134272909102ae35940318c991a9602446eb8411002613ac00587910e2605bc2208125097a12a46fe827504ca364c082803b0aea4a0405e924f1bd9007e0098003001e004410c801f004201a200fc003001e021400f4021806a002c001800f0f22004404680a9002618446ea841109ca4e74389816f088242440ab84bd0952099408285751b6e37d46b180632841004e0058003001e1e443898011011a02a40b784412122055c25e8219095200c4208802d0042004c6fb8d6500c6160c0718dfd02f60292009c0110006003c10c808d015205bc8488157005a0084018841100161e443898441024a12f49dc82a30c76004c071803880274244092800b0006003c3c88855002500e60058dc1283e356a016d091024a000c007808500161e441628d2f03ee00b40fd40218006003c008808d015240a401040358022000c007808d205202a2010c0110006003c04680a9249a0134272939d0062104400587910e2605bc220909102ae049464c84bd008a0864254826504ea04142ba80211b72352c6b28dfd1b26024403186fd278600ec180904f126e234c48280bb11690086001800f097a1394008808d01524e7413281050b2215d413a800b0f221c4c0b784412122055c0928c9904320a8c31d800b0006003c3c884a90e260cbc33085271ec61154278897b134e44bc4ce802080630044001800f011a02a48488157024a05bc10c800b0f22375c6d98d5f005b21542be801385f20c22008c011002600e200fc27f1a5d004e0058003001e1e44162808501ce4244806816f1a5e349409281570026215418881fb0afa0be2009c0030586003a008d3d1005a004c68989f70006003c16280b5032e33fc2c184e100b2002c3c88d190dfa0042009c003001e0234848812527a2004c25e804509c2000c00782c500161c4c00f845504f207ac06b8d731af636141118d7c805b000c007808d181a34049e88c0d207635548e3800b1b0a058c6be826502b9008601e8df4803f01141188013802612f40228003001e0b1402c84e1240e079c2358a0b089e)))) (q (q (ReplayFast.packedGroup 6 0x25a003c4e100a215d425d8059010a00c4003924d0171001e08e88c920ca230c82388cb121604d401b85ff01aa405c281911b0c76001c081820c8017019407480850c6a006c00e88c71192235c832800b23f60232005c035006e00c4052800b1825006e0748085003600d4018808d023e141c06a401b810a03a431a91a3119241940fa8030801f003c042401987de21541cb400f8036026c10e800e802b141c150400f81a60064019801500fa00cc00c802f002a09d403880ed01de06ac018802901d2215425984bd09c600ec284814b060204f40a0808d0aea003a014c16f00650056019802f003200d4035807100f600a4074803110aa00542838319014a04e492b808c80f709e400c406b84ea0062008c03b0a120042027c50903c900be00c8033005e01ac05c80ef010e00fc027803100f602345ab807d9932029203dd3bb006501ae0178019006602e401e804f006217fc9dd808d04de00b43c5806b00e2192403e813680d7062c145909101d205a40e492a70149013e8068032805f00640178031017200d428382271352256c13a922f00e100be00c8035017212bc027807b006602e401a802f011a01ac22a830513f101ae035818b095e02448e28957208e480c098811880f700fc165806ba0fe0292027c019007a09bc016827502120964038830f03f100be386939a8033006479780da803301ac765801900f600cc010802f00622134309802b014a495c04681cf283a09ac4d78071119a0782015c1490a120454892401981a63abc0108019017217fc2bb826b00e201fc08940198062008416286ff00f6020400c802b006600fc07680b9014a44fc71b90bd08aa198432b808d1ede03942fe9096805700cc03d802101021e7c16286ff003212dc01f80b909aa013c29991ef011a163c0ad809f089219e438682ad26aa00aa04fc965118a0444089408180f612e4019803d103202040528e3702da42f4962826b1ea2027c1368ffa813f09b40748083109e2e62040c0b9096e020401e80b90066163c0ad809f01b200fc02384750a9214cc9098b7d01a225a206cc58f09720c32068c9850a6615ba040d1ef011901fe08e9067016d01ee0358ecb00420264019c033004901862c7810480670204016807b006500e612d817c8007167425a800301b5006e01c801b01e900e6019807b00360092019c1330041006e0198039036601ac0328277003500e6010827d00670364068807f01a601ac0d98065007200cc05c85ff095a141c20780610dfa328c42a814e80ff036406880d300d606cc03280390066018403f811984f203a203fc4ad0a0e103c37e8855023201fc2ff8ca282331944a08922e81a300d403581b301b2019401c8033025a034414580e90e6e409414c80b901a61bf492589d512e24532068c06b036603640328039006602e406980710aee17fc068803d026e1de437e84db00c2031408c850308223d8c235803e82670b14094412b81320082019c0d904fa01ac0d980d900ca00e40958507027e034c01980710266053e14580e8826701ac0d980d900ca00e420f840f09b60184925811913aa276c2ba857d12e2419404689fb0332497443980a50266057c26e82b4827f034c09580d9005a04fc14280e8827f01ac0d980d900ca00e4283813f014a495c140808d00e204e418e413f80d606cc06c8065007200541408070825704b401a80d9025604de0b780e8825701ac0d980d900ca00e406984b3249621544ea89db12e241944fd887319320294284814b002604cc2d785fd093215f40468199025504ce42a84b30a12052c00985af0bfa15d42be85f703320232096c12901b104ae0ab809f273d04a6137802c81b306cc03580d8815b12cc05640c589660312009c4b30025032664380c8824f134465b406f88f601ba02ac97500a9005e85e801682470ca4169411b8a36388208cc4b32841033602580cc81b33b2c135801a81ab12d411740d18efe08fc26d806109661924827806f8012035200dc01b1ffe036200dcecb0042006c08c4049a5ee023200dc021023601bc00d8123024e01244c192ca809309b401b80e9023a232c46485f920ca053402484b5007a034c23586fd10aa1c9431d84390a0608542d780b9090e495c068412784da00dc07482ef04e2034a091c26d0245034625a808d039e15f4068806682470b3c074811d1186053425a8271009e104426d806101a61bf4056920d011a047e92b80b8823b12d49b0406fa0ae01ba00dc01b035a036200dcecb0042436401080f90036415c08d8271023904568338114823b09b404740b381723e54046408f8a12052425a80e9003a0c0446588c72556251c46b81c10166023404780d30172165442a819907da0e6208dc01b006104562d8847d0b55007607e937e8037009400e8ecb0232006a00ec1151d96006c08d9253197212e428e802501a600fc8ec90bd096e104405c801d0119046e00d8071004a09c485e8e370c7600f404680d30ee61bf425b872113be23348d18112822b0454765411984e2026606980990069045600d90d904e2006c79781dd022709b40744111896e0bc2086c301118e235c0e040eb81d60292081c389022500e6018801b80360092019c77905bd006e019802104fa40347f68045006a006c13a8070803709bc016877905321bf400d84150a0627549e08971229a) (q (ReplayFast.packedGroup 6 0x475c2ee4015a03e09a489e832c8023142c042400d87ca01da005c01101d2003c0098285001a002c98f801c8017002c0078013002203a4142800d002a4c7c23a400b8006004c007800b01a6004407482850042003400c803509720b1401c801d0b12078a00ec01f08aa00fc00181b3001e002c0698013002203a41428021001a006401a84b9010a02e43058533136a02340b38df9014a03ac080813b0039007e01f80030366003c00580d30026004407482850042003400c80350972021425b913f014a03ac080813b13e6230c8238015017203c42998167003b2d4c82f83a70451005600880e90006003c00982850042002c069800d003200d425c80ed01de46246778434802706cc05a81190023004401a800f002a01c4009802d0502008400e80d3001a092c98f82b4803b005400dc27700e1004e00781b3002200d41628041002a01c414780128023003c001801b020e0dfc00180ef01da0054038801b001e139c25c914f0096007421d865d1ede04140668011003e389c01e821d01a600b43c581b500b2009c0d980df13ed009e38584b9036614fc04e845301d604043a780ca803f03b40778003002a01c4007801b036a006c98f800e803b0334273914f0a2e046c21781df0369006e00a8071001e006c140800c8037005403881b304ea02d200ac0030366003c0058015008200d400d802d07de07fc1bf907f01d6040405281210602101c5aa401b836602d400ac00b01a6003c1378021001a139c3868015011a163c94580350033092c22a80890c990056007810b09ce0aac091919320aa015400a80768017002c0d982208017087400781b32326002a00ac02700b9003e0078044802319ac21581a880132f945ac856917c5000600780008007003c0228003006a0024020826f098a04ac01280c3001900260078008800f06040034003801e000c0698009843a0002001c003017200c400880a50012008495580848013029408c80b90012013c0424009897a1c4c4d685f9001e0dfc022826f01c600240164011801e00c400180010022003c9e88044802302e4042803f001e087406985ff0aee011400a89a50022008464c8279004a03fc0744011801e011400a89a5043a034c2ff857701da02dc074827300e200dc0088143039e03240124011896600440334015857a1c3426885330bfe139c2bb896312de049c2ee818110e601e43b7804d20810046464906503e1000e0078001001e000c008808500620294010821d01a62134309802a80270b1405a401181ba0112001c085043a00c43098011004232643168c99004a00c4069884d04de09e4016840707ea000a008c00f008a0af4008800f008a0af4018821d01a612cc272924304d600940388143006e019c464906501ee4f640464011a73a2e0a001c86d17d900060228031000209bc00080850006002c8c98000801b02c404d400b8136003401f400380064f7c01080290149000e16286ff04e2002c1fe8003032e02541b982af01da4ae2001c2710006008404d81cf00be0aac9ce93b92326034c01f93c304d6230c9bf8070801747249ef8021277203a413580d3017201c42ff807e800300c40428001001609e405a400b805a0884005802501d2026c06986152496276c83280130149002e0748b830442009430a800b01d2026c30a800901a6276c37e877902a2419405c81c926ce0232005c14501b6038492586fd0ef2276c0a88e6b20ca02ec00c81c906d64c7406b400981a6492c04d40018002002449a801f052205bc02080aa801300040048041001600840b780348017002400080850016034c04d80a5255602e40cf80b3224a230c25a805f0afa4f0c003400b84e6034c038802d0136002c0cb938e801700dc3bc86fd039e2134813400984f60002003c9f7007d000604280070022000449a8275003d0006000800904ea0382004c0e900020074004800b04ea016a005c0e9001612cc42a924b13b6419401080a5021e14240a58048801709d406d400981d2326406d80e700a6016c00186fd0ef2002406b91cb24ae15d490080bb0a0617fc06240099932016c074924b13aa018c2be93c30016022a000c09b005a0004074814d01a6029437e88550ef20aea000c02d096a03a40a6805f01a603b437e924b0ef2275445880010012483405c80c9181a023477380ad007d004600a801b006203a4010810f01e6034c03880a5011a12cc42a80108037019407c8935003601b404780a68037019407e80f901d212d403388cb0bf2006c9258073011e028a00dc0f900ca030404780c6802b03a400a801d19320082005cc99003e03a402d924b13b6419400d80d7039217fc005401d808202ac0508069017e373c087924b0966215404989d513b6018c2be813920ca4f0c2d680af0bfe3034054401581d2026c49a80d300e200b43bc80371161001e13b809b000e09f4010400b981a02ea003c085000e01c449a803701d2002c08e88c711ae0054052850906024aac0e080b90396023200ac11d1192419446588b70976005432f85cb0a06035405c925703ea023200ac03f005a03ec0239153007a18ec3bf86c680170ad449a814d002a00d2003c0710e0e03a4042800b0976001c00e8031011a02949508029a55602e200ec03701d200c4052811d0a120432003c98301f6001c046801b80b2065c8e3809504ce) (ReplayFast.packedGroup 5 0x15cc84b88370c7649a4038858b22aa03ec0374015800202e426b873700060044004800f008200d425c800d004200b406984b700be1e3c00987a910ea00540468583002e029488d863b209e10445a2803f09c2073200bc015011a00440048737001600943d480d30dfa0034010802d096e00043c780b9001e06bc097841114ae4c4401f40158006002400580250022003c02080350972003401080d30026005c2c78fb702b602942e781dd074e03a2009c0010022002400980150006007400c843d0822003c00580d30172026c3c780850082009425b86fd26b614cc01a851d014a06bc0468fb711021ea49c44019807e000c00a801300020044004800f01da03bc06980b901361e3c042804109c200d428d85170972006443a8609039a30cc2d980ce8033000c0088009001e010401a85170a36004c27080ef00ae1e9a00ac0110059004e009801d00020044004800d001e139c00180ed01de034c05c8b9516ba46dc25b8035011a0cac636851d0b72160c0528165273d004600480d30006003c1558013001e32ac8e3800f001200340108099011a00fc25c80110186026a008c001017213442088583001a008425b805f0dfa21d49e180bd13aa26cc2c080e902e60ff4008818103da17f400c8533010900462f18084800300040094009803609ec0048035001a0084138802d043a026c0058025000202e426b81ff01d2005443a878307e2007c01180a51846045c0a3801116dd008e00680210962002c01280010172000c011800e803f026c0058025000202e443a800d004212c426b8003001e007c0528023937e023404180850b06468c30488cb118626844b788af0bba15642a882a0803f051c1808026802b03a40068021001200d4258800b004a00dc001812502b605b4033808d014a231c18088d700220702004c271005a002c01280010172087404d80ef01da00340108003001e007c0ff9253014a021443a86090e0e09ec074814706020fc40148009002a45b48908bd2802b00045e78881268621fc1938014801307fc00f821d000603b4077800b004a0004042800d0042026c1389253014a02e443a802d04f603a40a3830107e200a40118c23022e0c4c18d8ccb03aa0cac3e0803f0a9614cc0044029a4a6009c10281171eea4c9416c81c7054d009e5b6916d16d1007e00f8271061d007e10e809b000612fc01e81ff0ef6021440c870704e2506412c80fb17810076010800d801a04a2009c00b004900360078003058a003401a900d00260092006c27d003900060078c0d2052000400f9141205213940d291950019007e8148ca5000100761628040801b21ec0d3800c8033))) (q (ReplayFast.packedGroup 2 0x162c02c915508e900562c18a1b00864462003c003002200240078041006a12e4006802101a612dc0058025000202e400986fd002a498c0468017014a06bc50d8411000d005e00a80010172135c00480d30dfa000c008800f008200d425c800d004200b425b800b004a017c3c780ef01da004c7fc911b02da) (q (ReplayFast.packedGroup 1 0x139c00280a50e1a0054030808c800b000c004800b004a003c003809b09ce00440208035097203bc0768013223605b489f800509ce12e415e814100ea) (ReplayFast.packedGroup 0 0x80110012003400780030042034c05c8041096e00d425c80070136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36646 : (runProg 6 (evenMask 217) (s36646,get4 s36646 0) p36646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h4 h8 h64 h68 h85 h86 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2998,(R Z7776 u108 108),(R u1 Z3 1)⟩,⟨Z887,Z3861,Z887,Z887⟩,⟨Z1653,Z5760,Z1653,Z1653⟩,⟨Z2437,(R (R Z6875 u4 4) u68 68),Z2437,Z2437⟩⟩,⟨⟨(R u8 Z361 8),Z3263,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u86 Z1133 86),Z4272,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u37 Z1879 37),(R (R Z5996 u4 4) u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2616,Z7024,Z2616,Z2616⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3472,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1324,Z4585,Z1324,Z1324⟩,⟨Z2112,(R (R Z6716 u4 4) u68 68),Z2112,Z2112⟩,⟨(R u101 Z2729 101),(R Z7250 u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z724,Z3694,Z724,Z724⟩,⟨Z1501,Z5153,Z1501,Z1501⟩,⟨(R u37 Z2290 37),(R (R Z6789 u4 4) u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u64 Z2867 64),(R Z7504 u104 104),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3100 u128 128),(R Z7810 u104 104),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4056,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,Z5785,Z1726,Z1726⟩,⟨(R u64 Z2454 64),(R Z6910 u108 108),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u65 Z450 65),(R u64 Z3280 64),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1170 u21 21),Z4392,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1901 101),Z6040,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2649,Z7071,Z2649,Z2649⟩⟩,⟨⟨(R Z669 u69 69),Z3542,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1374 27),Z4648,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2163,(R (R Z6734 u4 4) u68 68),Z2163,Z2163⟩,⟨(R Z2776 u22 22),Z7280,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z761,Z3729,Z761,Z761⟩,⟨Z1530,Z5276,Z1530,Z1530⟩,⟨Z2342,(R (R Z6820 u4 4) u68 68),Z2342,Z2342⟩,⟨Z2898,Z7643,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z3150 121),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1011,Z4128,Z1011,Z1011⟩,⟨Z1782,Z5864,Z1782,Z1782⟩,⟨Z2547,(R Z6938 u104 104),Z2547,Z2547⟩⟩,⟨⟨Z506,Z3341,Z506,Z506⟩,⟨Z1194,Z4456,Z1194,Z1194⟩,⟨(R u101 Z1940 101),Z6212,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2666,(R Z7138 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z685,Z3595,Z685,Z685⟩,⟨Z1394,Z4712,Z1394,Z1394⟩,⟨Z2214,(R (R Z6753 u4 4) u68 68),Z2214,Z2214⟩,⟨Z2815,(R Z7371 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z785 8),Z3775,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1553,Z5412,Z1553,Z1553⟩,⟨Z2369,(R (R Z6837 u4 4) u68 68),Z2369,Z2369⟩,⟨(R u121 Z2933 121),Z7683,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3202,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u86 (R u85 Z1069 85) 86),Z4192,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨Z1826,(R (R Z5969 u4 4) u68 68),Z1826,Z1826⟩,⟨Z2581,Z6995,Z2581,Z2581⟩⟩,⟨⟨(R u91 Z554 91),Z3433,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,Z4524,Z1234,Z1234⟩,⟨(R u101 Z1997 101),Z6534,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2687,Z7184,Z2687,Z2687⟩⟩,⟨⟨Z704,Z3641,Z704,Z704⟩,⟨(R u91 Z1426 91),Z5053,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2235,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2235,Z2235⟩,⟨Z2850,Z7438,Z2850,Z2850⟩⟩,⟨⟨Z815,Z3818,Z815,Z815⟩,⟨(R u91 Z1592 91),Z5716,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2406,(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),Z2406,Z2406⟩,⟨(R u57 Z2951 57),Z7738,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u57 (R u27 Z3015 27) 57),Z7784,(R u1 Z7 1)⟩,⟨(R Z904 u22 22),Z3866,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1657 u128 128),Z5772,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u64 Z2441 64),(R (R Z6881 u4 4) u68 68),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R u8 Z368 8),(R u64 Z3268 64),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u86 Z1137 86),Z4288,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1883 37),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2623,Z7034,Z2623,Z2623⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3491,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1331,Z4596,Z1331,Z1331⟩,⟨Z2130,(R (R Z6721 u4 4) u68 68),Z2130,Z2130⟩,⟨(R u101 Z2738 101),Z7254,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z733,Z3708,Z733,Z733⟩,⟨Z1507,Z5171,Z1507,Z1507⟩,⟨(R u101 Z2304 101),(R (R Z6795 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2871,(R Z7524 u108 108),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3105,(R Z7820 u108 108),(R u65 Z27 65)⟩,⟨(R u91 Z964 91),Z4076,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1737,Z5822,Z1737,Z1737⟩,⟨(R (R Z2484 u108 108) u128 128),Z6915,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩⟩,⟨⟨Z472,(R u64 Z3284 64),Z472,Z472⟩,⟨(R u85 Z1175 85),Z4408,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1908 37),Z6058,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2653,Z7085,Z2653,Z2653⟩⟩,⟨⟨Z673,Z3568,Z673,Z673⟩,⟨(R u91 Z1380 91),Z4664,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2167 u108 108),(R (R Z6739 u4 4) u68 68),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2784,(R Z7300 u108 108),Z2784,Z2784⟩⟩,⟨⟨Z772,Z3745,Z772,Z772⟩,⟨Z1536,Z5344,Z1536,Z1536⟩,⟨Z2351,(R (R Z6824 u4 4) u68 68),Z2351,Z2351⟩,⟨(R (R Z2909 u104 104) u128 128),Z7648,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3169 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1015 u4 4),Z4148,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1791,Z5872,Z1791,Z1791⟩,⟨Z2554,Z6949,Z2554,Z2554⟩⟩,⟨⟨Z510,Z3376,Z510,Z510⟩,⟨(R u8 Z1207 8),Z4472,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1959 37),Z6272,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2674,(R Z7147 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z689,Z3613,Z689,Z689⟩,⟨(R u27 Z1398 27),Z4724,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2221 u108 108),(R (R (R Z6757 u4 4) u68 68) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2829,Z7399,Z2829,Z2829⟩⟩,⟨⟨(R u8 Z791 8),Z3784,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1560 27),Z5582,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2377,(R (R Z6842 u4 4) u68 68),Z2377,Z2377⟩,⟨(R u121 Z2939 121),Z7691,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z3206 u128 128),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4212,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1835,(R (R Z5974 u4 4) u68 68),Z1835,Z1835⟩,⟨Z2586,Z7003,Z2586,Z2586⟩⟩,⟨⟨Z565,Z3441,Z565,Z565⟩,⟨(R u86 Z1242 86),Z4540,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u8 Z2020 8),Z6556,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2691,Z7196,Z2691,Z2691⟩⟩,⟨⟨Z708,Z3647,Z708,Z708⟩,⟨(R u91 Z1430 91),Z5116,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2239,(R (R Z6775 u4 4) u68 68),Z2239,Z2239⟩,⟨Z2855,Z7450,Z2855,Z2855⟩⟩,⟨⟨(R Z824 u72 72),Z3823,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1606,Z5734,Z1606,Z1606⟩,⟨Z2415,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2415,Z2415⟩,⟨(R u57 Z2955 57),(R Z7745 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u91 Z3041 91) 121),(R (R Z7797 u104 104) u108 108),(R u1 Z11 1)⟩,⟨(R Z909 u22 22),Z3876,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5776,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2446,Z6895,Z2446,Z2446⟩⟩,⟨⟨(R u1 Z411 1),(R u64 Z3272 64),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 Z1141 86),Z4304,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z1890 101),(R (R Z6010 u4 4) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2632,(R Z7045 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z642,Z3509,Z642,Z642⟩,⟨Z1353,Z4612,Z1353,Z1353⟩,⟨Z2139,(R (R Z6725 u4 4) u68 68),Z2139,Z2139⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7265 u104 104) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z748,Z3716,Z748,Z748⟩,⟨Z1516,Z5177,Z1516,Z1516⟩,⟨(R u101 Z2313 101),(R (R (R Z6799 u4 4) u68 68) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2875,(R Z7540 u104 104),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3118 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z973 91),Z4092,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1753,Z5848,Z1753,Z1753⟩,⟨Z2511,(R Z6924 u104 104),Z2511,Z2511⟩⟩,⟨⟨Z481,(R u64 Z3290 64),Z481,Z481⟩,⟨Z1181,Z4424,Z1181,Z1181⟩,⟨(R u37 Z1912 37),(R Z6072 u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2657,Z7118,Z2657,Z2657⟩⟩,⟨⟨Z677,Z3574,Z677,Z677⟩,⟨(R u91 Z1385 91),Z4680,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2172,(R (R Z6743 u4 4) u68 68),Z2172,Z2172⟩,⟨(R u86 Z2795 86),Z7333,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z776,Z3750,Z776,Z776⟩,⟨(R u86 Z1540 86),Z5378,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2355,(R (R Z6829 u4 4) u68 68),Z2355,Z2355⟩,⟨(R u57 Z2916 57),(R Z7653 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3174 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1030,Z4163,Z1030,Z1030⟩,⟨Z1814,(R (R Z5956 u4 4) u68 68),Z1814,Z1814⟩,⟨Z2560,Z6976,Z2560,Z2560⟩⟩,⟨⟨(R u27 Z522 27),Z3410,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1218 8),Z4488,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1969 37),Z6363,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2679,Z7173,Z2679,Z2679⟩⟩,⟨⟨Z694,Z3618,Z694,Z694⟩,⟨(R u27 Z1402 27),Z4911,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2226,(R (R Z6761 u4 4) u68 68),Z2226,Z2226⟩,⟨Z2834,Z7408,Z2834,Z2834⟩⟩,⟨⟨Z796,Z3795,Z796,Z796⟩,⟨(R u27 Z1570 27),Z5616,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2381,(R (R Z6846 u4 4) u68 68),Z2381,Z2381⟩,⟨(R u121 Z2943 121),Z7700,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R Z3210 u128 128),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z4228,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5985 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2590,(R Z7010 u104 104),Z2590,Z2590⟩⟩,⟨⟨(R Z587 u4 4),Z3449,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4556,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2032,(R (R Z6602 u104 104) u108 108),Z2032,Z2032⟩,⟨Z2695,(R Z7230 u104 104),Z2695,Z2695⟩⟩,⟨⟨Z712,Z3665,Z712,Z712⟩,⟨Z1470,Z5140,Z1470,Z1470⟩,⟨Z2245,(R (R Z6781 u4 4) u68 68),Z2245,Z2245⟩,⟨Z2859,(R Z7466 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z830,Z3830,Z830,Z830⟩,⟨(R u64 Z1621 64),Z5743,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2429,(R (R (R Z6865 u4 4) u68 68) u108 108),Z2429,Z2429⟩,⟨(R u121 Z2975 121),Z7756,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3069 64),(R Z7803 u104 104),(R u1 Z17 1)⟩,⟨(R u86 Z927 86),Z3890,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5780,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2450,Z6902,Z2450,Z2450⟩⟩,⟨⟨(R u65 Z434 65),(R u64 Z3276 64),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1158,Z4376,Z1158,Z1158⟩,⟨(R u101 Z1895 101),(R (R Z6018 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2644,Z7058,Z2644,Z2644⟩⟩,⟨⟨Z660,Z3515,Z660,Z660⟩,⟨Z1357,Z4628,Z1357,Z1357⟩,⟨Z2152,(R (R Z6729 u4 4) u68 68),Z2152,Z2152⟩,⟨Z2764,(R Z7270 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z754,Z3722,Z754,Z754⟩,⟨(R Z1525 u22 22),Z5190,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u101 Z2322 101),(R (R Z6803 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2882,(R Z7544 u104 104),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z3138 121),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z982 91),Z4112,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1762,Z5853,Z1762,Z1762⟩,⟨Z2537,Z6928,Z2537,Z2537⟩⟩,⟨⟨Z498,Z3327,Z498,Z498⟩,⟨(R u85 Z1186 85),Z4440,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1936 101),(R Z6140 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2662,Z7131,Z2662,Z2662⟩⟩,⟨⟨Z681,Z3579,Z681,Z681⟩,⟨(R u91 Z1390 91),Z4696,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2193,(R (R Z6748 u4 4) u68 68),Z2193,Z2193⟩,⟨Z2807,(R Z7354 u104 104),Z2807,Z2807⟩⟩,⟨⟨Z780,Z3756,Z780,Z780⟩,⟨(R u86 Z1544 86),Z5404,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2362,(R (R Z6833 u4 4) u68 68),Z2362,Z2362⟩,⟨(R u57 Z2929 57),(R Z7664 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u68 68),Z4176,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1820,(R (R Z5960 u4 4) u68 68),Z1820,Z1820⟩,⟨Z2571,Z6986,Z2571,Z2571⟩⟩,⟨⟨(R u91 Z544 91),Z3417,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u86 Z1228 86),Z4508,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u37 Z1973 37),(R Z6464 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2683,Z7179,Z2683,Z2683⟩⟩,⟨⟨Z700,Z3633,Z700,Z700⟩,⟨(R u91 Z1422 91),Z5004,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2231,(R (R Z6767 u4 4) u68 68),Z2231,Z2231⟩,⟨Z2840,Z7431,Z2840,Z2840⟩⟩,⟨⟨Z807,Z3813,Z807,Z807⟩,⟨(R u91 Z1584 91),Z5671,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2392,(R (R Z6851 u4 4) u68 68),Z2392,Z2392⟩,⟨(R u57 Z2947 57),(R Z7712 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z3258 u128 128),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z4248,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u37 Z1873 37),(R (R Z5990 u4 4) u68 68),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2594,(R Z7016 u108 108),Z2594,Z2594⟩⟩,⟨⟨(R Z591 u4 4),Z3463,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4572,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),Z6702,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2699,Z7242,Z2699,Z2699⟩⟩,⟨⟨Z717,Z3689,Z717,Z717⟩,⟨(R u85 Z1487 85),Z5146,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2281 37),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2863,Z7481,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z866 65),Z3841,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1635,Z5749,Z1635,Z1635⟩,⟨Z2433,(R (R Z6870 u4 4) u68 68),Z2433,Z2433⟩,⟨(R u121 Z2979 121),(R Z7770 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u27 Z3003 27) 57),(R Z7778 u108 108),(R u1 Z4 1)⟩,⟨Z892,Z3862,Z892,Z892⟩,⟨(R Z1654 u128 128),Z5764,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2438 64),(R (R Z6876 u4 4) u68 68),(R u64 Z2438 64),(R u64 Z2438 64)⟩⟩,⟨⟨(R u8 Z362 8),(R u64 Z3265 64),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u86 Z1134 86),Z4276,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u37 Z1880 37),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2618,Z7025,Z2618,Z2618⟩⟩,⟨⟨(R Z614 u108 108),Z3475,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1328,Z4587,Z1328,Z1328⟩,⟨Z2117,(R (R Z6717 u4 4) u68 68),Z2117,Z2117⟩,⟨(R u101 Z2732 101),Z7251,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z726,Z3696,Z726,Z726⟩,⟨Z1503,Z5155,Z1503,Z1503⟩,⟨(R u37 Z2291 37),(R (R Z6790 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u64 Z2868 64),Z7509,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3101 u108 108) u128 128),(R Z7812 u104 104),(R u65 Z23 65)⟩,⟨(R u27 Z951 27),Z4060,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1733,Z5787,Z1733,Z1733⟩,⟨Z2465,Z6911,Z2465,Z2465⟩⟩,⟨⟨Z455,(R u64 Z3281 64),Z455,Z455⟩,⟨(R Z1172 u21 21),Z4396,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6044,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2650,(R Z7074 u104 104),Z2650,Z2650⟩⟩,⟨⟨(R Z670 u69 69),Z3563,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1377 27),Z4652,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2164 u108 108),(R (R Z6736 u4 4) u68 68),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2777 u22 22),Z7296,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z765,Z3739,Z765,Z765⟩,⟨Z1533,Z5308,Z1533,Z1533⟩,⟨Z2345,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2345,Z2345⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7644 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3155,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1012 u4 4),Z4136,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1786,Z5869,Z1786,Z1786⟩,⟨Z2548,Z6940,Z2548,Z2548⟩⟩,⟨⟨Z507,Z3372,Z507,Z507⟩,⟨Z1199,Z4460,Z1199,Z1199⟩,⟨(R u101 Z1941 101),Z6252,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2667,Z7140,Z2667,Z2667⟩⟩,⟨⟨Z686,Z3598,Z686,Z686⟩,⟨(R u27 Z1395 27),Z4716,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2217 u108 108),(R (R Z6754 u4 4) u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2817,(R Z7375 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u8 Z786 8),Z3776,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1554 27),Z5414,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2371,(R (R Z6839 u4 4) u68 68),Z2371,Z2371⟩,⟨(R u121 Z2934 121),Z7685,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3203,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z4200,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨Z1829,(R (R Z5970 u4 4) u68 68),Z1829,Z1829⟩,⟨Z2582,Z6997,Z2582,Z2582⟩⟩,⟨⟨(R u91 Z555 91),Z3436,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z4528,Z1236,Z1236⟩,⟨(R u101 Z1998 101),(R Z6542 u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2688,Z7191,Z2688,Z2688⟩⟩,⟨⟨Z705,Z3642,Z705,Z705⟩,⟨(R u91 Z1427 91),Z5065,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2236,(R (R (R Z6772 u4 4) u68 68) u108 108),Z2236,Z2236⟩,⟨Z2852,Z7441,Z2852,Z2852⟩⟩,⟨⟨Z816,Z3820,Z816,Z816⟩,⟨(R u91 Z1596 91),Z5717,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2407,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2407,Z2407⟩,⟨(R u57 Z2952 57),(R Z7742 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u91 Z3029 91) 121),Z7788,(R u1 Z8 1)⟩,⟨(R Z905 u22 22),Z3868,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1658 u128 128),Z5773,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2442,Z6885,Z2442,Z2442⟩⟩,⟨⟨(R u8 Z369 8),(R u64 Z3269 64),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u86 Z1138 86),Z4292,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u37 Z1885 37),(R (R (R Z6002 u4 4) u68 68) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2626,Z7037,Z2626,Z2626⟩⟩,⟨⟨Z618,Z3495,Z618,Z618⟩,⟨Z1347,Z4600,Z1347,Z1347⟩,⟨Z2132,(R (R Z6722 u4 4) u68 68),Z2132,Z2132⟩,⟨(R u101 Z2740 101),(R Z7257 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z739,Z3712,Z739,Z739⟩,⟨Z1510,Z5174,Z1510,Z1510⟩,⟨(R u101 Z2307 101),(R (R Z6796 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2872,Z7525,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3106 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),Z4080,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1750,Z5829,Z1750,Z1750⟩,⟨(R (R (R Z2486 u104 104) u108 108) u128 128),Z6917,(R (R (R Z2486 u104 104) u108 108) u128 128),(R (R (R Z2486 u104 104) u108 108) u128 128)⟩⟩,⟨⟨Z475,(R u64 Z3285 64),Z475,Z475⟩,⟨(R u85 Z1177 85),Z4412,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1909 37),Z6060,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2654,(R Z7087 u104 104),Z2654,Z2654⟩⟩,⟨⟨Z674,Z3569,Z674,Z674⟩,⟨(R u91 Z1381 91),Z4668,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2168,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2168,Z2168⟩,⟨Z2790,Z7301,Z2790,Z2790⟩⟩,⟨⟨Z773,Z3746,Z773,Z773⟩,⟨(R u86 Z1537 86),Z5347,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2352,(R (R Z6825 u4 4) u68 68),Z2352,Z2352⟩,⟨(R (R Z2910 u104 104) u128 128),Z7649,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3170 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,Z4152,Z1019,Z1019⟩,⟨Z1799,(R (R Z5953 u4 4) u68 68),Z1799,Z1799⟩,⟨Z2557,(R Z6951 u104 104),Z2557,Z2557⟩⟩,⟨⟨Z511,Z3378,Z511,Z511⟩,⟨Z1208,Z4476,Z1208,Z1208⟩,⟨(R u37 Z1960 37),Z6304,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2675,(R Z7149 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z690,Z3614,Z690,Z690⟩,⟨(R u27 Z1399 27),Z4728,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2222,(R (R Z6758 u4 4) u68 68),Z2222,Z2222⟩,⟨Z2830,Z7400,Z2830,Z2830⟩⟩,⟨⟨(R u8 Z792 8),Z3786,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1564 27),Z5583,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2378,(R (R Z6843 u4 4) u68 68),Z2378,Z2378⟩,⟨(R u121 Z2940 121),Z7693,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨Z300,(R Z3207 u128 128),Z300,Z300⟩,⟨(R u86 (R u85 Z1122 85) 86),Z4216,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨Z1847,(R (R Z5976 u4 4) u68 68),Z1847,Z1847⟩,⟨Z2587,Z7004,Z2587,Z2587⟩⟩,⟨⟨Z578,Z3443,Z578,Z578⟩,⟨Z1245,Z4544,Z1245,Z1245⟩,⟨(R u8 Z2029 8),Z6558,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2692,Z7205,Z2692,Z2692⟩⟩,⟨⟨Z709,Z3649,Z709,Z709⟩,⟨Z1447,Z5117,Z1447,Z1447⟩,⟨Z2242,(R (R Z6776 u4 4) u68 68),Z2242,Z2242⟩,⟨Z2856,(R Z7454 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R Z825 u72 72),Z3824,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u64 Z1615 64),Z5735,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2418,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2418,Z2418⟩,⟨(R u57 Z2956 57),(R Z7746 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3052,(R (R Z7798 u104 104) u108 108),(R u1 Z12 1)⟩,⟨(R u86 Z916 86),Z3879,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5777,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u64 Z2447 64),Z6896,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R u1 Z415 1),(R u64 Z3273 64),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1147 86),Z4308,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u101 Z1891 101),(R (R Z6012 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2639,Z7047,Z2639,Z2639⟩⟩,⟨⟨Z643,Z3510,Z643,Z643⟩,⟨Z1354,Z4616,Z1354,Z1354⟩,⟨Z2140,(R (R Z6726 u4 4) u68 68),Z2140,Z2140⟩,⟨Z2753,(R Z7266 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z749,Z3718,Z749,Z749⟩,⟨Z1519,Z5181,Z1519,Z1519⟩,⟨(R u101 Z2316 101),(R (R Z6800 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u64 Z2876 64),(R Z7541 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3132 121),Z35,Z35⟩,⟨(R u91 Z977 91),Z4096,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1759,Z5849,Z1759,Z1759⟩,⟨(R u121 Z2516 121),(R Z6925 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z484,Z3317,Z484,Z484⟩,⟨Z1182,Z4428,Z1182,Z1182⟩,⟨(R u37 Z1913 37),Z6080,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2658,Z7119,Z2658,Z2658⟩⟩,⟨⟨Z678,Z3575,Z678,Z678⟩,⟨(R u91 Z1387 91),Z4684,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2175,(R (R Z6744 u4 4) u68 68),Z2175,Z2175⟩,⟨(R u86 Z2797 86),Z7337,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z777,Z3752,Z777,Z777⟩,⟨(R u86 Z1541 86),Z5379,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2356,(R (R Z6830 u4 4) u68 68),Z2356,Z2356⟩,⟨(R u57 Z2917 57),(R (R Z7660 u104 104) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3176,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1033,Z4164,Z1033,Z1033⟩,⟨Z1817,(R (R Z5957 u4 4) u68 68),Z1817,Z1817⟩,⟨Z2563,Z6979,Z2563,Z2563⟩⟩,⟨⟨(R u27 Z528 27),Z3412,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1219,Z4492,Z1219,Z1219⟩,⟨(R u37 Z1970 37),Z6366,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2680,Z7176,Z2680,Z2680⟩⟩,⟨⟨Z695,Z3619,Z695,Z695⟩,⟨(R u27 Z1403 27),Z4913,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2227,(R (R Z6762 u4 4) u68 68),Z2227,Z2227⟩,⟨Z2836,Z7424,Z2836,Z2836⟩⟩,⟨⟨(R u8 Z797 8),Z3799,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1571 27),Z5637,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2382,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2382,Z2382⟩,⟨(R u121 Z2944 121),Z7701,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3211,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z4232,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5986 u4 4) u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2591,(R Z7011 u104 104),Z2591,Z2591⟩⟩,⟨⟨Z588,Z3456,Z588,Z588⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4560,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z6604 u104 104) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2696,(R Z7231 u108 108),Z2696,Z2696⟩⟩,⟨⟨Z713,Z3666,Z713,Z713⟩,⟨Z1476,Z5143,Z1476,Z1476⟩,⟨Z2248,(R (R Z6782 u4 4) u68 68),Z2248,Z2248⟩,⟨Z2860,(R Z7468 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z833 1),Z3833,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u64 Z1622 64),Z5745,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2430,(R (R (R Z6866 u4 4) u68 68) u108 108),Z2430,Z2430⟩,⟨(R u121 Z2976 121),Z7759,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3072,(R Z7804 u104 104),(R u1 Z18 1)⟩,⟨Z933,Z3891,Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5782,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u64 Z2451 64),Z6906,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R u65 Z437 65),(R u64 Z3277 64),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1167,Z4380,Z1167,Z1167⟩,⟨(R u101 Z1896 101),(R (R Z6020 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2646,(R Z7060 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R Z665 u69 69),Z3536,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1358,Z4636,Z1358,Z1358⟩,⟨Z2160,(R (R Z6731 u4 4) u68 68),Z2160,Z2160⟩,⟨Z2770,(R Z7272 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z755,Z3724,Z755,Z755⟩,⟨Z1527,Z5191,Z1527,Z1527⟩,⟨Z2325,(R (R Z6804 u4 4) u68 68),Z2325,Z2325⟩,⟨Z2886,(R Z7550 u108 108),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3142 121),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z4116,Z985,Z985⟩,⟨Z1763,Z5854,Z1763,Z1763⟩,⟨Z2541,Z6934,Z2541,Z2541⟩⟩,⟨⟨Z499,Z3331,Z499,Z499⟩,⟨(R u85 Z1188 85),Z4444,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1937 101),Z6194,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2663,Z7133,Z2663,Z2663⟩⟩,⟨⟨Z682,Z3589,Z682,Z682⟩,⟨(R u91 Z1391 91),Z4700,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2194,(R (R Z6749 u4 4) u68 68),Z2194,Z2194⟩,⟨Z2808,Z7356,Z2808,Z2808⟩⟩,⟨⟨(R u8 Z782 8),Z3757,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1545,Z5405,Z1545,Z1545⟩,⟨Z2366,(R (R Z6834 u4 4) u68 68),Z2366,Z2366⟩,⟨(R u121 Z2930 121),(R Z7665 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3193,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1039 u68 68),Z4180,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1821,(R (R Z5962 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2573,Z6988,Z2573,Z2573⟩⟩,⟨⟨(R u91 Z546 91),Z3420,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u86 Z1229 86),Z4512,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u37 Z1974 37),Z6493,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2684,(R Z7180 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z701,Z3635,Z701,Z701⟩,⟨(R u91 Z1423 91),Z5008,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2232,(R (R Z6768 u4 4) u68 68),Z2232,Z2232⟩,⟨Z2841,Z7432,Z2841,Z2841⟩⟩,⟨⟨Z809,Z3814,Z809,Z809⟩,⟨(R u91 Z1585 91),Z5704,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2401,(R (R Z6852 u4 4) u68 68),Z2401,Z2401⟩,⟨(R u57 Z2948 57),(R Z7733 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z3259 u128 128),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z4252,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u37 Z1874 37),(R (R Z5992 u4 4) u68 68),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2598,(R Z7017 u108 108),Z2598,Z2598⟩⟩,⟨⟨Z592,Z3464,Z592,Z592⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4576,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2102 121),(R (R Z6713 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2700,Z7244,Z2700,Z2700⟩⟩,⟨⟨Z718,Z3690,Z718,Z718⟩,⟨(R u85 Z1493 85),Z5148,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z2284 37),(R (R (R Z6786 u4 4) u68 68) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u64 Z2864 64),Z7483,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3854,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1640,Z5750,Z1640,Z1640⟩,⟨Z2434,(R (R Z6871 u4 4) u68 68),Z2434,Z2434⟩,⟨(R u121 Z2980 121),(R Z7771 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u27 Z3012 27) 57),(R Z7780 u108 108),(R u1 Z5 1)⟩,⟨Z898,Z3863,Z898,Z898⟩,⟨(R Z1655 u128 128),Z5766,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2439,(R (R Z6878 u4 4) u68 68),Z2439,Z2439⟩⟩,⟨⟨(R u8 Z363 8),(R u64 Z3266 64),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u86 Z1135 86),Z4280,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 Z1881 37),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2619,Z7028,Z2619,Z2619⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3488,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1329,Z4588,Z1329,Z1329⟩,⟨Z2121,(R (R Z6719 u4 4) u68 68),Z2121,Z2121⟩,⟨(R u101 Z2734 101),Z7252,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z727,Z3706,Z727,Z727⟩,⟨Z1504,Z5156,Z1504,Z1504⟩,⟨(R u37 Z2294 37),(R (R Z6791 u4 4) u68 68),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2869,Z7512,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3102 u108 108),(R Z7815 u104 104),(R u65 Z25 65)⟩,⟨(R u27 Z954 27),Z4068,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),Z6913,(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩⟩,⟨⟨Z459,(R u64 Z3282 64),Z459,Z459⟩,⟨Z1173,Z4400,Z1173,Z1173⟩,⟨(R u37 Z1906 37),Z6046,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2651,(R Z7075 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z671,Z3564,Z671,Z671⟩,⟨(R u91 Z1378 91),Z4656,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2165 u108 108),(R (R Z6737 u4 4) u68 68),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z2778 u22 22),Z7297,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z768,Z3742,Z768,Z768⟩,⟨(R u86 Z1534 86),Z5309,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2348,(R (R (R Z6822 u4 4) u68 68) u108 108),Z2348,Z2348⟩,⟨(R Z2907 u128 128),(R Z7645 u108 108),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3158,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1013 u4 4),Z4140,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1787,Z5870,Z1787,Z1787⟩,⟨Z2551,Z6943,Z2551,Z2551⟩⟩,⟨⟨Z508,Z3373,Z508,Z508⟩,⟨Z1201,Z4464,Z1201,Z1201⟩,⟨(R Z1957 u104 104),Z6254,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2668,(R (R Z7145 u104 104) u108 108),Z2668,Z2668⟩⟩,⟨⟨Z687,Z3602,Z687,Z687⟩,⟨(R u27 Z1396 27),Z4719,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2219 u108 108),(R (R Z6755 u4 4) u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2824,(R Z7378 u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u8 Z788 8),Z3780,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u27 Z1558 27),Z5529,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2374,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2374,Z2374⟩,⟨(R u121 Z2935 121),Z7688,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨Z247,Z3204,Z247,Z247⟩,⟨(R u86 (R u85 Z1072 85) 86),Z4204,(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨Z1830,(R (R Z5971 u4 4) u68 68),Z1830,Z1830⟩,⟨Z2583,Z6998,Z2583,Z2583⟩⟩,⟨⟨(R u91 Z557 91),Z3437,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u86 Z1238 86),Z4532,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u101 Z1999 101),(R Z6544 u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2689,Z7192,Z2689,Z2689⟩⟩,⟨⟨Z706,Z3644,Z706,Z706⟩,⟨(R u91 Z1428 91),Z5066,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2237,(R (R Z6773 u4 4) u68 68),Z2237,Z2237⟩,⟨Z2853,Z7447,Z2853,Z2853⟩⟩,⟨⟨Z819,Z3821,Z819,Z819⟩,⟨(R u91 Z1597 91),Z5729,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2413,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2413,Z2413⟩,⟨(R u57 Z2953 57),(R Z7743 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u91 Z3038 91) 121),Z7789,(R u1 Z9 1)⟩,⟨(R Z906 u22 22),Z3873,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1659,Z5774,Z1659,Z1659⟩,⟨(R u64 Z2443 64),Z6890,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨(R u8 Z373 8),(R u64 Z3270 64),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u86 Z1139 86),Z4296,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u37 Z1888 37),(R (R Z6006 u4 4) u68 68),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2627,Z7042,Z2627,Z2627⟩⟩,⟨⟨Z621,Z3496,Z621,Z621⟩,⟨Z1350,Z4604,Z1350,Z1350⟩,⟨Z2135,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2135,Z2135⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7259,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z745,Z3713,Z745,Z745⟩,⟨Z1512,Z5175,Z1512,Z1512⟩,⟨(R u101 Z2310 101),(R (R Z6797 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u64 Z2873 64),Z7528,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3111 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z4084,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1751,Z5834,Z1751,Z1751⟩,⟨(R (R (R Z2487 u104 104) u108 108) u128 128),Z6921,(R (R (R Z2487 u104 104) u108 108) u128 128),(R (R (R Z2487 u104 104) u108 108) u128 128)⟩⟩,⟨⟨Z478,(R u64 Z3288 64),Z478,Z478⟩,⟨(R u85 Z1178 85),Z4416,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1910 37),Z6064,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2655,Z7108,Z2655,Z2655⟩⟩,⟨⟨Z675,Z3570,Z675,Z675⟩,⟨(R u91 Z1383 91),Z4672,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2169 u108 108),(R (R (R Z6741 u4 4) u68 68) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u86 Z2792 86),Z7311,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z774,Z3747,Z774,Z774⟩,⟨Z1538,Z5376,Z1538,Z1538⟩,⟨Z2353,(R (R Z6826 u4 4) u68 68),Z2353,Z2353⟩,⟨(R (R Z2911 u104 104) u128 128),Z7650,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3172 64),Z88,Z88⟩,⟨Z1022,Z4156,Z1022,Z1022⟩,⟨Z1812,(R (R Z5954 u4 4) u68 68),Z1812,Z1812⟩,⟨Z2558,Z6972,Z2558,Z2558⟩⟩,⟨⟨Z512,Z3380,Z512,Z512⟩,⟨(R u8 Z1209 8),Z4480,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1961 37),(R Z6318 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2676,(R Z7150 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z691,Z3615,Z691,Z691⟩,⟨(R u27 Z1400 27),Z4732,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2224,(R (R Z6759 u4 4) u68 68),Z2224,Z2224⟩,⟨Z2831,Z7401,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z794 8),Z3789,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1565 27),Z5604,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2379,(R (R Z6844 u4 4) u68 68),Z2379,Z2379⟩,⟨(R u121 Z2941 121),(R Z7697 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z3208 u128 128),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z4220,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5982 u4 4) u68 68),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2588,Z7006,Z2588,Z2588⟩⟩,⟨⟨Z581,Z3445,Z581,Z581⟩,⟨(R Z1252 u72 72),Z4548,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u8 Z2030 8),(R Z6570 u104 104),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2693,(R Z7207 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z710,Z3661,Z710,Z710⟩,⟨(R Z1468 u21 21),Z5126,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2243,(R (R Z6777 u4 4) u68 68),Z2243,Z2243⟩,⟨Z2857,(R Z7462 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R Z827 u72 72),Z3825,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u64 Z1616 64),Z5736,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2421,(R (R (R Z6863 u4 4) u68 68) u108 108),Z2421,Z2421⟩,⟨(R u121 Z2973 121),(R Z7751 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3064 64),(R (R Z7800 u104 104) u108 108),(R u1 Z15 1)⟩,⟨(R u86 Z920 86),Z3881,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5778,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2448,Z6898,Z2448,Z2448⟩⟩,⟨⟨(R u1 Z424 1),(R u64 Z3274 64),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1148,Z4312,Z1148,Z1148⟩,⟨(R u101 Z1892 101),(R (R Z6014 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2641,Z7056,Z2641,Z2641⟩⟩,⟨⟨Z644,Z3512,Z644,Z644⟩,⟨Z1355,Z4620,Z1355,Z1355⟩,⟨Z2143,(R (R Z6727 u4 4) u68 68),Z2143,Z2143⟩,⟨Z2754,(R Z7267 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z751,Z3719,Z751,Z751⟩,⟨(R Z1521 u22 22),Z5187,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u101 Z2317 101),(R (R Z6801 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u64 Z2877 64),(R Z7542 u104 104),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z3136 121),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z979 91),Z4100,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1760,Z5850,Z1760,Z1760⟩,⟨(R u121 Z2525 121),Z6926,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z488,Z3321,Z488,Z488⟩,⟨Z1183,Z4432,Z1183,Z1183⟩,⟨(R u37 Z1914 37),Z6084,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2660,Z7122,Z2660,Z2660⟩⟩,⟨⟨Z679,Z3577,Z679,Z679⟩,⟨(R u91 Z1388 91),Z4688,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2177,(R (R Z6745 u4 4) u68 68),Z2177,Z2177⟩,⟨Z2800,Z7343,Z2800,Z2800⟩⟩,⟨⟨Z778,Z3753,Z778,Z778⟩,⟨Z1542,Z5381,Z1542,Z1542⟩,⟨Z2358,(R (R (R Z6831 u4 4) u68 68) u104 104),Z2358,Z2358⟩,⟨(R u57 Z2926 57),(R Z7661 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3178,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1036 u68 68),Z4168,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1818,(R (R Z5958 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2565,Z6982,Z2565,Z2565⟩⟩,⟨⟨(R u27 Z531 27),Z3413,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1220 8),Z4500,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1971 37),Z6454,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2681,Z7177,Z2681,Z2681⟩⟩,⟨⟨Z698,Z3620,Z698,Z698⟩,⟨(R u27 Z1404 27),Z4980,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2229,(R (R Z6764 u4 4) u68 68),Z2229,Z2229⟩,⟨Z2837,(R Z7426 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z800,Z3810,Z800,Z800⟩,⟨(R u27 Z1572 27),Z5649,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2388,(R (R (R Z6849 u4 4) u68 68) u108 108),Z2388,Z2388⟩,⟨(R u121 Z2945 121),Z7702,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R u64 Z3219 64),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z4240,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z5987 u4 4) u68 68),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2592,(R Z7013 u104 104),Z2592,Z2592⟩⟩,⟨⟨(R Z589 u4 4),Z3460,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4564,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2070 57),(R Z6618 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2697,Z7232,Z2697,Z2697⟩⟩,⟨⟨Z715,Z3668,Z715,Z715⟩,⟨(R u85 Z1481 85),Z5144,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2276,(R (R Z6783 u4 4) u68 68),Z2276,Z2276⟩,⟨(R u64 Z2861 64),(R Z7469 u108 108),(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨(R u65 Z859 65),Z3835,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u64 Z1626 64),Z5747,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2431,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2431,Z2431⟩,⟨(R u121 Z2977 121),Z7763,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3076,(R Z7806 u104 104),(R u65 Z19 65)⟩,⟨Z936,Z3930,Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5783,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u64 Z2452 64),Z6907,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z441 65),(R u64 Z3278 64),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1168,Z4384,Z1168,Z1168⟩,⟨(R u101 Z1898 101),(R (R Z6022 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2647,(R Z7061 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R Z666 u69 69),Z3539,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1364 27),Z4640,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2161,(R (R Z6732 u4 4) u68 68),Z2161,Z2161⟩,⟨Z2774,Z7278,Z2774,Z2774⟩⟩,⟨⟨Z758,Z3726,Z758,Z758⟩,⟨(R u86 Z1528 86),Z5192,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2329,(R (R Z6818 u4 4) u68 68),Z2329,Z2329⟩,⟨Z2889,Z7633,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z3143 121),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z4120,Z989,Z989⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨Z2542,Z6935,Z2542,Z2542⟩⟩,⟨⟨Z501,Z3337,Z501,Z501⟩,⟨(R u85 Z1190 85),Z4448,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1938 101),Z6196,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2664,Z7134,Z2664,Z2664⟩⟩,⟨⟨Z683,Z3591,Z683,Z683⟩,⟨(R u91 Z1392 91),Z4704,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2195,(R (R Z6750 u4 4) u68 68),Z2195,Z2195⟩,⟨Z2811,Z7358,Z2811,Z2811⟩⟩,⟨⟨Z783,Z3763,Z783,Z783⟩,⟨(R u86 Z1546 86),Z5408,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2367,(R (R Z6835 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u121 Z2931 121),(R Z7667 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3194,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1040 u68 68),Z4184,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1823,(R (R Z5966 u4 4) u68 68),Z1823,Z1823⟩,⟨Z2577,Z6990,Z2577,Z2577⟩⟩,⟨⟨(R u91 Z548 91),Z3428,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u86 Z1231 86),Z4516,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u101 Z1995 101),Z6495,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2685,(R Z7181 u108 108),Z2685,Z2685⟩⟩,⟨⟨Z702,Z3637,Z702,Z702⟩,⟨(R u91 Z1424 91),Z5010,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2233,(R (R Z6769 u4 4) u68 68),Z2233,Z2233⟩,⟨Z2845,Z7434,Z2845,Z2845⟩⟩,⟨⟨Z810,Z3816,Z810,Z810⟩,⟨(R u91 Z1586 91),Z5711,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2403,(R (R Z6853 u4 4) u68 68),Z2403,Z2403⟩,⟨(R u57 Z2949 57),(R Z7734 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z3260 u128 128),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z4260,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u37 Z1875 37),(R (R Z5993 u4 4) u68 68),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2600,Z7022,Z2600,Z2600⟩⟩,⟨⟨Z603,Z3465,Z603,Z603⟩,⟨Z1307,Z4580,Z1307,Z1307⟩,⟨(R u121 Z2106 121),(R (R Z6714 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u37 Z2703 37),Z7248,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z721,Z3691,Z721,Z721⟩,⟨Z1496,Z5149,Z1496,Z1496⟩,⟨(R u37 Z2285 37),(R (R Z6787 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2865,Z7486,Z2865,Z2865⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3858,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1646,Z5751,Z1646,Z1646⟩,⟨Z2435,(R (R Z6872 u4 4) u68 68),Z2435,Z2435⟩,⟨(R u121 Z2981 121),(R Z7773 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 (R u27 Z3014 27) 57),Z7782,(R u1 Z6 1)⟩,⟨Z903,Z3864,Z903,Z903⟩,⟨(R Z1656 u128 128),Z5767,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2440,(R (R Z6879 u4 4) u68 68),Z2440,Z2440⟩⟩,⟨⟨(R u8 Z367 8),(R u64 Z3267 64),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u86 Z1136 86),Z4284,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 Z1882 37),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2621,Z7032,Z2621,Z2621⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3489,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1330,Z4592,Z1330,Z1330⟩,⟨Z2128,(R (R Z6720 u4 4) u68 68),Z2128,Z2128⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7253,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z728,Z3707,Z728,Z728⟩,⟨Z1506,Z5165,Z1506,Z1506⟩,⟨Z2299,(R (R Z6794 u4 4) u68 68),Z2299,Z2299⟩,⟨(R u64 Z2870 64),(R Z7523 u104 104),(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3103 u108 108) u128 128),(R Z7818 u108 108),(R u65 Z26 65)⟩,⟨(R u27 Z956 27),Z4072,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1735,Z5813,Z1735,Z1735⟩,⟨(R (R Z2483 u104 104) u108 108),Z6914,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z471,(R u64 Z3283 64),Z471,Z471⟩,⟨(R Z1174 u21 21),Z4404,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1907 37),Z6056,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2652,Z7083,Z2652,Z2652⟩⟩,⟨⟨Z672,Z3566,Z672,Z672⟩,⟨(R u91 Z1379 91),Z4660,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2166 u108 108),(R (R Z6738 u4 4) u68 68),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2779 u22 22),(R Z7299 u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z770,Z3743,Z770,Z770⟩,⟨(R u86 Z1535 86),Z5342,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2350,(R (R Z6823 u4 4) u68 68),Z2350,Z2350⟩,⟨(R Z2908 u104 104),Z7646,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3160 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1014 u4 4),Z4144,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1788,Z5871,Z1788,Z1788⟩,⟨Z2553,Z6948,Z2553,Z2553⟩⟩,⟨⟨Z509,Z3375,Z509,Z509⟩,⟨Z1206,Z4468,Z1206,Z1206⟩,⟨Z1958,Z6256,Z1958,Z1958⟩,⟨Z2670,(R Z7146 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z688,Z3603,Z688,Z688⟩,⟨(R u27 Z1397 27),Z4720,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2220 u108 108),(R (R (R Z6756 u4 4) u68 68) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2827,Z7383,Z2827,Z2827⟩⟩,⟨⟨Z789,Z3783,Z789,Z789⟩,⟨(R u27 Z1559 27),Z5550,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2376,(R (R (R Z6841 u4 4) u68 68) u108 108),Z2376,Z2376⟩,⟨(R u121 Z2938 121),(R Z7690 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z3205 u128 128),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u85 Z1079 85),Z4208,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1832,(R (R Z5972 u4 4) u68 68),Z1832,Z1832⟩,⟨Z2584,(R Z7001 u104 104),Z2584,Z2584⟩⟩,⟨⟨Z560,Z3439,Z560,Z560⟩,⟨(R u86 Z1240 86),Z4536,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u101 Z2000 101),Z6554,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2690,(R Z7194 u104 104),Z2690,Z2690⟩⟩,⟨⟨Z707,Z3645,Z707,Z707⟩,⟨(R u91 Z1429 91),Z5072,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2238,(R (R Z6774 u4 4) u68 68),Z2238,Z2238⟩,⟨Z2854,Z7449,Z2854,Z2854⟩⟩,⟨⟨Z822,Z3822,Z822,Z822⟩,⟨(R u91 Z1598 91),Z5730,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2414,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2414,Z2414⟩,⟨(R u57 Z2954 57),(R Z7744 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 (R u91 Z3040 91) 121),Z7791,(R u1 Z10 1)⟩,⟨(R Z908 u22 22),Z3875,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5775,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2444,Z6891,Z2444,Z2444⟩⟩,⟨⟨Z406,(R u64 Z3271 64),Z406,Z406⟩,⟨(R u86 Z1140 86),Z4300,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z1889 101),(R (R Z6008 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2630,Z7043,Z2630,Z2630⟩⟩,⟨⟨Z640,Z3508,Z640,Z640⟩,⟨Z1352,Z4608,Z1352,Z1352⟩,⟨Z2138,(R (R (R Z6724 u4 4) u68 68) u108 108),Z2138,Z2138⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7260,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z747,Z3715,Z747,Z747⟩,⟨Z1513,Z5176,Z1513,Z1513⟩,⟨(R u101 Z2311 101),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u64 Z2874 64),(R (R Z7539 u104 104) u108 108),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3112 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),Z4088,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1752,Z5847,Z1752,Z1752⟩,⟨(R u57 Z2490 57),Z6922,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z480,(R u64 Z3289 64),Z480,Z480⟩,⟨Z1180,Z4420,Z1180,Z1180⟩,⟨(R u37 Z1911 37),(R Z6070 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2656,Z7115,Z2656,Z2656⟩⟩,⟨⟨Z676,Z3572,Z676,Z676⟩,⟨(R u91 Z1384 91),Z4676,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2170,(R (R Z6742 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u86 Z2794 86),(R Z7312 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z775,Z3749,Z775,Z775⟩,⟨Z1539,Z5377,Z1539,Z1539⟩,⟨Z2354,(R (R Z6827 u4 4) u68 68),Z2354,Z2354⟩,⟨(R u57 Z2915 57),(R Z7652 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3173 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1028,Z4160,Z1028,Z1028⟩,⟨Z1813,(R (R Z5955 u4 4) u68 68),Z1813,Z1813⟩,⟨Z2559,(R Z6974 u104 104),Z2559,Z2559⟩⟩,⟨⟨(R u27 Z518 27),Z3382,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1211 8),Z4484,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1962 37),(R Z6320 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2678,(R Z7153 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z692,Z3616,Z692,Z692⟩,⟨(R u27 Z1401 27),Z4910,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2225,(R (R Z6760 u4 4) u68 68),Z2225,Z2225⟩,⟨Z2833,Z7407,Z2833,Z2833⟩⟩,⟨⟨(R u8 Z795 8),Z3792,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1566 27),Z5607,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2380,(R (R Z6845 u4 4) u68 68),Z2380,Z2380⟩,⟨(R u121 Z2942 121),Z7699,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z326,Z3209,Z326,Z326⟩,⟨(R u86 (R u85 Z1124 85) 86),Z4224,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z5984 u4 4) u68 68),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2589,(R (R Z7009 u104 104) u108 108),Z2589,Z2589⟩⟩,⟨⟨(R Z586 u4 4),Z3446,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4552,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u8 Z2031 8),Z6594,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2694,Z7209,Z2694,Z2694⟩⟩,⟨⟨Z711,Z3663,Z711,Z711⟩,⟨(R Z1469 u21 21),Z5139,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2244,(R (R Z6779 u4 4) u68 68),Z2244,Z2244⟩,⟨Z2858,(R Z7463 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R Z829 u72 72),Z3828,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,Z5737,Z1620,Z1620⟩,⟨Z2427,(R (R (R Z6864 u4 4) u68 68) u108 108),Z2427,Z2427⟩,⟨(R u121 Z2974 121),Z7755,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3066,(R (R Z7801 u104 104) u108 108),(R u1 Z16 1)⟩,⟨(R u86 Z922 86),Z3888,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5779,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u64 Z2449 64),Z6901,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z429,(R u64 Z3275 64),Z429,Z429⟩,⟨Z1154,Z4372,Z1154,Z1154⟩,⟨(R u101 Z1894 101),(R (R Z6016 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2642,Z7057,Z2642,Z2642⟩⟩,⟨⟨Z647,Z3514,Z647,Z647⟩,⟨Z1356,Z4624,Z1356,Z1356⟩,⟨Z2148,(R (R Z6728 u4 4) u68 68),Z2148,Z2148⟩,⟨Z2758,(R Z7269 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z752,Z3721,Z752,Z752⟩,⟨(R Z1524 u22 22),Z5189,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u101 Z2320 101),(R (R Z6802 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u64 Z2879 64),(R Z7543 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z3137 121),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z4108,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,Z5851,Z1761,Z1761⟩,⟨(R u121 Z2529 121),Z6927,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z497,Z3326,Z497,Z497⟩,⟨Z1184,Z4436,Z1184,Z1184⟩,⟨(R u37 Z1915 37),(R Z6138 u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2661,(R Z7129 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z680,Z3578,Z680,Z680⟩,⟨(R u91 Z1389 91),Z4692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2181,(R (R Z6746 u4 4) u68 68),Z2181,Z2181⟩,⟨Z2806,Z7347,Z2806,Z2806⟩⟩,⟨⟨(R u8 Z779 8),Z3754,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u86 Z1543 86),Z5403,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2361,(R (R (R Z6832 u4 4) u68 68) u108 108),Z2361,Z2361⟩,⟨(R u57 Z2928 57),(R Z7662 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3183,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,Z4175,Z1037,Z1037⟩,⟨Z1819,(R (R Z5959 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2570,Z6983,Z2570,Z2570⟩⟩,⟨⟨Z534,Z3415,Z534,Z534⟩,⟨(R u8 Z1221 8),Z4504,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1972 37),(R Z6462 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2682,Z7178,Z2682,Z2682⟩⟩,⟨⟨Z699,Z3632,Z699,Z699⟩,⟨(R u91 Z1421 91),Z4981,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2230,(R (R Z6765 u4 4) u68 68),Z2230,Z2230⟩,⟨Z2839,Z7428,Z2839,Z2839⟩⟩,⟨⟨Z806,Z3811,Z806,Z806⟩,⟨(R u91 Z1580 91),Z5659,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2389,(R (R Z6850 u4 4) u68 68),Z2389,Z2389⟩,⟨Z2946,Z7703,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3251,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z4244,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z5988 u4 4) u68 68),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2593,(R Z7014 u104 104),Z2593,Z2593⟩⟩,⟨⟨(R Z590 u4 4),Z3462,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4568,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2086,(R Z6622 u104 104),Z2086,Z2086⟩,⟨Z2698,Z7238,Z2698,Z2698⟩⟩,⟨⟨Z716,Z3670,Z716,Z716⟩,⟨Z1483,Z5145,Z1483,Z1483⟩,⟨(R u37 Z2278 37),(R (R Z6784 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2862,Z7474,Z2862,Z2862⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3840,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1627,Z5748,Z1627,Z1627⟩,⟨Z2432,(R (R Z6869 u4 4) u68 68),Z2432,Z2432⟩,⟨(R u121 Z2978 121),Z7766,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3099 u108 108) u128 128),(R Z7809 u104 104),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4052,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,Z5784,Z1712,Z1712⟩,⟨Z2453,(R Z6909 u104 104),Z2453,Z2453⟩⟩,⟨⟨(R u65 Z443 65),(R u64 Z3279 64),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1169 u21 21),Z4388,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1899 101),Z6038,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2648,Z7062,Z2648,Z2648⟩⟩,⟨⟨(R Z668 u69 69),Z3540,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1365 27),Z4644,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2162,(R (R Z6733 u4 4) u68 68),Z2162,Z2162⟩,⟨(R Z2775 u22 22),Z7279,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z759,Z3727,Z759,Z759⟩,⟨Z1529,Z5266,Z1529,Z1529⟩,⟨Z2341,(R (R Z6819 u4 4) u68 68),Z2341,Z2341⟩,⟨Z2892,Z7640,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z3144 121),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1002,Z4124,Z1002,Z1002⟩,⟨Z1773,Z5863,Z1773,Z1773⟩,⟨Z2544,Z6936,Z2544,Z2544⟩⟩,⟨⟨Z504,Z3339,Z504,Z504⟩,⟨Z1193,Z4452,Z1193,Z1193⟩,⟨(R u101 Z1939 101),Z6210,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2665,(R Z7137 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z684,Z3593,Z684,Z684⟩,⟨(R u91 Z1393 91),Z4708,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2207,(R (R Z6752 u4 4) u68 68),Z2207,Z2207⟩,⟨Z2813,Z7365,Z2813,Z2813⟩⟩,⟨⟨Z784,Z3767,Z784,Z784⟩,⟨Z1549,Z5409,Z1549,Z1549⟩,⟨Z2368,(R (R Z6836 u4 4) u68 68),Z2368,Z2368⟩,⟨(R u121 Z2932 121),Z7682,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3201,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1041 u68 68),Z4188,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1824,(R (R Z5968 u4 4) u68 68),Z1824,Z1824⟩,⟨Z2579,(R Z6993 u104 104),Z2579,Z2579⟩⟩,⟨⟨(R u91 Z550 91),Z3432,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,Z4520,Z1232,Z1232⟩,⟨(R u101 Z1996 101),Z6512,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2686,Z7182,Z2686,Z2686⟩⟩,⟨⟨Z703,Z3639,Z703,Z703⟩,⟨(R u91 Z1425 91),Z5020,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2234,(R (R Z6770 u4 4) u68 68),Z2234,Z2234⟩,⟨Z2847,Z7435,Z2847,Z2847⟩⟩,⟨⟨Z813,Z3817,Z813,Z813⟩,⟨(R u91 Z1591 91),Z5713,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2404,(R (R Z6854 u4 4) u68 68),Z2404,Z2404⟩,⟨(R u57 Z2950 57),Z7737,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),(R Z3262 u128 128),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u86 Z1132 86),Z4264,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u37 Z1876 37),(R (R Z5994 u4 4) u68 68),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2615,Z7023,Z2615,Z2615⟩⟩,⟨⟨(R Z612 u68 68),Z3470,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1321,Z4584,Z1321,Z1321⟩,⟨(R u121 Z2109 121),(R (R Z6715 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u37 Z2714 37),(R Z7249 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z723,Z3692,Z723,Z723⟩,⟨Z1500,Z5150,Z1500,Z1500⟩,⟨(R u37 Z2287 37),(R (R Z6788 u4 4) u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2866,Z7502,Z2866,Z2866⟩⟩,⟨⟨Z883,Z3859,Z883,Z883⟩,⟨Z1649,Z5752,Z1649,Z1649⟩,⟨Z2436,(R (R Z6874 u4 4) u68 68),Z2436,Z2436⟩,⟨(R u121 Z2982 121),(R Z7774 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36646 ok36646)
