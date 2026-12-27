import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s36301 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227925) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 7822239241346715402292) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 1022425977131155478) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563297027211302) (lf 8560036935707285307424) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13892837519) (lf 3293509) (lf 13892837519) (lf 13892837519)) (node (lf 1369155862660481040) (lf 8412670162993851039802) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1712209) (lf 1022431476434206768) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 7969885257028256448574) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707979) (lf 3260777) (lf 50031738707979) (lf 50031738707979)) (node (lf 32439015923739) (lf 8855401042256591503444) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232775720983) (lf 7010501415318493364236) (lf 52232775720983) (lf 52232775720983)) (lf 2023603)) (node (node (lf 52231030431767) (lf 94568603549726) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564833) (lf 9372081023002843512934) (lf 1564833) (lf 1564833)) (node (lf 1567320846287667276) (lf 7969786154746709934100) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 1007707))) (node (node (node (lf 1597603) (lf 3211553) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 8412670159695316156468) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 1022435873004388378) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404901) (lf 7010555471708161441828) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10134659219) (lf 3490127) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 9372062984415078187066) (lf 12148170899) (lf 12148170899)) (node (lf 5839151171) (lf 999902478013808700) (lf 5839151171) (lf 5839151171)) (lf 8523735143)) (node (node (lf 102815008776331) (lf 3506547) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860077) (lf 9150666041026793046100) (lf 68723570860077) (lf 68723570860077)) (node (lf 122609976533143) (lf 6493920524759159963662) (lf 122609976533143) (lf 122609976533143)) (lf 7852564565)) (node (node (lf 122606218043535) (lf 8412670147600688250910) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042021443) (lf 1022424876948422668) (lf 55531042021443) (lf 55531042021443)) (node (lf 52232909873183) (lf 6493947550754970746902) (lf 52232909873183) (lf 52232909873183)) (lf 1139548161054572732))) (node (node (node (lf 9740061028098951397380) (lf 3457325) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 90673421238059478307651620) (lf 7527109351664846848054) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 1022438072430329888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 7010609521500759752752) (lf 909411) (lf 909411))) (node (node (lf 10182981059645083369476) (lf 3178841) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170917) (lf 126457528238156) (lf 12148170917) (lf 12148170917)) (node (lf 48933972369429) (lf 1022438074846249028) (lf 48933972369429) (lf 48933972369429)) (lf 7584161873)) (node (node (lf 12684894349) (lf 3539325) (lf 12684894349) (lf 12684894349)) (node (lf 12685058221) (lf 131956025983066) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 7010483402019495477262) (lf 14564384981) (lf 14564384981)) (lf 8121147479)) (node (node (lf 2617548835) (lf 9371756731943835041836) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1022421578547707918) (lf 1630279) (lf 1630279)) (node (lf 140202699514015) (lf 7969786155846221561878) (lf 140202699514015) (lf 140202699514015)) (lf 8389599345))) (node (node (node (lf 7453250302387237781643) (lf 3473723) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819243175) (lf 131953610063926) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644899552838074382) (lf 1022413883576811558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 7969849227131725791292) (lf 1958059) (lf 1958059))) (node (node (lf 100066162565266) (lf 3514795) (lf 100066162565266) (lf 100066162565266)) (node (lf 12282388647) (lf 8855392031758801862734) (lf 12282388647) (lf 12282388647)) (node (lf 121510599237829) (lf 1022439175700070488) (lf 121510599237829) (lf 121510599237829)) (lf 1007735)) (node (node (lf 34636831121435) (lf 1035940071326973957) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819292319) (lf 136355548954736) (lf 12819292319) (lf 12819292319)) (node (lf 122610379350227) (lf 8191345238716696985614) (lf 122610379350227) (lf 122610379350227)) (lf 16577781943)) (node (node (lf 99517413499043) (lf 116559775957036) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712327) (lf 1022421578950361108) (lf 1712327) (lf 1712327)) (node (lf 57731139018789) (lf 8191291199919214952470) (lf 57731139018789) (lf 57731139018789)) (lf 3293449)))) (node (node (node (node (lf 155655) (lf 3162391) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 7527109350565335220276) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 1022438071759241238) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394278) (lf 8560081971703559094304) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473615) (lf 3227975) (lf 3288473615) (lf 3288473615)) (node (lf 1974449) (lf 119859250413626) (lf 1974449) (lf 1974449)) (node (lf 1513254010252525584) (lf 1044959919931719728) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16175177901) (lf 8117540274411494113342) (lf 16175177901) (lf 16175177901))) (node (node (lf 10404369013426501148682) (lf 3391851) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 94905178115550791936065562) (lf 125358553464916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232641372183) (lf 8117360102938608271372) (lf 52232641372183) (lf 52232641372183)) (lf 1859795)) (node (node (lf 88521357615255) (lf 100066161770526) (lf 88521357615255) (lf 88521357615255)) (node (lf 1450145) (lf 138001326563388) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 7969840197942238478356) (lf 14832853197) (lf 14832853197)) (lf 2056411))) (node (node (node (lf 303109) (lf 3359011) (lf 303109) (lf 303109)) (node (lf 1532075) (lf 125356405981236) (lf 1532075) (lf 1532075)) (node (lf 100344827939109294114897932) (lf 1044959918455324698) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 7231970443788607258660) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403111059) (lf 3260753) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 9371873843126332932172) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1044959920737026108) (lf 14430150867) (lf 14430150867)) (lf 17114734831)) (node (node (lf 10805797005) (lf 3408249) (lf 10805797005) (lf 10805797005)) (node (lf 12685107373) (lf 119861129461846) (lf 12685107373) (lf 12685107373)) (node (lf 8191327264458147414166) (lf 5903633721598635327502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712114405)) (node (node (lf 8191075032088930599054) (lf 125354929586206) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940565910645915652) (lf 1022438071088152588) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69825364418591) (lf 6125039690877872898070) (lf 69825364418591) (lf 69825364418591)) (lf 8523800639))) (node (node (node (lf 2885787659) (lf 3309873) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511141) (lf 112162400469046) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 1022408385884373028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 8191201142220318539824) (lf 811083) (lf 811083))) (node (node (lf 117110136283283) (lf 3293529) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058197) (lf 139651667968076) (lf 12685058197) (lf 12685058197)) (node (lf 51133264076869) (lf 1022435875957178438) (lf 51133264076869) (lf 51133264076869)) (lf 111225344864161882050265136)) (node (node (lf 14832279693) (lf 3441023) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 8486529214475047567450) (lf 1564735) (lf 1564735)) (node (lf 136354006221012) (lf 8560009904213916385294) (lf 136354006221012) (lf 136354006221012)) (lf 8523800631)) (node (node (lf 12013838499) (lf 9371765739143089799212) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504384708614) (lf 1022435872199081998) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1144036915530023070) (lf 7969840199041750106134) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3195139))) (node (node (node (lf 9887797105876965343236) (lf 3277117) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819193999) (lf 8486529194683838267446) (lf 12819193999) (lf 12819193999)) (node (lf 131406606508239) (lf 1022424878693253158) (lf 131406606508239) (lf 131406606508239)) (node (lf 1663147) (lf 8117450201319434911804) (lf 1663147) (lf 1663147))) (node (node (lf 963870386419851410) (lf 3457381) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282290327) (lf 125358150811726) (lf 12282290327) (lf 12282290327)) (node (lf 121510330671253) (lf 1044959922884509788) (lf 121510330671253) (lf 121510330671253)) (lf 811091)) (node (node (lf 52229017165847) (lf 1144027563506122759) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325151) (lf 139654620758136) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 7231799298206673846292) (lf 122610245001371) (lf 122610245001371)) (lf 66528440295513)) (node (node (lf 98967590576290) (lf 119858310889516) (lf 98967590576290) (lf 98967590576290)) (node (lf 1777861) (lf 1022435872601735188) (lf 1777861) (lf 1777861)) (node (lf 134705812644005) (lf 8117288053041151606810) (lf 134705812644005) (lf 134705812644005)) (lf 3244301)))) (node (node (node (node (lf 286739) (lf 3293463) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 8855274923874838855732) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1022407285701640218) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 8191201133424225517600) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957261) (lf 3375437) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595533) (lf 891816086956720188) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980484301) (lf 8191291225207982391364) (lf 16980484301) (lf 16980484301))) (node (node (lf 14698143899) (lf 3539307) (lf 14698143899) (lf 14698143899)) (node (lf 9224227824150620029098) (lf 138552693194836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110882003) (lf 8117414146134136815628) (lf 122610110882003) (lf 122610110882003)) (lf 2007157)) (node (node (lf 122606352326807) (lf 112160789856286) (lf 122606352326807) (lf 122606352326807)) (node (lf 97322144410151951708749891) (lf 1022401787203895308) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16980353237) (lf 8117423157731438084116) (lf 16980353237) (lf 16980353237)) (lf 8389566557))) (node (node (node (lf 319495) (lf 3309861) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 846764697520144416) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016101) (lf 7231979450987862016036) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834789) (lf 9371900864724097204300) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698602707) (lf 972881979761164350) (lf 14698602707) (lf 14698602707)) (lf 16040911055)) (node (node (lf 12684845205) (lf 3187075) (lf 12684845205) (lf 12684845205)) (node (lf 12685107373) (lf 136353804124246) (lf 12685107373) (lf 12685107373)) (node (lf 9076798001593970114710) (lf 7305586271203111387150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980549845)) (node (node (lf 1318945) (lf 138549069316126) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1022398488803180558) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612375) (lf 7969714098252183502870) (lf 140202699612375) (lf 140202699612375)) (lf 1148555360443678942))) (node (node (node (lf 10403029131) (lf 3522869) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 9371873831031705026614) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 1022421580024102948) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 7674728336952530599984) (lf 1958125) (lf 1958125))) (node (node (lf 47832447049751) (lf 3440987) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 8855473095452583051340) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 972891875365814352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8892402629997261095088)) (node (node (lf 990879889287708812) (lf 3309953) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216672799) (lf 131956697071716) (lf 69823216672799) (lf 69823216672799)) (node (lf 51133398212635) (lf 8560081961807954444302) (lf 51133398212635) (lf 51133398212635)) (lf 17114800375)) (node (node (lf 1351717) (lf 9371783753541599313964) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 1022399588717477908) (lf 15503843527) (lf 15503843527)) (node (lf 811075) (lf 7305766419586253045782) (lf 811075) (lf 811075)) (lf 3326211))) (node (node (node (lf 13758734477) (lf 3350935) (lf 13758734477) (lf 13758734477)) (node (lf 1071953479747289230) (lf 8855355991966666555450) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609439662223) (lf 1022438072832983078) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389533805) (lf 8191246184813662093372) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214797333) (lf 3408231) (lf 2214797333) (lf 2214797333)) (node (lf 16711606453) (lf 139651802185806) (lf 16711606453) (lf 16711606453)) (node (lf 9002984002601856041108) (lf 6936615359831718608908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023669)) (node (node (lf 17044242358287) (lf 15435874309) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 9371981942711529554020) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 8559982885914686996500) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 16712130793)) (node (node (lf 125356406571173) (lf 136350985551916) (lf 125356406571173) (lf 125356406571173)) (node (lf 1908953) (lf 1022401787874983958) (lf 1908953) (lf 1908953)) (node (lf 8707908163813707907236) (lf 7969786158045244817434) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162383)))) (node (node (node (node (lf 1335435) (lf 3277083) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 113261777895476) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140421) (lf 1022420479841370138) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282160193960349040680) (lf 8191210140623480274976) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1204243) (lf 3359055) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 139650460008506) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 972880880249536572) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 8191345275000580702288) (lf 1957999) (lf 1957999))) (node (node (lf 14698111115) (lf 3359091) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 9150611997831264501844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441649815) (lf 8191237151226128269324) (lf 119311441649815) (lf 119311441649815)) (lf 8121131061)) (node (node (lf 122606218076311) (lf 9371873817837565493278) (lf 122606218076311) (lf 122606218076311)) (node (lf 13624729795) (lf 1022413881831981068) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938767) (lf 8560226080294565445652) (lf 52232909938767) (lf 52232909938767)) (lf 114852565098911132447113276))) (node (node (node (lf 204805) (lf 3309863) (lf 204805) (lf 204805)) (node (lf 33538393350181) (lf 9371972909123995729972) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960629957) (lf 1022425977802244128) (lf 130306960629957) (lf 130306960629957)) (node (lf 893027) (lf 8191291207615796346916) (lf 893027) (lf 893027))) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950764785700) (lf 119860458373196) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14698569875) (lf 1044959920871243838) (lf 14698569875) (lf 14698569875)) (lf 1958095)) (node (node (lf 14832607387) (lf 3416479) (lf 14832607387) (lf 14832607387)) (node (lf 16980091061) (lf 9298194958719975735382) (lf 16980091061) (lf 16980091061)) (node (lf 1549287205854937112) (lf 6493947546356924235790) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 16443416757)) (node (node (lf 158331889238032) (lf 9372026940224896368670) (lf 158331889238032) (lf 158331889238032)) (node (lf 15369609413) (lf 1022408384407977998) (lf 15369609413) (lf 15369609413)) (node (lf 140202699612319) (lf 7010501420816051503126) (lf 140202699612319) (lf 140202699612319)) (lf 9408965512754617893054))) (node (node (node (lf 11476787339) (lf 3522871) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 9298122883533751631926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 1022435873675477028) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941675) (lf 8560280138883256778800) (lf 1941675) (lf 1941675))) (node (node (lf 100615985488019) (lf 3195229) (lf 100615985488019) (lf 100615985488019)) (node (lf 65425170161703) (lf 9372026965513663807564) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510599237843) (lf 1044959922079203408) (lf 121510599237843) (lf 121510599237843)) (lf 974965)) (node (node (lf 990895282853150860) (lf 12482723845) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1564859) (lf 131956831289446) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357961242) (lf 8117423154432903200782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114783975)) (node (node (lf 55528894308389) (lf 9371864818334892130348) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 1022408384810631188) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 8560145016600784257046) (lf 1859779) (lf 1859779)) (lf 3178761))) (node (node (node (lf 81605370651179753903570950) (lf 3178821) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 8412643141396086767674) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1022420481317765168) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693645) (lf 8117540273311982485564) (lf 7315693645) (lf 7315693645))) (node (node (lf 50029859659795) (lf 3539303) (lf 50029859659795) (lf 50029859659795)) (node (lf 1531963) (lf 8043744303011894837332) (lf 1531963) (lf 1531963)) (node (lf 52232775721043) (lf 6493974566855176880140) (lf 52232775721043) (lf 52232775721043)) (lf 2007219)) (node (node (lf 52228882915343) (lf 17046683655) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 9150666050922397696102) (lf 17114325151) (lf 17114325151)) (node (lf 68725718605909) (lf 7231862348601457147924) (lf 68725718605909) (lf 68725718605909)) (lf 16712016089)) (node (node (lf 88859811120682653817520134) (lf 9372026947921477763116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 1022413882503069718) (lf 6107553867) (lf 6107553867)) (node (lf 65427989127207) (lf 7969849208440028119066) (lf 65427989127207) (lf 65427989127207)) (lf 3293455))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 100067638165556) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 936831192509579286) (lf 14698520779) (lf 14698520779)) (node (lf 135805324288167) (lf 7674638256163890004000) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 113260302033034) (lf 3342661) (lf 113260302033034) (lf 113260302033034)) (node (lf 1369155862660448272) (lf 8855392020763685584954) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62127843434573) (lf 1022435874480783408) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177957) (lf 7969930293024530235454) (lf 16175177957) (lf 16175177957))) (node (node (lf 10404224882845061103626) (lf 3309929) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124558541550665770) (lf 119860995244116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106488855) (lf 8191093036038052151308) (lf 48934106488855) (lf 48934106488855)) (lf 2056419)) (node (node (lf 52231030431759) (lf 6715425577628246376478) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819243169) (lf 9298276037806919712880) (lf 12819243169) (lf 12819243169)) (node (lf 121510733455565) (lf 8560081965106489327636) (lf 121510733455565) (lf 121510733455565)) (lf 1007675))) (node (node (node (lf 106663500726410) (lf 3244321) (lf 106663500726410) (lf 106663500726410)) (node (lf 12550774955) (lf 9298113875234985246772) (lf 12550774955) (lf 12550774955)) (node (lf 100344827885064449117683724) (lf 1022438072027676698) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835916005) (lf 7231916400593078714404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 9372080998813587701818) (lf 12550856883) (lf 12550856883)) (node (lf 5839151123) (lf 1022439173821022268) (lf 5839151123) (lf 5839151123)) (lf 7449927759)) (node (node (lf 120407194820747) (lf 3539315) (lf 120407194820747) (lf 120407194820747)) (node (lf 68723570810925) (lf 9298239993616737894484) (lf 68723570810925) (lf 68723570810925)) (node (lf 135804653068439) (lf 7231790287708884205582) (lf 135804653068439) (lf 135804653068439)) (lf 7852564533)) (node (node (lf 122608365592727) (lf 117658348077086) (lf 122608365592727) (lf 122608365592727)) (node (lf 55531042086981) (lf 1022425976460066828) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364451359) (lf 8117261029244364079126) (lf 69825364451359) (lf 69825364451359)) (lf 1139548160517701820))) (node (node (node (lf 1138699) (lf 3522861) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 7822257256844736544822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1022439171941974048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007727) (lf 7674692308155511570480) (lf 1007727) (lf 1007727))) (node (node (lf 10182981059645284720644) (lf 3211609) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12148170901) (lf 131955086458956) (lf 12148170901) (lf 12148170901)) (node (lf 51132995625029) (lf 1022439174357893188) (lf 51132995625029) (lf 51132995625029)) (lf 7584161841)) (node (node (lf 14832377997) (lf 3359103) (lf 14832377997) (lf 14832377997)) (node (lf 139100905971885) (lf 136354072559706) (lf 139100905971885) (lf 139100905971885)) (node (lf 136903762043093) (lf 7969714093854136991758) (lf 136903762043093) (lf 136903762043093)) (lf 8121147447)) (node (node (lf 87650737709102135901454371) (lf 7822239236948668891180) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630687948871) (lf 1022424877082640398) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915530088654) (lf 8560081966206000955414) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 211114689265784))) (node (node (node (lf 1155085) (lf 3506491) (lf 1155085) (lf 1155085)) (node (lf 11879637135) (lf 136351656640566) (lf 11879637135) (lf 11879637135)) (node (lf 114912858300559) (lf 846767996055027750) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859787) (lf 8117423179721670639676) (lf 1859787) (lf 1859787))) (node (node (lf 117658348609682) (lf 3375461) (lf 117658348609682) (lf 117658348609682)) (node (lf 12282388631) (lf 117661569302606) (lf 12282388631) (lf 12282388631)) (node (lf 121510599237781) (lf 1130525566756962392) (lf 121510599237781) (lf 121510599237781)) (lf 974947)) (node (node (lf 52229017165851) (lf 1144026463994478597) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325175) (lf 138554572243056) (lf 17114325175) (lf 17114325175)) (node (lf 122610379350171) (lf 5903633724897170210836) (lf 122610379350171) (lf 122610379350171)) (lf 16577650871)) (node (node (lf 125905692565667) (lf 9150539918246993887276) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777863) (lf 1022424877485293588) (lf 1777863) (lf 1777863)) (node (lf 107598678076773038304280644) (lf 8560226081394077073430) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326217)))) (node (node (node (node (lf 155659) (lf 3211543) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 7822257255745224917044) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 1022439171270885398) (lf 13893197963) (lf 13893197963)) (node (lf 8781695141208057757862) (lf 7010609512704666730528) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957263) (lf 3260743) (lf 5435957263) (lf 5435957263)) (node (lf 16174686381) (lf 9298140900131284402234) (lf 16174686381) (lf 16174686381)) (node (lf 1513271052884099088) (lf 855787289937690684) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980484325) (lf 8191327250706466537534) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671579283) (lf 3441003) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124557991190806554) (lf 126458065109076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038939215151174) (lf 8191147079233580695564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1859763)) (node (node (lf 88521357615247) (lf 8412535039611866890270) (lf 88521357615247) (lf 88521357615247)) (node (lf 104466222547104) (lf 1022395190134030348) (lf 104466222547104) (lf 104466222547104)) (node (lf 16980353243) (lf 8117414150532183326740) (lf 16980353243) (lf 16980353243)) (lf 2056379))) (node (node (node (lf 565253) (lf 3178789) (lf 565253) (lf 565253)) (node (lf 1400971) (lf 126455917625396) (lf 1400971) (lf 1400971)) (node (lf 121510062301387) (lf 1022407286104293408) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712016103) (lf 8117414159328276348964) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 3293521) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 7896161338824648720460) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1022424880303865918) (lf 14698586323) (lf 14698586323)) (lf 16175194319)) (node (node (lf 12684894363) (lf 3424633) (lf 12684894363) (lf 12684894363)) (node (lf 1548475) (lf 125358687682646) (lf 1548475) (lf 1548475)) (node (lf 9076798002144061571222) (lf 6493929531958414721038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712114389)) (node (node (lf 8191210140627843104918) (lf 126454441230366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565911115702276) (lf 1022439170599796748) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 69825364353055) (lf 6936696430122569564182) (lf 69825364353055) (lf 69825364353055)) (lf 8523735103))) (node (node (node (lf 1812062219) (lf 3375413) (lf 1812062219) (lf 1812062219)) (node (lf 97318390243469) (lf 8855355989767643299894) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1022413883442593828) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 8560136023695180660784) (lf 811051) (lf 811051))) (node (node (lf 14295670933) (lf 3342681) (lf 14295670933) (lf 14295670933)) (node (lf 12148056213) (lf 8486529206778466173004) (lf 12148056213) (lf 12148056213)) (node (lf 51133264076821) (lf 1022438074980466758) (lf 51133264076821) (lf 51133264076821)) (lf 132506789224625)) (node (node (lf 14832607381) (lf 3473791) (lf 14832607381) (lf 14832607381)) (node (lf 34638576148511) (lf 9371972930014716657754) (lf 34638576148511) (lf 34638576148511)) (node (lf 1794139) (lf 7674638246268285353998) (lf 1794139) (lf 1794139)) (lf 7986798679)) (node (node (lf 12013854883) (lf 7822257251347178405932) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854511622) (lf 1022438071222370318) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1144036915261587614) (lf 8117414151631694954518) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3227907))) (node (node (node (lf 9887797121270128132100) (lf 3309885) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819161231) (lf 9371981917422762115126) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945487) (lf 1022425978204897318) (lf 122609573945487) (lf 122609573945487)) (node (lf 9224444023323630321834) (lf 8191237177614407335996) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1677910037) (lf 3506533) (lf 1677910037) (lf 1677910037)) (node (lf 16577388695) (lf 131955220676686) (lf 16577388695) (lf 16577388695)) (node (lf 9003002018649834406084) (lf 1044959923018727518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 811059)) (node (node (lf 34636831121423) (lf 14227767303) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325111) (lf 139654889193596) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 7969669061156398088212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8121131097)) (node (node (lf 125355869642914) (lf 125355869110316) (lf 125355869642914) (lf 125355869642914)) (node (lf 1908933) (lf 1022438071625023508) (lf 1908933) (lf 1908933)) (node (lf 128108474179749) (lf 8191075029336124031002) (lf 128108474179749) (lf 128108474179749)) (lf 3260685)))) (node (node (node (node (lf 548883) (lf 3326231) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 9371783757939645825076) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688581) (lf 1022408385213284378) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500755045) (lf 8560136014899087638560) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3440973) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 131953878499386) (lf 3557187619) (lf 3557187619)) (node (lf 16174948559) (lf 1022425979681292348) (lf 16174948559) (lf 16174948559)) (node (lf 16980484269) (lf 8560226106682844512324) (lf 16980484269) (lf 16980484269))) (node (node (lf 12550627475) (lf 3285391) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 139652204838996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441748119) (lf 8191201122429109239820) (lf 119311441748119) (lf 119311441748119)) (lf 8389599349)) (node (node (lf 122606352326799) (lf 9298077834343338311710) (lf 122606352326799) (lf 122606352326799)) (node (lf 13356277955) (lf 1022405085738827788) (lf 13356277955) (lf 13356277955)) (node (lf 16980353229) (lf 8191210134026410508308) (lf 16980353229) (lf 16980353229)) (lf 8389566525))) (node (node (node (lf 581639) (lf 3162407) (lf 581639) (lf 581639)) (node (lf 33538124898341) (lf 139650057355316) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724033677) (lf 1022420480244023328) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712081641) (lf 8117423166527531106340) (lf 16712081641) (lf 16712081641))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 117661435084876) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134467) (lf 1022435875420307518) (lf 14430134467) (lf 14430134467)) (lf 1958119)) (node (node (lf 14832328853) (lf 3219847) (lf 14832328853) (lf 14832328853)) (node (lf 16980091067) (lf 138552827412566) (lf 16980091067) (lf 16980091067)) (node (lf 1777753) (lf 8117243010447808053262) (lf 1777753) (lf 1777753)) (lf 16980549813)) (node (node (lf 1297054836638023696) (lf 139648580960286) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125907840311491) (lf 1022399588314824718) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099679) (lf 8117288050842128351254) (lf 122610245099679) (lf 122610245099679)) (lf 1148555360443678910))) (node (node (node (lf 11476770955) (lf 3408183) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 116560447045686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61029271347279) (lf 1022424878559035428) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941731) (lf 8560172052492199690288) (lf 1941731) (lf 1941731))) (node (node (lf 84022336846697872777953286) (lf 3473755) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680295) (lf 9150621000632472748108) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 1022435876628267088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1085498367919390896)) (node (node (lf 990895282853200020) (lf 11543085061) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1432179320012849182) (lf 136354743648356) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 52232909840411) (lf 7674692289463813898254) (lf 52232909840411) (lf 52232909840411)) (lf 16712130791)) (node (node (lf 29140078338083) (lf 7822338316140471222316) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503909063) (lf 1022401787740766228) (lf 15503909063) (lf 15503909063)) (node (lf 811043) (lf 7969849206241004863510) (lf 811043) (lf 811043)) (lf 3416479))) (node (node (node (lf 112161729912970) (lf 3547567) (lf 112161729912970) (lf 112161729912970)) (node (lf 1071961176731369614) (lf 9298077849736501100602) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131406606491791) (lf 1022439172344627238) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194637) (lf 8117504244514963456060) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 3424615) (lf 5972893717) (lf 5972893717)) (node (lf 2039991) (lf 9371981930616901648462) (lf 2039991) (lf 2039991)) (node (lf 9003002017000365523092) (lf 8117206980551277395980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056437)) (node (node (lf 34636696870935) (lf 16643981317) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325179) (lf 9372026978707803340900) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 7231844334202947633172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16712130777)) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1022405086409916438) (lf 1663051) (lf 1663051)) (node (lf 9003056068993060733092) (lf 8560081968405024210970) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211535)))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 9371873829932193398836) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 1022424877887946778) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757368004648) (lf 7969876233336327274528) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1543675923) (lf 3408207) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8486529196882861523002) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1022435875286089788) (lf 5839167571) (lf 5839167571)) (node (lf 7584211047) (lf 8560280156475442823248) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698373275) (lf 3391859) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 9298185950421209350228) (lf 1548349) (lf 1548349)) (node (lf 135804250415255) (lf 8191291194421656813580) (lf 135804250415255) (lf 135804250415255)) (lf 8389566565)) (node (node (lf 122606218076303) (lf 7896161313535881281566) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161600707) (lf 846753702403866636) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451415) (lf 8560262109091584475156) (lf 69825364451415) (lf 69825364451415)) (lf 139104664527069))) (node (node (node (lf 204817) (lf 3326247) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 9372026952319524274228) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1022431475360464928) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007725) (lf 8560226089090658467876) (lf 1007725) (lf 1007725))) (node (node (lf 10182836929063844724740) (lf 3424599) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363716799950764785684) (lf 9298140910026889052236) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8043744303020015894674) (lf 1022425980218163268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1974385)) (node (node (lf 10805747853) (lf 3441021) (lf 10805747853) (lf 10805747853)) (node (lf 1548461) (lf 9150666042126304673878) (lf 1548461) (lf 1548461)) (node (lf 12691900403601495457816) (lf 8191048001141289992206) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 2023543)) (node (node (lf 1297054836638023696) (lf 7527082324569524437036) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15369674949) (lf 1022413881966198798) (lf 15369674949) (lf 15369674949)) (node (lf 140202699579599) (lf 6936768487716607623190) (lf 140202699579599) (lf 140202699579599)) (lf 8523849849))) (node (node (node (lf 13624270987) (lf 3359035) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 119858981978166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 1022438072698765348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958115) (lf 8560289146082511536176) (lf 1958115) (lf 1958115))) (node (node (lf 118208171532435) (lf 3162463) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437512784544503578662) (lf 9372062994310682837068) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307530389) (lf 990910671921840216) (lf 119311307530389) (lf 119311307530389)) (lf 958563)) (node (node (lf 1302559) (lf 12482723847) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 136354877866086) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357895706) (lf 8191210130727875624974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114783959)) (node (node (lf 55528894341157) (lf 113261241024556) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 1022413882368851988) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 7969876227838769135638) (lf 1859747) (lf 1859747)) (lf 3211529))) (node (node (node (lf 9961593097067841052678) (lf 3195205) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 62125695672361) (lf 8855364999165921312826) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297806) (lf 1022421580829409328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693613) (lf 8191327249606954909756) (lf 7315693613) (lf 7315693613))) (node (node (lf 50029859659787) (lf 3178857) (lf 50029859659787) (lf 50029859659787)) (node (lf 34638710399027) (lf 117661971955796) (lf 34638710399027) (lf 34638710399027)) (node (lf 48934106587159) (lf 6936696424625011425292) (lf 48934106587159) (lf 48934106587159)) (lf 2056439)) (node (node (lf 52231030431771) (lf 1144052852273938439) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564861) (lf 9298240003512342544486) (lf 1564861) (lf 1564861)) (node (lf 68725718605901) (lf 8191093040436098662420) (lf 68725718605901) (lf 68725718605901)) (lf 1121531563521933528)) (node (node (lf 10847144912192706764806) (lf 9372062976718496792620) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107521091) (lf 846759199962005526) (lf 6107521091) (lf 6107521091)) (node (lf 57731273252903) (lf 8560226083593100328986) (lf 57731273252903) (lf 57731273252903)) (lf 3326223))))) (node (node (node (node (node (lf 548869) (lf 3293461) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 8412535051706494795828) (lf 15503646887) (lf 15503646887)) (node (lf 13758980235) (lf 1022431474689376278) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 7969786161343779700768) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3162439) (lf 1140973581) (lf 1140973581)) (node (lf 1450157) (lf 117660227125306) (lf 1450157) (lf 1450157)) (node (lf 44535523155985) (lf 1022438073504071728) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980517101) (lf 8191291221909447508030) (lf 16980517101) (lf 16980517101))) (node (node (lf 10404368998033136959498) (lf 3342697) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178124558541550665754) (lf 8412697198885266473044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232641470487) (lf 7010555458514021908492) (lf 52232641470487) (lf 52232641470487)) (lf 2056403)) (node (node (lf 86441664369572614550765582) (lf 98966650126366) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 9372063014101892137072) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 7010609506107596963860) (lf 14832853205) (lf 14832853205)) (lf 2072827))) (node (node (node (lf 106501) (lf 3277089) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 1022439171539320858) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257893) (lf 8191147092427720228900) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013707411) (lf 3211601) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 113263388508236) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 1130525564877914172) (lf 6107586627) (lf 6107586627)) (lf 8523735119)) (node (node (lf 8043618172539877081226) (lf 3252619) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1423205656064065580) (lf 9372026969911710318676) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 135804116066455) (lf 8559955861018387841038) (lf 135804116066455) (lf 135804116066455)) (lf 7852433461)) (node (node (lf 122608365592719) (lf 8412679154799943008286) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953868503918561476612) (lf 1022431474018287628) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 69825364418639) (lf 8191048005539336503318) (lf 69825364418639) (lf 69825364418639)) (lf 9335178535360133824700))) (node (node (node (lf 1006739467) (lf 3244337) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 102266795671606) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1130525562998865952) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 7969840213335401267248) (lf 909387) (lf 909387))) (node (node (lf 12147925139) (lf 3227993) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 136353133035596) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995624981) (lf 1044959921273897028) (lf 51132995624981) (lf 51132995624981)) (lf 62129454063665)) (node (node (lf 14832607393) (lf 3383707) (lf 14832607393) (lf 14832607393)) (node (lf 16980091061) (lf 138553095848026) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 8117288046444081840142) (lf 16711885015) (lf 16711885015)) (lf 8523800679)) (node (node (lf 11208532131) (lf 100067101294636) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512300269574) (lf 1022425976594284558) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1004422578034032798) (lf 7010609507207108591638) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 211114689233008))) (node (node (node (lf 42334217707533) (lf 3522875) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819243151) (lf 138550679928886) (lf 12819243151) (lf 12819243151)) (node (lf 122609573945543) (lf 1022420480646676518) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859755) (lf 8191210156016643063868) (lf 1859755) (lf 1859755))) (node (node (lf 117659959222418) (lf 3391845) (lf 117659959222418) (lf 117659959222418)) (node (lf 12819292327) (lf 8412679181188222074958) (lf 12819292327) (lf 12819292327)) (node (lf 119311307415701) (lf 1044959922616074328) (lf 119311307415701) (lf 119311307415701)) (lf 974931)) (node (node (lf 18144022421519) (lf 1144026463994478599) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564831) (lf 139654083887216) (lf 1564831) (lf 1564831)) (node (lf 121510733439131) (lf 6936651393026784149524) (lf 121510733439131) (lf 121510733439131)) (lf 2039929)) (node (node (lf 125906229436579) (lf 9371900847131911159852) (lf 125906229436579) (lf 125906229436579)) (node (lf 1908935) (lf 1022425976996937748) (lf 1908935) (lf 1908935)) (node (lf 107598678076773038304280612) (lf 8117540252421261557782) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178765)))) (node (node (node (node (lf 286731) (lf 3227927) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 102266661453876) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 1044959918186889238) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 7969840204539308245024) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 3293511) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 9371927876426256826426) (lf 1466419) (lf 1466419)) (node (lf 1513271052884082704) (lf 882808887701962812) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 15906676941) (lf 8560262132181328658494) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671579275) (lf 3457387) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648923) (lf 131955623329876) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038939215151126) (lf 8560081960708442816524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1728691)) (node (node (lf 122606352326811) (lf 102265185058846) (lf 122606352326811) (lf 122606352326811)) (node (lf 4765294659) (lf 1022398488668962828) (lf 4765294659) (lf 4765294659)) (node (lf 139103053717709) (lf 8191201126827155750932) (lf 139103053717709) (lf 139103053717709)) (lf 2072701))) (node (node (node (lf 122887) (lf 3195173) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 131953475846196) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 1022408385615937568) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 8191201135623248773156) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161207443) (lf 3342673) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 116561923440716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 1022425979815510078) (lf 14295916739) (lf 14295916739)) (lf 1974511)) (node (node (lf 14832378011) (lf 3449251) (lf 14832378011) (lf 14832378011)) (node (lf 16980091067) (lf 126458199326806) (lf 16980091067) (lf 16980091067)) (node (lf 9076770979996205891734) (lf 6936651389728249266190) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712114357)) (node (node (lf 8191210140627843104910) (lf 131951999451166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13758931139) (lf 1130525561656688652) (lf 13758931139) (lf 13758931139)) (node (lf 12913288357382309134366) (lf 7010483406417541988374) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 8523604031))) (node (node (node (lf 2885902347) (lf 3424565) (lf 2885902347) (lf 2885902347)) (node (lf 103915728511117) (lf 9371864823832450269238) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784583) (lf 846766896543399972) (lf 52232238784583) (lf 52232238784583)) (node (lf 614443) (lf 7674701315354766327856) (lf 614443) (lf 614443))) (node (node (lf 116560313360530) (lf 3359067) (lf 116560313360530) (lf 116560313360530)) (node (lf 16443154581) (lf 8855464088253328293964) (lf 16443154581) (lf 16443154581)) (node (lf 48933972254741) (lf 1022439174492110918) (lf 48933972254741) (lf 48933972254741)) (lf 1085498367919587536)) (node (node (lf 14832607373) (lf 3506559) (lf 14832607373) (lf 14832607373)) (node (lf 69823216705591) (lf 9372081016405773746266) (lf 69823216705591) (lf 69823216705591)) (node (lf 52233044189211) (lf 7969786151448175050766) (lf 52233044189211) (lf 52233044189211)) (lf 7986798647)) (node (node (lf 12013887651) (lf 102266124582956) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 1044959917650018318) (lf 13893165251) (lf 13893165251)) (node (lf 827491) (lf 8191201127926667378710) (lf 827491) (lf 827491)) (lf 3260675))) (node (node (node (lf 11610988683) (lf 3162431) (lf 11610988683) (lf 11610988683)) (node (lf 855780697633505422) (lf 9372026953419035902006) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609439695047) (lf 1022431475763118118) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941613) (lf 7674737350748855124028) (lf 1941613) (lf 1941613))) (node (node (lf 2214797335) (lf 3539301) (lf 2214797335) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 136353267253326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 5903597691702104670220) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 679987)) (node (node (lf 52229017165839) (lf 14630469639) (lf 52229017165839) (lf 52229017165839)) (node (lf 105015911309471) (lf 9150621013826612281444) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956933029675162) (lf 8559964871516177481748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8121032793)) (node (node (lf 125356406513826) (lf 126455380754476) (lf 125356406513826) (lf 125356406513826)) (node (lf 1777873) (lf 1022439171136667668) (lf 1777873) (lf 1777873)) (node (lf 9003074085041039229124) (lf 7010555466210603302938) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293453)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7600977391653600460852) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1022413882771505178) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 7969849211738563002400) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436088337) (lf 3457357) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 136351925076026) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 936852083230507068) (lf 16174948557) (lf 16174948557)) (node (lf 15906480301) (lf 8191345268403510935620) (lf 15906480301) (lf 15906480301))) (node (node (lf 14698111123) (lf 3457393) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 8486529211176512684116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653084887) (lf 8117423153333391573004) (lf 135804653084887) (lf 135804653084887)) (lf 8121131109)) (node (node (lf 87421577519247) (lf 9371864810638310735902) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 1022407284762116108) (lf 13624713411) (lf 13624713411)) (node (lf 1135028616763703500) (lf 8560181044298291658772) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 8389501021))) (node (node (node (lf 139271) (lf 3211559) (lf 139271) (lf 139271)) (node (lf 24741897609229) (lf 8486529193584326639668) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1022421579755667488) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117024664621465828) (lf 8191210142822503530532) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 8855401037858544992332) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 990896378270679102) (lf 14430134419) (lf 14430134419)) (lf 17114718415)) (node (node (lf 12684845197) (lf 3375485) (lf 12684845197) (lf 12684845197)) (node (lf 12685058221) (lf 139652339056726) (lf 12685058221) (lf 12685058221)) (node (lf 66526426882133) (lf 8191029986742780477454) (lf 66526426882133) (lf 66526426882133)) (lf 16443547861)) (node (node (lf 1297054836638023696) (lf 8486529181489698734110) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125908377182403) (lf 1022405085873045518) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699612367) (lf 8191075027137100775446) (lf 140202699612367) (lf 140202699612367)) (lf 1148555360443547838))) (node (node (node (lf 13624254603) (lf 3424567) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 8412670160794827784246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 1022425978070679588) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056429) (lf 8117504237917893689392) (lf 2056429) (lf 2056429))) (node (node (lf 84023517438318590189256710) (lf 3490139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307680279) (lf 9371981929517390020684) (lf 34638307680279) (lf 34638307680279)) (node (lf 102762974708232082422267924) (lf 1022438075651555408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1085498367650955440)) (node (node (lf 990895282853200012) (lf 11543085063) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1432213954964668446) (lf 138553766936676) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 50033349713947) (lf 8117414147233648443406) (lf 50033349713947) (lf 50033349713947)) (lf 16712130775)) (node (node (lf 55528894275619) (lf 112161729380396) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393151171) (lf 1022405086275698708) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 8117423158830949711894) (lf 1876195) (lf 1876195)) (lf 3514795))) (node (node (node (lf 1171471) (lf 3359043) (lf 1171471) (lf 1171471)) (node (lf 1071961176731336846) (lf 9371864826031473524794) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297862) (lf 1044959919260631078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194605) (lf 8191291220809935880252) (lf 7584194605) (lf 7584194605))) (node (node (lf 5972959257) (lf 3457383) (lf 5972959257) (lf 5972959257)) (node (lf 2039989) (lf 9372026966613175435342) (lf 2039989) (lf 2039989)) (node (lf 9003002018649834291348) (lf 6493920523659648335884) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007267)) (node (node (lf 52228882915351) (lf 16643981319) (lf 52228882915351) (lf 52228882915351)) (node (lf 140200551866527) (lf 9372063007504822370404) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810525) (lf 7969714097152671875092) (lf 1810525) (lf 1810525)) (lf 16712114409)) (node (node (lf 10846928731713944436742) (lf 139649520484396) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302231115) (lf 1022407285433204758) (lf 5302231115) (lf 5302231115)) (node (lf 9003074083391570215076) (lf 8117414153830718210074) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 8043735278220454035508) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 1022425977399590938) (lf 51132727140365) (lf 51132727140365)) (node (lf 13282196226605860044840) (lf 8560226086891635212320) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1812111379) (lf 3440975) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 9371972912422530613306) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 990895278759051324) (lf 6107603027) (lf 6107603027)) (node (lf 8523751535) (lf 8560289163674697580624) (lf 8523751535) (lf 8523751535))) (node (node (lf 102815008776339) (lf 3424627) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 8855473099850629562452) (lf 33539064504365) (lf 33539064504365)) (node (lf 122609976631447) (lf 8560226075896518934540) (lf 122609976631447) (lf 122609976631447)) (lf 8389566549)) (node (node (lf 122608365592731) (lf 8043735266125826129950) (lf 122608365592731) (lf 122608365592731)) (node (lf 8338874188302428700867) (lf 1022420478901846028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909938719) (lf 8191345242015231868948) (lf 52232909938719) (lf 52232909938719)) (lf 1139548161054703836))) (node (node (node (lf 335889) (lf 3375405) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 9372062981116543303732) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 1022435873407041568) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 8117414160427787976742) (lf 893003) (lf 893003))) (node (node (lf 10182981044251920580612) (lf 3473751) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11363716796102272647188) (lf 9371927886321861476428) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1744981) (lf 1022431477776384068) (lf 1744981) (lf 1744981)) (lf 7584211049)) (node (node (lf 12684894357) (lf 3473789) (lf 12684894357) (lf 12684894357)) (node (lf 16980091053) (lf 125358956118106) (lf 16980091053) (lf 16980091053)) (node (lf 1549304248486510616) (lf 6493974567954688507918) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8523817079)) (node (node (lf 158331889188880) (lf 98967589650476) (lf 158331889188880) (lf 158331889188880)) (node (lf 125908377247941) (lf 846754801915494414) (lf 125908377247941) (lf 125908377247941)) (node (lf 122609976598687) (lf 7010555464011580047382) (lf 122609976598687) (lf 122609976598687)) (lf 8523849841))) (node (node (node (lf 11476885643) (lf 3391803) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 125356540198966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 1022439172210409508) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056431) (lf 7231979464182001549372) (lf 2056431) (lf 2056431))) (node (node (lf 118209782145171) (lf 3244383) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 9372081008709192351820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330785989) (lf 1022438076188426328) (lf 121510330785989) (lf 121510330785989)) (lf 958547)) (node (node (lf 18144022454295) (lf 1144016568389681157) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325179) (lf 138553901154406) (lf 17114325179) (lf 17114325179)) (node (lf 104576584816600607743361050) (lf 7969876223440722624526) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17114783927)) (node (node (lf 88253503491431971867082756) (lf 9371873825534146887724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575865442498) (lf 846758100450377748) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876069) (lf 8117450180428713984022) (lf 1876069) (lf 1876069)) (lf 3227913))) (node (node (node (lf 10671480971) (lf 3227973) (lf 10671480971) (lf 10671480971)) (node (lf 62125695672337) (lf 9371873833230728282170) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125265038) (lf 1022424879364341808) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501005) (lf 8560262131081817030716) (lf 8389501005) (lf 8389501005))) (node (node (lf 50031738740763) (lf 3211625) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 8412679184486756958292) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232775721031) (lf 8117288045344570212364) (lf 52232775721031) (lf 52232775721031)) (lf 2023651)) (node (node (lf 34636696838159) (lf 6715389548831227346974) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819341489) (lf 9372026979807314968678) (lf 12819341489) (lf 12819341489)) (node (lf 68725718556749) (lf 7231916391796985692180) (lf 68725718556749) (lf 68725718556749)) (lf 1024123)) (node (node (lf 10847144912192639614982) (lf 9372080991117006307372) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107521035) (lf 1022420479572934678) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563847118798918) (lf 8191327230915257237530) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178773))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 90119) (lf 90119)) (node (lf 126456052375714) (lf 9371765743541136310324) (lf 126456052375714) (lf 126456052375714)) (node (lf 13893198019) (lf 1022435872735952918) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394310) (lf 8117360113933724549152) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731791) (lf 3211591) (lf 2214731791) (lf 2214731791)) (node (lf 16174686381) (lf 9371909862027747311674) (lf 16174686381) (lf 16174686381)) (node (lf 1513271052884099148) (lf 1022439173015715888) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16175177933) (lf 8560226103384309628990) (lf 16175177933) (lf 16175177933))) (node (node (lf 10404369013426501148690) (lf 3359083) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 94905178124558541550600218) (lf 8855419056655101018196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 65427317907527) (lf 7674638245168773726220) (lf 65427317907527) (lf 65427317907527)) (lf 2056371)) (node (node (lf 86441664369572064459407374) (lf 6863008537417445982238) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548449) (lf 9372081028500401651824) (lf 1548449) (lf 1548449)) (node (lf 139103053766861) (lf 7231970434992514236436) (lf 139103053766861) (lf 139103053766861)) (lf 2089211))) (node (node (node (lf 172037) (lf 3326241) (lf 172037) (lf 172037)) (node (lf 1400995) (lf 119858847760436) (lf 1400995) (lf 1400995)) (node (lf 100344827939107644646129676) (lf 1130525562596212762) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803303) (lf 7010609514903689986084) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161191059) (lf 3244369) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8855365009061525962828) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 1044938474623098940) (lf 6107586579) (lf 6107586579)) (lf 16175194343)) (node (node (lf 10805797013) (lf 3375481) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 9372081013107238862932) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 5682272792713718054926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980582645)) (node (node (lf 7010483411371519295630) (lf 119857371365406) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953940561512599404548) (lf 1022435872064864268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 52232641437727) (lf 6051252714582900473878) (lf 52232641437727) (lf 52232641437727)) (lf 2089087))) (node (node (node (lf 1812045835) (lf 3260721) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 9371783759039157452854) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1044959918857977888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 8117414165925346115632) (lf 909355) (lf 909355))) (node (node (lf 14295408787) (lf 3277145) (lf 14295408787) (lf 14295408787)) (node (lf 12685058213) (lf 138552156323916) (lf 12685058213) (lf 12685058213)) (node (lf 46734814781461) (lf 1022431477910601798) (lf 46734814781461) (lf 46734814781461)) (lf 7583965233)) (node (node (lf 12684796045) (lf 3408255) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 139652607492186) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 8191075022739054264334) (lf 16711885013) (lf 16711885013)) (lf 8523800663)) (node (node (lf 11476967587) (lf 8855256905078282829868) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 1022431474152505358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1144036915530088606) (lf 7674692293861860409366) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3162371))) (node (node (node (lf 9887652990688889487364) (lf 3244349) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040468623) (lf 139650191573046) (lf 16040468623) (lf 16040468623)) (node (lf 114912858267791) (lf 1022421580158320678) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056363) (lf 7969876248729490063420) (lf 2056363) (lf 2056363))) (node (node (lf 117659959279767) (lf 3424613) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819292311) (lf 119860592590926) (lf 12819292311) (lf 12819292311)) (node (lf 134704738771093) (lf 1022439175968505948) (lf 134704738771093) (lf 134704738771093)) (lf 974899)) (node (node (lf 34636831121431) (lf 1144027563506122757) (lf 34636831121431) (lf 34636831121431)) (node (lf 2089151) (lf 138555109113976) (lf 2089151) (lf 2089151)) (node (lf 122610245066907) (lf 7010438369321756573716) (lf 122610245066907) (lf 122610245066907)) (lf 8121147481)) (node (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712325) (lf 1022431474555158548) (lf 1712325) (lf 1712325)) (node (lf 107598678076771388835266596) (lf 8191345243114743496726) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195149)))) (node (node (node (node (lf 548875) (lf 3277079) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 8412553066105004310580) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 1022405086678351898) (lf 14698504331) (lf 14698504331)) (node (lf 1908841) (lf 8117414157129253093408) (lf 1908841) (lf 1908841))) (node (node (lf 3288473613) (lf 3342663) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 125356808634426) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 1022424880169648188) (lf 14027448525) (lf 14027448525)) (node (lf 15906676909) (lf 8191345265104976052286) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550660251) (lf 3506539) (lf 12550660251) (lf 12550660251)) (node (lf 102816351084699) (lf 136353669906516) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038389123694614) (lf 7010609501709550452748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9224480056518695862450)) (node (node (lf 88521357582479) (lf 8855274911780210950174) (lf 88521357582479) (lf 88521357582479)) (node (lf 5570617411) (lf 1022399588180606988) (lf 5570617411) (lf 5570617411)) (node (lf 14832804045) (lf 7969849205141493235732) (lf 14832804045) (lf 14832804045)) (lf 8389566573))) (node (node (node (lf 188423) (lf 3260709) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 136351522422836) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 1022413883174158368) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 8560136017098110894116) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013756563) (lf 3375445) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 8855392030659290234956) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1022431477373730878) (lf 14295916691) (lf 14295916691)) (lf 17114718439)) (node (node (lf 10403094669) (lf 3473785) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 131955757547606) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061472918) (lf 7010438366023221690382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16980549861)) (node (node (lf 8191210140627843072142) (lf 136350046027806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14295802051) (lf 1044959917515800588) (lf 14295802051) (lf 14295802051)) (node (lf 122610245099727) (lf 7231844335302459260950) (lf 122610245099727) (lf 122610245099727)) (lf 115457101795695841518534718))) (node (node (node (lf 9597722763) (lf 3473717) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 113261912113206) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028331806791) (lf 1022420480512458788) (lf 61028331806791) (lf 61028331806791)) (node (lf 109412288176133264657432618) (lf 7969849220534656024624) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9150611993433217990732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 1044959921408114758) (lf 51132995510293) (lf 51132995510293)) (lf 1085498367919587504)) (node (node (lf 846764701211852940) (lf 3539327) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216705567) (lf 126459138850916) (lf 69823216705567) (lf 69823216705567)) (node (lf 51133398278171) (lf 8117360104038119899150) (lf 51133398278171) (lf 51133398278171)) (lf 7986667575)) (node (node (lf 8338730055520019054755) (lf 8855274919476792344620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430036163) (lf 675621314609987604) (lf 14430036163) (lf 14430036163)) (node (lf 843875) (lf 7231979443291280621590) (lf 843875) (lf 843875)) (lf 3293443))) (node (node (node (lf 13758472331) (lf 3244351) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176731369638) (lf 112162668904506) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609439694991) (lf 1022435873809694758) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194661) (lf 8117459208518689669180) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893719) (lf 3359079) (lf 5972893719) (lf 5972893719)) (node (lf 1499317) (lf 138552290541646) (lf 1499317) (lf 1499317)) (node (lf 9003002018649834406036) (lf 6493893502061884063756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 111830139851395718072385586)) (node (node (lf 52231030448159) (lf 15301640197) (lf 52231030448159) (lf 52231030448159)) (node (lf 140200551866551) (lf 9298194966416557129828) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956933029609626) (lf 6493947549655459119124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 13872496543863466164312)) (node (node (lf 1026919682631049378) (lf 131952938975276) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1908945) (lf 1044959918052671508) (lf 1908945) (lf 1908945)) (node (lf 9003074085041039229092) (lf 7674638252865355120666) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326221)))) (node (node (node (node (lf 1204363) (lf 3244315) (lf 1204363) (lf 1204363)) (node (lf 3020251171) (lf 112162266251316) (lf 3020251171) (lf 3020251171)) (node (lf 51132458688525) (lf 846761398985261082) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528037642341) (lf 8117423164328507850784) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436219409) (lf 3490125) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 138550948364346) (lf 3691405347) (lf 3691405347)) (node (lf 131955422773452) (lf 1022431477239513148) (lf 131955422773452) (lf 131955422773452)) (node (lf 9298240007367613317292) (lf 8191345269503022563398) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12550627467) (lf 3482023) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 8855464092651374805076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610110881943) (lf 8191210129628363997196) (lf 122610110881943) (lf 122610110881943)) (lf 8121131093)) (node (node (lf 105014032031895) (lf 113260301500446) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 1022408384273760268) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 8191291198819703324692) (lf 1826911) (lf 1826911)) (lf 8389369917))) (node (node (node (lf 204807) (lf 3227943) (lf 204807) (lf 204807)) (node (lf 33538124898317) (lf 8855464075059188760628) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323533) (lf 1022424878290599968) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 8560172045895129923620) (lf 909421) (lf 909421))) (node (node (lf 46732801122323) (lf 3359063) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661720085) (lf 9371909871923351961676) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 1022439173955239998) (lf 14698569923) (lf 14698569923)) (lf 2089199)) (node (node (lf 14832328845) (lf 3391869) (lf 14832328845) (lf 14832328845)) (node (lf 1548469) (lf 8486529212276024311894) (lf 1548469) (lf 1548469)) (node (lf 1549304248486510676) (lf 5903651735997144842254) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 16443547829)) (node (node (lf 158331889238040) (lf 9298185920734395400222) (lf 158331889238040) (lf 158331889238040)) (node (lf 14295867589) (lf 1022407284896333838) (lf 14295867589) (lf 14295867589)) (node (lf 122610245034143) (lf 8560009908611962896406) (lf 122610245034143) (lf 122610245034143)) (lf 1148555359906676926))) (node (node (node (lf 10403045515) (lf 3506487) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 117659958689846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104534087) (lf 1022431475628900388) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941707) (lf 8191291214212866113584) (lf 1941707) (lf 1941707))) (node (node (lf 84023517546404981246148614) (lf 3539291) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 9150666036628746534988) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 1022439175163199568) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1085497268139327664)) (node (node (lf 990895282450497676) (lf 12214255623) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12819325111) (lf 139653278580836) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961290) (lf 8191201123528620867598) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16712130743)) (node (node (lf 55528357437477) (lf 8855355984270085161004) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486173379) (lf 1022407285298987028) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892579) (lf 8191210135125922136086) (lf 1892579) (lf 1892579)) (lf 3383707))) (node (node (node (lf 9961376916589078724614) (lf 3490115) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071961176328683662) (lf 113262180548666) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8191291231262545068174) (lf 846773493613166640) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501029) (lf 8560226102284798001212) (lf 8389501029) (lf 8389501029))) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (node (lf 16644489396) (lf 9372081009808703979598) (lf 16644489396) (lf 16644489396)) (node (lf 1761367) (lf 8559955859918876213260) (lf 1761367) (lf 1761367)) (lf 2007251)) (node (node (lf 34636696870927) (lf 16912449541) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551833759) (lf 9372081021903331885156) (lf 140200551833759) (lf 140200551833759)) (node (lf 51133398294605) (lf 8560009907512451268628) (lf 51133398294605) (lf 51133398294605)) (lf 16712114393)) (node (node (lf 10847144904496058220550) (lf 9150666019036560490540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107537483) (lf 1022408384944848918) (lf 6107537483) (lf 6107537483)) (node (lf 65427989127239) (lf 8191201130125690634266) (lf 65427989127239) (lf 65427989127239)) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (node (lf 1417387) (lf 116560312827956) (lf 1417387) (lf 1417387)) (node (lf 51132458639373) (lf 1022431474957811738) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282196226605860028456) (lf 8191345248612301635616) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1812127763) (lf 3457359) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 9372026955618059157562) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1022438074309378108) (lf 6107619411) (lf 6107619411)) (node (lf 7584211023) (lf 8191345279398627213400) (lf 7584211023) (lf 7584211023))) (node (node (lf 120407194820755) (lf 3473779) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860085) (lf 9150621005030519259220) (lf 68723570860085) (lf 68723570860085)) (node (lf 118211661586583) (lf 8191345237617185357836) (lf 118211661586583) (lf 118211661586583)) (lf 8389566517)) (node (node (lf 105014031999119) (lf 116558836432926) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 1022421578413490188) (lf 1613893) (lf 1613893)) (node (lf 69825364451407) (lf 5903651740395191353366) (lf 69825364451407) (lf 69825364451407)) (lf 1139548161054703804))) (node (node (node (lf 335897) (lf 3440941) (lf 335897) (lf 335897)) (node (lf 33538124849165) (lf 9372080995515052818484) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 990879885596262432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 8191201136722760400934) (lf 892971) (lf 892971))) (node (node (lf 83418980840614172431630340) (lf 3490135) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 125358016593996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133264076883) (lf 1022435875822960708) (lf 51133264076883) (lf 51133264076883)) (lf 62129856913489)) (node (node (lf 14832378005) (lf 3506557) (lf 14832378005) (lf 14832378005)) (node (lf 2072765) (lf 126458467762266) (lf 2072765) (lf 2072765)) (node (lf 1549304248486494232) (lf 6936696425724523053070) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 8121147495)) (node (node (lf 1319071) (lf 8855247897879028072492) (lf 1319071) (lf 1319071)) (node (lf 1026937276964839618) (lf 1022420479036063758) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140202699579551) (lf 7674638250666331865110) (lf 140202699579551) (lf 140202699579551)) (lf 8523817073))) (node (node (node (lf 13624369291) (lf 3440955) (lf 13624369291) (lf 13624369291)) (node (lf 11879669903) (lf 126456051843126) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465358) (lf 1044959919126413348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 7674701321951836094524) (lf 1958091) (lf 1958091))) (node (node (lf 118209782210711) (lf 3318163) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730988573316399126) (lf 116562057658446) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330785941) (lf 999917871176597592) (lf 121510330785941) (lf 121510330785941)) (lf 958515)) (node (node (lf 18144022454287) (lf 1144016568389681159) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564855) (lf 139653412798566) (lf 1564855) (lf 1564855)) (node (lf 104576584825607806998102042) (lf 8560226076996030562318) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 16577781975)) (node (node (lf 88255274414891845003001860) (lf 7896161321232462676012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630405) (lf 1022420479438716948) (lf 1630405) (lf 1630405)) (node (lf 59930430971941) (lf 8117504223624242528278) (lf 59930430971941) (lf 59930430971941)) (lf 3260681))) (node (node (node (lf 113810124955787) (lf 3260741) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369121227708629008) (lf 116560715481146) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8781650092016033906830) (lf 1022425978875985968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 8191345264005464424508) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738707987) (lf 3228009) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064487963) (lf 8486466160781729382484) (lf 33539064487963) (lf 33539064487963)) (node (lf 65427317923927) (lf 8560009903114404757516) (lf 65427317923927) (lf 65427317923927)) (lf 2023635)) (node (node (lf 52228882882575) (lf 7822194193255813709854) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564849) (lf 9372063008604333998182) (lf 1564849) (lf 1564849)) (node (lf 1567303803656110156) (lf 7674638249566820237332) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 1040507)) (node (node (lf 12282290339) (lf 7527091336166825705524) (lf 12282290339) (lf 12282290339)) (node (lf 13893214411) (lf 1022424877619511318) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798886) (lf 8191345245313766752282) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p36301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c3a98ffca023189c35386cea01f127c2cd8558913f245c44f500d855a1c3a805c4ab09e5402615c88e991d2245c42750078482239c496883ea00b19843694ee79dce1bba801c20918e9400612f826506313ffe35487b29ffb1a9c30446fb8d5a1bea479c5d51ff92276479892d11393ff6394862d0bd93fee2a185269ff3245c474407b805a01ea7fbc6a10bf93fd64548913104a06f27f9cff109151f7649287dd00813fc645681b510e2209a7f7c8e7125a24ea7f6c8c1101324c4404491b9272246c3774fbb836a20367dd880c9fd7024c0de4fe98056133429f80bd1fcf230c3ffc9330ffd3f9618f8eec8377056c0dd4fe3968e15ec56448c5918a24947ed4fe1863e27327efc9c11fbb0c7c4e84fdb904606f27eccb030afa2ae27ebc57b0af22ab27eac09b01a93f4e7e98af10b322cd27e9c59b0b3e2b8a7e8cb4715ce16945944fcf80821f74492884505053f365a28ac70aee2c427e5cb6b1e0b2d142cd8b328fcf3c143f34fc99e1609ba7e3c92d10a93f16391891d925a24743774fc3924a23127e0c81f0fe324c43f84fbf836a3ef64628fbb924a208a7dcc7450d4214b4295859707821ebc79985fc9e431d2c2858f210bf922964528fb792661f9a37dc2890d9d197637d865d0de618cc3668fb587da1dea572c59b0b3e2b92269c8af09a53ece75e88528fbf01043ef88c69f63231449288a69f5f0e143674fad84320c841834fab850e3ab6356827289eb1e142c88eac89db13b437b84f49f533e2c2b8866b097212dc112822100450e6e1cd839309d53b6e0878eda9f4f0aac1548404920f1e1c35b89069f4b1e0414a80fd1d9215647d1c86510e6235a7d0c7870eb21abc3d94f898e9e3e227cfc7850e6216443ce4f6d9eda1eca45dc92d1175242634f84830c9e242422d4f9d91c222827cdc87310c93e66142826e9f2f0a1413948f5922e23d278dc783069a3c6a7cac783052a0d2c1814f938b9a238c44885e7047e10a27c8c3db0c0d3e3e77189349f031e2c7c04f8d8656046c7b04899928a2262791c5cf1e453e2e33187090ae13e2606882de9f0f0f0c2fe4f858df20aa42758f838762008a7c0c3110df21e7a7bfc6850f3d3df61ff843e9ef7183c3664f79880612ac2c185709d531e2c75383171d520aa41558f3a902b24c440a4f77904a3dd63ef80409d4f1e2c334822d045e3a9a7b9c32b1e912426484893911353dc624f850c9edf1a1c3664f6d8e020c427b5c6ad0da52436486864e9ed31aa43d84f678d123d962048f469ec71ab41374f398f161c3415482ab1e7215ca49bc78b0ada1c3418c47d38fa624da7b0c78b04520d6418a4f5f845219aa7aec08108f53d6e1de843e9e93043c7a44f598df21c342774f558d2a3d527abc22306623d560388258919b25144664f5387b614527a8c7310b221e827a7c6a90f6d3d360688dd69e9702a40744f498f160a8c1b683128a5f12b425780228a5314bc37f85289e8f1aac3354f458816101c01146018b9e18027a1c5d70d620f6c3af860c9e831d6c3d8490786e61eca3ebc7d7120e193a79fc2890715235646a8eab1ddd1f563ea88d49e7b24e44674f3b881e3ce62068022880b101420080229e6f120c2124ee19dc2233a79ac6110bfd3cce79389489e6317642ed80229e5f12c42d985729e5b24f444ac91711293cae24e85770aad3bf62ea868f1df93ca6151832b1e3d3c9e49688f29d6f3adc3274f25867a3bc2791c3c30c013c8647a891711793c7e330865d06ae0c4278ec64f11a6245c4864f1b852a0c0a78cc4b10ec616cc06f85309e2f155c21288cd128a224272dc6c70d82396a78ac8cd128a24d2789c6b3040d3c4605080cc9e1f1acc00347df92261f7a786c055085e01ca785c1c503d93c26078809d017606dc783c7ff1e0b24cc4104109896215b2083c1090016041a052c0a7014a1c3a781c29d06213a8e070876301c514563b08ea28a23144428a870e9e033bf4335878902490e661cc8eff87be0f8421f439988da0e6277ec78b044619aa700c20b0426380277dc21f0d2a3be6201866a9c3b1b0c3638e1c9def175c3c387590e1d3bd609d8141059d20b6499882c800f07141034001801e001c0008041078a1f64442c931110921763c387511de5206e185818710ba24e440d485b8efa216c43187d70faa24d446a85590ab61b7431e87989de71adc1b387b29de31e14345872f0f3d3bbe3bf874906a21eba776c71d0efe1d1c24d8eeb9dd61e6449a87d710b62464181864b0ddd3bae31c863f1dd31bbc1818ee7923a24b442f4ee586b63b72091c6b908fd047e08f812300453b8e4a2885a9dc31f4c4a34ea59d4a15ca76fce5d1a1e106c72f4edd8f163b6e111832906293b66349833d04b13aee2e687230cf63aea76bc7850d261cc419e879e9dab17542f64ed3901a24943fa4ed18f12100c2b84ecf8196054a766c7850d22100c3d286f70ae13b2e1f4877a9d9303f41854ec78f1212c42d784090ad53b163c484b10b5e10242b94ec383ce3b062ea83bd0be93afe4a38ebd9272217275dc1db0bcd3ae61d18e689d6f24e44844eb5852a0c22759c2a30552081a758c781093a15e42ab4eaf8f0203f41834943928a250a756c7310f493aae3ea894c9d5315c438683169d4f15c4752c4b70972008a751c5d70d660814306439987320f72750c75d0f71) (ReplayFast.packedGroup 6 0x409c1f283eb21110ee634683b91da9425619f858b0f41424e3bf834f05221ebc848c91b128d423e18d8798a11b0ac42f2508b8faa242a7c3c3a31f0d4226278852d210f0284070508584460c5a841c32f062d42061398275044e081a83fc49f0a6a3ac483ec50b1176234283dc229062141e6838855a90cb0d3c43288ce9d93076c764504f8d1a413a83bc4a9077a163c27550758c263c8633c8f209f0f15dc7c38900a0e7251c79e8900a0e33c543cc506f8cfe1e62836c32b0621160e2558583077a13aa7adc68d1eb541ae02b8082a0d30cfc3d150678ea21ec2832c68b1f3d418e2c19061895615aa82fc6b71e8141761b3905b8d6e1eda82cc5e320af134482ac8b511d5414e19f8ef0a0a31a3439a904f877a3b522c3c6910b0e1e72811c6910f3d408635a8f40a01f1a442c6879ca003164c7fbc6910f453f562c9879c9f73127c2bd8fad87ee155a7d4c3c10bf93e9624e8f9387f2155a7c3c4d1116223427c2c01f01c13db605480e0896b14a429384b501c13cae258856a9e430e8c2f14f178cee1e62775c6b50f6111de32f847692030fdc4804ec98e46408275ac77f1f713abe1558f849d571e247d44ea58cf63e4a484c3f5121125463c08f1690371e0c40d49458efa3baa49cc2191d5d24ce2e78f2092630d2c7d2492d8f123a922f6c5d50bd924ae3a58f86924b1e1c7b649238f063b22490c5cf1d55247e3c59000923300bc7ea49178b9e3fda48ac6892045244e3bf900e92231e0c7d649018f023caa183c783060d178e2e685e28177009c05d45fd8b9e17f20efc02903bd077601481dc874f00ac1d343a580560e921d4c02b075101ae012806a80cf00940334069804a01a206bc02f01ad035601780d481a700bc06940bf804e02fa03bc02d00ed01e6016807883ef00c40fb41f9806207e20fac03103e907f601881fc8187009c06143ab80560eaa0fdc03103f5030601380c0817b009c05e48ff8f063ad21e3c033078d0f2601983c8878b00cc1e243cb80660f2a2ffc5cf0bfd239649c88e490eb251443a47e1928a1f820e1c945038523be4a288ee916f251445b47cd92261f3243fc91310fd20be489882e8fd7244c3f548e192262402423c913108d1fde48987f69153244c454488b9226222a3e5c9250f95222649288fe90fb249443e4837924a20da400c925100121ce492888890b321cc42c485190e62142421c87310850e464708390917f238445f48b591c222d244bc8e1112d2076470881c921b245c4864905922e2452473c92d12552136496884c916324b44584883925a239a438c8711105240e4388904919721c446548ad90e222b2447c871111d237e46f890290d7237c435484991be212241cc8df107120c646f8830921f237c4a847c992661f2246cc93311b121ee499887a8f8f24c43e348db9262236a436c93110d920ce49888328ddf248c377490b92421bba43bc91f0ddd21d648c86ee8c9f24443274829921e193a3f1c90b0c9d0e4643b83908fc321d41c841c39052070a020c7e300811f6e3f080408fb31f6c02047d18fb2010200ac7d100291f363e680148f9f1f3c00a47cb8f9600523e4c7c9002941361d186790e42109c031825b03a2179a432c86510e6253c3d74f358d36173c79a48cf8b460d3c07e83050dda1dfc183864d0dce191c3d789471272233c2af43038f060c0a185c78306150c163c1830486131e0c18447998efa1e623d7c77f0f5d156e3c0855a8abf1e042af45578f02155a2acc7810ab115763c0855c8bcb17342f245e78b9a179a816c5d92059406e3c3901a9fff1e1c7ff4ffd8bae3ff2815c491205540a634390289eaf1a547ab4edb8f163b6a7d5c21f1f553d3e3c38f4e9eff1e147bf4f698f0e3da27a0c7871e813c7e1518f1e9ea31e147a84f2f8f123cba084c78902113c0e3c58f029de71e1c77947b58f0e1ed23d9c7870f651ede3c387b68f631e1c3d847b98f0e1ee2750c7871d4115be3c4856e8adb1e242b643198f160c622b9c7890ae515ae3c4856a8ae31e242b84ecd8b0e3b323d0c7850f41073e2ed81ce873b17641ce460d8bae18322f7c5d50bdd17ce2ea85f28c17175c30546098bae1822303c5d70c0d0c463c5831086271e2c18943158f160c5218bc78b062d17c62ea85f08beb17542fa47a58f0a1e923d1c7850f451e7e3c2879e8f3b1e143ce4a8b8efa2a2a5a6c77d16993de63c48f7891e71a0c4794f8b8f123e2a757c32101fa216c75747c78f8e005202dc05b0cd5412e332822f045a1c3c824c4b3096a008a823c665208d3fa60798fe8a08f198c0308f30a08b05640a9904380a201ca755c6a10bfd22863bf86a508be1ebc75588a088c7118c81f50418dea1bf43bd503f80b6020a809c5d7040a404a545c7810f062a2a81ec62d0ef540ee33d81db048140e65a285a313612d363c0877f16993e463aa86ab0bae189c7c850378b9a173c5b74b398e8a1d1c59c503595de169459945ed8e523b2c2f6503384460cc40948258a06312a4278502f95de167c5a2440b881601fc030502d87c60fa41ce502b8d560ffc23d50298d56124436950278e5640962a3877aa0470a2c12e502190960ae280fc71b0cee17343be88e3109624d42f382bf099e1e6280ec5d72025406e3a88ffe90ab217c496885505b940663a88906a02f213c420c917108140561fc8eb0a027)) (q (ReplayFast.packedGroup 6 0x13c0415177881216dc2b951758e72032c0f582cea2e7013c0395171961615e459f516f8e7214bc278516d8b362cf252cc7430e8229628b5c74f22d30a544a25167813e034a8b2c089010e380a8b1c04b00f1458604a808b1a7935e6013802b005235e2455c8df1155457e6648c6f0bf6339230fc7db11be187a8aed0490a5507760e081dca2b7092c0f5515997de0adc62f446d88da158c85941d38526074c15f436b85460daa306c6b1040618328abc7ff1015455642682baa2a70a3c879446d88da2d028a8c2a306ae0c4a8a7c35d0656452a8a6c49b220541be38e906ea2970c4c18a87010cc21eca8a4c6792249451e3f5880286d70dac1148318a28b0fdc2135143945a2d440ed89eea1b70dcc86d42ed840a0bb2895c0a901c5446614782dca16308a488c509181a20b725bcc75d06de1eca592c6930f3d2c06151870e950714cc85849398e721c3a236c9391602164423648cf8d261e6e19e879e88db42442ba846d0b262c3424e890122561562236c15b0a96172484887850aea235c3ea8f9b129a0cfc5b28a83119e1bd4393879b145a2c945308a9301fa0d3c148830b042a191c35c87af0cd61d1439e846d0a2a2de2467c79f0d26235c7cd8a2d1526233c18e89ee9507450c541893105de29828a1c49d05de298446a8a92a2830a8c1ab8310a27f1ac43af83db0c0d424689f8a610b22424289fc32d225f0a8c1ab907aa1231e042ba8b651f1242425c2c1db0e461792592cef111a21e0489d879f0e221c9c5c290910f022c945b98a3b093a173486fc28f12394326326830a960324e4580504b8dce1eba580c15b0a96412c5b18aa785e643ba53dc329219124e689782d10a9615d40ad893921ba437c53d85bb152603f455385590b1a2c0253dc5750b2229ea86fc2d102b6152c49c88d71f36437c1a5829501fa0c14491831b04323bcc378879f0d2627ba86fc2d102b6152c49c8a9321bb0d7419690dd21be1e7a89ec73f123944ee39983390f3d44e631f8798a26f087c12c5135843e09ca899c21f0cd544c607e8308a25f2984896c75d1de52b8618f8a2c94f72b8407e8a831f4a29ea895c0fd14e144a60ed82b893af19f44eb5127893a1562892c3a30bcd2ad60f382ce954f2ad42ad85bb154d2b862ac855b093a0fe45704931852a0d2c498504ba0962d8a891cf450cd5445642c86eea0972d044d69115209643dc530857506a22a4c14a80fd21c60c7c17a8a2ca097448c88a89390b1e43dc19582f50efa29845618a2d051e1c7c8258b2f093e43e47dc504b8e561e2c25487550a8614ac07080a90556412c18b5123a22a29847c4877d0aea42465169091161944863af870ea1831ac4860511f8e6e3b5288ec6490aad43d638f867f21e9445688a8b64a23719f45615119863204e418851178ea21ed288ac93920b9444e0278022a2231adc3d8510f80e2079c12e510d8d4243cc4a48eee9f130d647c4510b850a0e2a884c39f084d441e3af860c970b1d243a18b84a20b1a94777510381a2440629a850ca1ff19f483850fd8cc20c9a49cc9ad12722d8a498c8d70faa3e6c4a689230c8e3bba46ac0fd1262156432388d4a12312743a4828f0e4a43e48488556927324e45a050fb83ce17ba49cc9390b8e2d345b290f714c243ec8138b0ca1f71d2438e849d05ea28b414790f91d624246322864921223bba87cc74911a21f5448e894d0c823bba4ebc67f13ad43de3dd8b60a1eb0c8c3cc50f38b9e1d3448e50f186962a7a877cb6121db1eec5b250eb8e72032c278509b845e0c5255ac55b0ab20fdc24f8ab4954f0fe41fb8aa69d871cd47614f8984520c9a6e9c0d11ba53dde10c83211f292e0e038869516f7087c59dc28504b12c8e0748f4b01560c4a56bc875126924e649c89ac93ef3ddc0d9493992722d024f1c2951f1124e61b389e30b1e2c8c8758b6314c20a541a58fa10aea24e435b8ef30e761d6c4fb87130f022b0c5ac8b2f0b9e127c8458fb893ef2b5c59d89f71f72087c14288d104de3f1c0f98f8896471e1c3a8872b0f66196c35a85c50952150c3bd83e52135278e3c083671f4215d4530859521da0a5407e89e316462dec42e849d0b9e1d345c185590e2e422a4f1c0fd052a0d2c3c0878712721adc779885d0e761bf43ad85c516020ffc4988559042a192c468866b123a1a54389871d13c543b61b390eb95260cac86d50e98b9e1d3484550e78cd20962580c49f093a2c027b8c0d10e9e3dc2872c2950609438e42d8304a1c30ae442886eea1bf194432c8924a1bb1bc437c87b30cc20c4286dc6b70452249286cc739019613ba842c3312109435e0f3868f0be943561ae90c4a1a7100c85c50d18236431a867c21905220c22866c6b90cd5432e1f484f2a193088c18850c7880616242b850c584460c9a861c1e104a942ae3a990aaa1830f6c23a4f03a15a142a193c3271e0542fe311904ea17b1d6435787b0a1770d6483d50b98d2a01c422250b78e4a247285ac873114d42ce1958f60a163183c3bd50af80320ab2856c3c10c0d42ae31190a6a15312ac27550a78d66181a754c11b06563aa22c1c58307e2413a852c3a309a21084851c89511654286285909f917e242a84ec4a909d5426e387852d0156038284ac727212942661d288710081425e345872f0f3942261f183e50ef517b631885eca04f1d542a2872b0952) (q (ReplayFast.packedGroup 6 0x14f257ec5e115f94bb63ee87f500ed46ce041844b236502c63ed861a815f02c405752eb883a4ba602292e89d831a3476052e9810a01a2123c2470cd54b9e1c683c4a5cb11341e2525da4ba01a2955c04b25554b8e0128095256b03b495a52e18eda14fa46fc1a111bd4b7e4478040a5bb1aec24b425d843e0952129c2530cb209728b7c017003a45ba06bc0d725b711f41e4524d899a0e348c7924d075114962928538a5b31de417b52d787924a941d452d5840e3c4c30346058c0a081a969c3e30a6148660f4921903d9460e360848c8a7714ec8c188c29e0f3c1c0d952d18122106c03452cf808e01a2966c9b313621eec4d74fbb81da05747dd80d4a5971614964c4ab0ae14b1e0c4912aa58b021403c52c38c5a1a0c36752c1904206f295fc50907894af6255856ca57700cc3ee52b983920ab28c4cfb723114ade20f8068a56b00bc0ae89f6a567246c4788600a13300cc1c6909885830b040f652b1957e2cf42bd8b54859b033416182cd0e1d4abe078918480ab014c02a866a8013009c0de882110461ffc3ee800901794ab622a816d00f14aae2288078a363009c8d852a9871a17ec1e352a78e621e82952c87b110d4a8e35a87b8a0430ffc7ecc6b908e93f5e2dd9020872f0e5c1df4fcd9fae3f647e64fd79fae3f32133c5b70ad5097e12f82670cd54a8604e84cf23751fb60cc912a885b140c06a41dd885a0154039406b80d61fb40ee4fbd836a3ef429c529f907207e294ec01d01993f9e076809f02ba3eec069451d817a3f9c29c40ad8a3a02b4071529b841207040ef529988e241aa94bc4a90a861cac278400591163dd400283c4a52b06d478380bca527012c03b52918e661cbc0f6479b8d261bd43cd528f97b217ec5f2528d8a063032472c8e511e14a2e02b8f30a50b1994942528985e24912943c087178d4a16922825aa5072f540798c3ca50322141e34b158c2a2c52939c0eb0136034a569c61115a5400e939900318bd49fe15b81dca4fb03d40788be8a4f7023493cc04700cd49de04b8089178d49d615b8a20a4e708441068c48a4df49bc3ec5271811a02545d251898ffe4622937c7ff018549b6274843b077d31d6165924498c33184644820b18e93186109820d18c149ae5f2850317a1497e046804724bd49a604e8fe8a4cf24344308308a4cb33543628c84963f2c643088b1e9fdb03547f68538a4c71fc403b5261811a011c0ae925f80ce49763f381b4a4b720240695259883213245565257a4aa2d3c30b8b58a4ab184c30a8b50a4a73b8c42552518bc230da927c0ed01a9493643f880ea49700cc0178c0095ff17542eb8aff0c262bf2924c4cf1441491e326855ca48b17542ed81eca0b319e41d19058a48730dc2668c3c91bf11ac8bc47db91be1f6a920c49f21e548fe4a38ebd060948f648e84c30bc548ee66c86c7191148e624d9092a46f18cc3664fb58dfa1bd41f78fb4a46b16944cb52338b562b8a918c2870d9d48be0f98270a45b2cd41e18af0a457028c914c0511e61489e37a879ca44b235c7cd8304a4471cbc3d2522182320454011521f8d6a170475050fb8e6e43ea90ec59b15091f7e3ef8538a437194432c8272a4331a3c76a52178a320392292c87f118d147e28f85250e1d48560e281e8a01f1cc48075213855208b418851cb8e2a472a8ffc75123fd48466898e2d0476392279cc70d1e71483e334822d045e24b2906c3a323bd482e1ff849121814826201856aa40f06742e44939895224e287fcfb90af643fa36bc32d1efd1b5636b86510da948162e7892a9d4f1c9c7bf45618e1a15842b38ea70631480e78a855ca4031b0422d51ff86ba1eca8fec28f0e9e21d28fdc5b10f7147e61ae91169e7315cc2078f38a3ef12c429351f587b61d7c2934fdb8fba3f6a580c757160147ce3478258a3e30cb48a04b018f162c028bfc221044a45fa760c7351d8147be0688dc4a3db1d7c30351eb85460c428f4c6210d4e1b328f3c90d10ed479634e8eeea3c73fe446951e1a3ba109a8efc5e30842477644b88ea9d970fac76551db851e21d28ecc0cf05b9475e1e18932a3ab1e1c3ae91d385361c3a8e8c2190605473e1de88f29d871a54761504f8b1e0ef482791cd87e213b28e5c6170bc54726255858521b1471e30885e2a38b03dc18550fb8d1e43ea8e1c9e113d215e44f940ab815a02ac387519987fe1ae48cc47fb878a223c3fd51c18d6609ba8dfc01d031e07fc07044498a32038a220c4490cae11027f8c0951fe212228dec2a9045a0c5a8ddc38d017a465c1d251b98bf607da8dbc68f0bdd46d617482f6a36717ec0fb83cb111e20ea0fac83303e946c68c187d8a35f19643348444a35b00fc01e88c50a7146ae16580cca3531cdc2fa447d911e204a23bc47708f9469e35787b8a34b0e9443887eea347071c33551a1a32e02f28cfc4ab0b0a04442b650638806418a8cec6f10dfe13ba8cdc6b706f21eda8ccc6952265465e4388806a32b1d8435982050c11464e32b866904a9464639987a4886f10b421b866aa31f03cc04d850301ad02be057870ea31b026c05e518b839207b22f4c5e903d9462605d91878016019a418c2eb05c61c3a3f6c8310fd9461604e80bca3071ffc05e518183f220cc415517d808a45f28abc0bb22ae03528bfc2a1004545f603c87f31f6e01a28bdc04700ce041440a87e4a2f3) (ReplayFast.packedGroup 6 0x3dc4758897116a109c9efc4d700c602d40ab534da69a4ed29eec85f0aba192448e53dba7a24ed29ecc74b12394f5e2e7873f27294dde14f9376a7ab085448653d3814603329e8c78311a2235c48e8f9b0c960c2a9dac57727694f3e07992eea79b0fe42ae4f1d8aee0fdc78e537784424dda9e5c6570cd2096a9e4d1a907d617ba880c741220143ee86b83eb21f511161ff8444803f007c0924ab58e6e2ad277cc6871df14f1e2bb93b0a1bf1d0c86f4f1d9e3a4ed29e2c68112194f0e69f8dab02fe38429e0c0a925e135166a28db302fe387a696d3c11b9a05b469653c182d205946ab53bf893a16849dec3f90abd483e11483149e73483c79c8316a7771bfc2b9442f885e10f433553b18e420e8c9d893b5893a4ed29dcc28f21154ede7fc889520994ed61fb855ca75f15dc9d753b390ea238a9d8d1e30bcd0e561ca83bea75f1c843378617093a0e8c1fb85e323c615729d6c6230ea618229d5cd551c1e05946e553a983ca008a9d3c3d900454e9678e855ca74718445c053a184de09b435c906aa73f08148e042ed8ec20bb29bad3750ad52dc630a8b70a73b12742ae4937926e19a42b7539b810609da9ccc0e10a614e5e2028444a72b1e0424e891aa5671d3c2e783c32566242c16b9393917e143a9c8c08103594e3e0f485f4a71b23d4300436d85460db418c4f5d8d723d729c5c22906e20c629c4c28b0d121b4a861c22121854e1e05080e2a70b0a5407e849f1dce43929c0c6ad050e1a2436782550c1e07449c05383844e07fc0e753818cee1c6c2f2537f8e1a0a8479d8572a6fb4dec910856d0ade12e42078022a6f712dc206856aa6f3100c0388695088d4dde0f081cea6eb1c243355373881a103c9108023018a054a933c6851ffe1bc43cf4b798f06499a1b7cb790cc20dba9b8c7510f654dbe356821f050e1a241378f0b04a947ae11191eaa6db087c344866aa6d714541f29194a0f30fdc2bd9078a6d31e8c3d086510de21eca9b0c31d26c14746148831d23a14d9e391936590be4d8e42682b8a6c30a449afc21906064d7642f935b909a44a63919128962b185c58a52b38b9e4aca004c0f100113ad62e78eb49d5f1c34757531182d64c4229dc0f30a7501ae104806a800b00cc002529581e24a52827c735209d41fe3a0907ea2071d3c88150f98efe43e2886c77f22192426339890892a30fdc4a84fbb813e3eea90ed21d151145363a7914c8b071cd42c148d58b462352432c5a310c93e1e3908f869e13009c7845357852a4d5a955c08b25554ab604592ac885b03bc216527f841249fa930c0ed24c14d1607880bca2fb02148be51b9841a46e2236c59708d924c62d18930a1ef1ef487b47e18ba21f820e1c5d303850e462e8839092571a8c49553178eb24d128b7c345262d0326064916e84cf102413351cb8cde472a942c65325094a660cd9298a40b1a8c90251e98d0647a2306c7610c1945960459164a2c3025c8b049d78ce2275a85fc729217d2e0e19d8b82a20b16ac88249218e8a248248cc0eb1231245e3a28916a43f0ddc90f51a78eb2469a86bc73721ad197632a865ca6b31ae40408276a6af08641a6830286df0dbc8f5532585424c929a9c4051f4e044c18b451d81e614729a7c287226d4d1e1a387a2a21f100c2c4856e9e4b0f7c30349258b3e156a31cd34f161218e44f0867f0cea2c44586872f269118e67928b110ce22c349a38b130d5218e453f8223065218ee1ae89248c734d5c430934f16123c945888671161a0a2c9a38b130d524b0c587866d0d9e1884585873f0e2619f4556863b0c7218fc887935310ee0c0c1a487b3263a3d3c3ae8afb14a6127c7ca8b030b72267a9abcf25162219c4586934f161219b4145934716261aa43678621161619f4556902915be183c31c863711ea24ac57d93558eb63bca9a9c2950522294c9a8c2ef143d443e18d831f221e287a9a3cf25162219c4586934f161219b43dd93469e4b4d3c7928b08a69f19b433d86790cee27845568b11067a164c3d1534d9f460c229a5cee10f5d4d2619f8f7ea68f2c3c316c62d0df54d162df91a6a687146c07253419236214c16d533f8d7245e2972c4fd25c9447e0f4911f03d54cf639485eea67711ac99cc19b20d54cde35c84788bd717ac0f653358d121b42999c16d03651f9e3f381bca6632d1c3dd8b44a65f0d940d5532d8ffe4b02995c15f25254ca6328866104a9017e423882480bb017c02e866aa64f089c0115325853e008a243c8ad090d498e0da9263103d4c8e35583ff0d0e19aa990c67d07ee15ec21042df852a0b7c7d98302a63f14941d2531d8eb63ffa98dc64d0c8e227c47a845b0d8217f298cc6b706f21eca98bc59323214c5608b81131e6140ae34383ff04be40aa989c3f508414c4604387f500f509d619f8f5084db09d4330826c8dc31b8c370864ea61f173c34d87d6a61b188c8ca530b94ce14545af53098f421c9c3998a2ea60f265c2df8ae2a60b26342e08a76a4471a2c91153038ade15c425885caa6031efc5b152ff81a229921abc2a306ae29ea97ed2fd01c612e42b551c78cde471a97ec0ad0fda15c297dc4b10b6215aa97cc81d12991b2e34386cb07d610fa97bc6ff0dee1dea97ac3c30c2624ca795c5b31e554bce2dc87b4a57f0e3422692bea31b03ac8c64ea39d4602b438752f185ce0382977cf75118e)))) (q (q (ReplayFast.packedGroup 6 0x12742bc85350e8227d4177832120de28cc49d8935052222c446694b9123a1344a0f85cd19b60e7c5788b570b2a05343419456a8db1d747ff8fa1243e52dc5a04dfd8eca12f417685490f761f049cf90ef168e26cc59a85c70af203f429a859d1bfa3a7c09681391e7d4e7e3ae885b8f661ed435a85c485db1eec3e087650ec6216c0df80df05de519c8778b47146615e418f8291054e27d410c90f5126a2334771830901ee06ac2cb85bd202a2bc2153c33b05160e2a152c2ed0512145415282a728da4e7a42dc7630f761f043be87170eca539c89690ef168e0a242bc80fd05de28cc18f829129d251d4a0e885b0faa0c2449f9138a9d3127489687171ea640a45af8ac9227a23449da54e793663ffc4d654e58f3218f49ce54e38eba3ffaa70c5b72721537e144826ca9bb0a8ca2054db8b2e51cca6cc081035d535e3478f0aa9ab3b1c0968ec4a9a7198412c54d18b124822a67c48108bd53363418ed4a9971a2412b54c98b2e15caa51c119081e15ca9cdc4b1021215ac9be81190cd2197c0ffc1ff27353c6678c83e32945531e3448258a98b0a1412c91792269527e14586891f56087ca4f530b9dc60a4418f84b10efa0b4410c867f23a20c2407b817b02ee3b148638af115920fd49f98b5f261646541e0860f08c22e1434f8b5727d22d929f9c5cf27e5530e10c94c1970627d2a20c32b288152fe195912ea97b1a8430054bb8b36268a1b5c11b06d54b4e969852aa9731c5c24d85350e82326448e53798b124de2a5bcaeb165e2d641fc859920ff0f0c83f54b5843e0a149cf54b395161c5c5a28a97146226c45778b5d093a0a449df913d11a152c6337890ca95f217c89854ad9dc644c2a55c15302b2014409254a98eba0d8c7ff54a7958e2bbc2418b62a93b527450b54a582364212a51c7630962037c2d9852aa9433c2c13853ef854a4fbaa4bc111292d4e0610f938086871ccc34983430f3d527e8bc8258a93b28b42418a18a93716e48cd5499881216dc2b754978b660422a4acf8f1221524e5b589b10b562bbaa48c7890e1e523e2ec85db24423e2a375cebd0dd63adaa46c56b027215caa43c58b0f421bdc37c9486a91712c42d88572a9134bec32f9462a90f046c2c583170cd215c28fdc75b23f54f5607b8ec49e4b1a9c792504d912a3fe42e6867927aa4132a42c60f0c423c8454754838f7e27ba792c6211e4a3b528f0c67907461a143c286ad050e44cc10f83f3232609640e8806323c24492a40c5a9165151fe4c883a3135151f63df8a2c9f4b167c7d254619e7a44727a4c3331e914c9e3c18ebd28c148d67c593270ae148ce91985a9246948ce91989a29df71e243568efa9dc33b847c9547ba27a217aa3ad47528f351e42d585a315cd51e65a385a115e151de5138a330b3e2862a3ac9b3134e167c4cb4f5f8d5a3d7aa39d02f16d54f2e9bb81c527954db6356936ca8e30f94294546f80e20552815d02b205151b611593a6a8d71d6c2d887b4a8d316d477543778eba0ddc97954678b7e1ed28b7c69122dd161e3998586a8cb1bd43cf54638b623d02a30c6eb12354c1e2cb8b29202a4c1a887c111221d517e2018589218e3e2c993c4b709724c9c33544458d0e1244222545d94ae507c527545ba60e265c2dd89a2a60f056c2e093069ba714d46e9545987820f0c28a8b5c86e70a741978372a7bf12749da83a301ee4f7c8a2545789220ffc2215455850e514e10f8f54a8a30854a27c2871ea951361d18a8ea897018c129544981fa4ed2a23c5c125450dce1b9907aa3b71d0c8ed54458d5e181a899c6930f3644caa1dc75b0d6e50ea1bcc3790b82469aa21c5110a9150ee2df943aa7b712749ed53c98b2e155a9d4d3a9279151060878312a87f1c5c1d19057239550f635b943b86f21ee27c3c49d1f0d50e65378577151150de10f9135273645e40e28256a86b225421053e98c42465289ec5cf227946a60f391a927d22ad2a19c8b10e3a1df42e68f21074624743b484d0a86320044534abd8afa15e455e542f8cc61c3aa08c2950e3a50429bfc29f26fd50b6992870ea8571c743be942989364f62375c64b0dd60c0aa13c4090add504624d9410a84b1f1c3f2542383a24492a10c4ff1239507e2cc9014a83b15e4893539d8af24e7292ec15d24b9420e14e9082a8371bdc2b854198d7211eaa0bc74f21210dc61b8831487af0f5ca0ac7530c0d4ffe1d193fea8270fd448654118e9e2512a07c60f232945a63a19168a81b15e4a05c5a11f494f3624e93cc884b0fdc212540981ee1572a03c69b0c2a1cfc2ff45f18d1e17c203cc0791f833f040da525d808e023492e5405804e00ac26b48a38b5a236c45153bf81fa4efa9c9c74b0b9e0fe42cc83c3272620a29ecc5cf27b1500e1cf83f300c6111a3e7c8390f9d4e0e1529382a64f08ac993540189064c4a82ad0550bcd4ffe26b914527fb02d4031814ea7f70e8c39085cd07ee15dc3398ff9112a243479086bf084146be03891af1ea94fe68ee9144a7ef173c351890ca7eb12c438753f38d461f5a8a2c57722894fc606f81aa804300841d9938ea7df0a9c0115375a6fa089c9ba53ed8aba193418353d78e2e4f5a9f5c6b9081219aa8e5c3a323954f862bb93e0a7d30e7c05a84d6a7cf02547dd53e5874647848e553e38e2e0e8c8e5905509ad4f86337849d0e2e0fdc1d193af2396) (ReplayFast.packedGroup 6 0xa9419f88990e7a1dfc38b940d0b260bbc9d793db0b9a51b45168f19052227bc43a869311c64f92a36c2a528b31a14a19c2890d5a508e37d83ef0da54f6e19f8b5114522afc9ed8349069e3fdc4d453db85224f6c07e89a9037e0d8479f540da2863b6424e82a5067e226438b922319be2d441778a2d1e3227bc9fec6930f454f965c18285043e2b0c12a867928453c6618e8f18a7c74d8451653e1843224328a1c8990f7e0a942c5833f2446337c5a882ef145a0a443d087a30dee195c349857113de450c07b8219063a4ec69b38308a3230d148c853afa0a60a929cdc91d11a2155a76cc8991db24dd63df8b40a6bf19a41394ed9854a22641af8ed8a52319e48928f2103a2183c99486cea1c30c749af4ed9867e3bc459e86852276289c66f8f7f21c24d844f4828b054e050c48a8ed904424a42870c34f134e3fde0df8f3e9e931dfc7a44f538d0a44ea7a4c5cf0d42479a78cc2910e7a1dfc2e68ecd83b6438244cc2a50e2e0cfc896889906c23d240df8a991ea62d947fb858b02223c649118ecd02a62cd45ab8ac9016a126c29a91cb074623ac45a84d4a6171d0429a87170b9a185c48d91fb92521dba7fbd12d168e1c5c152889906c206fc7a48a991ea62d9419f8ff70aea164c56490a11de22d5a850c67307ee12749d793e327ca03dc9fe4ff7a25a1c5c152889906c206fc7a48a991ea62d9419f922316ae3fdc9f08ac89fef3ba41524f53867e1a1466f82a71de244ec2c989f516ae28cc564867b03b60c741489009224922661af88989dd30cfc7fb4cdf8d0a1e8a477d0011591226689682a5067e22648978a98913344b44d982a5067e1c5c3c18ee916ca337c2c5922316ae173444c8b3509361d041778a33052221d447191cb1fee2b2244cd12d054a26cc7748cdf1ea628cc5b2858b1d8e2bc434f833f24462d5c33786170b9a1e0c9cd859723f62b241fa91cb0906238c47788990fae1e8c850845f042a194403a8276a3f70a4419f858b24462d5ca618b831d9a27d407b831d170a0c248ebcee311c53d4e25887630b160a6c399949099bf44b415289b30f060cfc38b8765097a2d1c24e80fd1ea6152459a85c70a6a1d042ce8e7b19be3a2c17d890b0faa4ed42ac8ac90aea3fda7a9d12d13662d1c8fd80fd093a44b415287830e2e475c7a993b516be2b248b794c3170628cc4fa8291063a44f4a5751fb93662d1c24e871715e24efc8ebc8d71f3623443c182ef14660a4489e8b5f296a27d410c831d226142860f98205280e2d7a774c33f0d0a44ec77887a314662d5c2ba858b0b262d1c56480fd0cf24ec40e881db13ea0a2c153814304a5336e2c58733068a1e821b7d1fb0cbe4bea176c78319624f4448e855f10be4322152c35f054a0bb41b7836b152d1a6635287ae86df0a94176836f16d61efc5b1873d0e2e1a6478c8b33093606fc15389f3043204443bf8f2929c20bbc5638aef14621a041fa86a50522479c2e685cf16aa4fa45ae4699854a1e24176836f16d61efc5b1873d0efe1c5c3b284bd13620d3c1778a3105221a642a48b33093614d42d48cb31d1632c42e5891d0812217c8e8936d13e51a6617682ef14620dbc5b582a50f7e2d8c39e828926162dac4d8834f15de524ca0686a50f5e27cc4a38ebd23a10a961af82ed054a52fc54b42a585da2d1424e836f16d61efc5b1873d0e2e1d9425e82ef14620a4434c82a50a922ccc29a82890d5a336c040921b09261b4a66dcb4516d62ccc2cd877f15de170ca2c8cdf21410a9638b82ed06de2dac39e8b45093a1efc5b182ef14621a6406f81bf054e27cc18e82910efe536c1528b5d0b9e44f443a88d11096240415c8ac703b61a1c5aa8ad78c5e1bea34cc291168a26c481c834f01fa4f442af86450c92424a1b7c2ed0eba0d8ca5487b30f6a3e845b186990d6a165c5ae861515de0dbca358b33093614d48eb436f85da2b5c54b832b06dd2b5e176875d06c61ecc35a8fa116ba52a45b186150f6a0bbc17c8b45093a1e045ae873f0b9e2bbc38b8a3129660a442df891b166623c490242ed86be0bb21aac6210d9d0bb617687c10f760d5456b836b15312b5e3ae8cda86ab1eec17687c1225a1d948778ad702b60b4408881bf1e322cd41778355146521be6588ee886ab0a4415389f506421d0429a849b0efa1c5c7948ac90afa41bc4a2893d12760d547fc884d11ce4f64437943305721dbc44482110c313ca635687890d0e517a56bcf29166a1d0429a849b0eca12f42a4877d0e2e0a241778a33063e0a449ba8ad720522b2433e8799127a24ec7fc93d928662d7c9f48b5695af2cd424d89b30efa2bc42e5940d0b4e27d466f8ad720dd4dd635687890aea15f456484030d0e40a42e59374a8af0c84a4a906e9e530a24794930b9d8e3b1409c812d07153ca61778a33063e26cc794940d13ea41bc49e89351ff2227c985540d8676527a794c2890d5a15f456486871bfb125436942ed86be1eec3e082ed1bfa537454c94e3152537f63dd87c10eca12f46fe875d0ec62d1c4d98b350b8e2a642a485350b3a0d5c19582ef1cf627d41918a329bfb539c66d90ef168e2a642bc878b05460d5c19589f50626450407b866505de28cc87a8935119a5034a0e93b515e2165c8158ac899b73ffc3d98f2915250bb63dd87c10efa1c5c3b284bd05da15246fe81bf28da43bc5a38b35054e)) (q (ReplayFast.packedGroup 6 0x2dac3a184bf0a922ccc8ec894910de16a44d881110a1521be29a82a514ca1d0c3c194910f5e3a2c4d886a50b6e2bba285cb330b2e40d42d48409136215cc0df81ab0972039225fc48707f62dac3df8b63097e21bc4f944bf890e0fec5b587bf16c60a9453287430532086425f8b5d0ebe44f43538aef0d4a1b9c285833714624d846c78b5486ab1a0c1aa450b958e2dac57786a50a16539c2e68c8b16aa0c743418f250e6e28c2285cb6b15de1a9428546e789621624a6890c7292e165c07b94dd136112fe1fd848716d60a9453282990b9e1a8425f8589158e1b9c18d813926ae3b1443094e715dd1b9e1fd848716d61efc5b186e729aa3cfa373c48705320a9453283fb16d612fc2c48ac70d42173c3df8b630e862bbca73850b92961ebc7fb9492897f1a842e7821909623b1ca4b8aef136244144a5894729ce3af456394430615121e1fd82990dce51ec24386a728f2142c3dd8e5d13e9121e2858765097a15241528487097e0a9c0df80e70f762cd46e989b2897f142c3dd84bf13e91b9e1fd82990dce24aca3dc7650f8243ba495c7bb12561a9c72e89f50d120a2c31486ce9cbb1a9c19084bf0b9a322c5ab8d8f8d0618847d7492b8f762d7c2e784bf13ea21be19d82a7037e5354a4f44bf8e861e0c38b821906420c0c42f8f9b109a24744a0906f097e130c262886f066e0aec519486f9cc20fa472e46e787f6142e15282fe87f70a643c182a50e2e3e84a35848707f629945ae8b3314b2126c48d88b911e21b9c5b1861512562bbc2da905c87f71d9425e946b0a923e8424387830e2e142c3a187c107f62d64597849b0a6a21d447188af10de27bc19d8e61063e1e5c5168e8909a216241cf8ac321ae41d45a8486f8f060864190886e87f71e0c285874328d63e847ff86a91e9e1bfc2cb85b50b72363c1fd94798d120a2ca39d38928bb0fbc3674d8f8eca12f42a484870f061c5c10c83210606218442f8f9b23b224744a08b2d15c641bc35193c5097e13145598e611b1e04c4863450ba8d63e8424382a50e2e297c52b873f093614d448d88b90f8229847a785970b6a142c1e18a4ea88703dc86351d98e2e538a89ec4b10b5e3b146fcc11129b50fee3b284bd0a921e0c4f3949113010a66152829514ca0a64a3582ff8f76299a14cc2a5052a0a4450183370eca12f42a48a570a6a39843e083210f2e0bfc53089c51bf23a2214bc29715160a641fd8a97151232d4758c7bb153132d624e8a970e2e3e8454893d7227a22e44688cb51c2b1f045494cb5893a4c747a78a850b2e440ca0f930487f70a643a1829715161c5c25e83fb168a12744ad8b6b29661efc4d88b63037e0a9c4f98eb11c2a165c8ec85cf196a2d74a398594a3b3086424e9395123a214c42f830b01ee47640d54e15968a52cc24e8e149d6326c40df82a713e608645b58b450e863f3470a854d28e60c2ca3d8b5c9c2b26c40df82a713e6385451891d110be3e6c48e894f1d0719043d74e15936206fc19b8f3e92b712743a187171f422d749eb88b912521b9c5b186151de61d6c599890b8a6a1dba373cfa116ba1d0c3b284bd263a3d3c59985490b2e14d4a48850b13620f0c2e08aee87f71d0c38b87c10f760fec5b28b47093a15e44a2832113ea1a2414582a7037e26cca57947909261aac36943fb8e861c5c7d082ed093a15e44a2831b06420fec4f78b59227a217c468924701fa26b40df910a87f7127438b87430af2251418f8fa1263a3d3c2cb94af090e0fea269c1bf054d121e3b284bd0a92173c658853516590fee7a785970eca12f498e85490af2127438b890b0faa4054a0e945b0a6a134c7448f090b2a38540df83892052265a176cfa10e861c5c3b284bd16822cfc98e8f4f0b9e15245948597093614d4a48890b134e22fc2e0850b07862b9a14cc29715160a9438b8765097a299452d8a45093a1f043dd8a6114ce3e8498e8fff1e9e297c2a48a570e76165c89e853511a20bb4a2e80fd0b82262214bc2a529da1d9425e944305320a5414b8a9712b2256c2bc87c10f762a4c54c8fa1263a3d3c5488549150a165c29a8e890b2a104437388b91e7a507c7588a7707fa0fec2488015090e3a0a373c5350b2e0a5437386ed2206142c1e19304a8870a94a76828d0eca12f45328a450af20a4450183370f821eec5308a671ffe3d3c3c3931d0de21bf4a218a570a6a3a24730832105fe27146fccdf9025a0a9a923d247061553b6544829514b551ce5b5859728e6166c9058b32a8a3514410c89f2a9d70aac18954e98666043c18a54e78f0608649e2c3f52789538e24d85351962247283ac71720e953767778ebf0615536e3af83db29733db429854b38b4652ba8cdc597233552be1a582950f06127407e93d10abe525632686491dce248a3dbc6b50b821edaa48c2950a6a126c3a187170696440c658909ea7a30d2c14a80fd27a1521e3df8a92a8db19ec414540d851240a29edc28b20514c9e3df8b5686730ce4778525391d20afa8d1c59701ee15ca7b5c2910432076c1849253057d3b661a791d091330a247b54431869e10c48e886411dcd10c61a785a9264e251c3d7442b85121ab43698431085617d48d1938e89a71c5c24d853510ea134a152c8990f7e3b64152833f225e516454953afa446337c5a8472f96822cf43978f7ea2870ccca434ed991321efc8a18ed9093a) (q (ReplayFast.packedGroup 6 0x27d45788f31061619fc1908ef910c2217c7cd82271ff223d44a092210f3244845ab835507662d7c1ce86a31f5144862e6923ca23b0a5c54b87bb06ce2a62881c59d295d440619d858b27f943a632f8270a15b07cc16d445d93621174599507fa90e2a6281ac57d15653ff611085ea872716241c94ff78b1251ba1c9c6870d5a1e24a2f8119022a1a1c20186ad0f123cc477c8269044e4df491085cb092210fc1c993369f2f0cac86d4f6f8d6e3e5a792c6590f3d3ba61458f56852f0a5c746c2a50eca3a2e7c482f6996343e42ac4b2d87aa0e72494d47b26022daa485c69d0d4a2baa1b7c7bf13590bfe8aa893a852f0dbc15282971d1a299c4858a5b093a4d5452b853505fe298419f8b2d26d23bc45248575287e2972485c36f054a0a5c7468a6711df0cfc792486f867e1e7a1b7c29720a60dba3daced507be429a1b7c86f052a1d0c74682ff0e2e0dbc3da88ef16ae2cac7d08535169e49549eb91fa91df1ed41b7849d10de0a543a18e8d05fe1e0c14b87170b9a4e5443a892911c623bc7d0890b165b0cfc2c9936892171d0c38b8e8b0c2e472c4858ab291df127414a87170f061d0c2e6887511c60cfc47747b586de1d0c746886f0e2e2cb45ab875b28ce1ed44d48597295d2cb61b7849d10de0a5438b87830e86173443a88e31d1a0bfc14b833f26aa23be5b291cb11dd0dbe43782950e863a3417f8783052e1c5c19f8f6f06de2d1c59e93690b9a164c55c91cb11c621d49aa8cb086df0a5c19f886f052a3a343c1858b26d22d5c1b7834b1366525c59a849b26150dbe7468297067e162c9b48b5710de0a543a187830e2e0dbc5968ee9166a2b2424d93b323953ba614b858b1dd10dbe14b858b067e3a34437836f16ae1e843d187330d2628cc9b089f49edf0cfc5b28b411e4b162c9b44e8d85fe0a9479287bf052e0cfc14b8ef105fe1c5c437873d1d1a2d0424e82950f060a5c5a885cd10ea238c7b789ef0d264f927b7c49d052a1c5c3c1873d0b9a21d4471891d1126217c33d8f1926ae28b48b78ac30746452411f91449d1b0bfc1528e8d1e4b1efc53044bf897e0f6614f937f07b2047a758c4b1224110a624084289d1b0a5c82982ff0f7e2d44437834d052e162c19f87a30f421a4c39993e329053a2e5a88ac320ea2d62215c5d5085537f614486ad1bf93a062c588bc9c2b1a1489d82f69ba70a2c9484cb1893a126c5944b2d8eca12f42a485cd196214d4595495b8f06173443a86ef11c63e6c7908933a3a2275245ec33f19bd21be4378fa11522256c5499355150a2cb482e853509361a6c30a85cf054a29143a187170b2e24cc1e18a77260a16d48818a89117a22e447a939505a6501a596c29710de3e84548895b152618549aa8a850a6a1d9425e85491d1a414c31a495b852e21bc19f926690df2a6417f948688bb16a48a642ffa8b20a5a176c2a5148a0a3c3a1871723b64d0447181f3290a3ff216ac575292d0a5e152829705aa0bfc22e82ed14ca38541528a5b0e2e3d3c7d0931d0b2e297c52b886f0b82293c1fc907e90df295c2cb8a5b0af212744c485c501fa156414488d1205250ac52482fb21fd0bb614b82d508ba0bfc3c1829505da256c5a241b98f9a06e2176c29705aa0bb41a5845d05fe21bc7d0943b0f8241745a085c1296d21be3e089ac85db0d2c14a874308ba0bfc3c187170d763d3c1768fa1263a165c24e895b0af221bc59685c11cba0a246e94e5d927624d448e88cd2239374e0df82a707160c6c837879913da276c31b92b2965b165c2e289ab051243cc81488d11f722642437c9a3165a43a4983445d854a121c17f87170e860d2c1a689b316d62d1c22e947a837320940dbc1b7007606e222ec57905121174437906f0f3227d433e8cb597062b22437c31b037e0e2a22ec2890d5a15e424e82950f0624f449d8935113e43cc48e88cd16be1734324864116ae155c9ce86830c42165c07b86d1090206fc0d6807501022bc47e9845d0ebe42b217fc2a505fe21bc65a8a6514ae126c29a8dd31c2b1f045304dd39e9e3e842cb85b514be293c35183c325ea24cc52e860f0d061bea65ac86f05fe0d2c65a949b136132d638b8783052a0d2c65a87c1293626b265acf4f1f42165c2da85b91356268c4cb849b12571a8c959486f854a121c17f834d16d62cd4a3d849b069a0d2c4d982950e861e0c38b892b16be4f6449d886e92571e0c437893b123a17345ab89278d06188437d486f851206fc08882a707163ca44fa831b159215f483742ff854a0bfc532834b069a26c4a1d8b6a85ff51aca3d82a505fe1d941a5834d13660a2435685b3037e04440d5838b1e5e0cdc33491b504dd0b5614b82a50e2e2a5c522877d0e86142c4378a89093a24ac3548f4f196a4c742cb82d5150a440429a88b9116e3cf4493941f12021dbc53b8a6f0c1e363e2488f6e9257385454b486f8efa51ac5428e1509360a9452287430e2e3d3c7d085970b6a16e45488a77131a1a8c1e192b322060b4c9c688bc8a173ac454b44bf8ebe16cc258852707e2181a243c2ff14c90fee75e87d322720c0a14cc7bb152d0a5e14b8765097a0a6454b83fb0a922a1424d85350f821eec5498a990d523d3c7d085970b6a2a4453b86a307864bd44998e81151e183c1f086830d990fee14c8a97052e51ac7584299852e0a943b284bd0f060a641fd848714ca) (ReplayFast.packedGroup 6 0x430c1b284870045048e0408122a5670da498b526780e2094a741c34b1d05491e34486ab081212c42d78ec5294603dc088811506163cc410a8f00a2af026c8ab511d8ebe4472864cebd1e7a4322918c6890d5a48c291ec1bf06ca16f49c8520b8d4a4f12152c5b30549413e065904ea213018c88451238d56448a8fac58525793fb60778feca38b0f341ce50c9a192157a7bdc1bf0222054a786c67d2825385638a829503b6474418e9364926316f48fa49238f06086433a890c8d971264a6445ef8abe1934491438f9c2a1eec1c7834d0f4e1d0c14a89290d9606fc4d88f0d168a03f44989451241617bc18549319c2a1eec36581bf13623c345a280fd126240e43d38929158e0fdc2af86e9093e2ccc7bd9266a243124c9c44f7b869a0a543c182190d0244841858aef10c224343508b5d0c5244fa786ce150f761b2c0df89b105da2c443d38929071e0d3414a8f7b24aa3c32880c65f28e53c362c284ab13e608648e8830b146203dc39c80cb0ae2055c78684f29ef70bb458885850e86491a365c7bb1c2a0bb458887a712520e3c1a68743052a48f44d88f7b28a2163c8808b450d96248a880c34d052a3de492391c49ef726c456392b3168a40e41fb893101fa157c2ad86e9093e15d45999267069a0a543c182190d023dec890886110be2bbc4868fc70d561a8416d8b5d03e64402959c9b1069a0a542c292471ef6499e4f992558d1250ca923c85f1f363f1c4a782dd220a03445778ec716651b2e343858f1f36253c8508aef0d56124481483ff0d961b3291ece150f4e24a4144838f06ca0e2a7bdc21923a20c2c7bd8a30a0e741cc3d74f7b81ee3b3a770d0a10b3e3b822f7c68710c23e6c28288f5129e2ccc85087af15de165c35584911ef617ba905c6870d4a2bbc8fdc491113147ce1cf84f28bcb1c5433c85e49c2b1efc3b282d104ea0bb470a8b0ca3c31cc47bf51db81020d9414286b9226947662c29496a36b087c356828704dd0e3e19b838e8bdf12441ff86ab241611d45ae83c1122d14167cd894f10c61f5424f859b0f5e19142af438f8f761efc19f8b630f760cfc1c7833b13e50e3e3dd91d9067e0bb418d834d0e860a543c1935710c2217c7cd88f5109a3f1c4a78a310e324d7415d82b905ba2d5404d80eb231a074439a86830bde1ff43078621110a20245ae91b50d4243cc48b87af0a0a0e3c1e251d9867e0bb48e5c7bb162146d683f910501a9453630a9204a273539c430511d87b614c26c7c6ab1b1d441e34286faa2030f6c88350a18d4a167c3d7507f8d4a16943d75075843e09c278cc6570cbe1b3a758c75f0d661822746c62907a71d7c35383d30c0d30fe142919303c24dca38bc10d00fa06b2243c10b01b606aa1ecc22323e50a9625887890ebe1cbc1ec8526852f0a5c19f8486852f0a9417682970e2e0d9c5334717854a0bb4243900114923bc452e8c3f14b612743c082970e2e1cf43df8a610d0a44ec5018359148a0a4478c9139138930fe15282ed090e30fc5338ef114ba0a5c86e8a45069244042c589c50f421ccc9b08a02987f121c15282ed0f7e3a045304487852e0d9c17682a5090d256e34188b78e6e4ea225fc5b30f1212fc39747a3881215aa397c5d71d610e4e35991ec86df0a5418542ed9d1a0a5c1b3872f093a0bb41c9833f0e860a5c1a48717116e1e8c2ba8e8306ca0dbc4d948b78e5e1274176829507260cfc8008743052e0d2438b8cdf0aea3a0c1b28cdf0aea1a1489d8ef1069226444c289a90df64784307895a8e5f0a5c1b382ed07261cbc19f87a30b164dd45a347a3852e0d243d087a30e661a4c45b8c3f26c2520c4fa4c3fa8fa28ca45bcef1264e4eba397c33f20020a5c1a487170d763a043428cdf0e5e2ae489d8575144e47849b089e885db0e4c19f90011de22a3c53788b7151250e43c0849d05da2a4c3df91cb214250fc54c88e3037e14d4466898d150a502c7eb8a7685db3bc454785cd052e0d2438b86851efe44ec3788a0d05da476c54888e320e922de1c9833f200229bc7788a8f052e162c74087a10f4641fc54986f10ca20da48e587b128c626344718597150a22dc8a64393852e0e4c88e8367187d45be35494789d070a543c080fd27a24f749234c3f8a961d0c14b8717097a24a48b78fcd1d0646d20dcc5d10ba606e461f5169903e06da741c295093a1e043a1829706921c5c3dd916915920c6c18f8321146627d41458e8321f62d5a8b7c9290e860a5c38b916f236b2daca598365136145be24e829706921c5c2bc87bb22d20c6c190945513e90e4e14b8367072544f62da8409277651a289cc28b1d053ea634486ce8727447414b933106ca0e4a741c6890b9a4ecc948445d8dce0c0a1c9c39312520a543c18743052e0d2438b8fa916d626c489c845d166622e445d849b0b522524741891aa27344e456bc68315ad44e656386ad16aa44e4a3c89f2a273173414a829706920a9410c912115de3b1489e80f716ba0c2c8eb9074a2431a9488294e712953ea635687170f7626cc564857d0cfa3e3ca3c89f49f1f0c847bb86e79f1e1e621c9c29706ca0e4a1aac6a706a90e4e4948297051240a4201858926060e4c494828920522e0c14a8743052e0d242588fa916d627cc57782190d4a1b9a7d4c119022a03dc20187890d0e1bec307828920522e0c3568783052e0d2438b87bb2986))))) (q (q (q (ReplayFast.packedGroup 6 0x1cce3998739162127263e0823285db0bb419089c8a1a3100c34394faa1831a249a75083887e0534221472d8e721cb41198ff3852e2c4a0c5c18b20d5267653f838f14a5266e7f9899d0b36266a7f9c5a30b522be258fc243011e090239bc0f5012a3fca396c233052e1ccc39c8b110f7608ca214c137087d0dae10c88fe85f7100c2c48f2a846753dc396823316d108d62d0950284674d2c39682350d0e08cc8fd8aec84671cb411986a505f622ac3a487af069a0daa17dc72d046a1bdc2cb859f29a22d0a11ac73729ea19dc9a5872d0e721c445878ac50afa0e8c19b823505160beca7787990c1e24f47fc88952292074448a932900c610a499a42fba69608d4344833729ea1cb439c8b0f158a15f44b989750efa1aec39b871105f62d0c1fb8b1f135e168c48087db11a6191c8264b1f8e721cb49a582350d121cdca7a877d161e2b142be8337084e476c576442787ee1a947d2904d11a50bee9a582350d120cdca7a872d0e722c3c562857d04661df439b85cd0e221be437b94a5152a109c4d7917725ea2bb459886a507ea1d1c24d907f209a0bec43b44278e5a08d437c94a5152a4d2c5628739161e08cc39b94f50efa1734388908311c6109c455c2ef14c5109e771834f0e92441414a8aed10ea491c24d8b30846b53d43968739161e2b142be87370cee1c444f882350f320c841b5cf89152908d639689f10e722c3c39b8ac5074653d42be82330cee1df49a586bb0b9a1bdc49e8ff9112a45245c28ea503ae08d42138aed0c8a0fdc5a19177135e22ac1908a9506d62c7c53185971ddd22ae39686f70e721cdc2e694f50efa19dc49e8b0f158a15f41d189f11ff2452411a8aed26961aec5c288951d4a075c21383f7168645dc4d78645126a3b8c11982ef14c63c6c7778a950b2e2c7a213c895121a108421386a101221874455848a846b22541fa82352415420e344828b066a4a42752c64d0469374e1a7830684671cb439c8b0f128e1f4c75e873729ea19dc38886f704661e642ba95070afa2d0c5628ea9218e434c54a80f7022227c44d7834f122108ce39683370e722c3c4a38f3d0e6e53d433b934b0e661c443cb823316863e94576940d16862c3c4a38f3d129222c44a588950b2a4f7c5624233a9ea1e5c39683370e722c3c4a58ff912864d2c39b871121822b141d19149170a183c11989f10d12374a119c77d0b9a0c841198ea5152a482c240811b15da420c35586590d99430639694f50dee43448698a95064227c206ed11d07b6430430680dd1e8954267eb8aecaa0f15e458755058b3a2cc2a81d0150af241c2881c74f220554063a487aea9ff044486354fd893a0e8c2bb84d6a9f7162421f504b8efe1a941fa890d10c2252c82583028fb70fdc2bb849d0cf20e8c3bf85cd29b624047c388d311a23fe444a890d11622e1421384210d42135c108809101e61f6a9fcc3a327f24522a7cc77f052a3b9c78d534ba6961cb487b94f4a8d351a45a1534ba69653de3788ef29037034440d54f58e661cb45b354f38b3a3ee2a78c6111709434e9bc83e721a553be2be8b851fde1e62a76c5c11dd54ffe24e93fea6971cb45b452f387462e1436093209fff0da497947378e5a1cdc5a982970e721cdc58449a181fa268277cc6ad1df12c861b38ffe926344fc1f88930963f1be437b832f02360c5c3348572963b1a1c7af49138b364d2c4894b17962e2c843098b1c962b2c5458f54e383b6536a11ac235084d53763a885ec8fb71f6c30e54db9202478c8a454d58b123b1aa64c4090b6a15aaa27c33b289d531e14594c6a6df0cec9b754c389d604fc278539f86c64e7a2f6c6830bd952f68a3918ca96f015c09254b58b1641a27eac7271fa952ce2559177822245daa57c1111ef1527e1b4901aa9271c9c9a454918c1e0b0281ec7350eaa150c81e5487844e4faaa42c28f0e4a246aa41c4a90a8614aa7a0c5bf1e8151f623a84790102171aa39c04500ed51be07380e10eaa02aaa33c68528bf1c9c3ce480d836a2034939545985560c62a28cb8507464fe2a22c3ff092210fa9c5c7cd1032040a1b8c229021e0dc27d3c68727161c2c7d38f5ea88743d419181db26c74d8c49d50cd84524332a20c49f0b323e4aa1fc4ab04cd50e61cf80b509e5507e2cc90fea827165c495517f868a3d4255ac4fb0edd079e1a080cb21ae079c55a83b522fd501e04d91b0a3c30d148f04f5f8f163d7a892c721224900863468020a7d71e249f54ef98f123be283fc74720fd1cbe3c4872ea1a7162486953fd86be52d28a4c72122914f963a294bca7c71d6ca33513386b65102790c78522652e163908f20858319ec5c241c983920b028d9c20d23654f760df8f3e83cf1a3c1a080cb21ae079c12d8ab5076a01b4992425d850a0972804c67b170a076c80453d78dd22de29ddc6870d9d4ebe3098b72a3bb0e8c44c86fb0902183c98991dd1e414e463ac8ef2a71b43cc3f153758afa50429b9c33b22154d961f78898a68f0da42dc8f4e87a718841e95115852a1e0c24d80d122293cfe1b28f3ea6831a4c9a353318eb25112993c3f90432479a98bc8d111ae24747cd864b06114c2e2488474a22b445416e4f8f8cfe3e3a983c33f20014c1618e89fca6071aa49c4530186d23e82851d0a3084d499e19b828b03ce499a97ac1111e5e103432b83370b6612c4a5181bf0516) (ReplayFast.packedGroup 6 0xcf4a7c88aa8c972da40108a95084e22aa215c93d1ff20b02213c32126ad0d0e3de8b6884cf008454a826706862d9c87b8b690856109c19089f12202215c10f8ef3225a0d9c795873b215a298a213c34316ce099c87b8b690c9627c410f83671e5607cc213910104ce2d8447b886300422a542158ef31f420c0c378873b16b6001c32385ff1e6a183c8db8b528c97218c8808021152a0864181842714c64d5c790442784ce0d0c5b3912d21ee2da21a1d02d16d244041338b6111d6008454a8783220e0854325864d043227c41a186931dae0d1c9a08a2f0f3e2c3c8008ef10aea162c39286f7158a2d4c5a193b7084e2e1424e88d310ee2bb430894490e8e2d6c4d789311661441e1338b61205a2da434e88eb00422a543c1833f260e09d47788ac5161e2d4c33985cd229220a41fb8b430b164d0498481db13e140b61338b6111d60cfc98382751de22b145878b53170a184481647db87ee0fd43ed510180422a5486dc291145e0a544554f2188562da2133c26715ae2d4a133c2670cae50ca133c267168624fc4758021152a436c5628f2113e2441c5b383212201441e8838f530c1e0b0451751018cf21c6c847c57b0f313c8686d8ac50cf2099c5a186ad127e23ac7908b6727021c6c2bd908ea1b7099c5a1828900422a548148aed07f2416c8368b8313e141b62e68783043251b2133c2671bfb2b14483c6871bf9099e1338aed20b6008454a925513e2086414487830d020fd4483882916a6173c1aa8b5aa0b71a94351903396d240b69c88b5a84cf008454a925513e208641448863127e10248148ac50d0240b4341868516a62d9c38d83210f3215d42be8b0f095653242b8826716d203dc6e989aea05b124c44c4e0b86764e026c2c28b0d1212c48808572920f173433c83f51051134e1b084d28fb751a457644a786921eda1d9c02108562a521b9d12d05ed0c5610f8f2a804342cc010811b168500862538ac5062a27c43ed8b6921ba2d9c33f835d021e044c08b832b135e484c01184051c16361403189070b1e2c3c38e8373145e40b4191868d00420ecc11a86f10dee110c576839d08ca4a8a483c0632426241c18a89f11cc60c8c11f8a2f1c660c9c0f586590766111a705d213062a15d4a83852f0762382c27980cb004240b2705c2330e6a40b26c2c32b21ba2d9c1ae8907062a27c48198e63026e343a253c7db16d20c542088117094e01cc82d44a78fb62da41ae90dd16ce15ec1958907094e41b473144a7862a27c403287db16d20d742a590dd16ce15ec19583f7082203dc483812d0266165425e906d1c16361407881bd10421ffc06180bd21ea129c901506d862a40cc4f8505b86ba0cac86e8b67120e0c544f88d0f20670c8c1b98a2e8fb71f6c2d1810f135d1f6e1958359062a27c43ed8b670cfe045c08980f72426008c83d86f9053a28bc81683230e3e008483c8ac4a05b2d4c9098907062a27c451781ef0646076c71347db81ee0c544f883330fb6488c5a9902d1ea2400458794db158940b69118b5303b64c223edc3330f02241c18a89f112ea25cc2ba85930b1a16448168ac511a62c3c44886811de22d4c39083a329b63a949fd87daa05b23344a1855b0ab2191437287ae9e471a8c791500f9f422d6a483cf81135e241c5b48351297e298a483d00f0e02241a807c349045241b27ccc10f229d3e0608790b2924b0fe4492463b8d5218ea795c6b71f313ca63ad8759166249045ad431586620c5276dc35b1db50c561ac8223062a2d9c3498f80862b088c18a90db16d243dc344828b20660e2a2c6c575224e156c58783f70b1a2b12230c78927e90cf624d8b31093a2d0c7638aed0dda126432683f31e5615ac2b889af067a03dc1a7830a867b165c3728f9b129e1ebc1a68a63116e26bc43086e90b66118459890f709362d9c587900f254e2b1419e94e713e1118624c8461125704442b844618932099c2dc8b690b66165c1b083f30cd2197c57686a516620a249b5827304de2d6c03a81f307864f9444e8460916f0d3c2d587ae8e230a543be86ef29f23e6c5b48601860610ae3c3878306923e8445b8ea116b6165c4d785cf0b724f8c2e08b4316622bb41fc849f0d4644b4531829512561c442158b670f1e1c6c38f879116a628bc7c990fb11a64f844f8442b8d460f0c3a5849f07f2173c3c188cf13e2086421587e327263c9c16b86008857233c4f8866d0cf619d4340879d22762d4c5b0842b1589226e35183c30b9e1f8c75b8f27113648049024ea18696399e8968a62916f0d2482d44bf8e3e0c7c1488349158a19f445b87990aea15f458792bd095615c432b865f1cce2da42dc87b3135e1d7425f4e67a86643da45bc349127a24d445b8b69069e0d344d78a63037e538457686a507ea19f43c190f7054e27c410c94e727e617345ad93e916a522de49e889f12760d24a358b31116e399c4d785b9234e15b45ad858528562c3a733c34928d62cc435b834b14c652a47508b610b2e16d457683f50d3e120c22d83c1078614545ad48b7869251ac598878309321bfc9ec8fff16b64dac4d784bf8696298a152c2a51de62da2152cf2921ed047e119872f09620a9425f829f26fe197c816811e8e73103c45b47339b12133c733472d87fe4c2a119c233052e1ccc39687390de22c8458649c98c264812399c9c90e65447624f80fd0abd)) (q (ReplayFast.packedGroup 6 0x2d847a98a2f0e4a15544d78601067e4c1c0df8ef1158a2d4c9da8679084918061bc8b6103722d9c2ba88bc8aab06e45b385a1161e099c3ea80210aaa2a521bcc5a1161e06e45b382670faa008454a8379135e1556a24855486f3168458781b916ce099c45a88970faa180453182ef145e1c941bc89f10cea0cfc98381bf1de22b145a98577276a109607b93fe86f3109459880df0ec61684587837916d206e45b382670faa4d0446785750dee3e9457685bd25a518060108a95037e180410c89f10d270d949b9460186f22da43a48021152a0a5434e85a1161e12740dc8b670f060cfc9838ef1158a2d4c1fb86730b9a1c848f345a1837209d45b344a7893a42da212c37916d2166c0dc8b6704ce1f542128ac5120209d4587442583720ece9838b6686f306e45b38021152a1e0c1d9866d0d261a2c342869113e22d4c5b08ac5043217341fb85a115da18045988425093e26bc90f84a706f2298c49187e3052a1d3c430891d23a21c84517917f161d1806a8485a183722d9c1d98691158a0fdc3458b530b9a008454a869313e208643428b610ca2099c3ea869f29ce21843008b311e8226bc07e85a10abe1bb4750830a8c030ecc33681b916ce1a2c5a985cd0d222b141fb8021152a1e0c34989f104321a145b0869f0fc6220c32882670faa51042cc85750aee242458783c107862d6c3ac86070c1e0fac1f882c109da032c51745bb8b9a52c22c6c091279d0ece0dc8b67076627c43cd87850b1a0fdc1fc8ac523322bb22c6c3b313e206e45b382670faa008454a85bb15da16340dc8b6704ce1f54a208575268116ee7eb84250f1e26ba212cb31093e099c3ea8021152a03f4a82855e87670ecc0dc8b6700422a5410c913b145e0a4418e85bb084a1b6c576860110be44c418184a7135d1b6e0108a9503722d9c13387d50db61636598943b135e03f49df85a1161e1634398879c8db706e45b382670faa51042ba90688c03008454a87830d6a3f5c598849f123a1cec3a787b306c6298a2ddc1b916ce0fdc2aad307158910960dc8b6704ce1f542e685cf0dd22d4c5ad9097217a15d49e443b383720ecc5b343798d3e1a6c576837916b50ece89d8f9f145e1c94587433580de111a0dcc1b9066a0dcc2128b688373008454a878313e20c842aa87a914c60a542dd81b9161e1c7424e906f1f1e24ec4d790f30dbe2d6a0dcc5bb00422a543d48a63052a27c42aa86db158a19fc19082190b1e06e41848f9b12821e6487a871b0f6d06e62dd8021152a1ea4531829513e20ecc5b085550cfe0c8410c897512e603fc07e8101135e06fc1b481b90dbe2d6c30083f90aa62bb42e084a71d1d180634d8021152a1e0c48688610c011b7e1b482670faa1d6495994470dbe2cc22ddc7a914c627c41d98b610aaa19fc0108a95043216ec07e85510a9e26bc1b48857201d249619b8ece90af008454a82950f06173c34d874d0f22479a2ddc021152a1ea453189f107662d842aa867f064208642dd905c8f6f1edc51745bb80422a5414a830910be3f1c13387d50b2e215c57685c10b7626bc598834b282d215e1fc869f27ae157a3d4c9f1225a15521d9c021152a086419085552952298c14a83b306063e6c4a086db158a19fc3d4879921ea41bc38d8a2f161e1ede8278b528f5315540108a952952298c14a83b304320c84181885f0f061e447948ef287670ecc2aac34316c215542bd8dfc8dbb1b84850455586862d845b48021152a099c3ea8555124a2bb436e83f7281a2b1236ec67f064208642ae855b0dba1bb43d6845c8aab0d0c5b08b690cfe008454a832104321e0c07e89af037e3cfc19b8a2f05221c7c87a845d127a1ea43d687ab1cba1ba42aa890c866b099c3ea8021152a0cd44d78b8301fa2b141fb857b0db6156c2d18b68866b0cd45c18ac4866b06fc19a86db06863cfc5b046dfa8822bb236dc021152a1b6c19086df13e11b6e2bd83f704ce1f540108a950f6e26bc07e86da8f6f15ec49387b7093e215a493c57b07ee099c3ea86dd2336155a42bc2670faa008454a944115da129c90f916b14c51b7e36f89af0af6099c3ea878f15da51043dbd43b16611e3e1b487b68dbf0fdc13387d500422a54a2480fd161e3b5c5b3857b0db753cc2ad8b310b2e16843ad8eeb15d91b6692a90f6884b43dc3448267112e0ceca2a90c111322b1403184810cfa15ec2124457873e435c5a983a3158a1a5403884472796101219ec39f0746435c5a9429f853e0b5666d8b66853f2bb414d8a63135e2da488289471d7a0a8414f870b0f12008454a842721ee27c479d936c823f0b542d984b100422a5488791d902222b1458791771e5e19f438e8aed0cc61e6449e89351dc60cf45178233023e4dfc5ad84610b9e1a8c3ad94e716d227c497a90f6867b04442d9910f00422a5425f91d113e250ec5b48d8521ed09065b4834316c2008454a87830c96215c4938f21067a1b6436d86df0e3a1e3c1818b0f10c23e6c7618ec120a2210447a890d129e27c40e8860f0c421ebc1208b5b04f217f4814845715d93c860108a95069a22aa493c34316c2008454a832124ce27c242bc021152a086487d89f08c971a844938b5a867b0d0c5b08021152a499c4f8867f067a436c22e433d86862d844938575209e2c3c1a18b6124ce27c45ad8b690e8a173c33f8021152a1e0c3258861121a) (q (ReplayFast.packedGroup 6 0x173c5a983d316b50856562867d0e3a10940108a95042a2d4c8ee868913e20864190904a842b1ab414486a5158a0fd40108a950f06099c7ce868307a6226437d8b5b0902183c3a2845f116e01d44a588f5121a248410a922e85ab06e45a1829f166216c482f429f83722d0c0748589158a16145878575023e26bc2128021152a0b54576829f06e60c7c19e8a2e86e7008454a94111ccd0cf633e8267112e008454a832113e20cf4989940109024c0c5b0429f95da0fd424d867d0e3a06e45a18021152a1e0c13388b516d20d0c83f86a516c2252c4a387d30f320c6c18f8321145e27c414f8689209a46a45a942d583722d0c0748585161e15d408f89af084a008454a82d516d20dcc51782911fc90dce1a18b610d5606e45a180e90b0a2c3c38e8575023e26bc0108a9505de298c7c7912113e104261a18b6103722d0c0748585161e15d408f89af084a1e240108a9501ee045408c810885ab06e45a180e90b0a2c3c38e811f135e10940108a950b6a51a485e873b0eba2d6c53185cf222909060dc8b4301d21614587871d023e26bc2128021152a165c1208b69217a2d6c2e782d51662169c3a58aed28d21d7488a8a6285ab165c120905f16d109062cb81b9168603a42c28b0f0aea047c4d784250f12008454a87a70b5216ac1a18b3115da2d8425884091d8a528c07b811502133cc4a2b936d13e103a60dc8b4301d203dc08f89af084a008454a810913e2244442f8fc705aa28bc1488373225a1adc531946304810dce07480f700422a5408f89af084a04244f889111f360b54517871f0522253c42f8fc7109a0c840dc8b4316d243dc22b837314c5115e1448021152a0a4408f89af084a06e45a182b903a2076c9c18b5326fa192c1aa859716b60de63a287ae85ab03a407b8021152a047c4d78425021227c44888f9b129e217c7e382d505de2da408f89af084a06e45a18021152a298c14a8373a20a1d245768ec721222cc216ac0e901ee008454a811f135e109408489f11222217c7e381b9168644b435b8a6328c60a54120d417166104260dc8b4301d2045408c8f31023e1e241208a2f06e604249b68b610686532437f946882132bb40dc8b4301d2045408c8f31023e26bc3c48b8306822b141b9936d16c2125c1a1848325f644b45988f4b14c603446e387971bbd03a608f81b9168603a416a8a2f046604241b9c3410812197c3348657187e0e04a6242d583722d0c0748403023e26bc2128021152a1c7c12089f104320b548e88b0f10c23e6c95e8597129e06e45a18403158a19f42048aed07e6008454a878320b63c3437085cf0f5e40ca120c379055e0dca074c11f135e10940dc8b4304ce22fc0108a950ade15c42cb8499095612e42588b0f166209044f884b714c603a4068874f0a1e115c517831f06f2504489e857d15da2b141e1869516b61abc755445783722d0c2558b0f09722e0c1a090fb158a115c1cb857d1bb912de12089f1225a0de636c8b68848306e45a1857109562c3c38e84b109321bdc08f89af084a08c40848241145e0de4531442580422a541a78ea116d10de65988021152a0a443c191d110be4f649b58b5a85ab008454a82910cfe0c8410c81b916862b1425f857d08b90a967c587890ada15c4204840d081e172c9f7875d0e1d09065988021152a0424517829113e20c8410c811f135e0d2c7ca80d10e9e2152084c2a513e219fc0108a950642086408f89af03722d0c13388bf02122cc416a849909562c3c12084b706f215bc97e859705de298c0688f8f0e9e10942868bfb099604f45e744b7823e27c40108a95064226bc10c867f02120b5424c8b31054a2d4c2e688ab084b008454a832104321092120c11f13e2008454a8321135e086433f810905aa126459882a504822d4c2e682ef14c610963a78710821306e45a18021152a12c47638109218e15c457685970b622b14206840f16d24c941a7872f2096173c5ad4241854a008454a89f10642047c4d781b916860b542558b0f04822b142be833702a605549c391732755090608f8021152a0c8416a824100de0cdc0aa424183722d0c25c84991662008454a83210432047c4d78425048244b453180e901a21d3c388833717f510960dc8b43097212dc01181e509562c3c37f870d0cfe008454a832104321e0c56293a912b615f432c8b611f1e41bc0e7834314c624d410187db261e2d6a1bcc4b70972195c39c42d583722d0c7c58021152a08644d790c70ada15c45628409081a103c57685cb264a475477b8a6316b63e542e786a322710a960dc8b430e3e1c7438d8a2f161e2d4c25580cb077613ca08fc1b91686047c51782d5054a047c517834316c20dde0df83371e7d0a960dc949b1685047e0dc8b430222008454a837916ce0c7c08f8b31054a2c3ca578585257a12fca4c85b915da2da436c86db13e10a960dc8b4302220de45b38021152a0c7c08f8b3106ee526421285a115da1bfc19d89f11ffe2da436d82a5097d1b6e8e886019d7e41fa1bbc1b91686008454a831f023e2cc414881110aea162425f8eed28222da41bb8a628b4306e45a1811106f22d9c25e81bf055e054c212855589720332212c1b91686008454a831f023e2cc41488111218e15b456284bf0b7215f47768b6886f3162ca5a833f0cae506c3d041b984ce22d444b87d503722d9c2d08b0f06f2) (ReplayFast.packedGroup 6 0x2ffc5e1817d24e53b0e018802f18d20ba45ff4ea1904206f4733c389186d37f62fd8cc49bf3050464748ab8cc6194c45591729bbf03c405d4ddd96ea08c40334b87808a4ab49628cbd08b20f8465d4b7d821a3cc25b9c7ad05d928fe0438093177528ee1798cda93fb184c01049e593ca05740af8bb293f32fe40508bda90df1bd4329886e93cb2fcc0b88bb4935f176c2ec80570146008a4bac29508bb086422e49739f824a4a42bc81f03651f6e5b08aa3260a28fa374cbf7181a17ec60042ed93ca199438585d50ca61bd46fc879f0fb632a442b837f06220bb49228c5f050a25ca176cdf913ca1f6c42b837f19721c2c33283110dea194c3cf82f512ea2dd41678c5f19521ba438585d50bb645d4176823f175e05240978ce918521e5c17e8aa292eb0a2c36f48579bf2279437a86530f3e196c367885705ea1b7a42bc9e50fb637e465486f50ca61e7c332870b0baa491462f8255217625ca3edc85713ca194c3ed897505ea1bec5be49758e1637e4332837f062209e437a86530f3e175492289751bba2dcc54f8a3b050a0c7c3e989f88fb7215c37a86531bf21e7c3748cdb13ca196c33285d50bb61b3c5be8b8705ea377c0f68a3b153e095418f87db189d215e37a86531bf21e7c4fe86e919b619942ea85db10ae26bc17a81ed1bbe37f412a8b610d8631e26fec6f50ca61e7c4d7828516c21b041f68c969bf31ba466d8df8970f26bc5c349fd8dd2336c4fe8df98cb619941c2837b04dd377e32d86650e1642ec1ac838504dd27f637a86fd13ca1dec6ee86530f3e1b7a176c2ed13f937764f286530df502fe8af853f11861ffc05f928f17dd371e6c58cc69b0b361461c4b7d90ae17542eb8021275e2df26c5ccd90bf631b26c2cc2d0bf6311a66dc5d70bb6081a61fccbb0bc231525e7cba1174e13345c649af8baa175c4d74b43a4862f524f1c9e3188d2a563908b42917f22fc64149fb97b649a460a47db96e61f6c51d49f18cca1c2c54a49758baa28fc551828512e927964f2865b0cca175c37485db040e09bc53385d516ae27c4307870b0ca61bd417a8385050a28cc3cf831113ea0a3c3918b6b16c240224f2c9f10c1e1ba433285d50ca61bd417a837f06f649143cf825516ae299c5198b6b13ea0a3c391832320110bb64fd89d105da27924f8c5d70baa27c431a49c18ca62262374c6e913821bd49a44b7f9086090a5bbc2c123ae47425bac5d50bb607aa5b8c0210c262d7a5b4cc57172a106c6294b679742107465e4b5b985e08e461949c193821ba44f8c65326c927064f886e913822da41778b6716b632a25b4c9f10dd219945b482ef16ce32a48a08b6096d31ba4332865305de0a2c5b3924504a9270637489c116cf196c3298fae938327c437486650e16175465482ef248a317c4e0812f062e2d9c4b9cb6112e628fa5b0cb611fbd2d9e3328653051609525b0c3230642284a4e0c9f1248a317c65486650ca62ebc12d823f13fa27048a08fdc96b749148ac8a3e96a72e74647841b192d2d0e33b94ee96633f8c5b54b0f972630bc11d8c2a95db07ac1638258958b304460a823b17212a5698a831694c70e7c2784a3d8cb6194c3694a2f9892178463449f193e20a2437449f18c1e1ba432d86530d9d278e9288c2a935f4e8c5bb497592e627f418e8c4e924f194ca3246e98dd2194c37a82ef124e21bc51f492796ca0bcc42b85d70baa18d417786e9124e0cec9228c5f0baa0cfc4b949278bae1754179863516ca215c177924518be1ba433286530dea45046549159124e1e7c4b9cb7703b627f2493cca90cca194c3cd825504b62a8c1bf922b19720bf461446e996ca19942ea85d705e60bbc31a88570dd2249c8a08ca9063e1f04550492796ca0bcc17786e90bae175431a8857248a317c19d892703b61f044fd495b8e9617fa493cb650baa0bcc49343358cc6194c19a49278f822dd215cc291063e0ae2491c29110e922fe5ed84cd18f922f632986f50282050c3d248ab828610fa42bc5d710ae185c3088b7e90af17542eb8b7116e909262ea85db049207aa40dd26519d11f6e0ed89f88fa70a44391821903b640ec3dbd01705711ea662d85e119811ce6054928a8e5f1e7c49447119fe600822c5c6ad0b15198632c86610d9d1ba63e08a3c8dc303c40d946df92522da21b6c929004108be14b91ca824308bc090836c8db30a5c01042ff85fe1e62357c5430ef5192e25892088b630f8c1f684748b43189ca0a458b8d120a1c7d586d300ea533a286cb2f0b362d02282c701273112fe25887891e621c3a25bc04500f1115e14a881a884b12c46fc43b39cd2362c2668e7886e703dc91e434592922134148831d22510d0e1a69410867b0d2c4f142d589561614a64429f8b36127c28290c90616251c32387ae84cf127c9de424187fe506210ac2910e3e11720dcc7470b521eba08fc74b1e45042611987890cc6103ca1640e98f1250bc2b9402183722d0c0108a95023e26bc21280e916ce162c9a0909713e22d4c33d8109042a2b1412082910e4647440ed886110be3fe442691250bce0afc587839f016a1cc4805424183722d0c0748b670b1628bc1a29308842b03a41d9410986360c7498440e983722d0c14f8b3101d210247628fd7021103a614f8b31048206e45a180e90b0a2c3c2c48575023e26bc57682d516d20d0c5b082150b9a)))) (q (q (ReplayFast.packedGroup 6 0x21165ff88ab108a306a455c28117c6028c5be48459e422d9c1408be30cc6194c37a80f7108a04fc09d813d0326330422387a51f9a031c823484581ee3c840ad8b6705022f8c33187090cca1c2c32985db0bb21bd461b80ed1dda33044228147191e0c5c3d288ab18fa32f421f8fcd036a031c275881f07c61fc465d92ab22262f0a63ec3e119763eec2818ddc9157175c04a8093010e32f463e8bc307c2069465d83ef1956098c66282fd18d217ec548484582b630dc77680f7174205547a0884511553d069308ba09ddb03b47764f2182b60a045f1854b0222306c7c5809f029604fc0a48c8f186e2e840468b7522f5377e1408be302ba059460d89af1785330e2ea85d724ad314e0508f30970f194c9134b679986377c6608b871836153433187090ad6175432985db16ce1e6c8c88c5296cf198c3298ddf1e42111c66087090ad62d9c7e64c5383de314c59e8a2703b627a25b3cddf0dea1c242758cc1170e306c79086630ca6111c661854d0ad62ae41f68b669e43330c6ef8cc1170e306c2a686630e1215ac1408be30ca61bd40a38c8f0f4a1e5c5a24b8785022f8c5c3812f17412e1e1408be3135e2f0c6618127186e05b45c387f122d13b0e07681b49bbf330c1408be31bbe32fc099814b027e052460d8c8f186e2e840b180f51d85377e1f6828117c6377c09f8c369bbf32f4661828117c602546ef8c1b02c631d4629814b029206dc6478ba1104208fc786cfb724f13bb61408be3029605246478ba11d87497c5bac231047e2dd46294df98a720a5c29e4ddf850204cc5f147f7808e023c03342818502377c63e87f7186e03c47f588231bf23b0a750c67923bd399e22583c49bf3377c63e82130fee30dc04980f11bf2009c3ee47f79bbe31f43fb82811d423edc05a86630e12194c37a812b025204b46478ba1088e330427987a5047a023c033804517864cec2b58fcc9bbf1fdc75087ff0baa176c6ef8ba100a2456c09a8c53191e0adc0948f209bbf1fdc7508fb71cce377c5e1804500ce08c45ba8c53047e323c7868e671d423edc6ef8bc3008a019c118828116ea314c1f78cc5042237e4013865b0cca03c47ba880f1dda3cd61bf82769bbf377c3fb8ea10ffe015c1c48f21986e03c405d80991e61399e0468e669e1b04ac61b4ddf855e491462982b71e191fde6ef8c371d423edc60d87f717423c841c48c7c9e43023c42292789bbf306c3fb8ba11d423edc078927b1e4221144558c8e8fef306c04e8df905023a843ff8ddf186e03c405d82af248a314c3fb82111d870fbc6624df980623b0c66d8c689bbf377c6fc8f21813a3a843ff80bb055e0adc9228c529bbf0a040798ddd87da32fa3fbcc1b013a3a843ff8c3701e202ec157924518a60adc64787f711570e1463e47f7986e03c460d802701261f743fa87f726562f0a408c2e519b51fde0138c3701e2024c60d8281016a1c2438585db0bb2013c01180b311be330c0b189f685033a844168027050231a401888110fee31f410588ab186e03c465e86c71f9d22ae3fb82810cb619941c0826e908b17542ed8231047607ac62947f79d4220b41408c6910223edc3fb8bc311562e840228ddd186e019c1188b75108a314a6eec7f7178622ac5d080451d4220b41408c69102200c47db802701e2377462982090fba208c0da816b1e4122ae3fb8bc31d4220b41408c69102200c401385d50bb6456c6298209115604d460d804b028230dc078815f25d922ae2ed85d522b6314c1408c691d4220b43ff8c8f056e49fc11888ab00a2306c04e80bb01e2399a455c6630ca601cc21f81370286306c61b8849813a377a3fbcea1105a0a0463488110ffe22ac62987f7186e03c4424804f1e6202647948c8f1e570adc05d4f298cc6194c126814d087e45ca424c28118d23a8441688111156314c5d088491e1b0e1464748ab9d423edc2ea85db248a07ac8ad82af04622e848c4927901d6306c39c8bfe8fef3a84416828118d2314c3fb8ba1108b21146478849847e49fa422cba11d4220b41408c6910223edc0958145183633045b392ce8fef050445587f7191d204665e85d50bb6025c0458091012a31f45e18ba1186e05048ad88ab191e314c3fbc23124fd0a0665e8281012e022c63e826317850a061408cdb05d22ffc0758ec3004e1f747ba8845101e3bb47868c7c8503336c1728cab05d22ffc2ea85db1e52204440788490fee0a0463e8263178605f4a39807b174211448ad8cbb18a60f941088cc48503336c2ea85d70bb6083c1098c53198a4a240f5863504621aec1404f2999b60b9465582e917fe0b4432d86651dda49cc63e8273030205cc1098cc31836331494c8cbb07e2463c65f4ea1804e196c332880b1d42336c17482e51dda0b447618bff195631f4939827301d606040b98cc318364cec94c8cbd1976025c8c787d9197e084c791c3f119893c861bf8caa9d433a846558f2106fe31f2790cea119563c84634820b0062009c7918c3701e21f62791cea1070232aa790c093070230da786c0970d8e0a0a750cea10cb619941a4826e9d430d2437e865b1d421ecc1764ea1869231a441a88210cca1c2c2eb8389070a30dc18880f11d423c841f783e11e1a3312790ccbd012a06f2786ccbb0bf607ec1a68a909def02540da4ea1807a082c7508c7c9ddb175c2ed820704c20ba413182d11956) (ReplayFast.packedGroup 6 0x25400184e924da0efc5d38133082230849678fdd0fdd000e0008fe519920a0409083e719a6025493e8be9004e4aec030400182423f947f182810baa17640008411077e06ec00188a701ea12f46618f9e800709fc0908fe5000210440dd85d50bb20efc27484bd1fc60a0407a85d7026e05342c889f100122f4c5ef8961000625dc4ac896f12e20c7c17e8613017e20445f04961914e03d47ed41bb82420f9c14080950126377c9388c81050a45ca000c12104fe0f9c7f282810bae000404a80931bbe49c4640843b04c6371c560400184fe04847f18fe50002229c14080f51b1606ec6618bc70fb201047db88ad259e0f9c8c18fce83770a0407a81210baa175c2ec926d087606ec5f283bf104612f47e187dd0a720f0c4b04bc7914e0a0407a8cc3008222b45e341bb889604841f382810baa17649368be717ca11445d881bb22f1362e7f288a7050203d401387dd00c3208c0304bc782420f9c8c18ba480c306f41404001914e0a0407a812107ce17542ec8061097a0efc21d927119861f640208fb7115a12246638ba5259e307c03492e900022f1c28187391809330e0138029004a3ebc5c648a79e822f8c9254061850203d409083e71986362c0308489114e3f0c970406189ee0a0407a812107ce198c33285d50bb2331c01984fd0a06335c60287ed183e3f7c5f3926d18a637f40304d8b82420f9c140870b0baa176c37a80950126377c9388cc7190237f421d915b029a2f9c62b82cf192e0adc50b4cc381ea14e44608885198602540498ddf198e32041e582631b15330e29c88c7198600146634fe587be04827f1c12107be0a0409083e719b2025407a85d50bb2333c0198fe3175e00943ec80410fba3edc4568823036a056c7f283bf082201a4974848900862f3422580829fcb0a0407a812104fe0f9c7f18baf19b202546678033004a1f7441181b502b61f643ff84bd09d21f7c5f784f719824d1404c80e29fc7333c0198281024209fc1f38cd9012a03d42ea85d924da10ec5f783bf004e12f43ef87d919821ffc55d92af18513f7e04e91b09fbb22b48c14fcf97ce04cc60f4fb18bae176c63a900318aa081c28182e917e93ebe63a8b949f3f3dd446392e09bfb13dc28184fd180a335c0d09386998712247d885388f3b057c955427f82420fac3ce405f837a017c13f479d82420f9c3ce4c07812602345cc47b181ea03b4603479d85021ec46ef81211bfa1e746618bcd19ca317c644802d01ea00a41078fda9987196c329879d0da21bf437a8cc30ef600823cec6fd0cb6194c37a837f20821e7401086cd0f6624a23d8c12105020f7c3d84f41806600c46354f2381ea3fc23d8c6fd0cb61c2432986f520821e7401086cd0db2330c49487b10f66069479084ef018e26bc9788cc49e432c34776c7c1162137f633187090baa176c2ec81eb03da42e486c83be9bbf02549434ddd9616184c5844cc59852336460693e7198333949468cce997f013c02b81568e5f30d46158263185a070404c8bd50e121c2c5f980b305ae04d40fa8c330ffa3caa140c1210e5e0a0265dc6c124751cbe09083e90e5d31a63de8a648e5f04841f58c690e5d323e1c087b28e5f194c32d86cd20821bf437a8021070e3bcc3974c7d8d9a21121c1c6fd0cb60e0c3d94c6987ce048261bc34d05d92df60858b7c983703aca0347f990721fe25ffc17707062e7a5f1c2e919b50a061f483eb05012f0e190879897431e5c6194b758a063fb25b3cce7199614246044abb815248a2140cc47187a1bf437a82809327140c7dd48ab957629cc07e899285031dec3b6802082430a045f1812109ee2d9c65f88ab0266052c09f81491836323c61b8ba101ea2dd493d87e91f8637e2455c28117c622ac0508b670e121bd466084eb291e3772455c12116ce1bf433187090ca61bd45ff852d11562f0c66084eb18d21e9477f8fcc98d32d9c4558cc105022f8c0908bc30dea1c242758cab186e13dc098814718d2306a5b3c1210a822d9a634cba1011a3eea5b3c28117c604845b3851717fe22ac6608bc31bba031463e83e31976175c6628c69197933160908b670a2e33145ff4cab8cc6194c37a8caa9bbb194c79880cd066a46447e64c6999b64b646fe8c6898fb31f4329812116ce145c5ff88ab0dea0b446ee87a5178633043318fcd07da10fa6eec28117c604f40988147186e306c5d0808d1fcd33164558b86997b45c45ae4c7d8a820482422ccc3004104861408be302424e1c5ff88ab198221146348c7d07c632ec1f88cc50bf62f0c6ee80c7197931f61408be302424e1c5ff88ab291e31f26eec6630ca61bd41f6843f0f3a3f3265ec28117c604849c38bff11563cc419a8cc10ca6175c37a879d167e2b042bd8b5c908b0a045f18121270e2ffc5b38bc3108a336a63ec28117c604849c38bff1156330433187090ca61bd42758c7d186e32ae09d813d088e1e947e64c7d8dea1c241408be302424e1c5ff88ab09d632fc6608b670ca6175c6ef899f134e268c2bb850313220e6465d48ab85022f8c09988aa97870a045f185db0bb2523c91088ab827e306c61b8ddf1dd9211637e865b0b8e0b943d9412196ce0a045f186630e12199432985d70dea211405087ed01ca068c0d08f3118360484655806100de05240a38cc10ae2323c3d282fd1f9a2a4427583e319760ba463485fb1e45)) (q (ReplayFast.packedGroup 6 0x58400a87cd136a223c40c81a125520f240828599175500360d8814e801306ec04a8001073e17542ed915b001a377c7948c57009e098c64b8c6d03ea093460f800918a609945f38caf056e0584784424d8bb617548ad8c5700020e7c331865324562f9c93f8231085201ca004c095001a301460f815d078a025400681bb1bbe013c798809904c631b401d80d305ae00220fac095001a00042ed81bb0baa456c62b8ddf04c631b40e0804f1e6202641cf8f29007620ac4178803049a30140fa8008849b325c6298f2b17cd07d601e82d703e900362ed81bb0baa456c043800107de00345e68bb70bc20f841f6824d19b609841688be317822f245e281b100021bf438485d5176614b4281924d02ce2ec44d2922b034d0936043800d07da2f241f08bc5000206ec1f78bcd0bb617548ad8bb70bc21bf42eb86f5177217ec126877b16d909361f7876d1799048601d827e801b0f8432981bb001a04d437a81370f4a00041cf922b0e1213cc331933b0ad62aec07b804f1e62026413183ef0bb617548ad808700761bf42eb8531049a112c090828107562f445f68bd717b22f942f085fb0a122cda140cc0919ce05a414043ab807600042ea84cf017a1ff4401888510fe10d45828b1b0af60eaa21ac001073e30fc9548a2e8243303462f812117de32a466781690a120adc8ab424d809e3cc4085808281b71d2414a829e801b013c79881bb04c60fbc2ed85d522b600d437e870b086a10ec0418265123e1fbc1f080db11be0034a1e8c5d16e6314206dc0990002198c384870b0bae2fc40598bf517ee3004374814903820e348dc8a910ae21e6c41a400d80021fbc2f0804f087606ec0418f3104c61bf4384870b0baa175c37a8c5311be036c074943d07c20bb40068bed17b220345f2400d809e020c37e943d05da1c2c37a870901d200042f0815b1e62026413185d50bae003415b824d19463194649880d95ca17ec5a4424d800217840278f310132098c01d814d049a01cc208880d110221c441c8807017a133c6388ccb038246e2406c00107560e9c267838d1995003601d803d0baa02ec3fe8803102a20bc94d81df182631cc0068ae502091fbe0dd804f08760994041843507de1bf46068cb911be50f45b98cea887710d40278f31013206ec1f785db0baa456c37e865b089611ac233843b0fde09943dc8b7319711fbe2ed81bb0baa456c1f7804f1e62026421a844b08d6119c21d880d02c61fba406c2630002304c6088c1d25520704446883923711fbe2ed81bb0baa456c225846b08ce1c2c37e8263007a00041cf865b0cca175c13287b90632020417687ef145e178461f92a918a217ec4468a9110720d340fd47ef8baa26a23cdc001005617542eb81c10bc21f240808b4888771c2c37a86fd0e1203a40dd8263006a000401586650baa175c6398c5d184a302c6668ceb038210ec1c685e10bf64aa44da8b49110e067c3e4831902022a6a21dc16104ca32da21ac43502b605740b4917908d6309213fc27f01a910d60dd804f1e6209941e280990376098c01d80d307c210d416b8cad085a0fb46594435813231ac21683ed18dd0f16404916886a70bf41a94281819e00ec000844b08d6119c5b38ccb01aa0e3413fc80f11160f120ddc093012a1c243858a3f180e32040278f310376033c13f8c85026e0524059427f81260254640800104fe13241f68c8284ff301c51f8575009e3cc4000839f0e121bd413f80c709e509fe0498c07147e025464081bb04fe056c0b4917908d6321a13fc5750376033c0278f310132196c38486650e1609fc1408c872676069460a80b3063231ec13786650baa194c0a380c518f23c2c17e8c4b04aa282c54081db13950a060db881f1012493c28483e118fd09fe37e870922f2523c23584672222321c298899b05d906ee0278f3113f22fe455d88df182a321c0b181bb255e1ffc41081b683772fe455d870b0dea1bf438488df01d2013c79889f9000212f42678c85086a45cc3cd8594824330a45e6933b19d5000609083e9000102fe04692af228e4b3a030c09d02be4a52004c265195d000e99680c2800304841f585d50bb600040048ce50006084c1068c8318de456c0dd8cda80130024000812104fe0a042ea85db0bb201841098211017e10ec1df84bd07be13a466d82e517c61fbc8ad8bf918fe140c8d647ef97ae31445fa8c550136059c5ba44e98baa176c630915b200502fe0008061041a002414080bf00120004030821104261fbc01e8be309d11fbe33285d50ca6176c6258aed248913a666d82d105ca0a0413181bb17ae2e546288bf5176e059ca398ed324e506ee2ea85db03d6092494490c1108902fe05f803f007a17542ed8bd918c22e5c8018bf7248a07ac1578231231220840da816502ce2ee41328c66817f00fc01e85d50bb62f8c5ec8b97200649140f582af046206ea030c009000200fc01e82810baa176c5f78061248a07ac1578231017e2ebc0ddd189258102fe0048bef050209fc000812100c217542ed85d90876456c1df8c61097a0f7c66d91ad05d23302030c03f007a0a048018cdb05ca0b441748cb9181a059c40640098002048413f83e7050231d41ef90030266336c1748003198a31d48018cdb05d200f41088fb117ea3eec608400399ca084462c4001824209fc1f382810baa17640008cd319ca) (q (ReplayFast.packedGroup 6 0x545fc8c0d22b62fd477a85e124e90056008808b07de3012008c00d001200041cf86630cca1c2c32986f5002204ec0978149028e303c62087a518660c5c00a803d187610fc0458419176a2e8453982fd02c100f6004800d002204ec2ed85d5002a456c09781471866194c37a81490f4a3104000839f07de278c01e83e10f2e303c4f285d50bae26dc5b781a704c2361201ec5db0baa456c000839f02760fbc4f1870b025e19940a383171866194c37a81490f4a175c131806507c236140628a91146a0c7c5b74015801a004409780090276051c3848663029215c46178089176a01940638c750ca61bd43d28c410cca09546158b5b238500460068009007600041cf87090dea00440948135026e2f5462084f30136133c05e87fd110a00546178089012e2ed461d83e126762df461c8c4322f20e342848e66802b00246198bd5001a00041cf870b0baa176c37a915b007a30ac167807d17690046008800d00121c2438580b300ca00545da808b07da30ea00ac7090e1602cc008800d00020e7c37a8143117a13cc00a808b07da048200ac70b0cca050418b87090cc6050c2b88001073e1bd427980650baa176c5d8801522b62eec1f69276802b000403281431796133c0a08bbf117a1c2c2ed85d90dea3bd40fa8bb680230034000839f0cc61c24332870b0baa176c2ec86f509e200448ad803d01b202cc0dd8143028222f477a8571062e00545e48bb117962efc5db84cd03eb0adc5058a1d1446008c190857b00da01bc4e940158e160034008803d01b206ec0a0870902861bd42ed85d522b63bd445e8001073e13c4045812107de00546728be918b2326c66e85e1056e4922090c7090cc615c4000839f0ca610fc7e68cd4802b176c00685d522b61c24000839f0dea13c409083e107de00545f58bd724d62fbc2648afc802b00041cf85d5099a00546678c9318aa30fc93a4015813600520ddc0090076000461e8bd5176a303c266809b0116279405e8c3b0ffa0f84404842d187103662ed85d522b61c24000839f0dea13c4004870b025204d461e8bd518562ed461982cf099a01f615b808b144230ec1f789e2807b176c00685d522b6002401d803d0e121c2c03280b3025209943974011801200446178c3d17aa025c04d8c3b07c230e400ac5030029004600687090e1604a40598065002203645e4850300f9036604580891902320c1f0850318fd01f65dd8bc507c249da008c01101122ec404d8015179101962ed85d92225005600084cd0a390046000839f19062f6c45f809b0a390036004803b00020e7c38486650ca61bd4006808f01b201f409083e1002231fc6178bf91906140ca618015027e05145ed88bf04b2026c8dd806513bd0056000839f0cc6194c2238015190900460068085001200441688cdb07122fcc5da8c2d05ae05861328c348023003404280090022098c1c48bb481af232c6fc401180fa0fbc06c83e1001200ec01e800102c20e2461e8c2d1b0a30e41c685030792035c4468011253d0586004838917e5048637e870907c214b203ec00d011e0244004807c81b30034047809100120fb403ecc3b0712320200ac41f09922aaa006c00d174600245c98001073e198c38486f5002a04fc0938ba90ae232ac1f184ea802b00345d185d70bb200545d5807d07c203641ee407d8e1200041cf86f5001a2e8c1f184f1179e2e3403e8b8e81b311c45d2808b171501f627b809b00122e4c01d8001073e1bf4331870b0ca61bd48c687fd1012035403e8b91025a04ac2238ba90f4a3f3408a8119097d01f60b98171173e2e2c1f08ba5012e09945cc4015801a2e8c5c786fd0e12165c00a803587c614aa00acb8d013600041cf87090dea0f945d783e3179e2e9c27885010069003600a800d171e2e3404d83c100020e7c37e87090dea0fb41f78bcf174e13c42968baf0a0600d657f853a801b2e3c00685090a062eac5d380351716022c1f68ba4806b13dc0048b930cc61c244d7803503262e9409f80970ae22e641c185c6801b003400acba5012e2e640048389172500360048b93171e00ec0068b8b01122e640938b91013e2ffc06a881311960fb46fc8ba6801b00245c98001071a0f045c786fd0e121c2c37a89af1722027c0068121089600545d5853101d204fc000839f0e121bd45d483ed0a9a2e9c27584c915f1005637e8709032604fca4783ed0a5a1712006c9af1722056c0b98175173e2eac235813f06ce523c2e440098002023404381bb001249c45c583ef04c62ebc5cb83e117460e342fd800d171e00545c8809f02ba00d41e4847d249d00d61f08ba30a060fb45d3401580020f845d1838d135e4cec5c68bab02d2142496d8918801b0234004808717161ce4004808d0376021c5c58263172e49c41f78baf07c22e8c2fd86650e16175c5c8800d173a0c5c54882fd04ca2e7a006c00d18a6002404681bb010e2e2c1318b9724e20fbc5d783e1174617ec0008249172a17841be8b910baa175c5cf816100fa26d2006c08d00122e440dd80871716098c5cb927107de2ebc1f08ba30bf6000437e865b0cca1c2c2ea85d7001a09245ca85e1002a09947988b9f0632058454889b5034203643dc8c3714d10056004808d0376021c5c58263172e2e540e0800124e20fbc5d785e1171a02741f08ba30bf60e3401a802b0baa175c0218265173e) (ReplayFast.packedGroup 6 0x163c24c84dd09b216445a68637082a008437b870d0dfe1ef43bd82d30e3e1d1c307867d08763ee418d8323063e234c46887d51ff22534214868111e6188c54989ef16b2088c188834906f11a0626c86ff0dee1dec3198b508853423421442d38e8e183c5138a17145a166c17988f30c4e3ee45018a291456234c46887d50e361a849ec88f5129a1ebc16989208c6f105417a80208bcb10542c28591169a136425486ff0e1a126437b858f0bc9188614884288bcb15d40108b33168a2b1c5e783f7179a234c3ea88f50e8e1dec2f289f30d0220a45ae86270c462d8c5aa869d17a117964a687470bca2d8c34e87af06920bcc53d8a65069a2a5a2f2c60f129a189c5ae86a106f2256c1a481f3236910562c28591169a137425484df0e1a126437b858f0aea1cf43dd8b33179e24a45a28ac7179a0fdc46988d10faa3fe444f88bb082a2bbc3528ee1069218842c589f2882b0fdc494873d0e1a1bdc2ba86ab17aa120420a85e513e61886340882917a22d745aa862129991796344828b28b91056494873d0e1a126431b86a112a22d74031828906aa2d545eb85e517a6074420a89f297af1bfc24c860f0eda3c0a5ead38913e61a044148b5d23d22d5414486d50c1e2f4e16085e51462074419b82ce97a325343d7906d06922f42414c94d0b9e1a841bc8829069208645e8d0b1152d2f3e2cd8b44979b2d147d68ac69793432c2774bc78a860082053d2c90ae2029c0664bc58d8e025c24644258b9e0f0c48440dd89623b142d780dd08491916322864127352f0e968841b23492f0604f817102092efe2ea87290e1d2eee4b78a831f0d2ee6347933c8a03027c28080d488ab115403d4bb7810a3f045724bb58e921d542a184a90d5e183c16e80cf1d692ece68b823f1c691bb6376830497630c6c9ee43798d420de23b0c5cd056e0acc9d985e680ab0154039440b821a102a293c3ef08e903761ed876101ba0fb4293440188020e725d5c35d20352e9e1ae90fd23fd2e8e49d8798971b3cb43cc4917804a00ac2bb83f70ce6428c5c648e591ca245a5d0c2ab1e892e7e1fa86730906108a5cbc77d093a422c80a4b918b523bba5c7d2531d752e3624e940497171c742bc849d280a22cc44a8025005619f48a2464b8b2e192a5bfc70923e600025bac71b1e2d1c1e38382ab0552088c8914b73823e3ccc83f4b6f8b9a1c8c147891a8497092c177921488af0d2c22b44a78f02129a3f3c08d0fcd14ee33f853a88271df42094b6d852e3c8210ac31f04290a7e3a3829e8a0b1c3428242358e3a08d25b3c63f1d49267614b899c92271d1c4894b498e3e510a59bc71d2a0523b624188ec965b1e2c86647d3863a1f4a15cc71f05712c6e2408cba960b19fc5e149298f4e24a2212c5af084922de35288b695ff1c84a7e4afd8cf2514257cc67927f1288e18e8a2295db19e49e340bb81d602ea259c4b316590c561b3831495cb0214a3949b786ce26da167c233059d17a611985e88de71bcc37a86f70de2139c1664aab8f064e1254dc21f29892a0600c943694d31e0472e4a3f8e8a3d2251ac7811e3928be391900894471c8c7b54a1d8e32437a4fcc78127f52796015909893a719cca0049b7843e3dba05dc09b017526d617480e0935f1c9c3d249a58f7e00824cdc3ff266d25de2548543123d25d63aa852c92e305ac0b38d3492df24048f18b8492c3363c24886ab07fe0f9423a447388e611bc33549398a2e039a3e7cfbf1bf1148e056883101c2039c29180aa85370a6c3e747f7847a1fda3e7c7631271154e01887cf03ed0c2e24e87490d3a0d349ca86ef23ce251c7cd87af0aa60c2a06ac15d01a90186043806092b317842668a20913b064475145fd89521d547fd445b8bfa227422d491f8e5613ba035c23f00d523b61fa869f08b51abe3aa872b0d5d237e14288bfa26a09b47879328911707c4714487f83b61c8c49d884d0571210e1479128907b1c345968022905f26cc4c4834d131920ae0cb93c0902303bc06a47e78fce49ea407c48314ed2036393860f0c221dec3a98a908fdf08a413746298e3a15e4838939c892b1a1c35384950c521b323dcc0d11bc11e6e3e080208e731b04a1a41f58cf607d2327c7270f3d135629984d4882f1c9c467441586762452209c3230cfa17340ed84171d76104c87a893d1082105448644138826107c5bf864e882f0c8c33e88e311da220c3eb88431276090c20b90f4882b105412145a18d4e1682397c32b22811ba638e859f2a051b9e14784288d2315e438e867d20e224022fdc3a30afa14c22acc7290be5153610c8b770d8640ea29dc34d064225d2298d0f51fde3aea295c6911fa914261ac84f386560e2a25fc02f183512ee3a494f888bb0cfc9ee427384e63c4c136443b8b3643fa21ac08129bd10a62e68fc4878b127c84f8f70875708f471243838dfe3bca1bec67d20f105e60bc81711b690c666a381751a510bf638684f0850348942ac427f89764032126c7512631092633f845c83eb17343eb883d207506ee0888f2e82c31c8482c41218cf2076c9e3406585221c942be867d00c903663b182330536118203ec3a31d75019618f86e7060900f60bb9292802b3c4426d84e70e1d004633c920c801b0024000839f0e121c2c2ea85db0dea00340088bf3028604ec094814118122f4427980b317fa133c0328bb30112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d543bd860f28ee18dc205880f12b6167c5748b7714ed203e4f487b9967a4d8454442b18e4e1e7c328906728ea3bc4393879f0ca61e14179946f05ea105c0f887a1026603dc2a682b089bb364c7328e35105e3a12158d4930e4e408c24b879f0ca2419c17a81230f4215d477887b904061374158880f09060fd45a88a61168226b45b28b2f0ab61c8c24f90f8905f0adca4e47b9892e52745018a250f722612407ca6915d22b9c4cb8af1149e2b8c391849f19611ed632c86511e6a09c2345c48313b5131e89488e91d7512d611f847f8bc227aa23dc755290510a6549880f14dd0b6e16d86c70d8637ea16dcdef0d8237ca15ec47b07c211fa0bdc6c31cad048e778841702460bd40f841238e4e1e7c32c82f302f6102c0918a4502460bd41798a031de20d24179817b037e0e2c13c812314ba105c3e989c482470d2439382f5024605ec20b8ef10f3e19449b88f5105e6196420581bf071609e416d82bd069a28cc5ab87d313e90af6393879f0cb2102c50687270f3e196420590950ca24dc47789023082e0af44e68a8929c62a3a15ec2bd14e90b6e16d8b13069a29fa16dca4314aa270c3e98a0082f7048c39382f5212a3d447789023082e05ec4d3899f130226444c294e3135105ee091834905e642547a887270f3e19449b88ef1204605ec15a90bb06a21c045248a5d14b62eec529417b88520d4416d412386920bcc393879f0ca24dc432c86572046524c2cb817b092e0fbc1f683e10ef6048c3808311098d10a62148a6682f71c9c3cf834905e61e8484a8f510ca24dc432c86570ca63bc481184170f0a05ec34584b504c60e2c09690b3098f1eb4263454d8eaa153225ac5970ca24dc432b847b14d21d542a2877b07ca12d2345c7270f3e194432b90950692165c17a93711eba29a43aa85450ef63bc43d68637146505ee1a482f526e209dc1379173071205eca378f110b6306540a7417b8b2e05ec3aa85450a9b51c43bd417b869209bc13c82770b2e29a4040947d0b620f7c1f2877b0e020c442a681330d1620bc0bd816f1b3d15363da854d126605bc41749339b56358c6d38daf1b6236dc15b89588f6b20bc0b781811b511a2e0c0882e8a9b0b5c0c0897d130e260c3e9898a865b0cb4263ca67136610a61a58a98865b0b6c1a6835113190b6e522834f13110af610182bd069a0bcc52442bd857a0cb453742bd885229ba101c4170a9a251c75e893304060a3414782bd05e6290215ec32d2175080e20b89d505b62b042a682db0406252c7fc85e514de0cb47788abe8407251ca498a7115a20ad419682030e8a1dfc7788a4b159a2dbc4a58ff91de22b3475d81db0e46252442682bd1ea2131c55742db85b61d4c393868b0c461ed216dcabf0ea615344a48fc712963fe44a187271d920b0418d860f0f3e0bcc328860903e62ec4524874905b52ec615a885d14e915365e68bb129262f4418e91d110c22104561854d179d080e393832d04052f46a498727158629bc34e832d0f3e19648f88a490e921ebc8a18ab90b46102c4c84bcfa0a62afa5e6c85d15912ec620b89d494d33f4c7e8495b8b3e276a4a8cda502ca34ea30fc5e10c3d24a6523828f14251cc613484630cd51b5e39886d692430a3c8aa894891e71c74a7248bb81ee4b22084c40d021120a638784eb0d030e7c000463796ae183c15a8417153227d4306c291063a28ba189c31300421a6c2e78675056a2a643c182190c1a1f8c1fb9095168d183613a8b1311060cfc77894f116ad179630882c0862709d47f9411d8556047418944df85ea28ca26ece751b2e0adc71c44d9875e151c27844298e4e1e7c32c840b86b653a215ac32d056a1c9c3cf865706b242ec7b092130e021c341558ecb022e008c844839c856b102c15a90dd0b222c4a20ac3a320ae4522205c4bd21ba1c42169c78127490ad686e832d254e1c42101cf2523e101fe1698585168e102c26c8429082a0ad416985850b222d3425486ff0932163c2ba8ac9153219f41fb82ef14661c7c18f829121fe25143cc85970b3a3f4c1a4893b126a26cc9ec88cd037e2d7c2ae86b101ee06b403f852f040618341f28608881713642148415056a0b4c25484990b1e16142ba8ac9168e299c54c867d07ee0a542058a330e3e0c7c74190ff128a1e644d985971fa60d2449a8081037e2334a0481ac88170b4c2148a9914ce0a542c78ac90b0a2d1c1fb8415056a16445a684dd095212bc26f870d093215d417a833700420b3c3898e8301ca26cc0df85e50b2e3f4c20589f506422c144a2893506922334a0481aa88170784297806d044a102a2f2cfb921fe2344190891d13ea173486b8b5689b30b4c2c88b6a88531c3419590ba882b0b4c2548b34856b0b4c2548b350e8200843a782d305670bcc53342b185660ac415a8d8c856735ec1598e2c85a718dc2f284150b0a16445a684dd095212642ba80210f7a0b4c5128b2f05e61c7c4798a5716561d2414785cd10ee2d247fc8e0b13cd0b4e26c86ff0dee105401085850b22163c24c84dd0bca18dc3bd87bd169a15d43a382d30e3e10a45a082f311e6296c59e828f0b9a21dc5a48ff91c1627a2214c5e50b0a163c24c84dd09b216445a68637082a008437b86ff0f7a1dec169871f0e8e15d42cd842915860bcc479862714922afc560828f14d244345ba8bb1132110a62cd85e50b0a) (ReplayFast.packedGroup 6 0x27a2189c1a7035602042e1430b93fe0a54504412185220482158c5c70b8a1ad49b842378c6e26cc59a859d168d01f619f807c82470a543a4885521c904861478a4480fb425403e8ef1167a08dc03e82b10a9a048409194931ea20c2c7b08a888617076c18e821923a22ddc4308ff91082452481d86c3160d08de03e841713d101f60908f611de208dc547830b02460ac48e888630faa08dc03e854d0e4e1e7c32887a10aea3bc47a88b5707ee4dc483383690b2e24044d0855a846f0c2c158812326c208dc13a8a7e846f0c2c15881db00fa1534393879f0ca2536c2cb9067153101f6185854d07ee1e0415882f50e4e1e7c33687a10aea3bc4a49841700fa09d418985cd0e46076c549869d14fe12741d19149082a2be447185330fae07c440682371c5e0fac4454313861601f47788a8e80fb09d409182b123a2218c3ea886104320a442a687270f3e19b432b86510f4215d477894931ff20fdc3c083130e4a12744808fa5147e166c03e859716562ba45a7913f07b6149a189cb09161a1a742dd430b85e6048c158854d06160c4c1b78291082e524c13a8ef113d61734393840b0e92137448089e089bb234425389e08817271c4e1869d17761cec839436f8b36168c20b812112b6260491e89e68627105c4e6430b882e21744fa42b185ea105c4de82f5144e04847b082f529260ac451642d3a0ce165c5dd42b184ea153417a8ef1040628a417a8a1f0b9a08643c082f50e4e1e7c33686510e4227e446989010b2e0bcc8338a03146609fe14a830a84070bd4506412182420ac407b82f502461c9c3cf866d0f4215d477890232926105c10189bd142e28b451482d3056a09fc51942d38b9a1a744898a250a86287c9da83a315da28d4469889516cd09fe15882f50e4e1e7c32986510f0a09d413f42038626048639382b11de2408c1f4853301ee0bd4091879f0ca2524c20b82d30b2e419c7a881f1040604841b789e907e214421b7c1230e4e408c3d082031ea21e7c32c85751de2105c2d1836f13c22c244cf840b26c229fa1b7c725276a127446888d711623e6c26883a313d626a48e8840b151d0b4e1b784171de20ac429987270f423d44091902304060b4c17a81f107d203dc2ba949305e60fc428883f70ab6235c3ea8f9b129a47442cf8f8709ba0ad4547459f961a294c53f899f23ca0ad2288cb03167a2d041d181db1c6e38c4361837f1c450dbe20b8ef1056214cc39387a11ea2048c811820305a61e7c328865905ea07c4096813701ee524c20582f30b3e06749b8838b024209e43dc84dd0fa63e1c53f42d393d627a47c389e084ff1d449b8836320ce09fc05783690b8a0494857851082430ad409187272046080c7788b131266048418e821923a221847fc8291269a01f45a54121953a048454642b184ea0b4c58182b10b2e0b4c1b7831284ff1d449b883691fae02bc092801b003209fa371c19d0b8d0dbe09187272046080c1798ef12926105c4f48a5b167a2d0440783a3056a3aec34e874911c6250c3d7431385ea289a169c2b10b2e0bcc07b82f5082e0b4c18989bd0e4e1e842ba890507ee156c46884171de227ac2e6872306de27144f0828f0e92129a1b7c7270f4215d448283f70ab6105c77889eb0f3e194415a89330ea24dc41b48fd7177620bc4bf89c313be272c3a793d086271c9c3d090230562165c17980f705ea048c3cf86590aea524c2a683f70ab6235c3ea8f9b129a0dbc307877b0ea21d543a985c708161b8c8e88a9106f20c4a371ca33129a1b261bc8a2a86df1c9c3d085750a9a0fdc2ad88d31ff20bd40918ef129260dbc26e82c112de287a26eca5d161213745a8436f8e4e1e842ba854d07ee156c46b8f9b11a63fe417a81231de20ad41b782c123a22a3a1b7c6c906de284c5058a0f0ea22eea364ca0512de28022a6c2f502461c9c8118203142d0dbe10c836e85a71c9c3d090230562165c17980f705ea048c3cf866d0cb2524c36487a70b92170c20587550a9a0b4c1fb83f904062852169c5750ab61f544a6890b0f5e1b94371874905a6086452246c990ba1b22482c2f502461c9c8118417040626ea364c2b50e4e1e84811812d0562165c07b82f502461e7c33685751de2524c58992070b8624cc893838b0eaa234c46b82790ef63fe44828f9b0c1e2d9451986c90582474434f8a788d9328cc36491d108510ac620b8ef1056227ac2e687270f3e194483382f505e603dc8118f51126627a43bf89d513c226f44e28725276a12743a493b89267105c4fa482f893e12744ef454d882e3bc44f582f502461c9c81189bd04062eec4f042bd8b36279a158c1231de20bd420b81f10e4e1e8409b859f05621e7c32890671ea204b415e838b10561534417893312b3289c2cd8a24926718dc1ad921d101e4d842cd8b2a905f0bcc17a82b516260d9441748e98e421c9451c482f94661c9459a8b471532299c88189b2857b1c9c3cf865120ce0bcc17a86590cae194c778878504f20dfc15e826326b251bc2a68637056a28cc54c87d316ad18de31b9481134d0c4e5af8b6506262b2231bc5a32975167e1d5837f176639921d5c3ab2421137634e874920e50eae1d58239047e342a1d5c3ab1a050ac6a49872720463bc417a841703e21e8409981230562167c1b2849709b9167e15887270f3e19448338ef105ea105c091865914d2)) (q (ReplayFast.packedGroup 6 0x6bc35b8277044e0eec8ba4141811e0bd42c8814080c31964113821f223d014e013926e80070fb402982ef011e164401e815705ea000c0df812d070237bc72685410f6a05cc0738dbe800700f4029815700c2032c6bf82af097a21a40018e0282af014c04784e1007a032c15784bd00c20b6c09683f110d6055c1c142db87e201840658053007a0abc25e832480c30184065833705de023c2c7859122e60bd41f883e30dbe4cc4502831480c3014c065833705de023c2c8803d055e12f40308d7f1a960bd422b82db037e04b41c08def1c9a05dc3da42db9a0e250c6a58d7f097a380c0a784bf06820b6a22bcd4b028604dc42d8e031bde057c25f42db82ca36fa030c3f100a6023c270803d01960abc25e806110d60c941c1812d02af0b6c04e80470182200c3f592d102ad0186029808f007a032c25e8143026e0182029c08f05ea164436f80cb066e0bbc029854100ea0e2417a808f0b1e16441428f8920ba45cc2cb814f01ee066c3cd87b513e62a5c5998a650432115a3dac79b1361014e1f8805301960cdc177837f05ea023c2c886df035f3bcc7d087011401014e1c483370196014c0a7837f05de023c270858504660a147c487b506823b543fb917500320074113812504ee4d642a081af0d6e170a3fbc2f5011e1644380814080a7023c17a82ef0b1e1644029837f050a01cc00c82071f421b7a029c37f011e0bd42c78591050a01cc02982770d6e1b7a1a0c54113410c9643486c11009055e3608e5280c30b6c3fb838300c225f2047c03d019612f404783251dae0d0443390d9138e1c34254815902ae0b3c96381bf03c20e241c089df13760e0c400886a90cf032c43349df997e14ba4e3c06d0682032c86c84ad095e27fc4e3480192fa200472a8e431c9a36fc3cb817d1361250e04280911a9520064a187e9100246344bfc6c11b85030e8c680c301e637024becd4b0d8235424a1c6c125d63962435cd0d0d82341a192c325128645fc17a80cb239243648ce84a910d5250e192917f05ea032c1198bc90a821bfc255886b84561b7a434c869011a0254683486999f20244701427d84fa34f40428cf8864b032c1928867a2fe0bd411986df1de61bfc865485ba2ca45846a548059c12000c6c147f79c061b0470443839b061b046bf4325866e09ee065827b09d909f6046808719dd09ee1db904482571d3c555408f87e2023a01ec03d07e204aa115c1bf0702216a095c22b025609c61c1807e8457023c01e416b819608cc5e4412b807a0fc409541419de61b7a095c03d07d643aa02dc22b00b609c2047c0cb07d613b201ec279019612f40b5812b05b600f436182af12fe250c047809d0182200c3f592790fee08ec4ef82c70d8e39da01ec6c3140e05040a1816b025609e416d80cb055e12f44a1809d0182200c402886b007a1b1c0138e9b1cee378c3cb80eb064a09f413d403d8d8e0abc25e80cb02d6250c095827905b60274060880510d6281c0a081431d3639dc3cb832504fa00f213dc02f04f63dd201ec16b140e0abc25e80cb1b3204ac6fd809d01821ff43f8838112fa3a1c25784a9007a038c0c78d5e8257281c0b580cb025a04ac09486c3055e12f44bf89430d8e023c73b8e9b0f2e08f4192886710d220043f591870181281e0b580cb097a1b0c70e82af130e250a502c1cb1403001c16749df8d8e38ea340c23301921a0405549cb833652da4e1c2e901c905ae19b816a905700b4698447f847611fa3dcc089011e33b225fc0f11e0e030a0b5c0cb04661aec4e1858f092e05ac4c186ff00fe1ad4647416b87da270c35d858f092e05ac0ce83e721d5067637f8eeb00fd05ae06584bf029e270c35d858f092e112c2c28591055e12f42358465105605ac0ce86c31b6e384c6a48cff01121ee20cec6c31aed05ae25e809302d6000c3618d6d1b3634946ca81650a06516a0b5c4bd130e05ac0ce85c70d5e1b7a0b5c6c313be34940b589ca9057032c0a7827910560e2a3dcc23d008a1ee24ffd3250046071416749cb8126366c4e58d2493f303b407a8d6a93bf34940228cf682d705940b58dd8897f270c35d858f092e032c119813713060f841f687050e1a1bfc38484af00fe4cc4a768eeb1d4611ac36180cb0e1a0b3c15784bd05de001c4e384bf008601ca25fc4bf130e024c6b88d9b1a4a057c4e5c0f524c5271e9bb806d0a5d12fe7008d49011212fa4e1c3ed1377032c1f384ec934302a4072498b82ca2eda4c3c093000703c4001498387ce0fb4278497f8d8e34724bec0cb0466050c5e4495b86ce1b7a4acc0210f82299236fc6bb134a1b7a4a1c6c71b3112fe6bb84bf1b6d24ce343944492271a3c482c7291da9235e37d82892435226e4ac8a3291171e1c3c485c690ab194c3318442886f10dc039482f87c60fc4853480fa136008a406c6d916191f4e3af852c86330d6485d8b2d24262e820bcc01302f205740b18d348027004c0bc8318802734dc6cf817f1bd5002e7f484cd0016004c5e147b9a97a019a3d0c6510cb209c234cc5970d3119b635b87b28c6f127c83e944081b703f406d45bb843e167e2ea868f0cd5156e2bc941d1e2a41ba2a6c1c703d114ce37c870d09d5149e07a8fbc817f104405f4511895610242c2856a82f3057c0bc44dd8d7251f220bd31b1135072e0e5820688170a4414a8a0686df3afc9ab42bd857a) (q (ReplayFast.packedGroup 6 0x29841a6898e939f273c1918a10982b0eec5f84c138466474a4c7c351131d12be088937d095e172a608cc110126021c6a64c119c0a02246a144af88124df49108567095d303e0ac91ab04a5303617a836c94431c7438d871f1441167e142821f04a6167ca504c0b87ce04bc2764c0787ce0f841ce4aab8cfe2aaa602c6ab08121a247554ae59a222b946aa41dd980a4b240ee8154980b044424985ca98030564276917317ff0f7c23c4bf987d60f9c3684bc197823f32310c7830c412fde065904497eb0334822456d8ae215b420485ca97e31cac8544be7844e3be25f2c78926d92f8e3dd80208c3f084430f4be18dfe1bdc319877a937712ac4dd856c895f11941ce44ad8f123d9a0f0d0d901963b3c38684af095a0564167805103c12f6e90e8a9897b31eec4d84b4b96962a5a0becd4702fa36d25ebc6891e8d2b8e355849115c640a25eacb57151e0e3c52e4bd38a161eec5a5cb4b16d52f465b28a93071e29825e7c35b03552e96000841f08322e925e6cb63168215ec5614bc180020e7c03884b4976f217c4268bb710c12eee4a4884d12962ede7fc81db17673aeca1c82be8ac7158c5374bb18d5a42025d0cb4501fa26c25ccc3f107da1b425bfca99146627d45338e1516ad2dbe4d88985131a260433f8219042908be1178b1296cf0fc41f686d490d70fa44354b4b871e2992596c6d916212c96a3f899e96372d441d18ac2961f1624a474b078afa2b0a571c25f08f12b4e75f8378959f195c32f86d295971c7c50f4aafa89a29ba555c67713d52a761798a608aa70ae40e8933c8383400c000802b183e331c6368ba518ae371c023838d0382154a546cc4719b22ebc61492e3181929e681f825e94e712c4a464a2b95e21ef457749519a8a28ac6f381651ac11d9e0108297155905e61c683c880ff3d147ec401382f2004c4a8816900fd1ade3b386b681ab027c06a4a71a91e3f3252ac4b11da11c1e38587069497021c99944b781e212da494cd2d278505e607b817881b70d3406d44d981ea14fa205c40b1251115625684d88117022c22a450181ea140206ac0ed01a927e63cd90ee8e5b03c44fc44b38d561cb2203c4070965116e351845a85ff1c7c17f44b7811a12da521c66926a529065788483159128fe3de8b10946b31a45334a2b82d205b46994a159362269c2bc899e88eb4cfc23a4a1396d6283e564857d1625282e580946e9413024c04a8e54940f00844ce871094032b1c3de8ac893ff09f46848d4f096e381a4efc04b178105ee72d817b1d39271e3de89b29377171c2e584092591260e9af9234857b0af44fa497f92fe3a6468f841b1d2922ae595916d16ad0c9619288aa92ff25fc68c84191a3525fe20e841f1d2125f6328865904dd256e087811b0b8d250e043808d19e10ab6191831d14e5073695c82ad039a09522b1ca890af62a5a0bac1750ac6058c0b48da282eb37a46d981751c3d22ae5698ace8f73078c2fa46c79ca61b1c749427d8f7209f244ec3f70c5121ae1f68440858b0b148c54869a64a0b3a35bc6b71b7d219e36086c71c95216e67486c119a920ae1098fda901f267c4d8857d1321201619d815890071d4433642db9f4244b416d437b86f61eca3dcc0930f71200634a82588fef21742a4476b8e4e2c923b3c6c712fd1ade3618de28d0311bc12f4591a4762c6c3618c808ac737fc0ae8de68a3b12aca6444f18ac6165225fc43f0292215221fc6530cc610fa25ac6530cc6111a22bd213023a203a047c70b0e12023a12dc0a101c907860f08022833b00bc0ce424f8ca6199412d4245848a093c33543838cae439a1a0c65129a50c9630b861515950b8610c8b7885b71adc840424784a2091a150c0230a5e0e72138c0f11fbd072e39191c681930064064403da432462c01e41af85c2072a0cec0331055007e00d801e82e3278c58789ea82af00041298b9918f2322425a8c4a82831bd45bf40c39322030c4d340c9803a0492061c57b136102ce25784ab2955023e0598f3080ff05b4693405f8126017a01ec5db0e1d000e0478591018600f403f80030f0e06bc0c782ef01ce03843ad8680807b023c2c8803d01870bd436f403d80fe1aec11980cb011e000c0648157025a050c0a0858f0b0a164401e82f5037e453c06183831afe33d46b783eb0f3622ac20d8d7c818712f4157803d0282000c06188071196023c0ab812d0b22453c0df82f505de16142ba83810f361ed40b880f3004214e45328b45152e1d9c3b58177893e3a0a0b8cdf11b8205cc72740c98b1e125c1f3846b033a13c203fc08f0b1e032c11986bb02ae05c40648983092e1c1438686ff0e1212bc03f889d1dd503260ab8171011e04b40a181450282000c01e80cb055e12f417781bf01c2007404c82a101920fac1dd838310d645d406089430462200c3f5827082e3055c0df80cb011e0bbc09681410006164401e84bd05ea1ed43cd81711a4235346958d39013a4bfc28e4171807a023c2c8814102ae06fc17a87b5025a0e040b88ded02fa36820b8c17702e236f2138d27900ce011469c41af82820cdc1b3838a82af05040478591066e0e2c17a895a82830e2417a83370006023c2c785850b22032c1428f8904e243ac0a09173029e0ebc1dd8057264a45d400e89cb20ba1b7a0a0c2f5011e164436f800302821bfc875833701961c04142837f05de) (ReplayFast.packedGroup 6 0x231429f4055823a073c0a9805527ba3aa42b684b900f6153202ac1550f124b247bc86570cbe01520e7c1cf0222172c08a85671d521e241348493095e03340ac41cf823a3aa48e4872d0232044408a8569003607747a5832d16de398c9d58265039d077614481a786be0e2a08ecea9023a254460285cb034e1c1450341a7980a172c4a891c905ee0d84153411d8f1215a49b64051871e296a00dc05102a605540ee878b1d5245442e3825b06b644cc7728457023a069c380870d003645cc21aceaf05990776028815303ba10d412d85b706270d9418945b780a210d40ee85970b6e1d5c9ee8c0d1396054c12d8a0727ba05544cd866b1da1266e50991731336069a4e5c153140e4f747fb8a1305ea096c9b9899b8692266c3de8b071619266e5998aef20fe252c44f89470efe125c5998b1115de2d8c5638a6514621d1c24d948511da120c668850318051ee634787b880e7103c039495185162f842b886331e311d5e0ee805102a610d412d81551ef21a4c8b98365034d10d60ee80510eae170c03d8951086a30d20f8c36103e110d60aa8435076e24ca21ac36122e6069c1b082e9086925461b0815500e22cc41538bcd0f7e250e17980208eaf07741b0805102aa054c3ab8705014e100c8b981a705de3c42053c15305de029a3abc1dd00a205549648f79081e01cc382c3612215077602885c7137615b40ee84b9140e0ebc0a946819376281c2b6866b89720eba0eec9bb00f70bcc1d8405180a2256c0ac80a300f607742a6ca07075f0bd406642a195122a5c2bc8a7e83bb0bbc066407b83ba170c22585c702b601440ac80a312b6272c4cd80f701961cb415093dd05ca10444a88943036e207c41287f1115201ec24784891aa50b965988563048a2f3414887bd146a0d3441542a1933601440ac80cb03ba170c2e3810d01461b8c0f8c54d27063d14011852f075e47120eec95b0f12159c0ee81f104d3182c6098757076107c60ee805116fd06760ce8b6a83bb014408885cb03ba11141b683b717e107764cd91c90222172c2b4878903ba0a2461a86b905ee2fc460a83e707be1a5c340847883bb0e2c4cd81dd0e0a04442e585690f120f9c1dd86b90d2e0f7c3358269266d07760288159022204642b480a313360e2c0e7c5cb0d5647240ee86d50da6196434183eb03e22fc429982f705ca073c1f282a0933701444cd81e1050a303a4cdc99b17a3171c8ed85c2933701444cd8b7fa7a605623f6cc370fda30e24cdc05102b204449c385cb0ad21e244ad80f70b2e266c14286b918364db410f82530b3e11cc7858075267625f41a48b7f17a2061c1f58a0f17ca2cd45b28a6701a21ada5f2c7bd15262cbc53080d10245061e0c389b097a3091c3cb818696ff2fc417b418796662dac5b18a650d3a034477792f9030d266e3c482850d72306c10f835f1f92094a382cbf106d9089e54c831f146506765998b11136228c45ae8a6509361c94147910c80a301444ad812f033a089c2e385c30336476c4cd846905de000c86c87050e1a14bc17a82cf0042071c5fb932317a1266e8ed872d16fe3f345f2899b07be1ccc61f4be587fe1aac5ff893296ff476c276904507be266a59ccbd316fd2cb63de882b968a0a7c59942459462289c2bd8a16844f067411384af048a30fc21ec2f50db10916122819d044e12bc08885cb0ad204bc4ad882b0e5a30fc21e8732941f26cc4d887bd135921a65188a330f7a28b2396c8690e5a0c8c7f0443d887a521c1d6922090d328c45068321137920ae8b9882b187e1ccc1ef9336905730dc61c87ed0e5b27cc18e8a96848b089c4ad84690489182e17a8a06848b04441138071033a12bc2e585690f1204bc4ad872d0d7230fc39982450c151cce39984c90996361a305c597101e30fc61c85cb07be11e460d83eb071609ac305882b141e15f43de8ac290571c945b18b33152e2dac59c90370d3a48e23f6c57d063e29ba396c071044e0674257895b186e30e439285970222203c2e585690f12306c3cb8b6316662d5454b8b6b0d3a126c3a385cd212517c6396805e895f04442e5940d0d564e24097904488d30bd41778a06886f1b645968a7f064227821d8c021045f1b641174227825e2844113836c848f26344d8831f1309089e097811109da172c2b4819d0d562f9460083b117ce48820cec19d0b86302c2478fcc833b01443c4811108d20f9c257819d044e10da0cec1110b9611942b4856712b6302c24983e7073a11a43c4933b025e01440388245048e203c1f785f110d21fb40ce882b182230fe5898a3f1619304626484cb1a4635cc0b28d68905735e46088c3f1c1a391473e872d105530fe61b8c39187e35d42678e1a987f30fc55784cf063e36046cd86c316c530fe6ed81651ab930e6518857d142d30de5888a7f063e287a61ac2f306d92b96997917893ff06642e3495199f645f469f454da42a15349ac427d82b64e1c4a841b3836633f4703823d1c1d06ce0d980f501da37920d9c27d13fe06cc40f87f115ca01ec11e8cf2981f05640518c0e985b1a541c18f55088e08941108f82922b0a2c344891504b208840f64c1f983e309605984ee98431a245fc84ed183f04bc0518259044a04920e6c1cd0e1d26e61f38446931f263c4dc4c1d8806102424b446988d2172a60dc6b90b752846255891e9373298487889b8931f)))) (q (q (ReplayFast.packedGroup 6 0x2f6c44d82bd05220864184885f1f363b8c4a0805d06da017c59a8b6b168e127c87a871f27b22d7c0598579162502ce85f8ec91155017e28687bd1e090176534893307be12ca00fc0730e5a001473f8e7b003e042c02e8f3f0e5a30fc26580cd1b190176039872d000a384400f815b036e208c7e1882111b239ec07a8e7f021a104402a8b4d01ee12f42c0857f0166017429f872d19421c4c3dd8b3515322bc4519849f0e820fe4148891d00bd02ce25e80051c2239ec07a81b280bb112c35d84910e6e39d200fc0730e5a00147088e7b1cfe043402a80f7003e02cc02e91c3142a0a8410c8125092a30fc2658d8d01464e1ca5b8d2c824b32f41ee8e71245a0d3c5698dd280bb1cb4708805d0e5a384473d80f506da1cac61280a3270e04bca5b8dcd1a26262c6ab405d8e5a39ec07a8687097a329414486ad1c9201747f581251042026406387ff017a3632059c0730e5a00146528e111cf639fc086841100aa112c0ce8d8d0166132c8158c3e81671cb4652902b016506760519387025e52dc6898d2d22fa355a086c0730e5a015407b8005033a2f6c44d82bd052208641848f9b1282043487a8fca821b03dc0398055000a067411b810d021629a47e681a703e20b920d3ca69046e0d9404094d90512270c136419d8e5a39fc73d8e1116623f342b1824501ea12f4148819d02b606dc4118fc3034e06ce1b687650a7d069e0ad81b7104a211c39686bb0512392404982830416083c71f92151c59067673f85631f9a03dc061834f10561eec010872b05e630947a580a3296e24a2064cafb1626166c58140738d2601cc0f080ba80e7015411b800500e62e0c7e68e7f1d3e091c61b81a7033a52ac6ce80a9099a379c74a850307be3a5a039c055046e03dc00280c900e606cc73f8bcd1662030c2b1824505220d3c59640c9819201c434a8159014610144dc93968367091c07b8073014e0674059c36d0166247a0cec0a3296e09f2053cb310ac60914148834f063e20aa039c0c905161a2460f8735184207b49944055822201548e480ba80ab03dc02a8073000a029c61f819d023a1cb40d984090ad6073c2aa87330765073e1ef848f204106ce0d98a9916d627d44d98a1316261c747c78c3514cd06ce39680f703ba30d4707832d044e2dba0cec0f7014e1cb461f8e7f1cf6132c6c681150199029e39684bd20c2418c1f98409183a04741b68e75194239ec708876517e210a4a4e94a7014e13641ef829113ae232473882e1121e242c2278a2b0f8901ce02a836d05ea001407b8055033a0db4039811d081215ac37b937d04a2073c0d9839704d2284c5648b571d722c4a134c1dd1c1e39a459282278b5205bc5998a8515f628940328ab283bb203c2d48b33206a2bea0e7c247034e16a41138b6a834f2ccc542831f144901ce0028055033a0774002836d26fa01cc0f18631177101ce9bd81b3077e073c1238c3700e6069c5094073892e3a5474c8073155d069e61b81a70fda126c59941dd800a01540ce81dd06d909460f187b907d62ee20eec4090ad612e437f86f7075e1dec0ac83ef07ca11d423b41cf9cd630fc73f84c91cf506ce038929d02b1069e61b87ed18722ccc5aa8b63152e1c943a385cd0d3a424a0ced0610cae19a41b68a11025e2cea039d49d063e529a02ac05500e602ee17a83b080e7001402a807301760ec20cdc6830c5902ee08a8bf517c25342039c3b10c6648c202ac0f7000a01548e480730e6a0eec8544073a0c2102408e80bb00e6008208ed233166a26cc2d38af08177197c32b8bf107ce48da039c72d00e62a644fa8a3316ae086414881db276101ce3968bd905320d3c732835f16710156830865f0cae0a2c1c1812f17f213b2002c0550009017e468855e80ab01f466f92a7001f008438887bf1019001600285c700aa003c0a9825b0625006e380870d0869003e02a800f000a170c22585c702b6006c4ad86e313fe066c02f8073020e06cc144836d05ea1cb473c8e0f01ea02ea083c9f5138a0d344e640bb9c1e372c688898b1aa901ce0ad844b025e0e2c82282890822123c1b682f50e5a39e47078f231ce5017e7318e891c2e37546ac872d01ea06dc04382af104201e43ff8045017634540978d9080ab00142e3836107160a2461a400f97a2001600d854b1d5200140a9815500be01cc12d8055001e3b3c062854c814f275434589ee801f056c3968df51cf2383c6e580f5036e027c40f88211012205443d842d01a6041c4ef81051cde0a546aa800f07be06948b98e691cc610441a683a716d627d45a48a3280ab00140a9805f00aa01ce0aa80a7080601ca02fc693000a054c03d80559d521a02002cea9003604442e5805f00aa3d2c00291c90c150016196844b0e5a2dbc73c8e0f1b96398c9d580f5267611c4132826b141239bc7238e3d037a140c10580051049015602a8c3480bf01ec02f8ea9140e0bd402f8285181e15a408881190b96006c7a586b9022a087c7808285046204bc128811d1c1e391c715820f0be1047608885cb1d52017c02a8597140e061c08e819c830f18ac3a983d1214d01ee14281a680bf472411881110b9615a407b80551d521e2400d859706da284409782f3065a01ec14286b90b3e01d41358187023a39e47078e471c7a03d4105805e823b089c3de8ae1152501ee3b284bd1d12385c68a80f5011a) (ReplayFast.packedGroup 6 0x1c2c37a8595092e16d4074400b9f6a01ec000839f001610fc10781350a9a2e9455684c9099e2fa209ac07b0002523c3b28653026a48a44d780991f9a155466e453f970e3f32005c20f05ea01f409c813700164a1498a872c841f1d94332870b041e01f417a8385062e14fc142872c8a431484073451580020e7c32985db223d083e2b487650dfa1bd43bd82f514760f9492288a7041e14522b4c0091876025c617456781461c0c066813300a9158661980f51935002e3b280011936325c5ce800b17bd15567f48bea8a7f000464d8bdf24d2306228ac5550eca00040158f751fb6231c61e85150a7d083e000820f13f6320a284c7b10a11155693e92828a9b1d940008cdd19aa2fac0058ba88a2b00041cf8b428a1330f40778bf2841f083c1058c4889f7008414b8ddc88d7196c329942280b33d0c8e0805901050ebe25590cb075d097e23786ab08d6097c36944f988d6125a257c88b095d13be271854889db14bc27744e9934a0ad226cc34104a60e0c77e81ec89671a0c9c744af8b8e3d942e544a1878e42d424544958c0618d2249c35f140d11de2e2931d0b9111d61298ffd04b111a6333825888cf1ed44d6445b87b61f4a22bc8671cee1b0c721444f87d64a5a091c34d024510de4568bc487bb1d0c1ee44358cb24012219cacf07de3c62214c45922c5105e254852c87bb1cfc53543d18c4624121dcc0211466280c1c78a0c839b02940e643b3a52e0f7c2fe43af895613ba1d5c0f31ac90e5e27c942086c3076c33d824286b708643c193f286a71c8c5dd42e587c60b9219ac7290c620ee2189c74f0dcd0b961cd83dc858b0f0c20b42bd8e5614bc58042a18c42217a14fcfc30a790a661d186ad0d120a1c91886d30c1e120475042838c1e2a520bac62302ea42aa13ec3f50ce63cda13dc49b0c4109e61b48f4e84d31bb49f64251893e1d042cc83c31f2618dc46988f50eda4812123c5d109422472122c79b152508be1b288de835b06b42af42278cf6076c6c790290c1e09e480382c083e31c7c1be41e19292251ca3084a683bb1c8400841cf8786116a0e4c07d001d06de148829e836722641f08514835b1e0c98b41a981022ec208fc289023e48140f9860f12fa1bea02ac6fd00a9069e14492c2833b1c74565417587be244a0a9c71f0e3628a2092c74f052a2472086c6ad2711042e10c841281931ef454940c58b322baa05dc0f10c3d02ce50282f6814f0a2c7d4407b8dea1c24531800080f300041cf885480bf15842b840558dea1c2c3848828803f16ec10f8fc8803719c488d40138eea1dc4387400d84a61a3c162400580260014000839f0dea194c3d289f1003e056c5be815302aa015400d843f066a0f847988c53018a00343968c9b1866324c5fe899318310156000802b0e161bd438487030dfa20a42eb85db178201b46208cdd1846314c00480f518121f3c7f392b50a060b44665820707ca13a200fc70b0dea1c2438186fd1052194c3d28001046e171c6518ce719c22f0415091c309920c84588401b82b61c2c37a87090e061bf44148fcd22e6310466e8c2300aa2f2c00480f50b86012c22580788027523c002c00500fa337c00792a7000b0014009801b1d5208dc0878f7302a6096c5e7401b80263d8400980050036387c087801f06b244bc7478b231bce059c507401f8512142200dc0131f12004c087801f270e04bc08b81131d521e2c002805f00f6006c85d407b81ee2cc4061824500f6029c1918e111b9a059c1ac8e64814f01ec5998ac7168a127c1fb855f0faa25341ac912f045229940538b630d3a2e42053c2890d5a09bc90a83aa80f727cc4f4857b13a901ce6ad8dd702ca386202fc013003e04bc02ec78b050a42ec1298383068216ec0e4401f8026043c754800502b2017c00f8e7b1c223634265805d00e639d4821843309da285457d807b225e3d2a03dcdcd1252140c83584671ce101ce07a8095037a20843ff918d2256373202ec05d02b1017e0ac80131d520bd4010805f04f608ba02fc07103c23f3200fc013021e3aa4002805f00e6007c8e1807b16662dac1ac912f164629941a88f4c80f70c8c5138579143d007e00f801280e726c44c083231309017e0ac80131d5201760388fcd003f3d6485d401380f6001400f801300ba054c02a80a7010229a202ec237284e047202ac1ad03520d8412d4013803e01cc00280551c2239ec07a801f1bee004c0a9805d02b606dc4118fc30166017c3b28e7b097a14fa059c1531bee384402e93dd06d9029e95e805f9e224cba02ec0f519424e1c6e6815d013e26c44d989a3131a26044c281b70e3e13ec10c881f0976496a02ac013003e1cb4767805c8027007c0aa8153000a01c4009807b00aa37dc73f8e1100be4e1c061815d1b9901ee00f80739d9e02ea02ac01f02a6001402a8dff1c3e01cc0ad81b7103e21b4997825b05a20d841a98e8e80e74e1c0ba824680ab001400f801302aa01c40a9805500bf4cbc03d825a80ab158c122831f1742029c123401382aa01c40a992bd284e11a47888013265e37346fb8e7f1c22057440740139e224cbc5728013048d007e02a801f00be01cc05980c880e7015402f801f00e62fdc064c43d0191017e00f805f017602ce06583b709d9017e00f807300aa00145fb8fcd1cfe017617a8436803f01cc02a8b4d01ee0014396810d003e)) (q (ReplayFast.packedGroup 6 0x1ac0478ba900160004035870300aa010c3b3408f80d62fac66e80f30002133400481291846027405e8807119622f4381805500161bf46fc83b109ee08aa03dc06b19ba00045f584cd00f633a41cf84b50e060154005865b0baa176c9dd915b0eda1ea458c404388360fbc66a403d8836024496888a5091900260358001073e02ec051800907da02ea004c1350012183c32d8653007a2e94047403d8bb6176403581350012010c0a080c70046032ca47860f028e01b44f885db0baa07bc37a806b0ca61e94396803d2561010e00585d50bae13ea004c135017601ac00085db0bb2053425e814102e2311c00480c70196008c0218145175e107c03487e910fa00040ab83a4828b176c2ec8145004505c61f780bb029a01ac0a084bd0002176c2ec83f119b2031c0658023008605145d78bc302af0e341f18cce828b01ac32986f5028e01b43d281451951053609a80bb07e205341f68cd8829b002c00084190ecd04d605d83ed026905164f8872c826b02ec1f8806b19d2002c32d865318f903a627d8ce8817701ac00585d70e0601542ea84fb01761c0c0358055000200ac2ea86530bae33a46238ce50012132407a8b0912d6523c581886f16223f345e0857b238603a44fb87df13ca167427b8ccf073233aa074c5d50bb6075c0f58c5e817701ac000839f017602fe1f7843e81770fbc381806b00aa02ec4378a708177002c381806b00aa1d9c2eb85d50c6a1aec66a83e500d6000438180550016008414b8c4119ba03d4665841b1752002437e870901762bec29c852d11822aec44287f10f9e308c973879d02b6112c8bc8bca8177002c01082970e0601ac02a8c4119ba03d466580090bae2c2c1e18ff50915023e366800b0bae17541928acd13fa2b4203dc00b0bae175431a870300d601540008cdd19d22fac266808e80d701ac00586fd0cb60e141bf89270f660a241b6406b80f6052c493807b027e01ec0058001073e196c3318653026601ac1f684ef09c612fc5cc859529160db2035c07b017e052409980bb0cca194c12c85d518ea01ac0ab8135049e002c235884519ca30a45d780f50fcd01ae332865304aa00041cf85d500d502fe0a5807b80f6194c37a879f067e01ee03d865b0ca602fc07489f117321994329814304b2002c38585d50bae18d428a82cf02ae1cb409a40bf817e03a4329865b0d9e0e2c1b3800b06d903a605f86530cb61b3c00586fd06f60db205fc3f100f701ec00586fd0cb6194c37a879f01761b3c1b683670f6501ee32d865301761b3c0b8814d0272051419f807b00160004422836d19ca2fbc5d78c29188e03a426680be82e3194c32d86cf00f600041cf86630b22420c0b840bb8016175c2ea846b0c69023e00585d50bae2c54047407980f2002c000839f0baa175c5a9803d19520c94566408f801617542eb8b1680df0c84124400b80160e24005865b0cca0e0451d826e807b000462785e11951002e00583ed00161bd43bc803d0ca61e7c03785470cb6194c3668001073e10fc0b8948f1f9a216a037c00b07da01bc000839f097e0bd4037800b09c6033404c8f110266194c1f1877918ea052432d86cd147607048018a8d0d8205c2037c2f5001600041cf806f011e028e1f6843e811f01bc01e808f208901be922800b00de0fb4005866307c6229c3bc87650dfa3bcc587854509ba29a42e180a280df002c2a3808f00de00f432986f50f3e28ec1bf820f0cb619948b98276811f0a14037c0bb00020e7c037843f07da002a037c00b07da01bc05d807900161de404780710a29023e01e8001073e1c2c25f82ce80df02ec000839f097e00f4922800b0ef2164451e80bb00f21d942c4806f026e0bcc1c5854507c6229c04780e706d2068c176850d014502ee00583ed0175093e11c823d1729083e2ed85d90b2a48840a740bb8016151c10785910cb6194c3698170807b0e1400583ed007a194c32d820f0da202ec000839f087e16440b88141028e2e94561403d8ca6196c10786d10176206c05d8ce900020e7c2ea803d0f522d420b8c1711619083e3bc800a8177052c05d41718002175458d40bb8272002c1f6800b0ef200f4000839f0cc6194c1f1814d21060e14453800b0ef2196c32986cd00020e7c33285d50ad2095c2c881710cca194c12b8001073e17544f78ac316a22b145b483a30bc2075c1388bee814700040158c4319ae33ac5f68c5d00121b0405d406b9856278c5ad89ea80173ed40058c7500020e7c38186530bae176c2ec820f0262028c2b382af05e2081c1278055087e26bc097948f00463f340218cd518b62ea464f8c71083601aa127c00b0266083e0058001073e198c3818653041e110c12780551f1605541648f110a1214fc0008c4119aa308c5d48c0908364972127c001073e198c329820f0886002c63a82c7049e0c5c61d8c2b172630cc20d823f13a90c5e107800b18ea0b1c12786530dea1e7c332870b062e0004015800905ea28ec3968c650ac2313c01882091fb511fe0d09086858f052c005420f80020e7c381820f187a30ec1638055087e496462042c78292002a107c009001631d4000802b073e1bf438186530dea1dec1f288a70292015421f8f8b28be3f3466e8c5b01ea3f6c1048a3b18e100f6000839f0dfa1c2438185d50dea0b1c01e4135800217545ce8c4f08fe32a2074c6fd0e12) (q (ReplayFast.packedGroup 6 0x72413c8a5310ba00843a182a7133e0d2c14a81b3161a0ce49aa8ef320ba2bec3ac859701a22c2c30a80a70b6a2c0c07e849f067b432442982dc814f165c57d8219133e09e452981b3161a029c50f878315be1714902842511e22ab475e85871eee2c4219cc85d004206cc0538a1f046627844678b6c854f06cc586885d06723bb40104279814e4d420d9c2a727ba09e4589935504f22c4ca54899f0366039c19e83210886278219ec279162652a45298afb01a20d2c15383671b890a9e0538337143d09e613c80a705ea287a13cc7a703661e341d841b39622029c7a98a1e814f029c4cf83d3161a06cc22e8b10836709e43c683b107a62c34053899f037e09e458982f314a60d3414486ad06ca4dcc96189e126c22c22053c27906ee09e4589835b15f616a41a781b307620a2435692c31612029c5858379068a49544f040a784f22c4c1ad8afb03662c4435683b10c4e407480980a703e6294c4f0833d1f66109a0d9c2a703662c2a153c2a71d022c0a0d9c27905f206ca1adc27905f20d6c58583d3161a11ac58881b380fa1a140d98a0688d711ac1ad8b0b07a62c34353875f04f22c4c3c683b10bda189c7c88b09014e2b7c4f08345116d11ae1ad8b0b07a62c3413c8b130e921cf4529901300410f4e13c81c886b709e41ad837783922c321adc2a7160609e45898745069e49544f091d11f3625044a788b715be3b1c2ba90f506ed0a9e13c8b130e8a1a840ad82f910ca0c7c18e8b1113c21e1403e8493021909e69aa835b161a52a45298afb04f2267c1a5846a84f32bec1ad8b0d2952294c1e98b0b0e9a173c14887830c720da413c9347037e527c2e08b03054e008456f849f13c21c64351932688d70d6c58694a914a6056c068844313c2474442f8fc710ba0f1401044438f0e11aa1e9c35b161a1d6459043779d022c421adc85d0d7600841ad912d14a60d2c4cf833916d90d6e010871905221e0c779935520ba44b439d875915f6294c58585cf0d36185422185ff240a07cc56f83150b8216d44f0899f16060c7401e41c996261aec0e48a3e84af1d5412b433980420da4980878f28760cfc9b488ef16162b7c57d857504a22c0a0a6c02121ba1aec5b6405580aa0532180c3010abd0ace5e39076853716cc2df8b470b7a2bc400780210b2e01f45b5829b16261c742bc90150faa24fc58289f505ea28cc18f869119690a6e2df800f00420acc00785bf004201f45b5829b0e3e137a14dc00f00420bd42de85bf15e2003c01085b3168e06fc03e8b6b14660c7c14a86af0c1e0ce45ab862316be1d34170829a867306fc14a8a2f05371a4c4fa400f853616fc13a876508ba003a14dc29b067216fc17c835b0eca0db42698bd286b71d941ad87bb06da28c44f98b5d15ae2d54309860c86b70be43b287bb06da2f4c51889f307a62d54a07860c85370ce414d87650b7a16cc2df8af116d62d1c5198291063e0db41ad8e8d16bd0d6e3b2836d16d61cfc17089f506764f72170c6a30b9e0fe43c1867f04320b841ad91e7126a153c58243398eca16fc1bb836c853716fc17c87130e320a6c5a582ef14610a6e38a87190b7e125c14d906514510a6e3c2871505f20a6c19c8bd4892f1c6414b82f9143e2c4c177899c821312c40848f2e820b056c40b8104891b0ccc753447386ce4dca235c367021911861ac805d11be0bb48bc445586ba0ac48fc444f8eaa1cac25481a2888723d449788f910b223c438c83c5156a246a21fc111257910be34f87d684d303f4134410d821a10560f084631f550f762e7938c878b1d0c88c43a581fa1c74148831f0f3218a449a864d29590e66252931e86df0dbc1bc425f851e43e20e7c74b039d0006000825e871b000425741cd8002073215ec0010579004e000801286f700045f3432980022b8a192c00109590c660008bd6862f000450542ed80020c6202dc00100b50b36000873085930004291429b80020a6a163c001085d0ab6000847284e3000458e40158002005206cc00101b1095e000846084ab0004a37424f80023d7a124c0011df508ae0009198841f00049f541e180024db2057c001015d075e00082cc8383000428f40ab800202aa052c0010149068e000870e82e30004254878b0e56282c23d415788f61abc843844e829b078477741459146122a0a0c379152104f605a82fe826b000453c412b800220c202fc05f126d0176194805c81d31a2438340bf8e7a0f7205dc72b08a9028e3928920811f486c4c1407b8e9e0f1203cc7230ec101ae07a87ce80ab190c32240438e3a2e5a01ec34b0255002e2bc88f280131c8420a400180160fb44e0806b00122e1c000400987da002a000c06b291e010c01e800900020e7c2ea85db087e3f340a080cb027a04ec94289f1174a27540f78a17055a01e2021c3f1001701ac5c3807b008600f4035948f0e060154004800b00020e7c33185d50ca6175c7e68411096a04a477f84fb000233945f78c29199e03cc950407b80d6523c3818055007a0024000839f1955010e0358b87007a01aca47870300aa00041cf80bf1f9900f601e804307e2196c32983ed0d99010e03583f119d2002c422403d801201ac000839f007a10fc25a813b07de01ea01ec06b291e1c0c02a800b0baa175c074806b0012002c00085d50bae18d435d8043024e04ec6118ba9008e0fbc01e8cd48087) (ReplayFast.packedGroup 6 0x434144859d1f422ec487f800106361cb44be80cb140909d613a8a96884b4d5454243d3a25a0b5442e824506ce417414494331f422ec432b933925950ebe0658bc887371c8482a84d086fb029c5ab8aed15910dee78688c2868f3b5c1a3876b02ad0d7621a83ef0cc1029605280cc867f05a46a04333893a029a09cd46702723a9a197c57b1f1d0b162e782c510ed0b3618f8944857b52bc2e59062821f19e4087427584ea055a14ec1bf00850a662be80a685030cec8d7401380260bda133c4b10f121d545df422d96fe05520f8c0b512ed07ae11993250345079e1ed90aa83cb1c94a1441c7800a049c50841778b0a16e421f412b8d3e0fd4241845e823f04ac23d410f893a0fdc852410b87ce4de2074c0fd093e0a541a581770f260a0202dc05b01050156392849d0e920a3c02a40ab8156146c0734043808601f619f83d28087010c4c689b100fa029c0ab871d10ba26cc0858989065a1d24087898106424d5c29d89c71f3615d450a880f135a253c3c480e906f6265c34c937c821f01f40ab885d136626c4053871d1706264440787bd135a19740cd81e113520fcc14c410b80fa030e179815680fb071c4d8810f1322030c03e92cd051226a435689b3008619740f289ab0d42047c14489a90d5a010c4c682af0216260419d868926de4e240f082cd0666464a0f2c98d05e6189c4c4832d1f520a5417a898121c226120e3c0c300fa066c966411f85ea2612087c90700f9030e89689b100fa030c4c281c71352047ca6e80210e26010c4c681e713020c8408741c7818626140e3811f8b0a047a0e3c9b100fa071c021898d064245bc4c041c78e36043a08fc0cb04660eba061c07d01862b5c4d440c39312047c2c284ab136201f4061871f0086263418f82950d5251e44c091d11c2a2edc3958020823f26c403e871f0086263418f810f934e0a241b3905d26aa165c23b810f1345030e38f8043131a0c7c3c3834905122c847a7875b0b2e04344d189810cfe030c4d38477021f43fc81489908187010c4c68787021a260410c8b210eb226ac2e7875b13461e0c2c2851d132e1a8c08f88f11d7a3adc47f83f3117501f64d889ad138e21742334043a166045c089807d0662010c76b80c3135a110c9098023021e04cc05d87b4821f42cc08b811300fa0cc40218ed7018626b42219213004629ec38687010df247ac08d89ad13621ed43de87c1136611545e38f6d073614b2061c07d06621a241ab846080fb071c4c2898103ca2624859811b0086030c03e89b10646043c4d6902700fa26c422a89c6821f071c4c2807d13621c7c859811b134e1e0408b80f700862eac08789a903d60df44c8858f03e2268c2e3849f062625844688267132d07c63b2878b089e2f1c75741eb8b2e05c411b410f80fa26c44d391cf207a264411b81f081870cac4c081e51312071c4c290b3022e046c0898043021e1b5c06189a903d608b41ae41eb8e6a008c1da84b2818726c4191828f145e2d2430780c30d0e1bea087c9ad021e119a0f2d0b3022e010c195872f0cb208b427a82bd259a52a423341c78086000c4d691e1038e0bd486a92cc838f010c00189ad23c20cbc14e80cb059e42cc08b811305ea07940f581c706bb18ec96641e58d0607942978023076a43ac1f8911e821f01f42744043814e055c1ae810f0656010c5d589ac86bb055c4d9835d135a01f422e435d82ae12344d8832b1ec2046c4d380f7014e0d7421289911dd226042ad859712c251d2212c67d11390d760ab89b30236269c053871d093a1dfc1ae8991084a23447c48985064626041ab828b0d122624808915313550d76774898106463e244c2404388ba26cc4d88157014e0d749b88ba7222e3e848a586b51e3e26142cb89ab0236265c4c4828f0b9e1d3402189a688bb1ef44d8444393620d744e3442581ee046c9da89a687a73d440ce41d7814203949a181d687671fec8b1434181da459a00fc25306820e0c00f41d78a26075a05ec41d091250c405e43b1a10e02849c382eb05c61bcc28981a286ef0a147ab43758556044c842435b8b0a3aa219ccab30b3a2652199cf0b20e90ca633e82d794421e620e2c007038a3c4ca0a40d3813e0b5c06942d381a20f12153c0cb0a9105de3a78176815702ac070415780420a5c053412b89521d543958157015604ac0704157854e0bc40ab42a78eca2f1c2fe84a9054e1e243c384f7097a51d4671853711863edc1d9878b0f0a04cc0a4814b027e309c5d68ca5188a1cb4118927a854f1cac1ef84ea84f30f7c2a28528839324ec458893d112a3fe424e857d0cfa1c741d19149170a2bfc990914509a208442c641b38afa19f438e8291063e129c5d1419d814e0a5c0a6c07d0041043e14b80210e4e1d440878333228614ac3278ef1134e264432882d31351043e1ba810f0666452a074c4910d0e100c19483df21a1029e0a68b13014e29fc0748b11066601f485d80210df21efc7bf8b0c81d3029c53f822901d21cbc52940e98f1a07244cf814d162606cc50f80a714fe08a41a88359065642cc7c6831101ee2c0c2d1819d064627845c18fcd0b2a1ef47478b0d01d217220cec14d1626267c58185a3014e29fc0d9835906a206743de8e6506fa2c342e4940d155907260538f8114fd05360538a7f10ba08a4195863b029a2c320d9c0a71f1229fa053c1b3161a))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc59b8b8321662d8203dc0110012019e2c994670e2101362ba85790e22519c5b5404980222c4c0048049009a04e4388404d9466152ca3a91270faa24fc2ee88e916d619dc3cc90f5063e2a641bb89f48093004458980090092152ca3a85c91bfe164c026831b0fb646f45218270809b152ca3a91270faa24fc5ba8b6a8093087ca274011833a28cc0088b130012019c54f804917062a8c2bc866f093a1e044e887db21ea10ac314893b0c1e18441fc8a9114fa465489f8a4706262a1a024caa30af22a7c337895f12ba12742ee88e90b9a1e045c189d10fb6076c87a842b0a6224ec49a860f0c2e18441d0884d15422a443a986b3232a181c523840b06260afc54380b707b629f411a8049009a085c9c5406780120ddc5b5867700ce28cc58990b301ee02fc03d89dc817f03dc2bc8677064643d42158629127a183c1fc8ff915ea1794579919514a20a3c5a4407b87f218a419189f480cf2dac3c085dd162623a424e8a33297e0024033857921ea24ec49e8ff900f610ac3078b5f14ce44fc1898b3480f717948a98a6c80cf1e2c11589f48023004451940498f020fe4217401180922c4c0ce8b6b13ea15e4008404997060022014c579074900461488b4880132c4c388816100120d1c5b5400982c200240148a33093a15dc02493b501ee421438086f90e460e8c008806715061342033c33104460d1c2bb83a30cf20fdc24e82310c1e1c8c2e68781116622bc7fc8895276e23348a491450842194434493b503a207640318047012203dc1298067210a3b743f4828d0e020a8c444887504c2182405f807b0c221d34536407b97024bcc30e400980122a62024c3a30e46177446988d10faa3fe4458893f2292135c15b8328805300240b08011146629d424e87230b9a1e0401488d106ae29341478a1d21e62b6c56a810315b21a241459010805300a4111878b0c1e1c8c2e683571db629344ca828f28162aa40248ad50c222b641458f190631012602493951172265424e87810d6244fc55b833900f614d40688adb0a1e0f04a0a40498e9a1d3c56a913f156d00a62bc81c2801305840088a330e46152c00485df01fe24d40148ab1068e2b7455e831f0f3100a607f8935115e224400880090bc228cc0ec85df00520a440b082310e4617741fb81fb162615dc8a28aff084a108404882b702021f647db927900ce01249a64101868e25ea07fcb13146600440b0800915920fdc46685e103aa177c014829104621c8c2ee85cd0f0212742bb8901276a21d407f810103de090c28384ff0fc2043c26888b31162225449d914503f6024493c897b2849090e0f78a33002205840048ac9119a4ed408080ff05221c8c2e68781093a21d4480857707ee17840ea85df005208c42ee8243021e134445988b1112a24ec8a281fb012249e44bd87e910e61f2c3f0844d0bee0f2a121ca3300220a4400485df0bc22b2446689010e4617343c0849d10ea07bca24857707ee17743b482430842225449e8244848728cc00481d900521c8c2ee8243084a22c449d824583f62daa121c53d1182236c2d68485053d07be1a38160801328cc14881610e46152c004863f03de2ac41a38add157a0c7c9b1879883df07bc004864d0c7e28cc1488161046200443918b130b9a1e0424e83a30aee2bb48a48af929b621d41cd88eb09fe1da444b88b508421094048837b0a7900261998a3305221c8c2e6878103de002443a41ef82c228cc47181ef22922c4a0fdc57b063e0ca20f7cab1028a070e1a38adc828b0a4418f901e801328cc0b087230a960024558834715ba0c7c33b8abd0f3224ec42682b88013233400885cd0f020fdc33c87d716260e8c2bb914915f2536ca24800911d613fc44b842101221afc229814482c3004451987230b9a1e040b08b13093a07bc4b2896313b229d433d81db05220c7410c82b520762c7c12182130526091403480b90fd20afc5118837109e212c07f8ff91dc621d42f391d107421f2c0e182d903f50ad618e829103b61c8c3db429384320c7414881db0cf61c8c3ee87e905261edc12141fb8bf207ea149c069048b0c7402383fd07a507be5898a3313ea07bc7f9814c82c328cc2ee854b15920ad419582450b2a27d40ed81ef164e0c8c0b041ef8bf62daa0b0ce2b03de46f407b837c82070d1c500401180222b2203cc59d223900460818a330e4617343c083f71626127448b83a30aee2bf44b78b8502c2238c47588cd116a4ed457f8047016e00442ce84fd09fe0e4443a8291052625e49c540119466040c58982970f02127457e896f0aee058439183f7002202445c288e3119a4ed447588b515fe109403c853d1192243c3e1429f92f24bba03cc3a30cde17ec3e08a9524f201e43f484ff053d040e5898103159110ae21590f48207127451987230b9a1e041fb83a30aee19e457e896f170a058400888e311d6233445a93b515fe109402380b712f210d446388191bf2167427f8923020510d6048802511521fac245806708a611343eb8391042e1f32212c49d0aee0e8c57f80f309a10f4e24e82190522288c184886110c63fe43ea8ebb099e157202ac5a300a909d62d180428003217400042458aee029a000c2750f1a00041e9815680032a240108001152e29dc2bd842504a24e44548400180422a5c54487130f1e10948968787048a010c0ab836720ba) (ReplayFast.packedGroup 6 0x305c0cc8ca1010e2f7412d803109ee022c648408780f6025c60b8199194206545de804f191a021c64c8c31006e01a443d88211495025e0278c8d010e3264618809717ba13340349197255d025e0278c8d010e326400a80370b9e096c27b8097006330c4018809507c23252018c01504b613dc0438c9900f630c45c4803104660b0c0e040979bf23244460888502f1021e03d8c31009e32340158015006e025c4d08c17016e32840d08bbd005a021c0258098816f30c403d815b016e00dc2e885cf07da325477b844d2502207a04bc07b02b630c40278c8d0b9e13dc28b8519194232440bc88730fea23740458c17012e2ef40cf8c8b01821eb42d640c19922113405c4097810e10a2045c04f191a173c0bc887300f630c40ca8197177a322c22c931080f730c400a807b19323db449c8c171942058c021407b802a421c5ee804f191a00dc266806910f621c446188070a724abc27b8f4b182d013e1f38c95009e31dc2e785cd00f623841f58ca704261b1430c407b80ee231c045801501ce13dc8438bdd004e013c63b83e7192a025c01b821300f632643b6853c8117013c63b83e7192a025c00a803702b6030401d8195033230c45de8ca11f82022a060c15b009e31dc1f38c95012e00dc60b80c1194206440d08c3112e62ef2060c0c101bf0f7c64840c187ce32541f48c99006e174497284fd110a23046fc40bf80961f1a027c3e7009d02ae01b8df88133174c2e880e501ce02640ad87c710ad013e1f583df194e0fa4648804f071230c2027cc99192a00542e985d10b9e173404a804f17ba421c12d84f700620f2415782cb110e3134416821103bd013e64a80950ba2173c0558b9b009e2ef422886c10941013e00a85d3009e02fc07384f704c646cc63140bf9932325404a815b0342328427e806a815702d464a81b100c602ac5de85b1036200547b6814e8157005422884b702b6057c7b68c168063056c78884bd0a4d00561748c630062323400a820d00ef0fac653401585a2174c2e782e918c607e42e6883b120600c4646801519320fac653876d0c3500c61748c6305a2174c2e885cf0b9a02ac5ee80a10062082462691ab097a01dc1d440ab802a32641748c6305a2174c2e7806900ef220441c81fc80630b442e985cf05d2318c0fc883510f620cc0188015193200dc2e885cd00561f441d484c9193a04fc0a48c31011a2e6a034c5d10b9a13341d44015817e005410680a8802b01a416885d30b9e0ba463181f9106600c400a8c3117ba009c01b83ed192a02543e8406985a2174c2e782e918c607e441d888f00d201da054c3f1194d01de16885d30b9e0ba463181f9106a1ffc018801517ba009c2e892c7182e02743e480471736050c64e8077099e03fa03dc519192200cc01b92df00d101de01b918480d317442e784f70a320f2464840678ba217341d4403f812a02e200acb8907620b8c17580df002a0bc415340379712174c2e7803f006e30c407880f501da2f7464c8bfb00ce0b4417182e905d60054631918100ed019e01b8c3101da2fec0788bdd014203d464c8b890ba2173c2e6825b03ae485c27b84bd09ca324496b8c8c806f01a401b803b17f603ac0938bdc807706247b6403988b20eca01bcc1700762f740758bfb01e6326404e8069007200dc01f8b890ba617442e785cd00ce0abc11980ab031e2ef41f8804b194e1f243e388fd0ffa186c14b80c080cf305c01d8bdd01d62fec0798c99013a00e401b803f0ba6174405488fb10661f1c0258bbd00ce01ec63140a980d24b64653803f0b9e173430d876505ed00ee034803b007200dc2e985d1027e04ec64e8b9b008e02a45fd80ef013e040464c40a9837e421a03bc5d30b9a02a2034c03b007e174c2e782d100ee326407980ef17ba2fec09382e9182e318c0fc88351f6e01a2054c2af059602a2034c13f027632745cd804700d24adc20e8c8d07ce3252080c7c70fca4adc07fc3e9191901de03b8bfb01d62f7401c80370ba61744093813b07d20fb460b8b9b191a325404f8047284a4b4207dc04701f304ec5cd40e3824e305a054c1df189901de168803b007e174c2e780a902b606240c78c17177a012c1748c6303f21fe403b40b987da3252054c2d1007200dc01f85d30ba2173c05c8bbd01c602640548c1700961f2441a80f881c70b4401f85d30ba2173c071844909ee32441e4888d107203e60fc80be817300fc2e885cf0172038c22484f719220f24446883900f602fe1748c62817300fc2e985d10b9e005c041844b05d2318c0fb883b111e0f1c05bc3e3192101ee2e985cf03ed019e0c782e9237e0fc41f180e7040e3c4c8f6404d856215c432f840926e2172a024c6270d5d004684e83df082d002600480110092013434383ff049d013600480110092019c5198b6b15324f6c5b089f50432089a024c0110012019c0048b1300220134024807b0bba23a45b586770f320c6c05b89f500e2245205bd0f5146501ee5b594c1127624d4466884d15e24f3451980f703b63e9c15c8a9880932c4c008804d093a177447480090822152ca3a804900f602dc50d89691332259c57b80fd01f603e433b8a7d06ee277419190f503b610ac298893d127624d41d08841109a23342ab864d06c240ec58f806904261fa43ee87cb0172074a05bc07b16260044026804901ee152ca3a800916d6)) (q (ReplayFast.packedGroup 6 0x7fc9f78f3b0972068a078c49b0e4201da045c28901161682076c111259503a618e829126b9035e0ed8883109a2eca03cc78100f1007e3b2801e815f1a9406b401d9d620e4c10093a6802f007400b80af1259039600f802081c7007c0a686de81bf1c9484940d784320fe43bf91d10dd63e6c4a386dc81ab0d3c07e81b681a70d7c9b940b9843202e2060cee72261007e0ab8003003d02fe1e182e51ba1007e03e81570dbe1f045188719003e02fc54b8783052241749aa8367225a165c5998a591f422d742e780c115de0f0c8a688f111ee246c7ce849f11da2d142c18ac6818301f436f912d12b21f049aa8a591666417405f8a970f0628c438c878f0b6a1ed403c8b44817f01f47cb86de803f01f436f8f9700fa1b7c896801e817b0fe424f82c4803f01f405f831b0f822d5405e86df0f0e0c541428367003e11cc7d0813b016502fe03e87c116aa02f436f86bb136e0c5482e82851de6125419d8b8309f2115a05ec7c100fa28c454b82910c2e1cb451789f28173173433a81f50fc61b0c44182c0816f16743a7877d01d21e4403c40b18d2a01c419d815507120a041c189b8815b1d540844079852a0d2c24f949500f2127c9e840ab80fa0db204cc131013102a684e80048143183c306409f86960b4a04ec9f5004227141c789cc813710cc2b940998266001204bd20f04524e8204ad21309b1024e136933f04dd024610f82590caa007a047c34d06dd023682883ef1eb5022e1f080878c661b52042c3f5039d01ee2e6871f05221e0c24d8875028901de3c1812480d71cd4159404f80e2013a034c7a717a500ce39a803280cf1e0413f405980b209b2027c58f1859012e3c4808e808f3d1441e40458f160c5a020c14f09e2056201fc379169d00ee51a8a60807329945f18a66806f291419089c4806b0f3c2964033877618bca6640318df20bf2017c70d0e0200d4282402d8e9e0b7a015d1fd203d009e4fa87bd13e5004e16482330df21bc405682e9136a1484009801d25a9009634683bd20a2163c1f78f7c802b00ac64683e70056323400a83e91931005600a8bfb007230c4012809b013e038c5ee4025807230c40168025002a2fec01785d30ba200cc0188c17004e2ef405588c10f8e011401f4027992a00e4618802d006600c460b802717ba00dc094818b1736112c01d812d193900ee04884cb017900c600a8bfb02e60e046454027804a00ac64680370062230401d853c804b009c01280f917b900fe0948b9a805b00e4618802d17ba00545fd803f013e038a01fc039186200b45ee8033007e049c07d8c16807f00545fd802f0ba61744408880b0f92009407c402d8056323400a802d17f500ee3b680768073325404a803900762f72016c02d002a2fec48c803f102500ee013803b006600fa01dc037104e00ec0da403f806e035a01ccc95002a2fec01c815d02ca059c60b8bbd191604cc1328c9d18ee04bc5cd8025083a10dc01d4039992a025403580338056323400a8bfb005b140c06f402b8ba21734016802b193201a41d38bdd007e00ac64c85cd0ba200b41d484c9193a01a45ee801517f6173c0998c17013e04fc6188033008210b423e803880830f84648402b805602e2019c01500662fea015c5d10b9a00b41d3841b173601045ee83a9099e32740158143186100ae05480950ba2173401683a708362e6c0208bdd0752133c64e802b002a2fec01780370b9e183c023876501620834109821118c631dc626824b07c60712023c095002a2fec09b8c1702ba011c3ff8849055e1b8440f880906820b4417b404782ba20843704041805a17442e683a707da00fe64a841b08322e6c0a48c9c806705740b28169182e2ef499d8ca0805b00b46188033193200fc0158871005a30c401d887b104200547618bfa807700545fd802f006e05940b38bbd1916099463b80930082082c1358c62806700b46188871100e00545fd803317ba026c26693448073140c0bc4033805621e4438802d186200cc60b802d186221ec4108037025e2e6c04681bc8067202400a8bfb005e00dc2e985d101aa057404f85010a061f1c6508c910096011c5de8b9b08e245e40d28c8b01a6318c13183e518ee329c0498213008100b643c802b006600b464c84cd00622f72016c3ed192a00cc25e8879110a00ac00a8bfb0ba2173c1f18c91257e05e41e38ca109ee112c01687f70b9500ce4388807002a2fec019918d17b900ce43c802b006300545fd802f0ba6174409d81271736305c023809f0f8d00b600a8bfb005e174c2e8818d0326305c5de809f017d005601b85d10b9a00540278c8d005a2f74050825b09ee00cc6489217193200c429283a8806300b45ee80a1002a00cc6489217193200c40278c8d099204fc64e4033806200540168bdd210e063c5de825b09ee056c03d8ca10076305c2e88039010a03e2016c015006200ec60b804f191a00ac2e985d1013a00cc0ad818f177a00b402587c70f9221e43f9806919320fb41f18c9525563242019c015006200ec60b809d009e323401b85cf01ce13dc019888702f2324428c8c99099a46840344033802a00c401d8c17013a013c646802b0ba6174443d8069193214640338c91099e00cc64e87c9008e050c5cd407b8062013c64680150b9e0644290908701ce24e46488bdd09ee32640bc92a500d100c603d8015012e) (q (ReplayFast.packedGroup 6 0x1bc43ac80bf16b104ee09d8216838708ac0eb41779682075c09d802102e605dc876413b968208b409d81c2845b010c7c081c284570d6c5a041c390ba03245b281d70386084c597804303fa03445a0817303b203dc17a8a2d063e048a0e1c055014e070c0dc8b4083872d04126822b03ae52cc0648b65042607f41a68b2f036e070c36d89ee845706fc5a080550676029c0dec1110b0a47d42a381bc84272d0402a80a704261d5439585430ef61614113c3eb17e1088ea8086a50385084e109821793f205ca109c1d70b0a5222108c2f313f1006e0b98677003600945a841fd83fa2982106c02513ad07f60b9912d154d075e02a80a683730cdc2c280cb1ef502b608880ac805303f4014831f052218fc31e83091f464e720a3c34d0599042e3a4894480bf0d8c4014055897a055c42e8b6500aa2a4c02f81730e3a10f4516831f0522030c530853b069a1d241a189ef128a2cbc085837f00aa2a4c148834d00be05cc18f871d0e92251424e8b4107f6251c29d89ef06760d94a2980431586441403293d515d5042e24e8b4106760154549829102e60c7c02f8e630b12006c17f84c126e6006473040c3897a030a059c2f502ad015602f82f902162d947c08043016604ec5a080551f1228b209dc32b03f9042e25e81d680bf017c25e808b90ba055a02fc4bd02ae0bd402f836502e615f4561804301162e0c4f7408b82e61e5c51685750af22d047548a9316ca017c1a4857d15861c743be91d11f36253c045813b165e5354575910506be00ea045c57502e615e45a08ea915262d942be8ac30dca126c0a3405f82e615e45a0857d1586100c2ba84bd02ae017c549880316ca042c4f7808b165e1d1c17a8a2d025e0cd45a8408b82e615e45a0857d1586100c2ba805f152612f40ab8803021627bc10c8b650f2e525ca6a8a5505ea022c48580f7041a28b40dc830716b21d24074803b261a2d42106c4bd02ae08344018b64841b05cc2bc8b410afa2b0c2ba87450d4206e60888043069e03dc0b9810b13de24447cd894f0372051e45b8b2f29aa2baa085c403021642e202fc11b00bd04ee3a38291086104be0ed807a811b1d1c13d4025a0a200941de858f23990096012808d1d82414482781e9066a160c01083bd02e60fbc312858f088204bc0a391bd041a04ec549408d818e3b040f1808c841b273c18f8321137d0236202808c82931cac2a184a90eaa4a5c84e81cd029211a2060c783093e0302104c62321564eb40ba83df242a1562100c7bd168d07fe2e78b4e80c301840b041fd9d52046c2368f3883f70c8c4f741f98c2205e205ec74b017902362c7808c806b0bd43aa832b2166045c90981132092052c01a80228117010c1a7835103f202cc14482f3148a1ab404541f98f4e00e40e3c021297e0682059c7a7007652fc059408b8fde0cac17992130116081a0d7c85d004104ee5ac8aeb02e627bc5a08a2d0e7e1c4c14882e081932a64059c0c902bd02ae0af8161069a059a034c289015501860348020809b0aa409d401987da018402683f1037e0e2436a8381070e02cc055807d00861ddc3b982f301ce00ec1f4882f0032001c0d785f320f6071c01d8043165e263c0688dc51ace37646e78db9056e178451b40198076039c021826d12fa025c00c825d0206115c597898f23dd02ce1c38061009a06fc1c483f107023e84896866d0e021d4417b80b307d20b6c00c82ce838f1adc06881a3966a1ef40ae406187e20e2436a935500c20bcc055406180c2052e2a282f680c34d541f88389029500664be806104de024c12c86b9223e0064041414b8daa01f2098c66921d102662c2891f0ada04c40e34031824e0262006c72b09d6068c018814b029200340e641f78e9e21da0fac219035107be3388b8d13a5077e24f83f707b907060e0802083b316144dd41d7a032055a0eac14d0459074e247824081bf126c3a385a901bd03c62e680f0838b0f441ef90aa83530d343008f1a82f70c84170413f9eda516407040958662431404a413b8e1a0aac2008022814b0a241b280810352189c46b404d870204fc0df8127038a04ec3c391170ea2013417a877709b6029209dc1c5027606fc09f838907d20bd43b987770a8e2d9c0528789111608dc0bd41cf95920a640b041c5824e04fc1c4854909ce136c06581c516ce02aa0e2c1bf05ee0a949cf40c596820314597417b87da0fc4435897f02f62b0a0bfc17f067d070e0cf8aea838328cc3dd8164837b16e42d9800480fb01f4606402780fa009a020c07d008100ee03e803a836f01f4434403980fa00e20dac07d169506c603e94a6834b01f42b141a180fa142a0cfc07d145501a603e8068833b01f451a419980fa2cc20cbc07d2561065603e8fcc832701f48e1419180fa40e20c7c07d1515063603e902e831301f45a6417980fa2d520b9c07d16c505a603e8b4482cf01f4532416580fa28c20b1c07d16b9058603e8b6a82bf01f454b415d80fa2cca0aac07d158d053e03e8aee829b01f42ca414380fa27ca09cc07d0d2d04ce155802281df03bc6e480eb1b1103be07783aa824b01f45b5810f80fa16a459941098212043c68282391a01043e11f823d1c4104267138e410476343a081c07d0e590406173825481ff076c3918b8e81f7002451c40f98c9a0c0207ac2c114b900060008a6e81e719a432f840f081a) (ReplayFast.packedGroup 6 0xc7c38f81a7157e173403989d504324d5c29d81db0976217c7718575028a1264053872b01ad01ce0c0827a80bb1cac3a981c92049015e0aa82f517c501460448184809b0cac1b8801b0085010619d8254807701445a3403582de008e42e80e480370d6400940198f7a050a009c013071200d485980311f2e0cac020811b025a049c094801b24260bd400c809503d204240c98e631b22008c7194013802613ca011c2b7036d004e0098385242600d485994bf02b63e5c85d870d0556010408d80c5004617247b68072804708a435c8f4504ee079c30280230739004e1c290b302b6015c142808305da195c859805721760314155870d242600ec859811b0d7252fc0ad8f9708e2171c1ce805d002500d619594bf01ca00d419382f6806b0a2403e838a806308a43978f8104520d2409f807f05123e241a48f97070a3d840728035009a048c2a38030809b0e1485d8f61022e031408d8389050a3e047cb8035017602a407c906b075a0f34026407f86560d24745838b24263d8485d8f810452025c1398eb3030e062a02ec2290f160b1c821403b980e01fa011c6b907ce11e2009c05d0656484c8598113022e008c7c08f970b92101c1ea82ed21761c047c482290f16075406681590076163c2708139082e0a24009826e819b008c2e48407209211fc07084e50199075620383b50d1a07520f3c02307ae081a0c8c19102c103d689f81e70c1e03d2099c1c90482119409941f983f2058a0bec59d01fa127c3a0829501a20d2c19e417194de0a44185413b827641d20b7c16f011501f61c4827e80e701f4039416f82de08f437884ab0b0a0eba0b7c23d0eba1d4417b416d82e208d2042ca6f14ee2a140428a90823b118c13140c78b2e08dc3d1811c80fb05bc03e8d2f02da36b2054c043046e171c039c0a900e502c60728edb066205dc0e1835905da2a6a054c97102f9013e2c78071067602c440280a9018e200c1bf804e81630cec2c78071071220040588221044a0062054c33b0e56163c2a383b701510536088814c851727d45f1814284e344dc12994d70f41060e144838a82df01f40b781831a5103ce144835f01e509b60b08a3313ea14c45ab426185ea039212fc69500e2163c23a8383088d04d625894b881eb03d44e2407f80460f3403f40f3843e1e240f081c304c2097c0bb826d026a45e454080f30bd209c20a3c67d211d021e14781468037021c00d40c98d760322144c2890035016e02d801a80ef01dc00d4287a2de006a140d255003509fe1ae801a8137026c00d40498092006a019c033003506de35d81b684f751e400d4271a996006a0cdc19b00350436086801a84df3d8c00d426d882a006a135c38d0035069e0d3801a84cb1aec60e4263959e006a130cead0035097e192801a84b7531c00d4255922a006a0d8c6bb036109465b3801a849f503400d424ba7ba006a124cf1900350916330801a84873a3400d42418b42006a11fc58b003508f6590801a84774eec00d4239a6de006a11ad433003508c679f801a845b092400d422ba952006a111c6bb28f5085e1aa801a8427111400d41e183c2006a108d01100350836814801a83fb197400d41fb8df6006a0fbcf4f0035075e7b4801a8393189c00d41c38d5a006a0c0c6ab003505fe354801a82ef1a2400d41738d0e006a0b8c683003504f6319801a82770a1c00d41398d7604e209ac6d1003504ce36a801a82474f4ca7580cc80331cac0968127003213b207cc14d208903868ae852d07aa1722043c32b00820a241c5863300320d740438f1925ee0c4460380c5855204ca05fca4914b615ec0b340a5851a2d22020c117213500ee23784710226045c3c5870d05520c34187802302b2010415684390739006e01d8f97018a006c0ad80bf0a9600ec052939f14c205cc05b8a92818b2cbc052d355007500de01b816680fb06040bf407785e6029200bc789002d016e144901080ab2e2c0e4402f81c200ba022c13500b500ee5b2817321ee0bcc0eb803b0952006c0ad8a6106a21e9c05f854b02e601f44fc8a2d0eaa1cac35785430c1e01545498171008a172422d8eb516b101563a4801b017e05cc07e831f0246219406786a11216116c5ac403b8036056c530803b017e152c3d385c70b4605cc59789f901a2036c549832b05ea039c516837703f6373201dc01b017e168c3d38173165e27e4561849f29e60bd4516871f04bd009614a81f68037006c021805502e606fca1d89f9014e0d94108807d0e56150c357803b036e0a3c7c09373020600941f5909d206215d409e401b8036010a012c173041a2aaa00dc17300362b0c597802516ca1eec01080770e3e0bd40db407782e602fc2bd849f0b363eb43ea894d11a21eec010874705e6298407c87af0c8201dc06240f9869a03167c08a92804b05cc05f801b158615ec597878f15d609341b480211f4209445ac401b817e2cbc02a80a70a9600945a8813b0f1e031400d8f991525006e05f878f15d60fe40b9871b0b9a127c02a80a700361df4126836900423e843a08b590d4627244788f3d1d6e03e448d413b80aa029c0128b51165e05cc5b290f71f022a4c54e8b65017e166c0b9871b0b9a127c03b834d10be2524213822323b627ba05fc13b038605dc5a081d7042607f4168858505aa039c0218b2f152603441a58aeb04262cbc0eb8ef306ce)))) (q (q (ReplayFast.packedGroup 6 0x1fe311801c80170864191828f0e3e23fc42f88631f3621343ea8941160a002c15d857503e2029a030c7bd0335014e0df84870e52099c0dd92b90cae17d41f5933c806700040ce819a805f00040cd819d03361ef400089f5005e061c0008033007f013454c40338002066c5af89f5005e0cd4000821905f21a6c519828f0e3e2cd4338877d006a077c5a3803322a6217c49d91d1160a0cb42ba943f039d00ce0008499093645dc053803181620262017c001166a1d3c5198323051e1c7c0cd86710efa2bc434f802f0ca2195c3468209006a2d7ca0f83f50b9e0f0c5a3804d153208645bc890923ce03dc365402f8002066c578869f166a1d3c5198323051e1c7c338877d038a2d7c2e7804d153205ec10c8b47005e4744184832d01ee00c449d87e3160a0fcc2ba892b0ade1264a094031909a3c9c902860f0aa500be2e7886110be4f140f280350b06029a00cc2f5000e054c52e802f003200045ab8007050227ac29d804d151d00660178019050227aa00cc00105ea28a452e8019005e01340038b57151e1e5401885750512109c7cd894f006600d414c84ab00a63b1c8bb8511018e04cc01f40538002001c17a8a2914ba00bc019803505322d5c0268a8f084e218410c877d15d2017435281ff278900ce0008019009a001c5ab8a8f0f2a00c418f8575051205cc106821115d22d3c36d808f0c962caa018c001000e2a3c18f828916ae2cf40cb8579041a029c574804f015e27aa017c00116ae1ef4003401980022d5c018834d151d001e0bc800705de0bd40008f8900c1005e19d8b7a800f000401980e500a6059c0b28161009a057c055800706fe0d940218017033e44144a58947112a3af48e880190d1e0cec5c19137006a06c4031867307ea108c1cf86311209005e000800706ca010c029804d0156057c01980e50e5205840b387490d3a059403f8143020647444328f9b02d2253c20487af0b2e02543aa8267002e00ba03fc001000e0d94021804d02be00cc072805302ca0584347833b043e097410781e302d2035403f815c800f000401980e500a605940b0808b00321a3c19d821f050a4dcc12e88bf04b206fc0499179030e001a045c001009a02ac0af80e502ce0a3c0b087490d3a0c748e8885f1f363f1c4a787af0b2e022c0ad85ab024a06440cf87551d8e3b1404b94d5026a3db409b803504f20f8476f408b8002165c0b0874900860a7416e80cf29b206ac088818c80fb46540b14053928600040b087bf0067014c179803302ad014e000819b009a0182028c00102ae00841ad81b4806f3b8c0a2402d838604ea011c0010b0a084c15e4015882600d2000c1af004605bc3c380bb019a010c0008f97002a00b401b8a271512027c4298ebd1eee27a41b3810c806f00b47cb80230512033402180bb02fa00dc2e685cf151e085c5484037805a00047cb8023019a010c05d817d141a0a3c24f80150e2605bc0c782890e8213dc04386ef006a216410694170b8a0d240fb402d802a1c4c011822b1f2e0004066804301761d040b78a4514b6280c07e831f0522127c2ce81ad0c9a1924060400180020056011816f02d2033402180bb1f2e08ac0af817d02cd000604580cb055e033402180bb09ee12f4011816f0efa1c4c000896d225a296c1448f97066e031407c80d11512039c4f4829506960c847bb8219005a359400a80ef1b76372442f88630416261c0298397103a0142000c713019a010c05d874109ee008c24f859d1f2e08ac062807d006a43fc7dc803727a20002066c765004608ac06640bba6aa02ec3b2815d144a1c4c011816f165205747cb822b019a031403e8a8514ae010c4f3832f006902ee3b2808b097a008c0b7871901764d545948f97045603345428a570242010c18f8743069603f4872886110be3e6c7fc884d1f8e239c4a082b905760f140a381d101d600d40708ec10c1e2cac3b786770c420e642f140bb804605743ad823c80fb022c2c780cb004605bc144807d01f208348ce80ba81f3008c144825081c3008c0bf828904750336011807d05ed03160118286817717140eb40b781e2217a03fc14b00fe07b2058c54701c902a62b2811903d5028e36386c30d82394204dc0b10b92047a04bc4090b5e29ca04ac10f0085022633983a3170a1b0421040878efa127c3a7908b29e5020e2d7851080ff1d5439486310ef5017e179814a808b183c0ee403582aa01fc02280350086093402f822b05ed01fe01a8043008a017c03ec1bf06d20cdc0c1405f806a010c022824d01c900d601a8045808a2b2201ac07d14de00d49aa8ab300be2174115802102fa292202fcab301ca017c05b8a48806b00d455c407d808a3e5c5644045809a01140aa805785e62f8a022ca6f02aa015c0b887bd00fa01fc0fe8a1714922a9418f834d05121a9404189d502ee0cec02d8ac1010e2acc2d2907f03522dcc4a5864d03e6227c11f81c306ca07840228130810f2a94352834d0e92055438f831f012a021c1fd849910a6251c5da90a1220a1ebc0448ab90086165c0a6809a812b055418f8015069a1d2438f877f0aea02244a48fc7123a2ed405384c5014502263a490a1220a2ae4a4b804281070d340aa871f063e19fc9ab853b0db602bc7cd857515662ae44a79497220a010a03fcbe302a901f60aa87bb0042015c0b88a6f02aa1ef40c08a171492) (q (ReplayFast.packedGroup 6 0x840ab801705224d6c00f82910642086441f893b06c22dd40318023006a107c26340138002001400582f9000e004c14482f302ae0bbc081802b05220a2c9ad885f219e03dc96580a1049100c6148935b127500ae00082f305de0702009c2f301c900160028261000a0cec00b828905ea05dc0ab90c30b0a06e4015937c800b0a0407280010676005c0058783000e173400980a7008a1c8401f8575008e05840ae81650062126c3a3829100860a7443a8f7b000a22bc05a84d4808f001c00b8013014e1c8401f829921a600d201fcb83000e005c00980a7008a00fc01a8047000e005c00980a7008a00fc1fa800123b6067a023c0010c9a005c00980a7000e19bc00582f9008600c40db821505e60cb2022c39f07464de401a403f802e004c869803e80270cec00981bf0379004e0008012807f00d40538001002e002c3c180070b9a068c0db849b052200fc0b08747011a21dc4498ff9011100fe337831f16ea2a5439c893c8063000400b800b000e17340b0815d02ca1a7406f4017801612c400b94ff006a525c2ba81111e5e0fcc8ec80a7000e0e8c0ab80ad007e00c413287550bba0e542d9805f23ee0f9414280a2807f0fcc14482630492120402240318002001c2ee826d0d3a00b43de82f902061e0c00380b9028500b600081b6802f00b40ab82f30062434c000803100160be4196802d02ae12c400385dd006a005c01f804715e2137c00081cf02c2029c003803507461c8418f81ef0501011e000816102ae1d54053800b0f123b14763840701ee02a40328a32807f00b40538007006a0e8c2ee8157007e00c43aa804300161e243a4803b008e095c11981650096053c20480dd1d8a16bc0f0816303f204d40e583c111c9012e003803507460cec45b894b1ff222548a4828505020744a258b9e808f00b40ab82f50002002c17c802d006200fc003803b0e92029c01a83a306760cb40218281050a011c0a781b1116e16ac1fa88a1129601d444a827100c62e7a023cec51d8e045409b92b904a500fe000816714ce00c401dc7bd050100c6000800b05f20cb401680a70086001c018803b008e00fc50189c501d23b6201fc001001600b405382f9065a00c401d80470206001c3de803f0512100c12482830069011e0008007146627d40ed803723a100fe000800b052a0be401d810300620cb4003802d014e1c8402185cd007e08647bb8f8f09763e6c2ba84c50986253c76380ff220a286201fc74900160a5417c8103000e19dc01680a70e42010c25889bd007e15d42c483fb042a00d44a3864700ca468ca80403f8962002c763857113b603dc91f88b6807700b40594031805a055c0b382f50002050c0b0802d014e010c00582f9000e040c0b2935703b60d1443091051ff2053c8a494d5006900b63c48585005a1d5422785430e5614cc1f5877a805b00042c2800b05f2001c010802d0ec603640188103007628cc4fa8291003e08640ed828926c24d9c1a4830901ee070c965811d009500ee5f18043069e001c0b28033a6c2050a018c00101c603ca016c0010042020c00582f9000e1774196803114ce00cc1dc8e1513ea0cec071806902ee44dc12e91791e1600b2019c5850962150486c403197c60142005c0010016055c010835b034100ae0008177043e09aa005c04d0015005e1f483bf07be3e144ba400b8002057c54c87bd0002005c0058a4504060a3c157800702be1c6c3be8a990b9a0a240b9820d045a29dc08189cd03b600bc02194af29fe0bec053849900562a12017d10512963fe4a4881fa802f00040058a4504060a3c1578a99000e005c144802f00860cb4018872b095616141408103139a0d4c8828a77010614440638133028100c601a815f0062001a017c017006a080c0af8007005e00c605385fb05022732017c017051203b48cf91d929660924131859700ba183c2408084802f0004064400b85e600040e3400780160bcc0008021002e2d5c003822302d9005e5f1800680170004003800b0042005c3dd8b568033000401d8a88802f002c072816c8017001c17a801903361ef40054013895600c2005c0010016299c519871f00262cd43a78017168e00bc0268a9900f2476c021402f8002004c59a8017168e299c519828f0e3e002c0cd86710efa05d45788fd3017a2d7a00bc00100262cd4519800b06761a3c0cd8729005e00d4019817515e24b745208b5f0786013454c831f002e39b42ba82e5039d00ce3c4800b0812306a017cb830015004e005801321a6004c005868f03361ca40268001006a12c43c4875514660cec54c831f002e15d40e794971d8e25dc19692dd148207341bf8e5e802f000418f871f0ce21e6449e821f002e083c44a806304fa2bc2009c00114661c7c005833b0d1e066c3388765168e014c5c1803507ee00bc0098a99063e1e6449e8285002e22548848148802700043b28bc70eaa0cec394878b1db60dd404d844f00860aa40098f4506fe1dec77e932907b217ac0368046805f00045a3803514ce029c0ba8b5f0b9e1d340d9803e801701340008061146627d4019828f0e3e00bc3b28a99001601bc2ba805300d62f1c11386ae80d7000419a81ce80a700045a381990af201ac053400b8002018454c803314660a3c38f89f5005e0d2419681bf0536121c38b8053168e002c07b923d15e201fc5af874d02f5) (ReplayFast.packedGroup 6 0x1c6c5a3818904320c8429d84270f7a15d4430828902e60bd402d820d1ff221045138b3f15ce3aec1b0940327ed000e0098b830002004c19d80070022058433b871b000a177401a8199000628cc18f8799127a0a1444a800f23b60d9457882390122018c13e400f8002001c00881610cee1c6c0028199000628cc18f8799126a3b8c466800b05a20be4021832d04d1000e00780a70026000c14040138002001c00881610e36003c053800b052a00140c485cd13ea0c840098af107f2005459a8a69007a1d3c24f90ff035a0a74377803501ee21442c78925108628ca00ac001002227d400780a700160b4417c8007002a0d241a5832d053a0a6c2438717002e28cc306860f0d5e00745b840178002004417c800b05a227d400a832d06960a7400780a7066e000c1184015800200440098af107f205841908219000e19dc0058295000a06242e6830310c24fdc4868b5f0d3e090a009c0010022003c053800b05a20be400380130e861d3c3a68021166a2d7c17a84a9227e24c4519860f065a2dda009c001002205841908219000e003c053800b052a00140098199002a0c0c771824f0002000c76481b6802b00040028011002606642ba81610642086400386770e36003c053800b052a0b4417c81890b9a0d2c196829d002a2cd424f8025123a3fe442f836b01ee154449287e3049e28cc35e82c0802b020414d81d28027000400881610642001c38d800b052a00140c485cd160a3e3c49d893500862474771849f06d60dcc59a40118002003c053800b052a0be40028189000e17341c7834d0e92008417a80110e36004c08187bd051200548508017041a00d42bd843b0a760fec4f3885300922ed44f6401785ea001c50c936113b500564a48947123a3af41fd854f0609004e01d80118002003c053800b071e008417a81650e920d3416880050312001c008833b009e00d4009814f031a42844a58949113e1b9c140812b093e23b403a815d078208bc2e485fc8027003c053800b071e008400882d123b6010c06d902702b90046005838f00420bd40b2834d0066001a007c001093a001c390800b052a0b4417c800503121734007816101561d2448e885f11a20044021819101fa17ba008c001001e002c0b0874905a20be405580050312127414a80070e42173448e89492142053c36c807723b619bc013821900cd003e000849d000e1b6425e800b0bba15e400780430052235417a80fa801f00042bc849d000e1c8436c84bd00160a5417c81bf06ca0bd49b9800902060d34085400b80161b6417a8001000e003c0b386770016001452d8579093a255c53382970db212f42ee8a03063e1ba416b8a4f127a24ec7fc808d0c42295c02a8745006a297c5c180f4801f030c005c00b02ce00041778165052200140b4816105f20d7c00781bf07120a7406a801102ba058c1028058801f05940698103001e050a008c00102c21d14350835f05de00140b482f9000e1774432810305e6039411c400f800e0bcc51780210c1e184c03e400b8016003c0008a3305de299a007cbe300ae0bd4501400b8016003c02b8a57000a296c18f8291014e004c1a48365008609d407e8be30f7a438c39581fd0a861d542ba81010021004e0078057055e001c2ee8013138a1ef411c4013801e015c002831f000e21fc3de87bb16ea0a240e18021017e04f411d400f8002002c0028b3514ce2d1c00789f505e60004533835f0002038c15780070bba08e2007c31f0522001c10c81db05e600849b093670692433c89880f700860a7400793f08017000418f8291000e1c6c0538005031217340058a67168e127c00989f51d9a1d044a14013800200145a3849f00261d2c9fe8b5e8027000419d831f055e001c002862112762dd40cc804f00e2038c034825b04be0912005c0a70016015c000831f000e1c6c0028a5b138a10ec01a804f0071002e3a38007000a015c52d800b093e0a82005c00123a20c7c86782190e8e0a4400386770e3600140c485cd14b6127c018887716ea1eac2a8890c800b0004003800b05f2005c0028013003e00ac15787230522040c0168219006e059c5338a570e8e04bc05384ab0b0a1cac3de80d7107e217c1b091d100c61eac0118014806f0004003802b005a076c00b800b007e029c0228b3502ba00dc2134045800200fc0538007005600b40ed800b0432001417c82af02061c8c2e6874f093601ec25d8160807f0004005802d0432001417c802b055e040c14880070e46007c00984ab0b0a1cac06b883f10be24ec1b090cf23a23e5403180f701560a740a88f7916ea02d401a841f01fd00b6000800500160be401582af0206007c0098017028627d44e2810713ce1ef4144802d20fe276c106803526ea029c255858529661444063813306f227b2016c001000a005c4f389f50e8e004c00582f9020e25544a989c500560abc0818291000e1c8c3c1854b1292251c0788313048e3af405384a30606439410e821b01ee1f2c08281d88057007c17a80010056029c0098005002e002c0038a03146628940b289bd016e109a015c001003e004c002801700160be4255858505ea040c5018a33144a05944de834d03ea00b42138a1905123e6ca5985110266253c06386c8803f0004009800b05f2055c2558585003e05ac1dc401f8002004c028800b05f2001404e8321000e))) (q (ReplayFast.packedGroup 3 0xc6c4e68a2f1692183c11d81a480270004010804300063e040d0401180060042004c00300120046026815e8013013400080a7001615e4003800f02ae0bd400482f3000617345068a4502421d2425388d112763e9487a8a7700e62732007c00100060134064400b800a000c0268a888007000400280070b9a0be400582d1052a000c5a3816900321c6c010800f002227a410c83210a76109c25d8575032a217c17a84990e56035c5134011850200040028003040205a2007c001000a002c16882f9000600640108169168e003c4f480710f7a001c2ee82f50081003e000800500160b4417c80030032008400381690cee) (q (ReplayFast.packedGroup 2 0x142e6876505ea0bcc0fe804d141a29140908015006a06940438a8509521d545e3844f0d5e0fac00680a5139900560008003001e0bcc0268a4505ea283454c801300120a24003804f02e608344e6802f14ed004e0218f81001e004c179800305ea2834090804300220a2400280070bba070c1b2824b0472) (ReplayFast.packedGroup 1 0x26006c00080050042000c0d040058026001c008871b0012003c144800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36301 : (runProg 6 (evenMask 217) (s36301,get4 s36301 0) p36301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h92 h96 h100 h112
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36301 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z956 87),Z5317,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1903 117),Z6206,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2639,Z7421,Z2639,Z2639⟩⟩,⟨⟨(R u87 Z327 87),Z3639,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R (R Z1206 u23 23) u32 32),Z5545,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨(R u53 Z2763 53),Z7777,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z619,Z3797,Z619,Z619⟩,⟨Z1464,Z5757,Z1464,Z1464⟩,⟨Z2196,Z6797,Z2196,Z2196⟩,(R u121 Z2938 121)⟩,⟨⟨Z724,(R (R Z4914 u48 48) u112 112),Z724,Z724⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5868,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R (R Z2374 u14 14) u48 48),Z7113,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z5376,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z6274,Z1945,Z1945⟩,⟨Z2693,Z7503,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z415 65),Z3686,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5585,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2097 57),Z6557,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u53 Z2817 53)⟩,⟨⟨Z639,Z3840,Z639,Z639⟩,⟨Z1509,Z5783,Z1509,Z1509⟩,⟨Z2233,Z6889,Z2233,Z2233⟩,(R u57 Z2954 57)⟩,⟨⟨Z749,Z5015,Z749,Z749⟩,⟨Z1720,Z5998,Z1720,Z1720⟩,⟨Z2416,Z7176,Z2416,Z2416⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3531,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1098,Z5419,Z1098,Z1098⟩,⟨Z1972,Z6334,Z1972,Z1972⟩,⟨(R u53 Z2726 53),Z7643,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3725,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u92 Z1316 92),(R (R Z5688 u48 48) u112 112),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2140,Z6614,Z2140,Z2140⟩,(R u64 Z2876 64)⟩,⟨⟨(R u78 Z692 78),Z3879,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1543 78),(R (R Z5819 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u100 Z2270 100),Z6937,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z814 1),Z5087,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨Z2447,Z7233,Z2447,Z2447⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨Z225,Z3594,Z225,Z225⟩,⟨(R u87 Z1160 87),(R (R Z5490 u48 48) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2003,Z6402,Z2003,Z2003⟩,⟨(R u117 Z2745 117),Z7736,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z3763,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u92 Z1369 92),Z5713,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2173,Z6678,Z2173,Z2173⟩,(R u57 Z2919 57)⟩,⟨⟨Z708,Z4493,Z708,Z708⟩,⟨(R u96 Z1585 96),(R (R Z5847 u48 48) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2322,Z7031,Z2322,Z2322⟩,(R u121 Z3040 121)⟩,⟨⟨Z895,(R (R Z5150 u48 48) u112 112),Z895,Z895⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6134,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨Z2576,Z7280,Z2576,Z2576⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z5328,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),Z6218,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2661,Z7432,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z340 4),Z3645,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z5559 u48 48) u112 112),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6486,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u117 Z2783 117),Z7787,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z623 u14 14),Z3803,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1472,(R (R Z5768 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2207,Z6825,Z2207,Z2207⟩,(R u121 Z2942 121)⟩,⟨⟨Z732,(R (R Z4959 u48 48) u112 112),Z732,Z732⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5914,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R u78 Z2383 78),Z7132,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3477,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5397 u48 48) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1950,Z6286,Z1950,Z1950⟩,⟨(R u100 Z2698 100),Z7523,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z424 65),Z3692,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5662,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6562,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u78 Z680 78),Z3859,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1528 96),(R (R Z5789 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2237,Z6902,Z2237,Z2237⟩,(R u121 Z2974 121)⟩,⟨⟨Z753,(R (R Z5036 u48 48) u112 112),Z753,Z753⟩,⟨(R Z1736 u36 36),Z6014,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2420,Z7189,Z2420,Z2420⟩,(R u64 Z3218 64)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3550,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1113,(R (R Z5447 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1976,Z6350,Z1976,Z1976⟩,⟨(R u53 Z2731 53),Z7649,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z476,Z3730,Z476,Z476⟩,⟨(R u92 Z1326 92),(R (R Z5692 u48 48) u112 112),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2147,Z6634,Z2147,Z2147⟩,Z2882⟩,⟨⟨(R u78 Z696 78),Z3883,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,Z5823,Z1553,Z1553⟩,⟨(R (R Z2291 u76 76) u112 112),Z6944,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z845 65),Z5101,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u36 36),Z6082,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2451 u112 112),Z7252,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3319⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3602,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1169 87),Z5494,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2011,Z6418,Z2011,Z2011⟩,⟨(R u117 Z2751 117),Z7744,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z545 u67 67),Z3780,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u92 Z1375 92),(R (R Z5732 u48 48) u112 112),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2180,Z6694,Z2180,Z2180⟩,(R u57 Z2926 57)⟩,⟨⟨Z712,Z4551,Z712,Z712⟩,⟨(R u96 Z1589 96),(R (R Z5851 u48 48) u112 112),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2336,Z7045,Z2336,Z2336⟩,Z3060⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5165 u48 48) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6150,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2601,Z7303,Z2601,Z2601⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),Z5336,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨Z2667,Z7450,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z347 4),Z3671,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R Z5567 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2059,Z6541,Z2059,Z2059⟩,⟨(R u117 Z2787 117),Z7805,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z629 78),Z3809,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1495,(R (R Z5772 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2216,Z6844,Z2216,Z2216⟩,Z2946⟩,⟨⟨Z738,(R (R Z4995 u48 48) u112 112),Z738,Z738⟩,⟨Z1680,Z5966,Z1680,Z1680⟩,⟨(R u78 Z2393 78),Z7141,(R u78 Z2393 78),(R u78 Z2393 78)⟩,(R u64 Z3170 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3495,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R Z5401 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1961,Z6309,Z1961,Z1961⟩,⟨(R u100 Z2706 100),Z7531,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z431 65),Z3710,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1293,Z5671,Z1293,Z1293⟩,⟨(R u121 Z2121 121),Z6581,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u78 Z684 78),Z3866,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1534 78),(R (R Z5799 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2241,Z6910,Z2241,Z2241⟩,(R u121 Z2978 121)⟩,⟨⟨Z758,(R (R Z5040 u48 48) u112 112),Z758,Z758⟩,⟨Z1743,Z6030,Z1743,Z1743⟩,⟨Z2439,Z7197,Z2439,Z2439⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3570,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,Z5463,Z1121,Z1121⟩,⟨Z1984,Z6366,Z1984,Z1984⟩,⟨(R u117 Z2737 117),Z7661,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z512,Z3737,Z512,Z512⟩,⟨Z1341,Z5698,Z1341,Z1341⟩,⟨Z2157,Z6653,Z2157,Z2157⟩,Z2908⟩,⟨⟨(R u78 Z700 78),Z3891,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1572,(R (R Z5839 u48 48) u112 112),Z1572,Z1572⟩,⟨Z2304,Z6980,Z2304,Z2304⟩,(R u121 Z3026 121)⟩,⟨⟨Z864,Z5114,Z864,Z864⟩,⟨(R u100 Z1797 100),Z6102,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7258,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3327⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3613,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1178 87),Z5528,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2021,Z6434,Z2021,Z2021⟩,⟨(R u53 Z2755 53),Z7751,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3786,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u92 Z1424 92),(R (R Z5737 u48 48) u112 112),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2186,Z6721,Z2186,Z2186⟩,(R u121 Z2930 121)⟩,⟨⟨Z716,(R (R Z4653 u48 48) u112 112),Z716,Z716⟩,⟨(R u87 Z1593 87),Z5856,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2346,Z7066,Z2346,Z2346⟩,(R u92 Z3087 92)⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R Z5175 u48 48) u112 112),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6170,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨Z2609,Z7338,Z2609,Z2609⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3446,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R (R Z5366 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1935,Z6254,Z1935,Z1935⟩,⟨(R Z2689 u36 36),Z7458,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z387,Z3680,Z387,Z387⟩,⟨(R u57 Z1251 57),(R (R Z5571 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2083,Z6549,Z2083,Z2083⟩,⟨Z2806,Z7837,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z634 78),Z3833,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1499,Z5776,Z1499,Z1499⟩,⟨Z2224,Z6860,Z2224,Z2224⟩,(R u57 Z2950 57)⟩,⟨⟨Z744,Z5011,Z744,Z744⟩,⟨(R u65 Z1698 65),Z5982,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2412,Z7161,Z2412,Z2412⟩,Z3183⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3505,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1087,Z5407,Z1087,Z1087⟩,⟨Z1967,Z6322,Z1967,Z1967⟩,⟨(R u53 Z2722 53),Z7554,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z456,Z3718,Z456,Z456⟩,⟨(R Z1310 u28 28),(R (R Z5680 u48 48) u112 112),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u121 Z2128 121),Z6594,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u78 Z688 78),Z3875,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1539 96),Z5809,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2264 u36 36) u48 48),Z6920,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z5053,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u100 Z1750 100),Z6050,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2443,Z7206,Z2443,Z2443⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3579,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1126,Z5479,Z1126,Z1126⟩,⟨Z1995,Z6382,Z1995,Z1995⟩,⟨(R u117 Z2741 117),Z7683,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z531,Z3743,Z531,Z531⟩,⟨Z1359,Z5704,Z1359,Z1359⟩,⟨Z2163,Z6666,Z2163,Z2163⟩,(R u57 Z2914 57)⟩,⟨⟨(R u78 Z704 78),(R (R Z4393 u48 48) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R (R Z5843 u48 48) u112 112),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2318,Z7005,Z2318,Z2318⟩,(R u121 Z3036 121)⟩,⟨⟨Z879,Z5137,Z879,Z879⟩,⟨Z1805,Z6118,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7263,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3351⟩⟩,⟨⟨⟨Z303,Z3632,Z303,Z303⟩,⟨Z1182,Z5536,Z1182,Z1182⟩,⟨Z2026,Z6454,Z2026,Z2026⟩,⟨(R u53 Z2759 53),Z7759,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z612,Z3792,Z612,Z612⟩,⟨Z1447,Z5753,Z1447,Z1447⟩,⟨Z2190,Z6781,Z2190,Z2190⟩,(R u121 Z2934 121)⟩,⟨⟨Z720,(R (R Z4671 u48 48) u112 112),Z720,Z720⟩,⟨(R u87 Z1599 87),Z5863,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2354,Z7087,Z2354,Z2354⟩,(R u92 Z3098 92)⟩,⟨⟨Z941,Z5189,Z941,Z941⟩,⟨(R u53 Z1885 53),Z6186,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2622,Z7365,Z2622,Z2622⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R (R Z5320 u48 48) u112 112),Z958,Z958⟩,⟨(R u117 Z1905 117),Z6209,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2648,Z7428,Z2648,Z2648⟩⟩,⟨⟨(R (R Z329 u67 67) u72 72),Z3641,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5547,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2033,Z6474,Z2033,Z2033⟩,⟨(R u117 Z2780 117),Z7782,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3799,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1469,(R (R Z5761 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2198,Z6803,Z2198,Z2198⟩,(R u121 Z2939 121)⟩,⟨⟨Z725,Z4937,Z725,Z725⟩,⟨(R u96 Z1640 96),Z5869,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2379,Z7116,Z2379,Z2379⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3471,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u117 Z1058 117),Z5380,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1947,Z6278,Z1947,Z1947⟩,⟨Z2694,Z7504,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z418 65),Z3689,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5586,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2099 57),Z6558,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u53 Z2818 53)⟩,⟨⟨Z640,Z3841,Z640,Z640⟩,⟨Z1518,Z5784,Z1518,Z1518⟩,⟨Z2234,Z6893,Z2234,Z2234⟩,(R u57 Z2955 57)⟩,⟨⟨Z750,(R (R Z5022 u48 48) u112 112),Z750,Z750⟩,⟨Z1729,Z6002,Z1729,Z1729⟩,⟨Z2417,Z7184,Z2417,Z2417⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z175,Z3534,Z175,Z175⟩,⟨Z1101,Z5421,Z1101,Z1101⟩,⟨Z1973,Z6338,Z1973,Z1973⟩,⟨(R u53 Z2727 53),Z7646,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3726,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u92 Z1317 92),(R (R Z5689 u48 48) u112 112),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2141,Z6618,Z2141,Z2141⟩,(R u64 Z2877 64)⟩,⟨⟨(R u78 Z693 78),Z3880,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1544,(R (R Z5820 u48 48) u112 112),Z1544,Z1544⟩,⟨Z2271,Z6941,Z2271,Z2271⟩,(R u57 Z3003 57)⟩,⟨⟨Z833,Z5092,Z833,Z833⟩,⟨Z1782,Z6070,Z1782,Z1782⟩,⟨(R Z2448 u112 112),Z7236,(R Z2448 u112 112),(R Z2448 u112 112)⟩,(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨⟨Z228,Z3595,Z228,Z228⟩,⟨(R u87 Z1161 87),(R (R Z5491 u48 48) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2007,Z6409,Z2007,Z2007⟩,⟨(R u117 Z2747 117),Z7737,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z3775,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u92 Z1370 92),(R (R Z5718 u48 48) u112 112),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2175,Z6680,Z2175,Z2175⟩,(R u57 Z2920 57)⟩,⟨⟨Z709,Z4509,Z709,Z709⟩,⟨(R u96 Z1586 96),(R (R Z5848 u48 48) u112 112),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2325,Z7038,Z2325,Z2325⟩,(R u121 Z3041 121)⟩,⟨⟨Z897,Z5154,Z897,Z897⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6138,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨Z2581,Z7281,Z2581,Z2581⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5330,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),Z6222,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2662,Z7444,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z341 4),Z3647,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1223 96),Z5564,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6533,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u117 Z2784 117),Z7788,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3805,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1473,(R (R Z5769 u48 48) u112 112),Z1473,Z1473⟩,⟨Z2210,Z6826,Z2210,Z2210⟩,(R u121 Z2943 121)⟩,⟨⟨Z733,Z4960,Z733,Z733⟩,⟨(R (R u96 Z1656 96) u128 128),Z5954,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u78 Z2384 78),Z7133,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3488,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5398 u48 48) u112 112),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1952,Z6294,Z1952,Z1952⟩,⟨(R u100 Z2700 100),Z7527,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z427 65),Z3694,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5663,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6570,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u78 Z681 78),Z3860,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5796 u48 48) u112 112),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2238,Z6905,Z2238,Z2238⟩,(R u121 Z2975 121)⟩,⟨⟨Z754,(R (R Z5037 u48 48) u112 112),Z754,Z754⟩,⟨(R Z1738 u36 36),Z6018,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2421,Z7192,Z2421,Z2421⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3563,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1114,Z5450,Z1114,Z1114⟩,⟨Z1977,Z6354,Z1977,Z1977⟩,⟨(R u53 Z2732 53),Z7650,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3732,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u92 Z1328 92),Z5693,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2149,Z6638,Z2149,Z2149⟩,Z2904⟩,⟨⟨(R u78 Z697 78),Z3884,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1565,Z5827,Z1565,Z1565⟩,⟨Z2295,Z6976,Z2295,Z2295⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z851 65),Z5105,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u36 36),Z6086,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2452 u112 112),Z7253,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3321⟩⟩,⟨⟨⟨(R Z253 u14 14),Z3603,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1172 87),Z5502,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2012,Z6422,Z2012,Z2012⟩,⟨(R u117 Z2752 117),Z7745,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3782,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u92 Z1377 92),(R (R Z5734 u48 48) u112 112),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2183,Z6702,Z2183,Z2183⟩,(R u57 Z2927 57)⟩,⟨⟨Z713,(R (R Z4563 u48 48) u112 112),Z713,Z713⟩,⟨(R u87 Z1590 87),(R (R Z5852 u48 48) u112 112),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2342,Z7048,Z2342,Z2342⟩,(R u64 Z3064 64)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5172 u48 48) u112 112),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6154,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2602,Z7304,Z2602,Z2602⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),Z5339,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1929,Z6242,Z1929,Z1929⟩,⟨Z2668,Z7451,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z351 4),Z3674,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1244 57),(R (R Z5568 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2062 100),Z6542,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u117 Z2788 117),Z7806,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3823,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1496,(R (R Z5773 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2219,Z6845,Z2219,Z2219⟩,(R u57 Z2947 57)⟩,⟨⟨Z740,Z5000,Z740,Z740⟩,⟨(R u65 Z1689 65),Z5970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2394 78),Z7142,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u64 Z3171 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3498,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,(R (R Z5402 u48 48) u112 112),Z1081,Z1081⟩,⟨Z1963,Z6310,Z1963,Z1963⟩,⟨(R u100 Z2709 100),Z7535,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z436,Z3712,Z436,Z436⟩,⟨Z1294,(R (R Z5673 u48 48) u112 112),Z1294,Z1294⟩,⟨(R u121 Z2123 121),Z6582,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u78 Z685 78),Z3868,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1536 78),(R (R Z5800 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2242,Z6913,Z2242,Z2242⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5041 u48 48) u112 112),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1744,Z6034,Z1744,Z1744⟩,⟨Z2440,Z7198,Z2440,Z2440⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3574,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1123,(R (R Z5466 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1985,Z6370,Z1985,Z1985⟩,⟨(R u117 Z2738 117),Z7665,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z514,Z3738,Z514,Z514⟩,⟨Z1352,Z5699,Z1352,Z1352⟩,⟨Z2159,Z6654,Z2159,Z2159⟩,(R Z2909 u128 128)⟩,⟨⟨(R u78 Z701 78),(R (R Z4161 u48 48) u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5840 u48 48) u112 112),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2310,Z6995,Z2310,Z2310⟩,(R u121 Z3027 121)⟩,⟨⟨Z869,Z5128,Z869,Z869⟩,⟨(R u100 Z1799 100),Z6106,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7260,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3620,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨(R u87 Z1179 87),Z5530,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2023,Z6438,Z2023,Z2023⟩,⟨(R u53 Z2756 53),Z7755,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3787,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z5746,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2187,Z6727,Z2187,Z2187⟩,(R u121 Z2931 121)⟩,⟨⟨Z717,(R (R Z4661 u48 48) u112 112),Z717,Z717⟩,⟨(R u87 Z1594 87),Z5859,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2347,Z7074,Z2347,Z2347⟩,(R u92 Z3088 92)⟩,⟨⟨Z917,(R (R Z5176 u48 48) u112 112),Z917,Z917⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨Z2610,Z7341,Z2610,Z2610⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),Z5372,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,Z6262,Z1937,Z1937⟩,⟨(R Z2690 u36 36),Z7463,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z3682,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5572,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z6550,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2807 53),Z7838,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3835,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1500,Z5777,Z1500,Z1500⟩,⟨Z2225,Z6871,Z2225,Z2225⟩,(R u57 Z2951 57)⟩,⟨⟨Z746,Z5012,Z746,Z746⟩,⟨(R u65 Z1700 65),Z5989,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2413,Z7165,Z2413,Z2413⟩,Z3201⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3506,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,Z5414,Z1088,Z1088⟩,⟨Z1968,Z6326,Z1968,Z1968⟩,⟨(R u53 Z2723 53),Z7555,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3719,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1311 u28 28),Z5685,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2131,Z6602,Z2131,Z2131⟩,Z2859⟩,⟨⟨(R u78 Z689 78),Z3876,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5811,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2266 u36 36),Z6929,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z2999⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5076,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u100 Z1752 100),Z6054,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2444,Z7228,Z2444,Z2444⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3589,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1127,(R (R Z5481 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1998,Z6386,Z1998,Z1998⟩,⟨(R u117 Z2742 117),Z7685,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z532,Z3750,Z532,Z532⟩,⟨(R Z1363 u28 28),Z5706,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2166,Z6673,Z2166,Z2166⟩,(R u57 Z2916 57)⟩,⟨⟨Z705,(R (R Z4395 u48 48) u112 112),Z705,Z705⟩,⟨(R u96 Z1582 96),(R (R Z5844 u48 48) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2319,Z7006,Z2319,Z2319⟩,(R u121 Z3037 121)⟩,⟨⟨Z882,(R (R Z5141 u48 48) u112 112),Z882,Z882⟩,⟨Z1808,Z6122,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7267,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3352⟩⟩,⟨⟨⟨(R Z306 u23 23),Z3633,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1195,Z5538,Z1195,Z1195⟩,⟨Z2027,Z6458,Z2027,Z2027⟩,⟨(R u53 Z2760 53),Z7760,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z614,Z3793,Z614,Z614⟩,⟨Z1448,(R (R Z5754 u48 48) u112 112),Z1448,Z1448⟩,⟨Z2193,Z6783,Z2193,Z2193⟩,(R u121 Z2935 121)⟩,⟨⟨Z721,Z4731,Z721,Z721⟩,⟨(R u96 (R u92 Z1633 92) 96),Z5864,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2356,Z7092,Z2356,Z2356⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z942 u23 23),Z5191,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u53 Z1888 53),Z6193,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2623,Z7386,Z2623,Z2623⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3418,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 Z961 87),Z5321,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1907 117),Z6210,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z7429,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3642,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z5552 u48 48) u112 112),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2034,Z6478,Z2034,Z2034⟩,⟨(R u117 Z2781 117),Z7784,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3800,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1470,Z5762,Z1470,Z1470⟩,⟨Z2202,Z6820,Z2202,Z2202⟩,(R u121 Z2940 121)⟩,⟨⟨Z730,(R (R Z4945 u48 48) u112 112),Z730,Z730⟩,⟨(R u96 (R u92 Z1643 92) 96),Z5870,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R u78 Z2381 78),Z7128,(R u78 Z2381 78),(R u78 Z2381 78)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3472,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5383 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1948,Z6282,Z1948,Z1948⟩,⟨(R u100 Z2695 100),Z7509,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z421 65),Z3690,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z5656 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z6560,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u53 Z2820 53)⟩,⟨⟨Z651,Z3854,Z651,Z651⟩,⟨(R (R Z1526 u14 14) u32 32),Z5785,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2235,Z6899,Z2235,Z2235⟩,(R u57 Z2956 57)⟩,⟨⟨Z751,Z5023,Z751,Z751⟩,⟨(R Z1734 u36 36),Z6006,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2418,Z7185,Z2418,Z2418⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3547,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1105,(R (R Z5424 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1974,Z6340,Z1974,Z1974⟩,⟨(R u53 Z2728 53),Z7647,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3727,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R (R Z5690 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2143,Z6622,Z2143,Z2143⟩,Z2878⟩,⟨⟨(R u78 Z694 78),Z3881,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1545 78),(R (R Z5821 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u100 Z2276 100),Z6942,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z840 65),(R (R Z5095 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u36 36),Z6074,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2449 u112 112),Z7248,(R Z2449 u112 112),(R Z2449 u112 112)⟩,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨⟨Z244,Z3596,Z244,Z244⟩,⟨(R u87 Z1163 87),(R (R Z5492 u48 48) u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2008,Z6410,Z2008,Z2008⟩,⟨(R u117 Z2748 117),Z7738,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z3776,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u92 Z1372 92),Z5719,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2177,Z6682,Z2177,Z2177⟩,(R u57 Z2921 57)⟩,⟨⟨Z710,Z4511,Z710,Z710⟩,⟨(R u96 (R u87 Z1587 87) 96),(R (R Z5849 u48 48) u112 112),(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨Z2328,Z7043,Z2328,Z2328⟩,Z3052⟩,⟨⟨Z899,Z5156,Z899,Z899⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6142,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2582,Z7283,Z2582,Z2582⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3425,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R Z5333 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z6226,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,Z7448,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z345 4),Z3649,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,Z5565,Z1235,Z1235⟩,⟨(R (R Z2056 u36 36) u48 48),Z6537,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u117 Z2785 117),Z7789,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3806,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1479,(R (R Z5770 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2212,Z6827,Z2212,Z2212⟩,(R u121 Z2944 121)⟩,⟨⟨Z735,(R (R Z4972 u48 48) u112 112),Z735,Z735⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2391,Z7134,Z2391,Z2391⟩,Z3158⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5399 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z6298,Z1954,Z1954⟩,⟨Z2703,Z7528,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z428 65),Z3696,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R (R Z5665 u48 48) u112 112),Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z6574,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R u78 Z682 78),Z3861,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1530 96),(R (R Z5797 u48 48) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2239,Z6907,Z2239,Z2239⟩,(R u121 Z2976 121)⟩,⟨⟨Z755,(R (R Z5038 u48 48) u112 112),Z755,Z755⟩,⟨(R u100 Z1739 100),Z6020,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2426 u48 48),Z7193,(R Z2426 u48 48),(R Z2426 u48 48)⟩,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3566,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1116,Z5453,Z1116,Z1116⟩,⟨Z1982,Z6361,Z1982,Z1982⟩,⟨(R u53 Z2735 53),Z7654,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z3733,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R u92 Z1330 92),Z5694,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2151,Z6642,Z2151,Z2151⟩,(R Z2906 u128 128)⟩,⟨⟨(R u78 Z698 78),Z3885,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1566,Z5837,Z1566,Z1566⟩,⟨Z2299,Z6977,Z2299,Z2299⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z854 65),(R (R Z5108 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1792 100),Z6094,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7254,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3323⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3606,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1176 87),Z5505,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2014,Z6426,Z2014,Z2014⟩,⟨Z2753,Z7748,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z551 4),Z3783,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1393,(R (R Z5735 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2184,Z6716,Z2184,Z2184⟩,(R u57 Z2928 57)⟩,⟨⟨Z714,(R (R Z4623 u48 48) u112 112),Z714,Z714⟩,⟨Z1591,Z5854,Z1591,Z1591⟩,⟨Z2344,Z7051,Z2344,Z2344⟩,(R u64 Z3069 64)⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5173 u48 48) u112 112),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6158,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨Z2607,Z7334,Z2607,Z2607⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3441,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5352,Z1023,Z1023⟩,⟨Z1931,Z6246,Z1931,Z1931⟩,⟨Z2671,Z7456,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z352 4),Z3675,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),(R (R Z5569 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2068 100),Z6545,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u117 Z2789 117),Z7812,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3829,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1497,Z5774,Z1497,Z1497⟩,⟨Z2221,Z6852,Z2221,Z2221⟩,(R u57 Z2948 57)⟩,⟨⟨Z742,Z5001,Z742,Z742⟩,⟨(R u65 Z1692 65),Z5974,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2395 u112 112),Z7156,(R Z2395 u112 112),(R Z2395 u112 112)⟩,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3500,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1082,Z5403,Z1082,Z1082⟩,⟨Z1965,Z6314,Z1965,Z1965⟩,⟨(R Z2714 u84 84),Z7536,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z440,Z3713,Z440,Z440⟩,⟨Z1296,Z5676,Z1296,Z1296⟩,⟨(R u121 Z2125 121),Z6585,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u78 Z686 78),Z3873,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1537 96),(R (R Z5801 u48 48) u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2245,Z6914,Z2245,Z2245⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5042,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1746,Z6042,Z1746,Z1746⟩,⟨Z2441,Z7199,Z2441,Z2441⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3575,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1124,Z5467,Z1124,Z1124⟩,⟨Z1986,Z6374,Z1986,Z1986⟩,⟨(R u117 Z2739 117),Z7674,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z515,Z3739,Z515,Z515⟩,⟨Z1353,Z5701,Z1353,Z1353⟩,⟨Z2160,Z6658,Z2160,Z2160⟩,(R Z2910 u128 128)⟩,⟨⟨(R u78 Z702 78),(R (R Z4163 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R Z5841 u48 48) u112 112),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2313,Z6997,Z2313,Z2313⟩,(R u121 Z3028 121)⟩,⟨⟨Z873,(R (R Z5131 u48 48) u112 112),Z873,Z873⟩,⟨Z1802,Z6110,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7261,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3337⟩⟩,⟨⟨⟨Z281,Z3621,Z281,Z281⟩,⟨(R u87 Z1180 87),Z5531,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2024,Z6442,Z2024,Z2024⟩,⟨(R u53 Z2757 53),Z7756,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3789,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5749,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2188,Z6736,Z2188,Z2188⟩,(R u121 Z2932 121)⟩,⟨⟨Z718,(R (R Z4663 u48 48) u112 112),Z718,Z718⟩,⟨Z1595,Z5861,Z1595,Z1595⟩,⟨Z2348,Z7077,Z2348,Z2348⟩,(R u92 Z3093 92)⟩,⟨⟨(R Z938 u23 23),(R (R Z5177 u48 48) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1874 53),Z6178,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2611,Z7358,Z2611,Z2611⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),Z5374,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1939,Z6266,Z1939,Z1939⟩,⟨(R Z2691 u36 36),Z7477,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u1 Z392 1),Z3683,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5576,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z6553,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2808 53),Z7840,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z637,Z3837,Z637,Z637⟩,⟨Z1505,Z5779,Z1505,Z1505⟩,⟨Z2228,Z6872,Z2228,Z2228⟩,(R u57 Z2952 57)⟩,⟨⟨Z747,Z5013,Z747,Z747⟩,⟨Z1706,Z5990,Z1706,Z1706⟩,⟨Z2414,Z7167,Z2414,Z2414⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3527,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,Z5416,Z1090,Z1090⟩,⟨Z1969,Z6330,Z1969,Z1969⟩,⟨(R u53 Z2724 53),Z7593,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3721,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1312 u28 28),Z5686,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2136,Z6606,Z2136,Z2136⟩,(R u64 Z2864 64)⟩,⟨⟨(R u78 Z690 78),Z3877,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 Z1541 96),(R (R Z5817 u48 48) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6934,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5081 u48 48) u112 112),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1755,Z6061,Z1755,Z1755⟩,⟨Z2445,Z7229,Z2445,Z2445⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3591,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1128,(R (R Z5488 u48 48) u112 112),Z1128,Z1128⟩,⟨Z2000,Z6390,Z2000,Z2000⟩,⟨(R u117 Z2743 117),Z7733,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z535,Z3753,Z535,Z535⟩,⟨(R Z1364 u28 28),Z5707,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2167,Z6674,Z2167,Z2167⟩,(R u57 Z2917 57)⟩,⟨⟨Z706,Z4417,Z706,Z706⟩,⟨(R u96 Z1583 96),(R (R Z5845 u48 48) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2320,Z7011,Z2320,Z2320⟩,(R u121 Z3038 121)⟩,⟨⟨Z885,Z5147,Z885,Z885⟩,⟨(R Z1817 u67 67),Z6129,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2560,Z7268,Z2560,Z2560⟩,Z3353⟩⟩,⟨⟨⟨(R u87 Z321 87),Z3635,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1198,Z5541,Z1198,Z1198⟩,⟨Z2028,Z6462,Z2028,Z2028⟩,⟨(R u53 Z2761 53),Z7761,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z615,Z3794,Z615,Z615⟩,⟨Z1450,Z5755,Z1450,Z1450⟩,⟨Z2194,Z6789,Z2194,Z2194⟩,(R u121 Z2936 121)⟩,⟨⟨Z722,Z4906,Z722,Z722⟩,⟨(R u96 Z1634 96),Z5865,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2365,Z7110,Z2365,Z2365⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z943 u23 23),Z5192,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u53 Z1891 53),Z6194,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2634,Z7389,Z2634,Z2634⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5326,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u117 Z1909 117),Z6214,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2660,Z7430,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z339 4),Z3644,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1212 87),Z5558,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6482,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u117 Z2782 117),Z7785,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z622 u14 14),Z3801,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1471,Z5764,Z1471,Z1471⟩,⟨Z2206,Z6823,Z2206,Z2206⟩,(R u121 Z2941 121)⟩,⟨⟨Z731,Z4952,Z731,Z731⟩,⟨(R u96 (R u92 Z1644 92) 96),Z5871,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2382,Z7129,Z2382,Z2382⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3475,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5390 u48 48) u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1949,Z6284,Z1949,Z1949⟩,⟨Z2697,Z7522,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z422 65),Z3691,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5659,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6561,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u78 Z679 78),Z3858,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1527 96),Z5788,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2236,Z6901,Z2236,Z2236⟩,(R u121 Z2973 121)⟩,⟨⟨Z752,(R (R Z5029 u48 48) u112 112),Z752,Z752⟩,⟨(R Z1735 u36 36),Z6010,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2419,Z7188,Z2419,Z2419⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3548,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1108,Z5430,Z1108,Z1108⟩,⟨Z1975,Z6342,Z1975,Z1975⟩,⟨(R u53 Z2729 53),Z7648,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z473 78),Z3729,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u92 Z1325 92),(R (R Z5691 u48 48) u112 112),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2145,Z6630,Z2145,Z2145⟩,(R u64 Z2879 64)⟩,⟨⟨(R u78 Z695 78),Z3882,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1546 78),(R (R Z5822 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u100 Z2282 100),Z6943,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z843 65),Z5098,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u36 36),Z6078,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2450 u112 112),Z7251,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3317⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3601,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1165 87),(R (R Z5493 u48 48) u112 112),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2010,Z6414,Z2010,Z2010⟩,⟨(R u117 Z2750 117),Z7743,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z3778,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u92 Z1373 92),(R (R Z5725 u48 48) u112 112),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2178,Z6690,Z2178,Z2178⟩,(R u57 Z2922 57)⟩,⟨⟨Z711,Z4549,Z711,Z711⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R Z5850 u48 48) u112 112),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2334,Z7044,Z2334,Z2334⟩,(R u64 Z3058 64)⟩,⟨⟨Z908,(R (R Z5158 u48 48) u112 112),Z908,Z908⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6146,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨Z2585,Z7287,Z2585,Z2585⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z5334,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z6234,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2666,Z7449,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z346 4),Z3651,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R (R Z5566 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2057 100),Z6538,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u117 Z2786 117),Z7791,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3808,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1490,(R (R Z5771 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2215,Z6839,Z2215,Z2215⟩,(R u121 Z2945 121)⟩,⟨⟨Z736,Z4975,Z736,Z736⟩,⟨(R u1 Z1674 1),Z5962,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u78 Z2392 78),Z7140,(R u78 Z2392 78),(R u78 Z2392 78)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3493,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5400 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,Z6302,Z1957,Z1957⟩,⟨(R u100 Z2704 100),Z7529,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u65 Z430 65),Z3707,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5668,Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6578,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z683 78),Z3862,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),(R (R Z5798 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2240,Z6908,Z2240,Z2240⟩,(R u121 Z2977 121)⟩,⟨⟨Z756,(R (R Z5039 u48 48) u112 112),Z756,Z756⟩,⟨(R u100 Z1740 100),Z6022,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2438,Z7194,Z2438,Z2438⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3568,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1118,(R (R Z5457 u48 48) u112 112),Z1118,Z1118⟩,⟨Z1983,Z6362,Z1983,Z1983⟩,⟨(R u53 Z2736 53),Z7655,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z3735,Z493,Z493⟩,⟨Z1339,Z5695,Z1339,Z1339⟩,⟨Z2154,Z6646,Z2154,Z2154⟩,(R Z2907 u128 128)⟩,⟨⟨(R u78 Z699 78),Z3886,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1569,(R (R Z5838 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2302,Z6978,Z2302,Z2302⟩,(R u57 Z3015 57)⟩,⟨⟨Z859,Z5111,Z859,Z859⟩,⟨(R u100 Z1793 100),Z6101,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7257,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3325⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3609,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1177 87),(R (R Z5525 u48 48) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,Z6430,Z2018,Z2018⟩,⟨(R u53 Z2754 53),Z7750,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3784,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z5736 u48 48) u112 112),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2185,Z6719,Z2185,Z2185⟩,(R u57 Z2929 57)⟩,⟨⟨Z715,(R (R Z4649 u48 48) u112 112),Z715,Z715⟩,⟨Z1592,Z5855,Z1592,Z1592⟩,⟨Z2345,Z7056,Z2345,Z2345⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z915 u66 66),(R (R Z5174 u48 48) u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6162,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨Z2608,Z7337,Z2608,Z2608⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3445,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1030 53),(R (R Z5356 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1933,Z6253,Z1933,Z1933⟩,⟨Z2677,Z7457,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z353 4),Z3677,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1250 57),(R (R Z5570 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2080 u72 72) u112 112),Z6546,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨Z2805,Z7827,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z633 78),Z3830,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1498,Z5775,Z1498,Z1498⟩,⟨Z2222,Z6853,Z2222,Z2222⟩,(R u57 Z2949 57)⟩,⟨⟨Z743,(R (R Z5005 u48 48) u112 112),Z743,Z743⟩,⟨(R u65 Z1694 65),Z5978,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z7160,Z2401,Z2401⟩,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3501,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1084,Z5404,Z1084,Z1084⟩,⟨Z1966,Z6318,Z1966,Z1966⟩,⟨(R u53 Z2721 53),Z7544,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z450,Z3716,Z450,Z450⟩,⟨Z1305,Z5679,Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z6590,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u78 Z687 78),Z3874,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5802,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6917,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z5045,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R u100 Z1749 100),Z6046,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2442,Z7200,Z2442,Z2442⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3578,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1125,(R (R Z5474 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1988,Z6378,Z1988,Z1988⟩,⟨(R u117 Z2740 117),Z7675,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z517,Z3741,Z517,Z517⟩,⟨Z1358,Z5702,Z1358,Z1358⟩,⟨Z2161,Z6662,Z2161,Z2161⟩,(R Z2911 u128 128)⟩,⟨⟨(R u78 Z703 78),(R (R Z4343 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1580 96),(R (R Z5842 u48 48) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2316,Z6998,Z2316,Z2316⟩,(R u121 Z3029 121)⟩,⟨⟨Z877,Z5134,Z877,Z877⟩,⟨Z1803,Z6114,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7262,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3341⟩⟩,⟨⟨⟨(R Z302 u23 23),Z3629,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u87 Z1181 87),(R (R Z5535 u48 48) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2025,Z6453,Z2025,Z2025⟩,⟨(R u53 Z2758 53),Z7757,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z599,Z3791,Z599,Z599⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),Z5752,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨Z2189,Z6746,Z2189,Z2189⟩,(R u121 Z2933 121)⟩,⟨⟨Z719,(R (R Z4665 u48 48) u112 112),Z719,Z719⟩,⟨Z1598,Z5862,Z1598,Z1598⟩,⟨Z2353,Z7080,Z2353,Z2353⟩,(R u92 Z3094 92)⟩,⟨⟨(R Z940 u23 23),Z5187,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 Z1879 53),Z6182,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2621,Z7359,Z2621,Z2621⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5375 u48 48) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1942,Z6270,Z1942,Z1942⟩,⟨(R Z2692 u36 36),Z7483,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u1 Z398 1),Z3684,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5583,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6554,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2809 53),Z7843,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z638,Z3839,Z638,Z638⟩,⟨Z1507,Z5780,Z1507,Z1507⟩,⟨Z2230,Z6878,Z2230,Z2230⟩,(R u57 Z2953 57)⟩,⟨⟨Z748,(R (R Z5014 u48 48) u112 112),Z748,Z748⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨Z2415,Z7173,Z2415,Z2415⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3530,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1093,Z5417,Z1093,Z1093⟩,⟨Z1971,Z6333,Z1971,Z1971⟩,⟨(R u53 Z2725 53),Z7594,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z464,Z3722,Z464,Z464⟩,⟨Z1313,(R (R Z5687 u48 48) u112 112),Z1313,Z1313⟩,⟨Z2137,Z6610,Z2137,Z2137⟩,Z2865⟩,⟨⟨(R u78 Z691 78),Z3878,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5818 u48 48) u112 112),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R Z2268 u36 36) u48 48),Z6936,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5084,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R Z1763 u66 66),Z6062,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2446,Z7232,Z2446,Z2446⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3593,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1158 87),(R (R Z5489 u48 48) u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2001,Z6394,Z2001,Z2001⟩,⟨(R u117 Z2744 117),Z7735,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z538,Z3756,Z538,Z538⟩,⟨Z1367,(R (R Z5710 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2169,Z6677,Z2169,Z2169⟩,(R u57 Z2918 57)⟩,⟨⟨Z707,Z4419,Z707,Z707⟩,⟨(R u96 (R u87 Z1584 87) 96),(R (R Z5846 u48 48) u112 112),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2321,Z7025,Z2321,Z2321⟩,(R u121 Z3039 121)⟩,⟨⟨Z888,Z5148,Z888,Z888⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6130,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2573,Z7279,Z2573,Z2573⟩,Z3355⟩⟩,⟨⟨⟨Z322,Z3637,Z322,Z322⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5544 u48 48) u112 112),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2029,Z6466,Z2029,Z2029⟩,⟨(R u53 Z2762 53),Z7763,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z618,Z3795,Z618,Z618⟩,⟨Z1453,Z5756,Z1453,Z1453⟩,⟨Z2195,Z6791,Z2195,Z2195⟩,(R u121 Z2937 121)⟩,⟨⟨Z723,Z4911,Z723,Z723⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5867,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R (R Z2370 u14 14) u48 48),Z7112,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u87 Z954 87),Z5315,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u117 Z1900 117),Z6202,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2635,Z7392,Z2635,Z2635⟩,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36301 ok36301)
