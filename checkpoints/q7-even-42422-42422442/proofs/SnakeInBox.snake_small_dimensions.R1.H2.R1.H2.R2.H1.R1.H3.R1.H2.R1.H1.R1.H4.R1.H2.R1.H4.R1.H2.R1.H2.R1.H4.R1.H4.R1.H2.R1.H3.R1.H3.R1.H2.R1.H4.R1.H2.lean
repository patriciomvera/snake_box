import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s17934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 8560226076996030562318) (lf 57727112224777) (lf 57727112224777)) (lf 5302181895) (lf 8523817079)) (node (node (lf 6198790635083801870468) (lf 12080578612) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637770743823) (lf 9003083079038570184784) (lf 34637770743823) (lf 34637770743823)) (lf 1513254010118275088) (lf 3260715)) (node (node (lf 3288473615) (lf 92367298756648) (lf 3288473615) (lf 3288473615)) (lf 8929061901273753084066) (lf 1728667) (lf 3342697)) (node (node (lf 105014031999119) (lf 7674593206973476683784) (lf 105014031999119) (lf 105014031999119)) (lf 12819325099) (lf 13282196222757368004648) (lf 92369916002344))) (node (node (node (lf 1597587) (lf 92369580261406) (lf 1597587) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 8560081973902582349860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8560262142083443769540) (lf 16846250171)) (node (node (lf 7453250302387237781643) (lf 14227767360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131404458762415) (lf 696403) (lf 3211577)) (node (node (lf 12013756563) (lf 900815587818078254) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 843877) (lf 3449251)) (node (node (lf 1400995) (lf 8707745983091911983112) (lf 1400995) (lf 1400995)) (lf 35738356244535) (lf 1941613) (lf 13087260796))) (node (node (node (lf 13221601413) (lf 11274813480) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 8560226090190170095654) (lf 26941055082509) (lf 26941055082509)) (lf 100344827939109294114947084) (lf 3293443)) (node (node (lf 918828891648401546) (lf 14228062292) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622125) (lf 729159) (lf 3375433)) (node (node (lf 2080579607) (lf 954873077803057216) (lf 2080579607) (lf 2080579607)) (lf 100617327796375) (lf 1925315) (lf 3539327)) (node (node (lf 125905692565637) (lf 8781289767206029213708) (lf 125905692565637) (lf 125905692565637)) (lf 69823216607263) (lf 1958121) (lf 116557896908816))) (node (node (node (lf 22541666230281) (lf 11543707692) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739076749) (lf 1044942872669356088) (lf 130303739076749) (lf 130303739076749)) (lf 100948774286038799349235726) (lf 3375385)) (node (node (lf 113811198713999) (lf 954849988058808350) (lf 113811198713999) (lf 113811198713999)) (lf 11879686289) (lf 8120901705) (lf 3359063)) (node (node (lf 118757524684948) (lf 7674476113383164837896) (lf 118757524684948) (lf 118757524684948)) (lf 66524279136281) (lf 15638241445) (lf 13423370312)) (node (node (lf 6715398561535624495238) (lf 738668407972724750) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1614019) (lf 66528306159701) (lf 918813493921579024)))) (node (node (node (node (lf 155655) (lf 711652312329994264) (lf 155655) (lf 155655)) (node (lf 57728185999369) (lf 8707908115977032499214) (lf 57728185999369) (lf 57728185999369)) (lf 13893165191) (lf 135805928259766)) (node (node (lf 1138699) (lf 12214337590) (lf 1138699) (lf 1138699)) (lf 61027123585063) (lf 14027448521) (lf 3178801)) (node (node (lf 5435957261) (lf 783720897457799212) (lf 5435957261) (lf 5435957261)) (lf 1482805) (lf 6241820749) (lf 3309933)) (node (node (lf 104464276177038) (lf 8560054936911655288840) (lf 104464276177038) (lf 104464276177038)) (lf 12550824091) (lf 13282196222757233557544) (lf 107214598045750))) (node (node (node (lf 2483101701) (lf 100066161770526) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 8560172045895129923620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8560262142083443753096) (lf 1711436586065690716)) (node (node (lf 9887797105876965343236) (lf 116561655005256) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 131403384971431) (lf 1744981) (lf 3350935)) (node (node (lf 46732801155093) (lf 95665565204526) (lf 46732801155093) (lf 46732801155093)) (lf 12148056213) (lf 876647) (lf 3375485)) (node (node (lf 88253503491431971867082756) (lf 8781587002582412951560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211743) (lf 13429720636300764741676) (lf 684626316653428752))) (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 8560172049193664806954) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 130306960629957) (lf 3326217)) (node (node (lf 25840603766799) (lf 1032312) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 1777863) (lf 3359055)) (node (node (lf 10671562903) (lf 927853678659469376) (lf 10671562903) (lf 10671562903)) (lf 1107989974220161190) (lf 1876069) (lf 10939990040)) (node (node (lf 8412490009117514285188) (lf 8781388846397831544844) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911243935) (lf 15906709681) (lf 711647910256951312))) (node (node (node (lf 79791760533807327459983364) (lf 102266258800686) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941189349415) (lf 1062963868517138488) (lf 26941189349415) (lf 26941189349415)) (lf 1071971074416656582) (lf 3195173)) (node (node (lf 113810124955783) (lf 6715389554328785485864) (lf 113810124955783) (lf 113810124955783)) (lf 32439284441139) (lf 14564368585) (lf 3359067)) (node (node (lf 1269787) (lf 6124958618387998687240) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 16443547813) (lf 14228676692)) (node (node (lf 1384489) (lf 8781388847497343172622) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 66528305913909) (lf 79173293441040)))) (node (node (node (node (lf 1138821) (lf 6715398552731947221016) (lf 1138821) (lf 1138821)) (node (lf 128104984289445) (lf 1071938082557067284) (lf 128104984289445) (lf 128104984289445)) (lf 57729259986953) (lf 13872496543863466033208)) (node (node (lf 9597722763) (lf 12214845494) (lf 9597722763) (lf 9597722763)) (lf 97318524510375) (lf 14027432137) (lf 3195187)) (node (node (lf 936828446616682632) (lf 7527082324569524437036) (lf 936828446616682632) (lf 936828446616682632)) (lf 29140480991253) (lf 1810637) (lf 3482023)) (node (node (lf 4362330129) (lf 8560090965708674318344) (lf 4362330129) (lf 4362330129)) (lf 105015911276715) (lf 7449976939) (lf 116559171977280))) (node (node (node (lf 4630618117) (lf 112160789856286) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 8707908128071660404772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 15772262603) (lf 14093884496544365527102)) (node (node (lf 9887797121270329483268) (lf 116561923440716) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 105015105872015) (lf 102762974726248130400632852) (lf 3473729)) (node (node (lf 117110136283283) (lf 954862082686713908) (lf 117110136283283) (lf 117110136283283)) (lf 34638441930803) (lf 1892581) (lf 3506557)) (node (node (lf 88255274414894044026257412) (lf 9003056017858387312648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956063) (lf 1957999) (lf 95667175669776))) (node (node (node (lf 9597689991) (lf 95669054717996) (lf 9597689991) (lf 9597689991)) (node (lf 11611234469) (lf 8781695107665167712298) (lf 11611234469) (lf 11611234469)) (lf 8707854109071898132676) (lf 3293453)) (node (node (lf 81605370723237347941498886) (lf 6715398556030482104350) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524526761) (lf 2023623) (lf 3244369)) (node (node (lf 10671546503) (lf 116556554731584) (lf 10671546503) (lf 10671546503)) (lf 9076653868811560468630) (lf 7047258149) (lf 107212585271320)) (node (node (lf 30239724216359) (lf 8781415867995595816972) (lf 30239724216359) (lf 30239724216359)) (lf 105015844126878) (lf 1908913) (lf 7600815242275805528080))) (node (node (node (lf 110511187370119) (lf 116559910174766) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189316623) (lf 1071986461069115448) (lf 26941189316623) (lf 26941189316623)) (lf 1712209) (lf 3162407)) (node (node (lf 7600842271574581174410) (lf 810740296198815784) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 92484965266054652776169490) (lf 14564270233) (lf 3162467)) (node (node (lf 10671579275) (lf 7674512142180183867400) (lf 10671579275) (lf 10671579275)) (lf 66524279021593) (lf 7449927719) (lf 1597560)) (node (node (lf 57727112241189) (lf 8560054940210190172174) (lf 57727112241189) (lf 57727112241189)) (lf 7822338331541218279556) (lf 134706483601589) (lf 95667712540696)))) (node (node (node (node (lf 1204359) (lf 7822320290746845429784) (lf 1204359) (lf 1204359)) (node (lf 1044931881915941000) (lf 765702100364902436) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 48933703852041) (lf 8389615675)) (node (node (lf 11476787339) (lf 12483280954) (lf 11476787339) (lf 11476787339)) (lf 105015240155303) (lf 1712329) (lf 3522869)) (node (node (lf 936845489248239752) (lf 810743594733699118) (lf 936845489248239752) (lf 936845489248239752)) (lf 64325255864357) (lf 778271) (lf 3252619)) (node (node (lf 352291) (lf 7674701293364533772296) (lf 352291) (lf 352291)) (lf 1523892) (lf 15906726059) (lf 954873085252239432))) (node (node (node (lf 10000343173) (lf 10604232734) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 1071947978161717286) (lf 59926672416811) (lf 59926672416811)) (lf 59928820162629) (lf 3195139)) (node (node (lf 112709673787525) (lf 116562057658446) (lf 112709673787525) (lf 112709673787525)) (lf 8781505959783715651750) (lf 8117540287063797563540) (lf 3195205)) (node (node (lf 810731505810817156) (lf 927841584031465526) (lf 810731505810817156) (lf 810731505810817156)) (lf 93696104730989123407855638) (lf 1925351) (lf 3408255)) (node (node (lf 99517145063557) (lf 6272532573176966791180) (lf 99517145063557) (lf 99517145063557)) (lf 69823216705583) (lf 16040714415) (lf 9664200720))) (node (node (node (lf 13355835527) (lf 11543248940) (lf 13355835527) (lf 13355835527)) (node (lf 11879686285) (lf 7231979457584931782704) (lf 11879686285) (lf 11879686285)) (lf 8707854109071898083468) (lf 3178773)) (node (node (lf 96216999387271) (lf 819742002056183838) (lf 96216999387271) (lf 96216999387271)) (lf 11879702697) (lf 1777753) (lf 3424597)) (node (node (lf 3825410069) (lf 950373879711924232) (lf 3825410069) (lf 3825410069)) (lf 35737953558569) (lf 7852564549) (lf 13087719478)) (node (node (lf 88859811120682653817520134) (lf 8781695091172493295628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 4362592305) (lf 7852679219) (lf 7527046280379342618640))) (node (node (node (lf 92919001391241) (lf 100067638165556) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060943) (lf 9002947964452679057476) (lf 61026184060943) (lf 61026184060943)) (lf 44535388905489) (lf 3326247)) (node (node (lf 26939175854093) (lf 918826688061112360) (lf 26939175854093) (lf 26939175854093)) (lf 102816619602099) (lf 1810643) (lf 3178857)) (node (node (lf 1302559) (lf 7674584199774221926408) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 16577781927) (lf 1597564)) (node (node (lf 31339370061861) (lf 1062927584633225230) (lf 31339370061861) (lf 31339370061861)) (lf 1630279) (lf 134706416484532) (lf 10201071640))))) (node (node (node (node (node (lf 90117) (lf 10201530392) (lf 90117) (lf 90117)) (node (lf 31339370061833) (lf 8707800029585975410702) (lf 31339370061833) (lf 31339370061833)) (lf 13893181639) (lf 8121147447)) (node (node (lf 7379382255801213173892) (lf 12080611380) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61027123585067) (lf 8781713156148537688168) (lf 61027123585067) (lf 61027123585067)) (lf 14027448525) (lf 3309867)) (node (node (lf 5435957263) (lf 92367432974376) (lf 5435957263) (lf 5435957263)) (lf 8929043885775664726162) (lf 1663131) (lf 3178861)) (node (node (lf 87421510402190) (lf 8560036922513145774088) (lf 87421510402190) (lf 87421510402190)) (lf 12819325083) (lf 13282128667113555558440) (lf 92363473551400))) (node (node (node (lf 7158066364012550996100) (lf 94568603549726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 936838887815708708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 7969930299079227113608) (lf 14020088513050675347548)) (node (node (lf 1155085) (lf 983104) (lf 1155085) (lf 1155085)) (lf 131403519221903) (lf 1745107) (lf 3277113)) (node (node (lf 7748434236364146507923) (lf 918829986595995694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 876645) (lf 3506553)) (node (node (lf 1466531) (lf 8781532959386884407304) (lf 1466531) (lf 1466531)) (lf 35738356244527) (lf 68726792478797) (lf 83572547584016))) (node (node (node (lf 11074183301) (lf 109962437656616) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 8707908129171172032550) (lf 59926672416805) (lf 59926672416805)) (lf 130305886871749) (lf 3318163)) (node (node (lf 918828891447050372) (lf 14228095060) (lf 918828891447050372) (lf 918828891447050372)) (lf 35737416622121) (lf 974937) (lf 3424585)) (node (node (lf 3691192343) (lf 109959216431168) (lf 3691192343) (lf 3691192343)) (lf 105015642742935) (lf 1925283) (lf 13087408144)) (node (node (lf 125906229436549) (lf 6272631652368769122316) (lf 125906229436549) (lf 125906229436549)) (lf 96111964126363120197550110) (lf 16040927409) (lf 9664659472))) (node (node (node (lf 40133852274697) (lf 11543740460) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218125) (lf 1062957271447273528) (lf 15906218125) (lf 15906218125)) (lf 100949364644900102929465358) (lf 3424537)) (node (node (lf 96217938911371) (lf 86869874835486) (lf 96217938911371) (lf 96217938911371)) (lf 11879653521) (lf 5973286937) (lf 3408215)) (node (node (lf 972861642219094152) (lf 8559919828922833928200) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953542185) (lf 16443613413) (lf 13691805772)) (node (node (lf 8486322024707362447522) (lf 7674584203072756809742) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1630403) (lf 68727597867093) (lf 927820693310537744)))) (node (node (node (node (lf 548875) (lf 6715371531134182948888) (lf 548875) (lf 548875)) (node (lf 97318121824421) (lf 8781695092272004923406) (lf 97318121824421) (lf 97318121824421)) (lf 8486430125394151096454) (lf 66528306077753)) (node (node (lf 1006739467) (lf 116560447045686) (lf 1006739467) (lf 1006739467)) (lf 61026049777679) (lf 1712335) (lf 3211569)) (node (node (lf 5435957257) (lf 783720901215895596) (lf 5435957257) (lf 5435957257)) (lf 31339638579237) (lf 8389369941) (lf 3342701)) (node (node (lf 855771350710796430) (lf 7674638242969750470664) (lf 855771350710796430) (lf 855771350710796430)) (lf 16845856947) (lf 15638241449) (lf 954870335600754742))) (node (node (node (lf 4630585349) (lf 102265185058846) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810658) (lf 8560226089090658467876) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 1663051) (lf 1711436585663037532)) (node (node (lf 81000834017446539126980612) (lf 13422755912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 105015105904783) (lf 64327135043605) (lf 3375425)) (node (node (lf 83418980840614172431630340) (lf 95665833639982) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 16443154597) (lf 942183) (lf 3391869)) (node (node (lf 88255274414894044227608610) (lf 9002947931467330224136) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 69823350956087) (lf 15906726061) (lf 86871082516496))) (node (node (node (lf 1006706695) (lf 11275272232) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292645) (lf 8560226092389193351210) (lf 97318390292645) (lf 97318390292645)) (lf 121509793800333) (lf 3178765)) (node (node (lf 43432789811215) (lf 1032316) (lf 43432789811215) (lf 43432789811215)) (lf 91880723694654925561987088) (lf 2023641) (lf 3457359)) (node (node (lf 10268893319) (lf 112158239719488) (lf 10268893319) (lf 10268893319)) (lf 1107989974220161174) (lf 7315726437) (lf 13087473688)) (node (node (lf 8412526037914533249156) (lf 7674593209172499939340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015642808479) (lf 1941713) (lf 6420223621556246741008))) (node (node (node (lf 79791760605864921497911300) (lf 11677466670) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34637904994347) (lf 1071971067906097208) (lf 34637904994347) (lf 34637904994347)) (lf 936862535504150670) (lf 3227941)) (node (node (lf 113811198828687) (lf 774711499179786280) (lf 113811198828687) (lf 113811198828687)) (lf 32439150206995) (lf 14564368537) (lf 3391835)) (node (node (lf 3959676955) (lf 7674485120582419595272) (lf 3959676955) (lf 3959676955)) (lf 35737953443865) (lf 15369543845) (lf 983075)) (node (node (lf 26940786663461) (lf 7674593210272011567118) (lf 26940786663461) (lf 26940786663461)) (lf 97926681079912863791333380) (lf 68727329300565) (lf 86871619387416)))) (node (node (node (node (lf 1204357) (lf 783709902341521432) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 8781695095570539806740) (lf 792726454291169416) (lf 792726454291169416)) (lf 57729796874309) (lf 13872496543862660726840)) (node (node (lf 11476770955) (lf 12482773050) (lf 11476770955) (lf 11476770955)) (lf 105015240155307) (lf 1712333) (lf 3227955)) (node (node (lf 7674638247921714299016) (lf 819749694476828716) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 64324987412517) (lf 14832804045) (lf 3178869)) (node (node (lf 4362280977) (lf 882780298319167496) (lf 4362280977) (lf 4362280977)) (lf 9224227823600260169882) (lf 7315742763) (lf 116561319460928))) (node (node (node (lf 2483200005) (lf 116558836432926) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 8781695104366632828964) (lf 1417261) (lf 1417261)) (lf 13893197963) (lf 14093884494345342271550)) (node (node (lf 95117487743115) (lf 13691191372) (lf 95117487743115) (lf 95117487743115)) (lf 131404458746023) (lf 134704738771093) (lf 3522881)) (node (node (lf 99516071190661) (lf 98964368523316) (lf 99516071190661) (lf 99516071190661)) (lf 31339772796967) (lf 1925349) (lf 3539325)) (node (node (lf 99517413531813) (lf 8781713103371979554824) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 69826438094895) (lf 98965710602256))) (node (node (node (lf 11208302727) (lf 98967589650476) (lf 11208302727) (lf 11208302727)) (node (lf 11611234445) (lf 8781713122063677227050) (lf 11611234445) (lf 11611234445)) (lf 8117504253868195217548) (lf 3326221)) (node (node (lf 87420906365067) (lf 783713200876404766) (lf 87420906365067) (lf 87420906365067)) (lf 97318524526737) (lf 1630359) (lf 3342673)) (node (node (lf 12282224791) (lf 116556688949312) (lf 12282224791) (lf 12282224791)) (lf 35737953558581) (lf 7852630117) (lf 13087522846)) (node (node (lf 88858040197222780681601030) (lf 8560226075896518934540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015575691422) (lf 1712305) (lf 756683910691487760))) (node (node (node (lf 84122371432581) (lf 11677925422) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 1099008059235991608) (lf 61026184060967) (lf 61026184060967)) (lf 44535523156041) (lf 3211559)) (node (node (lf 7600842271574581174406) (lf 819747495453573160) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 92487031319406406334308386) (lf 1007709) (lf 3195235)) (node (node (lf 12550660251) (lf 8559955857719852957704) (lf 12550660251) (lf 12550660251)) (lf 94298575369917379513745432) (lf 15638257831) (lf 1015843)) (node (node (lf 57727649128487) (lf 8707628892800135020558) (lf 57727649128487) (lf 57727649128487)) (lf 8412634141899923931268) (lf 134705544077493) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 900803496814116888) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 7674611236765148987428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 57729796874249) (lf 8523833451)) (node (node (lf 13624270987) (lf 13422362688) (lf 13624270987) (lf 13624270987)) (lf 97318524477583) (lf 14027399313) (lf 3359031)) (node (node (lf 3422724115) (lf 819750793988456494) (lf 3422724115) (lf 3422724115)) (lf 64325255864341) (lf 1810641) (lf 3375481)) (node (node (lf 417827) (lf 8560145008904202862600) (lf 417827) (lf 417827)) (lf 1523884) (lf 16040943787) (lf 109964250021960))) (node (node (node (lf 13221568645) (lf 94569274638376) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 8560145025396877279270) (lf 24741897609229) (lf 24741897609229)) (lf 59928820162573) (lf 3219847)) (node (node (lf 112711552868493) (lf 13825409102) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715651726) (lf 9003002018649834406036) (lf 3227973)) (node (node (lf 954846693886673028) (lf 100064014368822) (lf 954846693886673028) (lf 954846693886673028)) (lf 93696104730989123407757334) (lf 1990887) (lf 3441023)) (node (node (lf 125906229469349) (lf 7674485122781442850828) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 1076488969238724782) (lf 109960827043856))) (node (node (node (lf 11208417415) (lf 109962706092076) (lf 11208417415) (lf 11208417415)) (node (lf 15906250925) (lf 8707718983484380266544) (lf 15906250925) (lf 15906250925)) (lf 61028331806735) (lf 3195157)) (node (node (lf 113809185431687) (lf 900806791725056030) (lf 113809185431687) (lf 113809185431687)) (lf 11879702673) (lf 5973385289) (lf 3473749)) (node (node (lf 84628054252196339615170568) (lf 950363985986175012) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558553) (lf 7852564517) (lf 13087752250)) (node (node (lf 88859811120685952352403462) (lf 8781316789903305113614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4362543153) (lf 16443662515) (lf 783705504295010320))) (node (node (node (lf 110511187435657) (lf 12080119860) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637770743847) (lf 8781695121958818873412) (lf 34637770743847) (lf 34637770743847)) (lf 12396576851988690042896) (lf 3162411)) (node (node (lf 44531361898509) (lf 927833887450071080) (lf 44531361898509) (lf 44531361898509)) (lf 100617462112403) (lf 1810635) (lf 3211625)) (node (node (lf 4228112411) (lf 8560027915313891016712) (lf 4228112411) (lf 4228112411)) (lf 34638576115755) (lf 15503777959) (lf 1335422)) (node (node (lf 57727649128485) (lf 7674728318260832927758) (lf 57727649128485) (lf 57727649128485)) (lf 5302198343) (lf 1103514964915290292) (lf 109961363914776))))) (node (node (node (node (node (lf 155653) (lf 10201563160) (lf 155653) (lf 155653)) (node (lf 57728186064937) (lf 8781587005880947834894) (lf 57728186064937) (lf 57728186064937)) (lf 13490512007) (lf 8523800631)) (node (node (lf 7379454317793767399558) (lf 12080627764) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 61026049810447) (lf 14027448525) (lf 3391789)) (node (node (lf 1140957193) (lf 6641611587432091074604) (lf 1140957193) (lf 1140957193)) (lf 8929061900174174208146) (lf 1126020867216195738) (lf 3195245)) (node (node (lf 104464276209814) (lf 8781397851398063046664) (lf 104464276209814) (lf 104464276209814)) (lf 16845889723) (lf 108807751456828358694338600) (lf 918828892922937388))) (node (node (node (lf 1089541) (lf 95668115193886) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 1044925280483213348) (lf 102816082665643) (lf 102816082665643)) (lf 8560226109437932765320) (lf 1711436586065756268)) (node (node (lf 42334217707533) (lf 1015872) (lf 42334217707533) (lf 42334217707533)) (lf 105015105904807) (lf 1728707) (lf 3391803)) (node (node (lf 1220629) (lf 927837185984954414) (lf 1220629) (lf 1220629)) (lf 134702322573477) (lf 942181) (lf 3187075)) (node (node (lf 1351717) (lf 8560226073697495678984) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 68726792233005) (lf 684626312492679184))) (node (node (node (lf 13221666949) (lf 112161460944936) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 8781695105466144456742) (lf 59926672416781) (lf 59926672416781)) (lf 112713566560397) (lf 3350935)) (node (node (lf 918828891648401540) (lf 14228111444) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622097) (lf 103367511432038938879508502) (lf 3457357)) (node (node (lf 3691241495) (lf 109959484866624) (lf 3691241495) (lf 3691241495)) (lf 135802505322663) (lf 1990851) (lf 878297594512916496)) (node (node (lf 6641602578041397330052) (lf 7674584201973245181964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309487) (lf 1958065) (lf 9664692240))) (node (node (node (lf 40134926016521) (lf 11543756844) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707655931444491223180) (lf 1071964470836232248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 100949364644899552838074382) (lf 3490079)) (node (node (lf 113810124955787) (lf 900806795349000222) (lf 113810124955787) (lf 113810124955787)) (lf 797232803100295312) (lf 8120901657) (lf 3424599)) (node (node (lf 118757524684936) (lf 8707493781512778776584) (lf 118757524684936) (lf 118757524684936)) (lf 66524816023605) (lf 15906676901) (lf 13826023502)) (node (node (lf 8486285992611741450374) (lf 8560027918612425900046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1663171) (lf 68727597867061) (lf 79172890787856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756688304577249304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 9003056021156922195982) (lf 128104447402149) (lf 128104447402149)) (lf 1646665) (lf 13872496543863466164312)) (node (node (lf 2885787659) (lf 12214796342) (lf 2885787659) (lf 2885787659)) (lf 61027123585039) (lf 14027448465) (lf 3244337)) (node (node (lf 82209907429028706310520840) (lf 6715425585324827770924) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 31339638579221) (lf 8389369933) (lf 3162479)) (node (node (lf 2080579601) (lf 9002803816279254106120) (lf 2080579601) (lf 2080579601)) (lf 12550758555) (lf 15638012073) (lf 107214598537270))) (node (node (node (lf 1409392645) (lf 10603724830) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 8707800041680603316260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5302231115) (lf 14093884496544902529118)) (node (node (lf 9887797121270329483274) (lf 13422788680) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 131404458746027) (lf 102762974726248130400632900) (lf 3408193)) (node (node (lf 10182981059645083369476) (lf 95665967857710) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16443154581) (lf 942187) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 8707908112678497615880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356146207) (lf 15906480301) (lf 92368640737296))) (node (node (node (lf 2617319431) (lf 11275305000) (lf 2617319431) (lf 2617319431)) (node (lf 11879686315) (lf 8781587021274110623786) (lf 11879686315) (lf 11879686315)) (lf 130305886822541) (lf 3195149)) (node (node (lf 43433863553039) (lf 756691603112132638) (lf 43433863553039) (lf 43433863553039)) (lf 11215908654132681343016) (lf 1777815) (lf 3178833)) (node (node (lf 12282175639) (lf 954876376337989696) (lf 12282175639) (lf 12282175639)) (lf 1107986125593821334) (lf 7852597349) (lf 878301993096364056)) (node (node (lf 8412526040113556504708) (lf 7674611223571009454092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 860289795624386718) (lf 1941681) (lf 756683906530738192))) (node (node (node (lf 84122371432583) (lf 109962840309806) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189349391) (lf 1062977062656868408) (lf 26941189349391) (lf 26941189349391)) (lf 1071971074416656526) (lf 3309861)) (node (node (lf 6420178585566483398790) (lf 774711502937882664) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 32439284424723) (lf 1777865) (lf 3318163)) (node (node (lf 3959644171) (lf 8559928836122088685576) (lf 3959644171) (lf 3959644171)) (lf 66524816023593) (lf 7449944167) (lf 1335416)) (node (node (lf 31338833174565) (lf 8560036925811680657422) (lf 31338833174565) (lf 31338833174565)) (lf 97926681115943859833552900) (lf 68727329169461) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 819738703118647320) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957412) (lf 6494001601647080685604) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 44535120437257) (lf 13872496542763149099064)) (node (node (lf 13624254603) (lf 12483231802) (lf 13624254603) (lf 13624254603)) (lf 97318524510351) (lf 14027432081) (lf 3277107)) (node (node (lf 936845489248256140) (lf 94566053576748) (lf 936845489248256140) (lf 936845489248256140)) (lf 64324987412501) (lf 778319) (lf 3195253)) (node (node (lf 303139) (lf 936823494652919816) (lf 303139) (lf 303139)) (lf 12550840493) (lf 7449960491) (lf 13087244352))) (node (node (node (lf 4630683653) (lf 10604183582) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8781713118765142343716) (lf 26941055131685) (lf 26941055131685)) (lf 1679437) (lf 3162371)) (node (node (lf 112709673787531) (lf 13691224140) (lf 112709673787531) (lf 112709673787531)) (lf 131403384938639) (lf 134704470204565) (lf 3547567)) (node (node (lf 117110136316053) (lf 918833288083767348) (lf 117110136316053) (lf 117110136316053)) (lf 34638441930791) (lf 1990885) (lf 3359103)) (node (node (lf 95119098552453) (lf 6051171644292049518604) (lf 95119098552453) (lf 95119098552453)) (lf 34638576148511) (lf 13503516619794991923246) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 100067101294636) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 1062946276330897456) (lf 130303739125901) (lf 130303739125901)) (lf 8707800064226900869260) (lf 3293455)) (node (node (lf 113809185431691) (lf 7379481342685233922078) (lf 113809185431691) (lf 113809185431691)) (lf 11879702701) (lf 2023575) (lf 3375445)) (node (node (lf 1253401) (lf 8456699968) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 7315693637) (lf 13087653934)) (node (node (lf 88859811120685952419553314) (lf 8707800028486463782924) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 35738356228145) (lf 1071986469257216176) (lf 6641602564839673528336))) (node (node (node (lf 92919001325701) (lf 11677958190) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637904994319) (lf 1099009158747635768) (lf 34637904994319) (lf 34637904994319)) (lf 44535523155985) (lf 3227943)) (node (node (lf 1187857) (lf 819747499211669544) (lf 1187857) (lf 1187857)) (lf 92487031301390908245950482) (lf 1007699) (lf 3260771)) (node (node (lf 12550627475) (lf 6125057697579801018376) (lf 12550627475) (lf 12550627475)) (lf 94300641436780481776877608) (lf 16040911047) (lf 1335420)) (node (node (lf 57728185999399) (lf 8781415869095107444750) (lf 57728185999399) (lf 57728185999399)) (lf 8412670170696942895236) (lf 134706416615636) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 918817895323631640) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622626) (lf 8560054952304818077732) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 99135754527527676485877768) (lf 8523833403)) (node (node (lf 11476885643) (lf 13690830912) (lf 11476885643) (lf 11476885643)) (lf 131403519221927) (lf 14027399313) (lf 3424567)) (node (node (lf 10403094675) (lf 7822239238048180518958) (lf 10403094675) (lf 10403094675)) (lf 11363716797751741415444) (lf 1777873) (lf 3408249)) (node (node (lf 1351843) (lf 7674728314962298044424) (lf 1351843) (lf 1351843)) (lf 1474732) (lf 16846250155) (lf 954875284275494988))) (node (node (node (lf 10000375941) (lf 95668786282536) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 8707718977986822127654) (lf 59926403964965) (lf 59926403964965)) (lf 59928551661581) (lf 3252619)) (node (node (lf 774698310208405636) (lf 13825441870) (lf 774698310208405636) (lf 774698310208405636)) (lf 8781505959783715618958) (lf 9002984002601856041108) (lf 3260741)) (node (node (lf 954862087049461892) (lf 100064014860342) (lf 954862087049461892) (lf 954862087049461892)) (lf 105015642841255) (lf 1892547) (lf 3473791)) (node (node (lf 99517413499013) (lf 8559928838321111941132) (lf 99517413499013) (lf 99517413499013)) (lf 69823216672815) (lf 1958125) (lf 112159850332176))) (node (node (node (lf 13356032135) (lf 112161729380396) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 1062953972912341048) (lf 11611185293) (lf 11611185293)) (lf 61028197556295) (lf 3227925)) (node (node (lf 96217938927759) (lf 918821190502973470) (lf 96217938927759) (lf 96217938927759)) (lf 97318390276241) (lf 8120901717) (lf 3490133)) (node (node (lf 84122707067016) (lf 5239505895649074839560) (lf 84122707067016) (lf 84122707067016)) (lf 66524816023607) (lf 6778560549) (lf 1335360)) (node (node (lf 100617059377319) (lf 6125057700878335901710) (lf 100617059377319) (lf 100617059377319)) (lf 1441187619047669808) (lf 2007157) (lf 810727102059282448))) (node (node (node (lf 110512261177481) (lf 112162266251316) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 8707908152260916215888) (lf 25841409253391) (lf 25841409253391)) (lf 1513254010252525584) (lf 3195179)) (node (node (lf 1140973577) (lf 954855485616947240) (lf 1140973577) (lf 1140973577)) (lf 102816485367955) (lf 2056413) (lf 3228009)) (node (node (lf 4228112399) (lf 8781388844198808289288) (lf 4228112399) (lf 4228112399)) (lf 11585104751532957909018) (lf 1908841) (lf 1597566)) (node (node (lf 31338833158153) (lf 8560172033800502018062) (lf 31338833158153) (lf 31338833158153)) (lf 6912811079) (lf 134705476960436) (lf 112160387203096))))) (node (node (node (node (node (lf 90119) (lf 10201579544) (lf 90119) (lf 90119)) (node (lf 57727649128457) (lf 9002947934765865107470) (lf 57727649128457) (lf 57727649128457)) (lf 15503843527) (lf 16577781943)) (node (node (lf 7379454317793767399556) (lf 102266795671606) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 34637770711055) (lf 14027448521) (lf 3457327)) (node (node (lf 44531361882121) (lf 6715398563727063498796) (lf 44531361882121) (lf 44531361882121)) (lf 8929061901273685835922) (lf 1810525) (lf 3244397)) (node (node (lf 104464276209806) (lf 7674611221371986198536) (lf 104464276209806) (lf 104464276209806)) (lf 12550824107) (lf 13282196222757367775272) (lf 107214061666350))) (node (node (node (lf 872488965) (lf 98966650126366) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 1071946878650089508) (lf 102816082649227) (lf 102816082649227)) (lf 8560262142083443769480) (lf 1711436586065756252)) (node (node (lf 9887652990688889487364) (lf 1032256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 96218744414351) (lf 1728659) (lf 3162431)) (node (node (lf 46730922074117) (lf 954858784151830574) (lf 46730922074117) (lf 46730922074117)) (lf 134702322573461) (lf 827459) (lf 3219847)) (node (node (lf 29140078370853) (lf 8707800026287440527368) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211759) (lf 13429788191944845590604) (lf 684626316519211024))) (node (node (node (lf 13221798021) (lf 113260972589096) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1044928579018096682) (lf 59926403915789) (lf 59926403915789)) (lf 130305886871693) (lf 3293449)) (node (node (lf 1171471) (lf 1015928) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 1777875) (lf 3490125)) (node (node (lf 10268893331) (lf 109959619084352) (lf 10268893331) (lf 10268893331)) (lf 855784546461073558) (lf 8929278100447367282850) (lf 89619861864464)) (node (node (lf 8412526040113757855906) (lf 8560027917512914272268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 105015911309471) (lf 1941737) (lf 9664708624))) (node (node (node (lf 40134926082057) (lf 98967723868206) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 1044949469739221048) (lf 1433647) (lf 1433647)) (lf 131405532684431) (lf 3178789)) (node (node (lf 96217938911367) (lf 6641602578033813061672) (lf 96217938911367) (lf 96217938911367)) (lf 1466419) (lf 1777877) (lf 3490135)) (node (node (lf 118757524668552) (lf 6051171642093026263048) (lf 118757524668552) (lf 118757524668552)) (lf 66524279119913) (lf 16443547845) (lf 14228414548)) (node (node (lf 8486322024707295297670) (lf 8707601871202370748430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 66528306045013) (lf 79173159223312)))) (node (node (node (node (lf 1106053) (lf 756688308335345688) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 9003083042754686468110) (lf 128104984289447) (lf 128104984289447)) (lf 57729259987013) (lf 13872496543863466164280)) (node (node (lf 2885804043) (lf 12214829110) (lf 2885804043) (lf 2885804043)) (lf 91277957943850287122169894) (lf 14027448465) (lf 3162419)) (node (node (lf 97316511015053) (lf 810742495222071340) (lf 97316511015053) (lf 97316511015053)) (lf 64325255864371) (lf 1810645) (lf 3285391)) (node (node (lf 4362330137) (lf 7674647250169005228040) (lf 4362330137) (lf 4362330137)) (lf 16845856939) (lf 1925227) (lf 107214598553654))) (node (node (node (lf 2483134469) (lf 109961766567966) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 8781587017975575740452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 13893214411) (lf 14093884496544902398014)) (node (node (lf 9887797121270128132100) (lf 13422805064) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 131403384971407) (lf 102762089264516544363790356) (lf 3440961)) (node (node (lf 99516071190675) (lf 900815591442022446) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 106994141370981130044981282) (lf 3441021)) (node (node (lf 88255274414891845003001860) (lf 8781695088973470040072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 69823350956079) (lf 1067481769849749676) (lf 94567664025616))) (node (node (node (lf 2617368583) (lf 11275321384) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292621) (lf 8707908131370195288106) (lf 97318390292621) (lf 97318390292621)) (lf 130306960629901) (lf 3244301)) (node (node (lf 43433863667727) (lf 6420241643651337650206) (lf 43433863667727) (lf 43433863667727)) (lf 11215841098488869093392) (lf 1728711) (lf 3211601)) (node (node (lf 10671546515) (lf 113257751363648) (lf 10671546515) (lf 10671546515)) (lf 1107989974220062870) (lf 7047258181) (lf 107212584779800)) (node (node (lf 1368103) (lf 8560054939110678544396) (lf 1368103) (lf 1368103)) (lf 105015844192430) (lf 1908945) (lf 7379454313390888255504))) (node (node (node (lf 92919001325703) (lf 113261375242286) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060971) (lf 1071984262045827128) (lf 61026184060971) (lf 61026184060971)) (lf 1071971074416623758) (lf 3326245)) (node (node (lf 7600842263877932630150) (lf 783718698434543656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225878470707) (lf 1777817) (lf 3514795)) (node (node (lf 10671579283) (lf 8781289765007005958152) (lf 10671579283) (lf 10671579283)) (lf 66524816023577) (lf 7047274535) (lf 983107)) (node (node (lf 22542605918217) (lf 7674611224670521081870) (lf 22542605918217) (lf 22542605918217)) (lf 117111747322053) (lf 112434528969722038816768052) (lf 94568200896536)))) (node (node (node (node (lf 1138823) (lf 900803493190172696) (lf 1138823) (lf 1138823)) (node (lf 1044931881915957384) (lf 7674593222366639472676) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 57729259970569) (lf 8523849851)) (node (node (lf 10403045515) (lf 12483264570) (lf 10403045515) (lf 10403045515)) (lf 131403519221931) (lf 14027432081) (lf 3424565)) (node (node (lf 936845489248256136) (lf 918828890037256236) (lf 936845489248256136) (lf 936845489248256136)) (lf 31339638464533) (lf 1040479) (lf 3277173)) (node (node (lf 319523) (lf 1044909887320424456) (lf 319523) (lf 319523)) (lf 12483723436) (lf 16040960235) (lf 13087260736))) (node (node (node (lf 4630814725) (lf 10604216350) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1044926379994841126) (lf 26941055131661) (lf 26941055131661)) (lf 59928551710789) (lf 3187075)) (node (node (lf 95117487743109) (lf 13691240524) (lf 95117487743109) (lf 95117487743109)) (lf 131404458745999) (lf 9003002018649834406084) (lf 3178821)) (node (node (lf 117110136283269) (lf 900819985864589366) (lf 117110136283269) (lf 117110136283269)) (lf 34638307680295) (lf 1876163) (lf 3383707)) (node (node (lf 125905692598437) (lf 6124958620587021942796) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 16040911055) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 102266124582956) (lf 11208351879) (lf 11208351879)) (node (lf 11879686309) (lf 1098975073886732336) (lf 11879686309) (lf 11879686309)) (lf 8707854109071898132620) (lf 3457297)) (node (node (lf 87420906365063) (lf 783713205037154334) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 1108004269683425430) (lf 3391829)) (node (node (lf 1677893641) (lf 954875279242330188) (lf 1677893641) (lf 1677893641)) (lf 31339772813337) (lf 7315693605) (lf 12215148598)) (node (node (lf 88859811084653856798556166) (lf 8781587004781436207116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4362592313) (lf 1990771) (lf 774698305040252944))) (node (node (node (lf 110511187370117) (lf 11677974574) (lf 110511187370117) (lf 110511187370117)) (node (lf 61027123601455) (lf 8560226103384309628990) (lf 61027123601455) (lf 61027123601455)) (lf 44535523123217) (lf 3260711)) (node (node (lf 9346855575561) (lf 900812289283194920) (lf 9346855575561) (lf 9346855575561)) (lf 92487031319405306755432466) (lf 104576584825608356753915930) (lf 3309923)) (node (node (lf 12550627467) (lf 6493992579054663139336) (lf 12550627467) (lf 12550627467)) (lf 94300641405253634983526424) (lf 16040911015) (lf 1015875)) (node (node (lf 57727112241161) (lf 1044913185855307790) (lf 57727112241161) (lf 57727112241161)) (lf 8412670172895966150788) (lf 134706416615604) (lf 102264782405656)))) (node (node (node (node (lf 1597579) (lf 954846692342661144) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 8781415881189735350308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 114912455598217) (lf 16846315707)) (node (node (lf 13624500363) (lf 13825065024) (lf 13624500363) (lf 13624500363)) (lf 105015240155279) (lf 1712273) (lf 3178809)) (node (node (lf 12013707411) (lf 819750798149206062) (lf 12013707411) (lf 12013707411)) (lf 12148170917) (lf 14765719760) (lf 3424633)) (node (node (lf 1368227) (lf 8560172030501967134728) (lf 1368227) (lf 1368227)) (lf 1564735) (lf 15772246187) (lf 116561319788628))) (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 8560172046994641551398) (lf 59926403964941) (lf 59926403964941)) (lf 100344237589254090412032012) (lf 3285391)) (node (node (lf 7527046280383705464964) (lf 13825458254) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1450033) (lf 9003002017000365523092) (lf 3342661)) (node (node (lf 1237015) (lf 102263038083130) (lf 1237015) (lf 1237015)) (lf 105015642841239) (lf 1990891) (lf 3506559)) (node (node (lf 125906229502117) (lf 8707502790911056789516) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 16040960177) (lf 113259361976336))) (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 936856480001851448) (lf 15906218149) (lf 15906218149)) (lf 100949364644900102929465414) (lf 3277077)) (node (node (lf 113810124972175) (lf 927828389891932190) (lf 113810124972175) (lf 113810124972175)) (lf 11879686313) (lf 5973385241) (lf 3539285)) (node (node (lf 972861642219094152) (lf 6051162634893771505672) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279136297) (lf 15638241477) (lf 1597504)) (node (node (lf 100617059360903) (lf 6272631653468280750094) (lf 100617059360903) (lf 100617059360903)) (lf 565315) (lf 68727597867123) (lf 900799095143661584))) (node (node (node (lf 110512261243017) (lf 116560312827956) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810471) (lf 8781695128555888640080) (lf 61026049810471) (lf 61026049810471)) (lf 1513254010252492816) (lf 3244331)) (node (node (lf 44531361898505) (lf 92367030321192) (lf 44531361898505) (lf 44531361898505)) (lf 6863008549520194945170) (lf 1810587) (lf 3260777)) (node (node (lf 86441664369572064459407374) (lf 6494001586253917896712) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12819325107) (lf 66527500509225) (lf 92363272028195)) (node (node (lf 57728185999397) (lf 8781532962685419290638) (lf 57728185999397) (lf 57728185999397)) (lf 6912860231) (lf 2023543) (lf 113259898847256))))))
set_option maxRecDepth 524288 in
private def p17934 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2560f483090002262c0ce8569039a004c01f8ab512c20dfc0468237133209ac10d867b0c6e1a244ca83d5059900060ce8257132a02544b8800106120c34553831b0386263c4c389ab03d2082c10885db033215a44c089a5039a15bc009803f156a0c0c4b0837906fe0cbc4cc828903aa16fc33980498e4e19f2000c09512e2095c4ca819d0002082c559899d03862b3431a8999053201240e4800f03ca07842b9832f067a26944c7854f02360cac4d584ab0c16176456482f48c6b0004566820b03862b3c5574049812a25c42b489ab04ae00041058ab30ac210940fa8995134a182c2a48531122e261c56681c3133a00d41ef819d03c60794024805712d6023c5658ac313320cf44c7811b0bb200342f78ac70c692b2e197809512e215a44d582570002082c5598561084a07d44ca89a50c16152456681c3155e266419e8aca922f082c0ce829115a207242988533122d2b3610581c304ae06740cc819b130e263c1488ad1039214c429981e305f22b32568c00f0022079429c822c959f082c0e18257033a0de4561898705222b34114853300220722561c37b15852b36148822a8387095c559899d033a071c0e181c49597263c2ec82f1159317bc3478ac78e4a1c4a557c995155e0cc4561c31f131d2abe04a82570002082c559899d155e0c7c5614ac58b922692561c971135612ac01a898f02360bc434786370cb22b12557c00104162a7e12b819d0ad2196e19581c6800302544b88257132a06744c08197000226ac2b4865b13320cd419581c7039a07a41088011002600fc4d289610ade2a7c14481d50ce618ec33e86910b7e261c1788aaf131d0bc608d82f08b7f023411185950b2626a42df89a6851309ec1448986953f0de455a898f06f6261c16c8228926b18fc34a428984ce0a241438a9e8dff08b42cd89a88d47075434fc45905e1196e00089ab0b9a269c2b48257033a0cac0e68011007e011c4b0899d08aa10f4488823f130e0a4c1c082288b030dd434785138e4a1a7a000c98104ae265449a898f00020cbc19a89990603067418f830086ef0f84023856b07e507d625484ab133a07661f080470ad60fd2004c599045d00064c0809512e226540fa81e9042226942a6860b0ade000425484ab133a0f84023856b07ea10342c286ff0c7e1a8c1bb4001930207d410889a50ade2654305854d03d2177404a897112b216044ce83e1008e15ac0008585081a0fd41f9851309ce12ea000c1970df21bec31b863b0ce2196c0ec8001001116060fa8211134a15bc4ca860b0a9a07a40cb809512e200d42c086f90df618dc31d86710cb60764004c00902590dde1bb899483eb02544b88257132a2acc4ce8559006a12ac56189a50c1615bc0fa82d7132a07d42b7819712e2076400485810df618ec32d8ac5951204aa561c257126a263c0ce8561063e071a560c7250cf524d60cb809512e2095c4ca811b0bb20ccc17a868f0c6e1c4c49a8ab3133a156425585ef0c162afe2e889a4926b265419981970bb202544b8811b05ea1a3c31b869f03d208444d2860b06ef2a241bb4095812a17344d344598ce61c9c3484095865211644b0804304ae26540ce81cd038a14d42a485610ad615a410589a51356260449a8987012a0c3c4c7811f150e219e09e8139029a13ac0b240959356182c0f48095157e02f4087896b04fa219a55fc56f012225ac07982d78ce218dc37c8580812b168416b80bd018a007404a813d0a26114249ac257033a010c2a181c508b2258404982d9045911662d0804304ae06740518459130e0ca40e68aa70ac215ac2b4899d08aa10f44d58995134a182c49a491783ca005c1164459847e0ca405185a10086095c4ca819d039a15842b58569134a26744d5843d0c16245c22ac45909f6115255ec70915771bb43284ab98a1e12ea552c67b0c6e2a9255bc7190d752ad62ed83048387010c4b8803f12c20094009801107be067429985350a9215842b28569038626944d389ab087a12ac1f686b70d7618dc31e86710de2193c55a8987011a08fc0574ab5845a099c14b8295052226a44b589810b2215b402781970a5e076c2ec832f0606263a559c19d008e15ac0e44ab18e3219aa557c5db155b0e1c1824aa7954e25c4555c995061a0c6c4c789ab070e2aa62b485db060a004c0e64aa78086073429a8569132a26ac187898f070e047c182478581320afc2be8785039a14cc2b2822d055e1752552c64b015d2a8e2b285d4954309c41398a9f92d626a404c859b04592a762d4867b0e4a1c0a180c37f05fe0c04009853503992a6e106832b134a26ac2a68a998ada16023ecc961057e25ac08980f90fb12a5e28784e70a3d03ce0cc804f04fa075a078c0f1002e03ca405c36d06ba0dbc4054a95809a15bc0eb4a938e3e1c8435742699302262c13489868c4313b424d851e8723068c1c883050a7e08aa30fc6210c3e151a214c171004507662b781d8884b10a4264842495230f8425a856707ed1b5e27881648b131cb436b45878b1214842c3443f885a10fa243c487080611ba547c59b04611b3e2cf850482cf0274117838f0a0905760b384cd02b902761c6809d045d1ae620a83eb09021ae439386ce8b6b15b42ca85b4856b0ad40f34a8d82e60612545c4e506c21842544c97102b226522a1c5430a66010c0e64a87823e0c0a542c1950359) (q (ReplayFast.packedGroup 6 0x1a3a04ac0310002262c0ce809504662acc4ce83df039607240e38025007e010c4b08971046e09144c389a706061664195898f135626540dfc5af0ab212ac0df41cb812a08cc559899d07be00c4000898b0a9215942b489a71356091411c8961130e00fc17f809306520c7c4b8898f132a030c2558035037f10d409583ec837b0f841fb41b58b8e269204ac1b5135600044c5819d132a025401f825d039215844d282050c1623b204ac1cb132a0c7c4c7832912e206d44d5803112c200b40de8ab3133a0f7c2ac84ab02560fb421a8095087a269c2b285990b5d02564b081bd156626740da89ab0ab2072c1948971005a12ac018831f131e046c0ce8987012a06fc2b281c9001e0c3418ac6370cb204b2186c08d03960ca44b8831f131e046c0da89ab0bb2066c4ca80310002262c0ce867b0d1e070c10f82f5158616541998999135226042bb82b303c904ae08d85d903361adc35e86370c7e1a3c32f871702560bd20dfc99d12c202bc4d341bd83960ca44b8802d063e263c08d81b5135617640cd89950062094412f81bd037e261c04a89a70b2602342a9821f0cf619fc31b863d0cb21c0c389869305ea0c3421a843d133a0f841fb84a9025717bc1b0812a861b16a44d341cb836a26ac0188467133a15640e58565134e0bfc4b08455087a24441288987012a02ba17fc19d007e09740e240af8b260664046843d015d072e0da89ab08ce26742ac83df033a071c0e5825104ba097c0128043130e02544b089a712e206640468593087a12ac10f83ed0cf61c9435b41b5833a15a40da832b04a2071a174c05703c90986393868a8423099c000898b033a09cc138820b935225ac0e0c099151d06de2b989a4836b15a40ce865b130e097c4d38593012a0664195825d08ce25844ce808d087a1554057ca9d043d02564c38001131609a4136809500ae25aa04ac9870002262c0ce826704d209bc0f28577135100c60da81b7046600c44d5825f015d00c618481b5033a00c40e5804312e200fc4b08025002606dc1198467133a153c04a837900020c544c782ff04a2097c5538987134e0984046843d154a087a018c1b70ad606dc11981b50aca12cc4c38001134e15a44d5826103821524298830908ce26741ef854f033a00c4046843d0b521c0c38386370c7a19ec35d821f07da099c13484a9095607944b88019027906de0da83090002262c0ce81c7038a159401f89a70c8608420dac54f012a0de4184819d036a2654205898f041626ac18d81b68417067455441b792e2010c08f81cd0a6a0c120dac995036a263c2a7809506f20c240db89ab0636219c4b841b7836a263c0db8309041506d64ca830f13560c344b8854f0466094404a82e9130e09744b0808d04be269c2c9837b133206d40db83090002262c0ce89590a861c2c10689a50a9616a438186370cf6087c136826f12d626a402b8577056a0d0c1a283910bf91c2e4c3859303d22604134821f0cf619f431b863b0e0619cc0ea85210b511916322870a8ca31c94338454f8332261c128819b131e06644c38309033a153c4b88043023e073429a8aac896709441084095861200044c5819d012a12cc11981c7038a159401f89a70c8709144b044b3861202540ce84b30aca097c0e344b3812a02bc4d5821104a2261c13089a70aa60c24233899d096615ae12e89608967023421e8a9d0441119e0ce80470ad6072a108c0af13560c240ce81c5008608444b84261934e0c24000898b033a163c2c885931352261c1288ab3038a2674008803f045a258422a82af087a1f62057c9a7061206742b481c70396009401f804712c22674057859304c102be4d38555087a16a438486430ca202bc046826184a2261a04ac001131607a404a898f09662654186830f08ce102c4b889ab130e08cc0da825d04be09844b089a70cf619f42c986370c761a2438186730a860b342d483530a42152c0ea89a5041a260233ac63d0ce91e160ce81cd0ad626742b289a70002262c4b08455087a1e143ec4aab807e07322bac2330002262c0ce8011012607344b08565048a269a259c095131e12cc119899508170c240ce830d061e25c420589aa896702544c7830900020674259898704d208344ca89a5061a0c3c4b889ab008615a40e6825d04be25844d3808d0a96164c110867b0c6e1c0c2d48543886a10f4548899c89672654233c309033a0c34187897113560944205c0430ad207321c8c4b3096a135c21283e300b2119c2ba840a812b0c24000898b033a02544b88043023e2aac2a181cd0a6a15945438305134e2b1c5678acd04ce2a9c11683910132266413a896a959f08e45654acd83d20b3434486370cf62b24565c387130d2b262c9821c958f02544b8819d0612010c55581cd0a6a047c182800113160dfc4cc83d513292aae4ca8aab04a2261c11981e90002262c12e837f12c22664046826b07aa086c33d8637155f1a24166426184660004130898a954f261c553898a955702544b8830910cd2a9e134826b067a2662433c11f033a0bfc02188668c6b0b342dfc6710e4a1a2204ac095130e09442a7c19d06122aaa181c03f12c20044000898b033a09144d38009870e0022108c31b1329025604a8211132909860e1821d12c2164c13089a6842306dc184831b1356082e2ed85f6812b265418d80951355070e04682370435) (ReplayFast.packedGroup 6 0x2540df820d134a26540448987033207a4018831f06520cac4c789711356046c305802d03820cbc17a868f0c6e1be438981f50b0d00b604a81bf132a08344d2832b1356182c18f898f001615b44d4802d007e2664159890a807f02544ca8089130e066401681e9006200044c583d515860cc410e83750a2619ea005c089130e00044c5803f133209ac0e5831f0016263a0e5c02d0062214a01fc1bf132a00044c58239131e00fc0e0832f03960f6c10b41cb8112261c0cc803106520cac4b889ab023617640e58250807f06fc11c898f012a0834016803100020674005890505620acc186803f15460732005c095037e08344d28089130e06640168329065625c44d585d90a9a094431b867b0de2087c005852e84a302540df8995041a2694305854d03d200c437c87130b0a07d62f7840d03e908e619e8300838306fc04489870002262c0ce81c082ef05dc0ba8022842f00b4018890e838309bc13689a912d615dc02b82b4837f022400082691302261c0cc809503d2265410b8561047209444c7833303aa19cc31d867d0d2207040448987033200b4018819d037e25c408d82f50a5a176410f89ab011a0cac5558960838302244c382a90381094604a81e9132a26041288999066a00044c583d50112261c0cc8269047207543388637005a2aba128c25104bd0c0e0cc86710cf6075c17fc007043d097e18f837f072d094611c8995011200041348981130e0664016809503d2262c12f89a90b2a0bfc0eb8007043e19ec31b868907b6094217fc089130e26a42ca8199005a19cc31d867d043e0aa6046856a84bf025400085c1042d09761ed82cc84a30254044800104d200b40f482cd131509160c683728473000404a8217130215c42e089a8842326a415b896a838302244c38199005a087c2c9825f134d03ce33f867501e5044e2ca89a8811302540f480310002262c0ce899504a208e40dd808907aa26640df838106560c7c4b889ab131e046c2ec819b02262604108833305ea1a4431d867303aa074c2b8804f135225ac15681c082272654000898b01120f544cc838104a202540ce820d054a0bfc115408984a200b4000898b022602244cc824513020a9404a820d04a200040ce8302848b094401680011316044c0cb808913322654016809503d200044c5824504ce0aac4b58635046d0916128802d0002262c0ce822d0b3626a4139890881130944016800113160224089c09301322584089896b01f21f5a044c2450c6e19c412e8095047209444ca802d03d200044c5819d045a099c0e382cd13021a3410681dd055218f44d285d50dfa244c198898f064a26ac2a6808884bb265404a81e90002262c2cc859b1352175413b820d1302065c19a857103a90916128802d012a07a4000898b033a1a2412282cd04ce09dc37f4245805a02540f480011316024c04c896112d609d407c82ca847309440ce8239048a15840e6803f061a0aac12e8998861b258401680310002262c4b5811301f21f5212ec095048a08344c0823904ce265401681e90002262c1ea825c848b08e41288995005a025401880011316085c152899907aa243a11cc251012a00040ce8239130208344d28245060708b417fc5990b361752122c251005a091212ec2cd0b7e071a11bc267038e013c4cc823703ad091600880930f0908e601680310002262c0ce8aa11209059e0cb826703aa075c19b804f13320aac4b5402d932a00044c5802d0aca269c11c89870a6608cc0ce824512c2024c117838113322b3c4c78379045a15a44d58561134a02540f480310c16059c1ea83310b0108de2b882ad1351071e1338197066a07540e98571009e26a4157896a82cf066c2ec81c705e502262de85c7135226943058a98805b08cc000898b037e25c40448025005a00d44b0899d046e269c11c8167130d08de226823682cf06744ac809302ce030a0e3c331066626641528980811308cc0df89710002262c0ce8089134e091411c8961130e00fc04981cd01860c7c4c7832b13562654049819d12b2097425581c684bb10d44d38553012600c40ce8959025602a40e3c99d02cf112c22281670b3a14141c6839a811308cc0df8971006206740448961007e0734195831f1356263c4ca81c7046e10d4226899d0ab204ac0544237837e25c401f819d039a0cac4d581c7065626ac18f898f0bb2265404a81e9006200042d785971352171c4d282170a9a182c2f78a9b0e2a1c9c37d41c7895212ac4ce83e1025b11341fb40a987be156425583ec811308cc0df8971012a07a401880011316067411b89870b3202244d5832b039a15d42d78303045a08bc21a898f04ce0de41c0819b0236266409680a901f225ac15782a7135226042b883370d4502a60df8971065600c4054412d8336099c003808b12d60abc15389a9130215c419b869f03b502a608d819b015204b432584a90c6e17ec34785d705ed06fe0ce804306520732044c2330002262c11b8987033a166404a81e9006225640e381cd063e263c4ca811b037e26742d784350892110c0b38089013225ac07c80a9025a19340fa863b081a163437d89a50c16161a096c12d0152197438c864e840b11242218504839718dc34782f4837f08cc1ef81be838f00044c58237130e08cc018819d0022011c181822f133a263c1bc84ab0336176408d82f7062a))) (q (q (ReplayFast.packedGroup 6 0x79c0058321000225e4018805b03ce07a44d5855b00160c2413d8379132a06544b88033070e06c44c386670e4a19ec0db88eb11d20d7447641b7932a068c0008979032a07b40ff8981134a15cc0db81e312d6099c047821a83d30c8c005c995034600044bc800b121e24341ac88e683cf016c13d8031132a00044bc82f903ce0c0447341e780b62664018899507ae23ac1b3891480b709ec1bc8999006226540d1800112f206544ac81e904fa261c02d8981066a0a240e587250cce079c17c820f062e0c644b889ab027a0e2c1c481ad040b15742ab899d134e01141028a90841f00044bc8195035606a42ad813d1355079e4ca83d71225016e0f4827d130e09ec1bc8995034600044bc8195041e26942a8805b04ce077414e89a90b2a087433f87190cd606ac184800b862e0c644b8800b1355016e0008979134a154413e898704f600c402d82f90739016e1bc8999132a068c0008979032a016c0f3857713521654141821d1212241c33f83530e3219ac0d5405b9332015c02d896b0502242448383a9119e0e240c5427d870e09ee018839a84b700044bc819506460c844d589710ab600cc0d7422180ae079a08fc32102b901264ca8001023e25e2018c995000225e40ca823300920554126825b04b2261c4d389610aae164c017808d006226940ff81ad0cce19a439287270cf61a8410f822106f209ec4cc83b307460dcc08fc317063225c408f89aa84f709344c3825912c20234119800112f2065412d89a70b2600bc2ab8995006226940ff81ad0cce1c9433d822106f20e64024824d130e09644b0808d046600044bc819504b6269c2c9802f0aae265401889a503fe06b433387250cf608841bc821f04ce0ba419084ef02c500c6126898704b225840008979005e096c4d38557046626540ca803104f626040f681ad0cce1c9412f85c3135109ee0d1833d0ae6083c14c81e2806309344c381a3133209ec0188981050209f2174c149067e0f3208fc1a3023d09f60db896a84bf16541814121935225ac076c595050a023c10f4049809209344c3825904be02344b040498092260413e80570536048407641b7853615cc10782e8824326540d1800112f207a40ff81b703c903b6126898704b22584046800112f200bc12d89a70b26155c024898104fa0a6c02b8233132a068c0ca81ad0cce19a439287270cf61a841108379060a26641d98283074626a42bb81e705d20d0416e820f134a03b40908ab513560c641834121932a0c2419183750c1626aa076c01d024206140764305849a261c12d89a70b2608cc0008979032a09644b0808d0cf608841bc8049130209f414d833d079d09f60248981049a261c4b5827d05020a144cc89a90aee0b7c186427d849a261c047825f809226041268987046626540008979032a096c12c8031134e258414c833d0aae164c017821f0cfe1c6433581b1035a0d8c1aa891a809309344c38233132a00044bc81ed04f6097c4b5808f04fa013c13f8309062e0c644b889ab0bb6012213fc04f04fa065413f81d70a4214a40d5826f062909fe0ca86710ce61c9439386670cfa06ac291831484f7266413d8031846600044bc819504b609644d3803112c1097e126898704be0c144ca800112f207b411981950b2a09fc2b881d50ce61c9c33e821f011a09644b0425f853e0c144ca800112f207b41268987046606542ca827f06061c94333825f10260d4c0d5825b0aae269a12fc995000225e40ca835706b62a240d58919064e097a08fc11f064e2ad218ac08f04fa087a181c27f0ae20c0a186c1a305320cf40f143078c160dd2182c5c513510c060ff8abe856b00044bc8291052626044cc81ed038d0aa629481da84df2b04333426d800225e411d8aca84bf156c4d54251888e113c28240318b2602340188ac1043d08e60d185390a7e079c00c8306842f19a413082cc837f068c13381bf039b005c00e81e70a760c1a0dfc267034607340f3801900ae0c1c4b5853f04da06fa0e6c2670a7215dc11889a904de261a024c11f034600044bc8195150e0c141978379070e074c4c386730092086a004c1a3000225e41198241046a090c4b08987134e024c004413d800225e40128037006626744b884b5023e04f2096c563000225e40128037006600bc4ce897112c20f8425a812c839719ec338821d043614a400381d6838300044bc8233046a08bc4c341bf8462261a018c08d000225e401781950cce00c410f85230b262a144d3825b041900c633f863d0d2600c44c0867d0c7619cc333800112f200bc4cc800112f206540df8a850a42075419a8994837f00044bc80af83da2652018c667000225e40178999006226940df898f0382072c54281cd133a02bc4d3800112f21724106c98b03eb07e44ca41cd861200044bc81cd1356265418b8971023e011425a813c839b00044bc83191329072e184800112f215242ad855d135626742ed85fb096a265418b8970838315cc0cf800112f206540d885490aae156c2ae89a7135626742ed83e10b56151a0dfc667000225e4017819506f602240d88525012b0bcc1988994811300044bc803f86162652018c667000225e40178551150a07fc4ca400b8bb62a1a000c0950002002c0d9803110f50006000898b07b62652005c089130e002c2ca802d9352164c2de89a68017072c005852b0a42) (ReplayFast.packedGroup 6 0x269c2c785570486009433587190e0e16a421a8253022e016a012c005006e00144c5800112f200c44cc8009131e0dec4c381a106f207a44d382430aae094c0ca80490355001e01889990012263c1bd898703420de4002898b04ce00044bc819513020cdc0f5800712d60abc4d4857103aa19c439287030cce02544b081e9007e269c2c785570486009204ac00112f209040794007800a262c0008979130207ac004898f0062266419b837b130e0de41338195018e013c15e81d30b3619c433987250e4e199c31c800700160bac01f8961005e022c0d68527001900fe0d0809304a608ba003c1a1000225e412081c101262582002c0311332099c004898f000225e40ca803f13560c4c2ad85d9000e0dec4c3829505220a5c4b589811352013c19b857103b619c433987250e4e199c34882f5000a02bc0d740078012263c01f89ab0bb200044bc8313006226641338195018a261c0038981053603044b5808f044619fc38c86930129001e06289870012263c01f89ab0bb200044bc8313006226641338195066e0bcc34a870f0cee1a04087896b054626a42ca8571000d043e047804f0552088a062c009131e00fc4d585d9000225e418980311332099c0ca829505220a5c4b5898113520cdc027857105e611640ed403f800225e401f85570aa22b144d340c185220a740898986807f17344d380311332099c004898f000225e406087270cd219f434880c5130e00fc1bc824d073500fe004898f006226641488981066e00044bc8195021e08cc01f82f112e20cb41ce410f85222604079c9950012263c0008979061607b400540c5832a0dec11e8ac881832afc33985cd134e2654018899904ce00244c7800112f2065418582b503fe261c1bd823d159209bc0d5403f86120e72003c1db000e088a01bc001041a25e2018c031000225e41068031000225e414c80af130100c6004898f000225e40ca803113020a6415282b30562262c4c389a912d608d4076867f0e3219ac01640258012263c000897900160c4c4d5831112e206540d68025006e04b44ce89a701822a42018c009131e00044bc8031130e03144d3823d007d0316018898704ce00044bc8195018a0de4087823513160a7c150896b1352023c2ca857101e6088a087c0c5070a0e0c1bc8031130e099c004898f000225e40ca812103960c44189872512e226ac333810f025a06b2062c009131e00044bc80c5007f00fc090c031130e00044bc800b04fe199c4b58725056e097c4d440c584660e6a024c309072d00c6004898f000225e40d08293055a262c4d4857102ce19c43928667006209041218961134e0e040f440318012263c0008979005b00fc005c00112f206540d481ab004a00dc019802f0aae156c4ce897112c2269c4d5844d152100260008979032a2654005898b03f204f402480090062199c3928671005a26040628121133206dc4c382ab046e25aa0dbc121133203140168981027a012400480310cce1c944ca800112f2002c4c581f904be09fc1084121818a099c0168981027a012400480310cce1c9433d8671132a00044bc800b131607e40ca8335038e07540e989870a520bfa062c02d001204f40248031132a00044bc800b131607e406282690cd21c9c345825c818b03144b5802d130204f402480090062199c3928671132a00044bc800b131607e40d18195038602644cc8a8f135209cc2b881d5065e0f3a062c02d130204f402480090062199c3928671132a00044bc800b131607e40ca8271009e075c2b8856f135217044d2402d827a012400480310cce1c9433d800b1316068c0008979032a078c4cc833d037e048411c80c5036e08c44b58987011e03b4016821e8243078c4cc813d0092002401886670e4a19ec0008979032a0a9415982b10242261a0dbc057036e08640f04009801600244c541e3932a002c4c583d5027a0124000897903f2068c0ca81e704ce078c4c382a712d608144b081e9134e155c12182cd039a06aa102c13d0092265400089790016262c0fc820483d316640498255045d078e0f38267132a002c4c583d5027a0124000897903f208d40f141e7932a002c4c583d5027a0124000897903f2070c4c3823504d6078a0e1c9950016262c1ea813d009200044bc81f9038607a44b581e701262584102c24101f200c40e682ca83cf04f40248995000225e4005898b03f2068c0f341e9827a01244ca800112f2002c4c581f9034602640f3c2290466078e10b8030839b098433441c3827a002c4c581a304ee09d4105413d827a2b2a0dbc573044104f61bf89990016262c135800112f208d44ca83d506f207e40ca895907160e2409e80310cce19a439287270cf61a2c0e18ac9059625844d380f504a2098c02d413d8016262c0008979046a26540fc819512b20c2418b831912e226ac09e810f035a199c392867b03862b2410e8961134e163c12882630363158c2d7410f800225e44ac82048063265400089790016262c0fc825b041d002e018800b073503160d181cc80170dfc00540c1886a16a2005c0c104f6002c1368961133200c4000897912b20e1c1c58389130e08f414089a712d60944087805a818309ec005826d12c226640188995000225e44ac838707160e244c3823d134e094402d810f030e25ac1eb817d05b6234a02dc0c100220312005c03100b6)) (q (ReplayFast.packedGroup 6 0x1226276849b084d1216301844488cf2ac432744658b4a18a2231c58d093a1092230c6030c0224f2070c0e1022d070e15781c30c25117e284832e86f717a4284837a88b30fa4128444f84f6002a226c20d0015112e285850d12ad11262f282978c2e0a5c192444787d20c32222c4dd0bc6142c1bd42ad855a070c12a440388061224213444380fe053436b443f8bc6184221ec093045910762dc840b890a11b21bfc5e506fd0fde3008610842b077410a43f5804605c60b880e503050fce2498a96861b142421f830d064d0fc619381e70c190fb627783eb8a220f7e249851e85670acc39143d5828a072c1e6c605056a1cea1e3c729073e096a1e1c14d02c90ef621682bc87670104151431787f60c5a1cbc0db00450e460c580e781c6039c01142538afe094a1a4c4130afa105c1a4438b80f205721c4c07902c908e62648238870f05240b2438380a608521bfc3690c210dee108832e86eb0564308436386c61cf200cc083003204e21b9c73b02860ad21b1c1b5035d0d5e30b8601063502be05781c305590ac62508427084a0fe41f382b10b120c9a144c289064d0d561fd83308693000410c430d861a1b6a1a3c14f00450d1630083438c2e0c921a0c56705410cfe0f38326867b10bc23443378bfa14d42fc42cd829e048a006c00d05990c5e2168316866b15f410c41bb85f2082a022c045054106e60dd81b9037900ee01c803b0551015602a84d6861f0f7c35c412b861e04aa10ec60504390bde0c687f8844707dc54a41a183422b420cdc19b05ed075e0cb81d683330664111433387be0faa198c51508c10cbe25084b0864f128425643258a2e18ba0bfc51902fd0c8e28b86308637145c31643198a2a119218bc51508bd06be28a8462832b06540d743158d6a1a62159c6ef05650b2e39382ca86271c9c33443118e4e1c12186c7110d890c2e3888656856b1c8415a43078e421c7a182c7210d2d0ade39682b686071cb434242bd8e6e0af2180c6a90e010bfe35486d285eb1aa435f42f38dda1952178c6ed0c8d0bae392870c85d31bd429742cd8dee14ba165c6f30a5d0af637484f6856f1bac27b42b58dca1312159c6e709890ac637184c4855f145c31942ad8c062a2a054c035015103b60cc80ec83930f841fa4123894e048a0cec19d039107160ce81c48453068411441e5833e07920f0c19f03c10aae25184be8553128c25c42a5894612f2151c3e107e10a861f083f284630684118422b834208aa116c1a1045909ce2768272841f0f1c107424b8496245a14ec0dd053305cc1e48186852f070c308429382860cea144c3e708450a0e27d851e850301ec0a486d684ff1cc413ec6ef0d8d09ee11b873084ef05340b1427581a6035c01142738a22124428f426f89a6109a136c20d0c4d09ae38e860c83f304d40fc426995260f72131c02507b90986270857f0c25097e39086c284bb184c38d825b8e6e145c39a862e84ab187428b83b70c0a18ba129c35f0c06184a05cc0b90045094625084ae848b0fec20e424387d22962006c00d0dda1902120c4f100f6046408b80910186010401e84230473134c0af42378dde1b7211ac9af12fa07c44c2422f8e6e1b2210ec3bd043908862bf84e100ca0fec23b841c843f05240c1816502c2034c09781e2843b074419d421b8e221a1a0d5c4a30355085e308820d841a1caa108c1e70c2104c609b81310045083e0a981730315077e0a6820b0696132c0f181df02c604cc011420d8e5a1c72105c34709aa0d22102c5e50c4d07e60a681f589d605820f5c4a10bc612c207cc4ff01f107a603d86d683cf162438e41e380e601b401141db8bd218420eac601007d074e39686a4839b12841f484ac8397185c05741c78e6e1a6a0e1c0c50e35070639b86e1098906fe35a86b2836f1cf40dac7110d9506c62f28610835b127c54b41ab826a12ea0d4c48f08dd059e2518ab8827b05c40c1412d8a22125428f41218e421a72089c7210cc500960128734810f128c25d4085894612da007c085001e021a087c6190c4d03e60a9818481e705c40698182818b1cdc39a40c18a2e18141d5862e815f145c30283bf0c5d027630283ab007d0256396872a81131b6431387210e5d01261e38153151900fe28b8617001618bc395872d0e7100de0a48160806705340b040318bba189a016c6ef0cc9009639b86aa8017185c313400982922a32003c57b0af2135a002c009131e00044bc819512b200144c58007001608cc11a82430482261c4d38961034216640f48093013a0e3c128802512e200cc188811b005a00c40d786670e4a1a3c17b85d9036226aa018c959000a262c00089790016090c4d38235130e08cc0d08599013a09044b081e9071e09442a485ae805b00144c5800112f2002c12189a703f606d2012c03d0185002e0168025000e00144c580311332099c004898f000225e44ca833103f20f5400586670cd21c9439386a70d4209141e1402d801202244c74025800a262c018899907b22654002898b04ce00244c7800112f20c2c0fc82cb039a002a003c005131600044bc81f5000a262c004898f004a25840008979048200b4002898b00622664004898f06f6261c00382a712d600944b080f9000225e412082670cd21c9c34582ce804b00c44cc8009131e0dec4c38007054e06841bc8005131600044bc81e9007e) (ReplayFast.packedGroup 6 0x134c0f440b3895a13bc24d807b0a9e0464120840501660ba4242837a8b330cdc18a84ad09de16642968239893601ec11c84890846153c02085d10231166e1b6835d107d14b6448835d0a59166625684ef152e143c15480870ace0a840ae4561816e153a296c8c50a5a22da129c4e104a514ee24b8118866f06440cd83150f8e13bc1e1814d03f212b40f48079118a22dc42785e306da0cda22fc8c3115a0fa445a417582ea117a297c495152d045603685590229043e2f1810e8a57125c08a448389a60592130c36d04c10f7e28585e30a750c5e23983168337066c1ef848309de0fac43e45258a161582241c3df031e1fca1efc52f0a220f7c241852502f2063c29544838a4a14bc288848307bf13bc1ef448387e609cc24884830322063c3d4452f8a4a066c0c887bc8a4b066c07a8525031e110a292c1ad0bca14bc256852489070d942414525831e200429288068a5f06b40cd85e5116e22c4292c50b0a75120e1d8833e888722d43e284ad10090cf6285810e844f144424185250679084611383928337066c1088191035a1eca108c2110a1a066c2f2853b032206b43e34211833606440d687c48337066c10888a910fe230c27083650a1a14bc462421189ba1424108818f0fe620141b2852f100d08460cd8191042214e4442853903220d94221852d89ba224429688ae888713bc1b285e3066f22bc3e382190712213a108c7c5115a220c1b285e909de084410c860303f721341c4888e8337066c0fd818f100107ee0cd81fb0a720c560c7880685130f9c21241fb831e20120cdc19b03f6143443f85e50a7623120fdc8c303370cdc0cd8539110a14e40c8836503f6142427884990f8e224403d8603051107ee1b285390322053422181fa845701ec1698559023107ee2f1850909ba13c43e3884f00f6057c092832f062a08ac2c488650e3a0b842a481fb040226320cdc50909e206443e28883093601ec1b282890c02232a08dc11b0335165e1f4859686bf24dc1af88f68af710b42bd459789ba1424193458f8c06129a232c50d08c9161e286810e87e313741f845858b7211b22c0c3b1068915ee23a83308a5b180c296457989ce059a168c1dd0ac9085616882148ab70b442ad45778bba02122bac129011115ce301835d0c210ade21682b68ab707742ad45718bc6189a2b5c5370a8a17da252c53d0a8a1824252441f8c0218741dd825c8683139c0b3834105510a8620f803b0541158626e81ea872f207c1f4881a860b1584308422b860a08aa18ec0d5072d0c160d3872f060a0c722b4c50d09ca11262f1844f03d508ae2d2822a867f180422442bb844a0aea15cc225057108662bf850907d20cfa041c08304310e0e18383f681070e0c04144118822184a1bac5e306ea07aa10ac1b3042911062d280a5088110de04a85890a1a13742f18327056e10dc31144bd8996133425e440389da100a2b2c3c50375158e272836f0c25158610686228abf180c300893a8abb15742f285e31261157649985e912a1156e0d98212894b0f8c25284d68ab302cc05b8022837306e410c433f89ba0cfa22fc2fd02450c5618a845e8247051c091454f884e108c2af81bc83b713740ed454d8932147a15bc4a10a120ada1bdc7670ed2008a174c7590eae008a0cdc5e70bc2066c49a82e8851313742f4837b0c22049438e815f0b12134c14445498c1e130c30a45438c0214342f2803e835f0abc0db81ae867f0cfc30a4389829a0e22038c14b00e2057a108c4e10a120fa42f482108a6b0e9429a453f87922a3229dc601076200fa29cc3b10a6b180428485e3007d14be2f282168a5b14341f484f68a5720240c887a6830f06240c384cd0a5313fc28f43a1874a0e84448452782a60f2c0c445258992147a27ac517018a070427a84288a07123428f84c9099a11ac28181828a47142422c427183e609c21dfc3c1077d0bde0c882f68a43185c060449189ca1242154c4e70551144e30e83a508531804192440988de11b4204842889ef178c108c211064d085e3008217001513ce0b98182898b05240b280f303c502262f68089065d10ce39c809500150216273850f010908d611a8433097f08241008a26886726bc52281ef1465081e24e83e107c601ec278842284070354219846a83db081c0f684bf144a080c4bd44bf83da2882154c50f055112f60ee83c5069d08ae31284f30c5507260e48450845323fc47e85e3120106764aa85b3129d0046114822b00220672111c19704450676299819c85e3024c114406b80d60bc433641e191c20fa446d405780ae078225dc92501961f6a25cc5910b510efe1d883bf123512de22d85b4896b119c05344b38ae2075a258c1d70603160c1808678895f00a454242cf805e2a12138c04f0ade09c416785bf03ad12b6277812c880f16cc191411d8b6e101c2344097823a025c01141ed895a07b40fe8982895b265c0f78a36840f12b40fd81f3040e25d2256c4ad040207c44bf44ad895a25da18ac6df062a0c72256c1f71429011e0218047055110a62198022831711bc23684d30a06062a13ac03d00820aa20a8c14f04ea053c0c4818702a210a2254c583060219ba06dc40901b611aa231c07d08c5053e0b7814f03090b360b782cc894f1844106862a835f10b40d7434782a20d1a248c4dd09c22062247c6030c022242159c2b30c25)))) (q (q (q (ReplayFast.packedGroup 6 0xdbc1d28779052e14bc1bd4325874a052a077c0dd01dd0c5e1f0801507ca007c18b417f892e02ec0bf431b8102108a135c627012a09aa18bc5110926114418b8452838f0f841f184ed0932071a18bc5ad01790c564fc8a7108b629a2187c763095a1d0a04ec5ed01390c162d980cd12dd0c060c9874284ab050c1e6825482cf137c0b341c583a228f2021c04306520712137c6d709e209ba17ac361052d07d609a81f485d31cf40da8316827b04bc01180e702790a061e5809681f3216c07c82e910b20a040c8882300120124432839f10aa12644308863152e0d7415d885e85030a043d780af10c10a0641182810f5d0ba6430885b10c62164139886505d20bce24c8a9685d3217442b853510bd0b760a48185030603741e740f981f2216a16bc4dd0bc6163a07cc4ed10b212644308a970a3e1fbc431886506de139442f8071052e208c1cf83ab01f22152111c6cf072506662d98318803300e400c40d1811e0a1422d80d1033101a6025802b0aaa105411880ff00d104ae0fb856f082e15541808222815302a4255812a809f07c42b7804f09610aae2b782aa85a71f0c05288b285a3037429342cf868e135a15ec42d08810aee26e82978bc6180414b42b389de00da158c3c9001104c60748130834713842f18446812f052404b419f8346067c10541a5834a285c0fb819a834b0694100819a85570b5c0eb42a3941627fc20b896e83ab180415741c3875e16cc30081c28297142c2f181d481df05240c1409b813603ba034c2f50c9201a202ac14b00a90a8613d85248513155c12382ce84c30524279425d8b6603341b1831a812f13bc04b821e80bb01740f2425b8a1e00ec1a0423188721054199419588b611ea0bfc5ad08a9034606882f30d0505962a8819481bf123406f416182ba0a8454b4099813208c2018c0310af1025e0c2816502c2014401c8096828b05ac0a283b502fd094e0328479000106ae27581aa84a30e5c40e40df81be140c27d84ff08d6134c0c14245855e06dc18c421f829206220b7c21f02de1312044c5ed0112130c01f42398b3e08b210ec4db0a45086628b83d4842700ac18741fb87520eb448f41eb84b61aaa0f4c6170c51079e1e08344839f16b422b41b186ca06c20e3c58d084106e6217840a836710bc20e419b934a28ac0f78a4082fb15fc1b3861282f7051c097815e82f3021c15584e906ed05d6092815a828319440eb412d878a0aea094c60104b90476097817481ab0d741b288788167221409488c4815f02cc45280d5095a02ba06ac0b3113a02bc28681ad0166127c06a88a10bc6137408e889b07d20c9c36a80c51112072c453411d89de143403d84dd0bc6157c28c8889114e05140e582b10e7615f40cd40d5815e13bc28681ad016605341c480d503d2226c4508841114e0fa42bf860107e1035605784ef0712053424f851f09f606b405981790bc615743c9879112a623f41e1803300be01cc036807b025e250401184e10afe03544a6842d07f611cc12286c1045e0314198817d0689035610180d50b0a047426881e5069a0d3c17c83d0815f02cc3fc80b3114a13940a080b30a32127c0d98511025a071c0e784a10a16178c45386170c0206e41a2831b073e05ec1e085b1044e079c1b4837102b207ac36a82bd038207ec057845d127107ee26684cb06960be448c84bd11e1079e2f1850b094213dc182861107ce168438d845108560af20e7c49f152e02cc45041b3893e2a5c05988a10bc606cc4538617015e22220d9c0b3093e2a5c45085e309ca050428c81c7114e185c30081b9068a0c6c0bd83c1039e18441b4837102b206cc2b48922839f16c428584a10e361c740e082bd086e0fe4215845d08d225220dcc50b09ca06e20e3c0b3093e2a5c450850b09ca224c30c88a70c020eec19281b98e721cec2c4830706e906ce42082d110f5066e183860c82cf142c2ba411b80fa163423182e3037102ce0c880710f8a01c40c7880509de02cc1b6835d03f502ce0c88071031e110c402819b023604d4461850909ba1284099812509de10d428c849f119618041d88167111e0514059807b0a9e0fe427a82b30daa15f414482508167051430088c30a12137425084350eee1dcc1848519115a117c15180b308b2213436a858900f2070438e84111325059e28484dd029a0e240f4884d115a15fc22c81e70c25046e038818f100a13bc0c88443086a1ddc3b9819b06120e2c019884d0b36223c1d481ad1196230c0598239115902ce28484dd0942051430185190afe0864129841f05661c6c38e83fd038e03142c483390852116430d811a80e3063c0c8819b05d2160439d830700e21e8c27783ed0f7a14e43e0850f03f204d40b3854d0f6a17743dd84e10ae501c617485810e7604841838739012a162430b83b10c02063c0cd81ad062a13bc1f68071024a04cc09785251162119442f826111160d740a2833b039e02cc424807903660b7410940b39116094c10e88a910e20b4c0594261829a0e240f4884904c222a2038c4ef0b021cec1838601071600cc2cd80710457137421f40718b3613bc2c0873b02420c1c39c80950c2e0ec4300888b0ece1da44588849028a0ce410e846504a60b9c438885f1152188424d807109fe048c115431587be2002174c1910f8e0c5425684ef066e066c2cc8133026a14b424d807b0a9e) (ReplayFast.packedGroup 6 0x22c19d401d8e8e1f8c16b81b3003a02fa00bc5310a66005c0f241d18fce01944a240fd81fa040c0024197909a21d40e8888e827701c43d54017802e08b2030c061101902c60cb856d0b2212cc155867306220b2c2ef85a6815b093c21e40038a9604ec058870900062aec056433b805212d413c40b181622af425c432b8f621efc2d987c6841b1eb43f68063108507ee04580f7014d05c60b881fb06750816106820484470d742d2822285770f6c16182bb10910ca6194880085ef21ac44e889b0422227a0c6c18d074222641d58886831b224c45383b7111105f617b817d07460ebc44c417d90d20e9443b40cf914606343fc40cd826a05f2064c0cd0976032406787e2819b1f2446f80cd11a50aee42582bb10990ca640188070576201218ec831105e0fa4419418d831a02bc3dc42f790d6224c1dc88a684cb228c2f188a0840f1f140c888a483c314340f441d980c21e920bcc5dd0b0d053e0a7882d0f56064c3f5414f85ee1ee40c787a281b70cac19481788177180430b82068143078446e402389f6036c18e80230ab2045412680a081330b840bf82730b5a02ec0a7836303b2099421880dd01310116022858b0105058615484e70a1e05820b3c61702cd00c630b8579006217741c1872e86c70b8405d852a80c301843e680670fbd0186031806111ed0d4e30b8619127d06be2d98475019a06ba18dc5e30afe09aa012c2c10049087e09782fb0599084e21c8212833f0b8405d853a812f0f2c0cf821f0636025a1a8c49f022d045608a8116869f1374224434d86da0a92134c35d04d10d2e1ae83a704d309a42b94019803205f2187c50b061d0b5e15b84088277152c25c402b805604ea017c08b005d043e285810e84f300a413c401b892a006a111c50b05ad013e2a8804e83770a1425b41a580be06920d1c4730345014e28781ab0be217cc09a84e70946053417c819f04ee06ec111803b00a605da12dc2d50571088e111860704b50ba60a481f484eb16cc17482ae808f09d4023826485eb10b417a42238c3e088c2a3433b82e20cec46b42f588e60d52108c5b305d2101a0c4c1890a3d03be27780ef093e14a20a7c511029d04ce0a480f301be005409941df85f20f1410881de830714541de413383c6008c09982f482e30ebc0c14055829205c40748055004500961ee8025055d0d061a9826286770eb41d388d883070eac1df88d080bb001c1a6405583060152003c4d7000e017219bc3af07562042197c44f065d073e1ca8862830714040c1418989fe060a074c17101d2008a0a7c493039d039e0a780e70311077e1e2811d05f2077a05cc3ab075e247205ac0b501710c6e075801484ff007c13f846485eb13bc17a40a189f613fc05042b787c60f942348014838f14240e340d18b2a0342120c515056d058e24e8240817b05340b184cb0695004e00e801301790c5e03087fa862b04d40ae430189de0e1a17ac14902bd09b6285861706de18042f1826d045500be123802e857b20fc1b6888c856b0a5c405836b06b22052152c2c307b90a5e14b880d1016203a14bc29711e60d8447f429786b6202c47a428985120ebc1d888d4851324bc1d688e484f315441008a84810f17cc043425b800e0d4211cc18f100508c641b8191015e1f120eac3c9072107362638504827703fc21c813a839312bc20d84a8838f136c0e64195824a087209dc13b082a2adc36881948303178c2cb41018a16040200fc50d003d05f6273825a82771554118409f813e08e209cc60109e9040626e84f6815713840be408189ca0dfa017c02f08ce0a22017c02f087603ec05540218aae12ba00fc4750579006e297851104e6072200ac75f002a1dc40388778802b02043a980490ebe1dc415282b50ea61d940ea84cd04f204041f08015055202141968138802b005428f849f06021d2a00ac5450a6e17d41f582b507c2005401083e30a3604ec3be801b038e108414e85c1066e29d45088a6514d612ac21c879c80370ad400a8021003e006c0c04279856a0f8400a802107c6007c00d85cb0b8e2a5c210877d030312443ac877906f60eac14b41018ee213341f0854507c614dc53181010ba6174454b8a69084229b42fa8413062e29ca080c7650a8214f417a83c9030216ec52a89f9062a29c40808279093e1d1217ac2f507ae0f6c52d42f594aa0f6452e42b586de0d743a641d58ea60a943b884a509b2139c0ea8a8d0e9e1e543c487930f2e0e7c17a41d58ee21d4c25284e709da136415287650a7e2a341cf81d5056a1e2c3a6878f06de0a5a15ac39f0efa0d7400a8021003e006c14b837a83ab14543a8879f0f1a1e1c230879b0f4212840a185b307f60ad439d81d4854b1d4c0a4808109de0c6a040c0810eb504e61f08015004204e42b582a4855f16cc1d782ae866f16cc3aa4317862e1e62199c3af02950276285809c8663074451c431b8092129218bc5e30f350c3e198810e81031dc418780810ebd081e2f1826a8103081c04041c787c200541f1801b09da071c24c831a81030f8400a83e3003613b40e3849908460204310851106661d8a103c207062d0cc6106822a861f1d7c3b0830f0ee20c5e18b83310ec50c3e18783338ee20cc63be87790a261ce404a83e1002a008400f801b0a6a1434005857706f50c3e07a80150042007c00d830f0e96138c3b187710efa)) (q (ReplayFast.packedGroup 6 0x1961cd820d10962134158806481632a5c1398849108a1eb4425884d108e13742f180a5061902b613988450f5a11d4423409f85b6024e54b808d907a212c427884d06662122032c071104100862e28209040201940108a2680cb080410485d31445008601082010412171420d806502161eea032c48713c203fc22d87be8043080410485c5144e080410485d30042288a030c86d0afe21ca010c2010412004400185d30836278454b82db01ea174c2e282bf08b611fc36682eb0376004c07c81110146092418186ad07ba0e7c0c382888027121c43788b9117622fc45e828d0295004600185d30ba217340108013153e010c5598579084a0044017808d00c2240447f890311fa23dc270850b017501860e880651282251c0308942811b023411488f70836105c53c408d80ca08240254011956610940218a9f0af203d416d804d011a01ac0088a01050a0a2c525824b148100465598a9f0022282450689fd0aa6084a008cab3050a0a2c1468093049600441c08a3a8127293c0158a48811b2acc104804b009f106c20b8a5e809725044a38943128a007628585e309ba085a009c021000621642e985d10b9a171400982db00962a5c026801d00d6022c142828d009e292c53b838105e1022e4f28a0903de08f44f6801713e1013e16d806b009a013c142828b03fa006c523406b925224b4495892700c3142c26e80ba8037005c00d8a43005628fa027ca31005628a400d8a1d050a24a4496892b124e180428585e307e1006e02080ad013e14cc00d81bc809b23fc4778903015e16cc46680df11f5007610082091446082410089e10736116c104820101ea007427d846d113d012e0458012804f012c068401d88360de4025845b01a200741468921090e249200eca19013e0e041c7838d12b61412009c021000621642e985d10b9a1714172804f004e0074480804d140229f400985a511f101362e285cd0ba2174c0018021004e007408587cc803b2164172804f0052007401eca7d1456069411e8291149500a64f28a0903de08f44f6829113e1007607f845b003a1f8c020803d08060aa401740278b8a17342e885d30006216401082e504ce15b401387830efe24043e6808d0052154403580611406164411e85a513de0a444f5804d03ae04ac058867313f6281c18982cb0ace05942eb83090bed018620d88f7090e23ec23a827311f1004e3e68781056e06e447d80cb119a0fb4030842509da109c02084d3080a0e6c009817703a902362e685d10ba6000c01080270f9a023408589e2811b17342e885d300060084172802700d703f43e6402790b20804104802713c6279c0858068804f082410082e510b2009c51680fd00d31f943f387e90afe169430087df0fc210941f783e702021f02027c04f00d2023404980ff0f9a07f40d3806a812726f41238a08811b29f412389d280d703fc22d87e50fce1fa43ee87e30372100c3f0802f0fbe076428684e1026a00c2034c9e51456271c518845b01fe10ec3f181b90fc1013e133856d00d61f3403481b3052202342a8804f0126280c12389ba8127106c0838583136e1be40268140809f1f34480802701ee27544e585a5009e23e420683ed00c1023604689e3020e26d2046c02701ee2712034c069047608f44df802713a901ae10081f700d201ac01389df05222772035ca1b05220692034c069004e26d411f89e680d3271411f8a2c804f03fc22d841b0fc6100c3ef40218006174c2e885cd0b8a008454f8043156615e4212808f00d6009c5418a0b142629ec0ab8068804f082420d8a751282250c2f189448043009c16d80030ba617442e685c5011a2a5c0478235017e008400bc093013e005c0d0801b018502fe42c84bf150608f4519408f920223fc48188fd04520d5c2858432811b009c045c5d30221009e00185d30ba217140138a9f00862acc2bc8425005e01ac07f8a0f13b60a8c4ff84ab128101ae53f8a8114d60824114402f8f9a1f943f387e90f821f7c300861709b6142c18d402780060b9442c85d30ba217342e28027005e042c502402f8b8a17342e885d310b20b9407e80278f9a1f943f387e9046a0d5c30082910e760c1c0138a83146608f45284027841208042bf822b146a1f7c3e085a5084a0fbc3f0402194a2080450f400384ae093412c82e105aa08cc2e985d10b9a1714001802114a2287c100802e8043008404781e5004e28bc53f833b13ad009e0258027139227640148201083601ac13c4027811e009c0fd86530c8a0bfc0458a831466155c21d85930b51022e20d833b090210ec51a4021941628144e089e9011a041c19d40038ba617442e685c50006022c076867f1562029c07f80f713aa27144e982010041029e14287b08117174c2e885cd0b8a022c08280a7136a26f4100841b0f961f4c2d980be814f009c04680a70c9e194c558864505fe072450489e50aae10ec25c41c984f2106c4f3843b090104164dd89e31402023419d408b8ba217340458107136a26f44df82010a9615b40e4408b8ba604144dd40038366000c045845b045a270c4e78201083602fa116c02703f6194c17f847f08fa106c21d8a4e8117286c525808b1399000e4f989f113de26e421d800283cb03fc07b89d6805f294c4fa89d1149a00bc50f41b38366273407f89b8836703dc08389ee817f1f3c24387d08117) (ReplayFast.packedGroup 6 0x64c3e240438296150c458403d8bca0204286844c806b13742f1850b065d00be0388828800b11944184001800a228c00285d30ba217340008a97006a096401788a4806b0c041cd8035114900be01788a6806b01242af8a971142229c28585e309ba128428b80bb00160cbc39487310e5e031411b8307068a0c9c115839f07ce05645468425102e04fc20781c0805f228428585e309ba002c3988237064e0f9c2128455000f22740c0889a8003001400085d30ba2171400380af1059001e54b800701e2100c113803509de00ba01ac8a70922228445286170bc6142c01587290e62031411b83270142079c4354007952e0a6c14f829505b20b541cd839d000e13bc28f84fd09fe047c1c9400791422294453850b0bc613743008617017600ac398872f046e0c1c193822b07ce10942b28013052d001600085cd0b8a001446380070f860b8c16d82e1109621cc1cd8861006a037c1808049002e015c15a8331111900d64648873075e20d411c8873109612b427783c31166015c1e9888d0b4a0712003c191106a0c0400340058002174c2e282bf000a0b8c16d82e1152e0e6c04f808d0092037c1b68057091e0c0401a84e5007a21dc46588c51122178c1a5403d807a185c13680b903d60f7201ec875032e22f42d98a38806b201c19b8328800b00140aa85d3152e009e0c98002800b00042e985c5004e00141808029900a201c3f883af02962a5c40040058b8a174c0008027053e0b54075839b02e60ac43d18805100e1fbc3ff861704fe1ff428880050309009e01484ef004e03c4017c51f09f6120c234402785360b541cd839d004e15940c88a97107220dc41488330756052a014c80500e21faa002c4cd0a3d000600288a30ba6001400088a5114e13bc54b815d0a3e0494283834f1141000600082df0b8a17442e982e305b200141cd814f0052061c279839f099a134c1f58427114a229c30b82f68057142c2b8400580020b6416f82e30ba60e6c00287c30022098400dc191106900463e180078326200a002c00509de09840138191152e0f0c41c8837106605c40a54005952e053c0c3839f0006064c402880702962002001c7c70f8a00443d14001800e17142e685d10ba6000c54b8001011a212c42682d500e20e6c14c8820800300a454b8001003600ac16a800507360a640a784ef07d6016c045810302122572015c02b004100a6014846e805700ac2bf88730f86232418288ba805726bc4d2896d02060caa00dc4ed084e134c0c4826f029d004613687c0800f21042e285cd0ba2174c0018001000e0014008896d00362a5c081802e803700144d7896d08b6121c08187e28023001c16a80030ba600142e285cd0ba2000400d8a97005e00ac008804302ba004c4a18253129500ae0dc83eb09de004c4a18477129d004e2bf804b06e2205a008c85900b6004c00882d28037001c00185d3000a17142e685d10002121c139889f0f7211d444e401392be25944ae81ff020601a2003c5c50b9a17442e9800300020b9412c824d000e26bc4d2896d12c6262407d80a6800f17142e685d10ba6000c00082e504ae001c45180118afe226a003c48709da109c26984d1099e001c0088189019100464b481f112cd000616d82e100222a7c0218ab3000215e4212839b073a0c7c00d8013011a00842bf8413118e21844d089a30b4a005c0dc88b28027004c026808e803726b44b9899f1362265c4c88555006a10e4054401185c20b6c1cd80110056006c049402b85b626bc4d2896d08b62a5c01588b9117622fc45e833310dd006e17082db057e006c54b80210afe231c43988c910c20ebc30b802b1176005c20389b312fa1cf40f8823d04360a3a015c1a9005311b4264828280430084436401b890e13b424484d309a2133c0038235002e2a5c279809e802f21cc46485b3117500461cd80170022013454b808e802f21644d6897b12da091c11e896313120e0400b8a971336260c143806a80230044009ca97114615fc057804b11b6083c1af4011890e13b424484d309a2133c0038235002613cc057801080270674494401191be238c2d988d28007174c2e885cd0b8a000c008801300360b9401e8ab3084a010c1cd839d063e00a4015835906d60db415e8803078a02f2014c15d009e15fc18b87ba80372acc2128043153e15e416d808d0052006a015ca6714de27dc536802b14c1006e088815d009e0db453789f70036299a027c8ab00ce200a014c20900c2013c010c8af115622b419988a88027004400185d30ba21734010801305ca00a401ec39b10962134032807109da109c41084d30a7d00a6172839b053202b4014803c815b218c4308071104500a601480ff01171f0c013c13b0f89004e00885d305b6024c01085d10b8a004c51981fd14dd004e00982db0042004400185d30ba217342e28111004e280453e8a2b034a005c525823d050a2142013c01b13ca022c0fe885110c6218443280f90c2e0ebc20c812880372a5c1cd837901ea116c013801b013e037c0c388b9117e22f41cf814a8037116c43988ab11760a2c20a81b900360ecc524409f815e20e44128833066620da009c2db0042000c2e985d10b9a171424484d3099e13b42688007046a066c2068111152e03e4045845b0025008600880030ba617442e280211076027c1728065090e10941f380ad0161))) (q (q (ReplayFast.packedGroup 6 0x4bc091400d874a0d6c30281430a421cec090833905de0bb408987390c2e128426f8241004a056c0b683ff0802049c006402b914a228c45380610ff200ac43d803d02ce01a2015c02b00c21fe4451803500b222840d6800f006a018445187f900560164034c3f311410166453801d06c20162015c8a300c21fe41cc839b005606b400788a300c21fe41cc839b07e600ae44984e5114e185c13288a1055a142c00e80bb005622241b8857d0e522104062821502fa0d12030c8a70c2e228c300803507da2274286806110f60e642f28009078e002a030c8a70c2e228c01a82e900c2228201dc3f3001f2a5c28780db09ce000401d84990ba6173c007406180d600aa01ac8a3105a005445188a70c0220b4277803510f60e741cc85e507d62274286800b0e521cbc0628307068a079c1ab81cb073e21ac2d8888904b6077442083670156007444d82f3114100d627788a7105a228c1f5889d0a1a01a413288a1001600d43948125018a00cc030400f8106003a035c731046e01ac29240878f8206444194085895a01ec066408180fe0acc0ca88aa80d70494159406989de143c09a808702c1018e28b825480b30124444404b9102200c0b388c8808f180c149401b80361f0a020c3b1075620a200fc01f107100c629083ab0681007e0c887c6802b02bc0a74013831e20e2003c04b1009000600a88a3002a229c0208301002a0164034803d008200043af875d0ff222742868007035a143c06d87b900620e5442c85a503c21ca439880c504fa0d5c1a2801f0b620e7c44f848b03160394098801280630054020800100b201a400381ad0f72143c01e80db09ce22743fc875d0ebe185c300839b152e11c424c848b0b96173c44d889f07f6018c216825d10d600c40a983cb0ab6149c0738841008e0a9c0f6403191261394444818d06c2050c15681390bba19840ba85788027139430b86010af200c42ee837104d60cd442040078c2e004c4508499005609ec0034069802a229202cc015114e0fb424980150002229454b80138c2e228426e85e30a1600ac05d87310afa08dc19383e7084a004c2be83e7084a226c1a48840808300540008059114e01044528069035a20b418a860107320e7443d889d0f721794286800b0e521cbc11780c5060e0d5c1a281e7039616c41cf886b111204b415c80c703ba21041b380ab07ee152444d84c10afa100c2bd889e80d3229441684ef0c2e228401a802b024a1ca413b80c500c3072c444403d8c0221ec3fc803d1139016600a83ed0083033c416401580d20c0403484ef002a231c46486170eda1dc40008835076206443e1849f095a06b428f88b30232045c460844b012201840358873008202dc2ac802300b222ec2a782111155010643988b3119220d41d888610186058c1e182c1008222ac1e9824280d7045c08c876d0ee2038406c88bb0ab201aa030c14702f6057c440812500c101ae25088c702c60f0c455888d09b60fec10c4069802a231c46486170002200c034849f031e20d406f81ad0232045c45d80c701ba21cc00b83af080e1ce439e8095036a01ac459842d0422119418c88ab10c20fe4276856080d706b446084df0942037c45d88c704e6067c455839b07f60124012888c80d3005400840618c2e0222022c27b038d009628b860506e6148200ac01509de00940388045070e20e2022c015004a13bc1f5806109320e1c0388831008a20bc28684e100ca0c5441340658c2e180410281b080c313bc54b83010089013e021887e808b01c4419814b006a0eac09282771051009618082308043081c41b4015800200544038025093e0082012c025008a22dc286880706de13940388839152e23142f181930f8e037c08c811701ba035c06988bf0146068c45784ed0c4213e40278049091e111425380b30b4a0e54432404f918a201c1b7877d0ef60e6c1cc8899016e156418783470bfe123c08d82fb00b90116403836f0efa01c441c877b09262a5c46285e3007e046408b80dd01ae067c05a8877073a0e6c43282fd059a0b041968a56807f201c010c1930f8d0056000802500c2019401084710932127c24585cb0a3a146c013801509ca0dbc0c986010f761efc3de8275085a1ec401f804905321ed40638521036e0d5201fc7bd0a1a1eec30b860107321edc06d83a5007e04a42ee857f0af202143d681370089005625180150c2e18043a487a30ffa1fec3ff827504fe1fc43f7804f0a7e0a6411284d309aa038c02382ce809f1ff428687fb0f4618041cc87f701b60e94289803f0e76177412f8579010a088409b80450fd9009e01380668043180454b806709ca0dbc13688b10326000c06f811701ba22e40638871085a0ebc13a85b30386013c01040679002015c0a5804907561fd2032c071009a2a5c24f814e80c3009403884930a220fac1398a97099a013401480df022e03740cf80c700420e6c0b98a8d073e0e141a2814b039a1cf445c8871085606d41fd8198805301c42498a97009a0fac26680030052016e0c9805790020c943fb4029952e000c29f8193005101363f5826d10650096465880509ca0dbc0268025116a064c3e2835101be22f4216860101ba031c43a83af04ea16cc0e188ad009f09142be83f9091100961b786010926064c3e280df022e03740cf88bd10ea218c1d78024809b20dc05782068097) (ReplayFast.packedGroup 6 0x2312002c00b005600043008005093e001c0068015015e01e403d84ad035a00ca006c007000a002c001802b0002012414e81ad001a035400e887f01720cfc02184d907d500361ca800d00ce01cc036814900120474079839f02960dea006c36f04da222c43880b910be14841608262800f001400580030056001c0578836800f1804024829d01be06b44478875117a230c1ae83ab055e1cec3a08307037e076c1ee88830582073a002c02b000a001c002800b005600040a7800d0052009c54b8499003100360058005001e053a002c003000a003444780490041003601580050f8a002c300800306ba0eac0068883040e20dc1f682b1116a21d40d782c5117a0f7424586af152e0c1c0ed88c2801b00ac1d5800b06ba00143e287790eea1804001800100be0e5408e8863058e0f74358830b040e20dc0a483ed0562098445a8875018e02940d7810d117a11e40748077115900160058003005600140248011002601c441383ed0019004e02483b1104e0d9400e883307da20c4286806509c20bcc417401180060014024800b005600440a581f900e220ca008c2f900920e7c1d883af04161d4c41281dd00a62084419836d00390016277800b000600ac000800501aa007400883ed02e60ac40048261073e0e14028804f0946143c54b85050916026a008c0410276064441383eb001b150c418400589de002c001802b00020e54002814900120ba4252839f004a0182002c617005e148439c807107d602b404a80048017000c01588c70016200c008849f001a22340248022801b200c46483ab06b614840c78741152e20d40df88c1053a0f74025887305820032008c02b0022002e01588c71192185c001800109de004c24f807b095a06b445588b30896147c46084f909fa005c4468049106a0ec400d88810bda0114005401b829a1dc4039876d00da05dc03d88ab00f204740ef82f903c621cc02e821109a2080c45d40178c2e148404e8739110202541ca846510c1004e015800300262234024801a802700ac3e188c71192185c00183ab00360ac401e887311020b14018400d872a2182001c02b00020e6c00188c7112e232c289861d074a180439d8741060e04840df800d100a0dbc0c7856307ba20dc0c987c501be06b404c88bd118622d42508017111e0b4443a82bb0422004a00bc4e5008e018c0f983fb109a004e03e88ac801b000c3bc8775118e0e64000800d015e01cc036883702660544077821f079d00360158003112e0e64000800d11860ba4010400d918e232c2898741037e1ce42c483a5001a223c103883707da025c15988b510ea04941a6821d109a01fc456400d8f8a13bc0168207109a0fac41b807f116a0acc0ca88ac80070e6c0158001001a005c00980031132007c0d682d1013223140be8877116e043c3988733046e06fc0c0834d115e01f4427401f8056007c01f80038026007c00b800d073600ac00086170006037c0d682d10132015c0be826d068a22e443888b10e8208440df88a9069a01f44244003803e0e6401d801f002e00ac02d80028027007c0158013002e007c0a7849f002a00aa00fc017001a0e64015800109de053400f82e907da087c04b803702fa049401c804d11322314150810e809b18041a2814b0e821da43b388b110e206fc262834d0f8221240d7806f07ea22e200fc0170056007c01ac0711071007e00b839900560004300801f015e01e403d84ad010a00ce410831d10660db4080401f802e00ac00f80711055007e00b800d0732053401583a5029607d40434017801a0e6c0158001119222541a983a5003e200c019803501be06b416880991176005c43988b304220c8c455874100fa06fc425836b054900d6015801f002100ce4018023831e20d200fc02b112a23241d283530ee21db40068399000213bc0a6801f05d20fb410f828102de0acc46088b310e61f0c09280390642008c39c8589006a087445584990a3e062427c80e900ba22ec2ff81ae80471dc43b68343080e17fc02a88ba803f13bc1a9802b112a1dc43b6800d07360e64000883502d6006c24f807300f612b404288ab116600cc28f88c10896049409780230942087445d81830da900361cd8233005600040c6800d091e007c02c806901be06b404c806106ba0ca402684e506ba03d430b8345029604a439d873d0e8222e44588121036a06fc02383dd03e609c442482f500fa22a2034c059003e00ac0068399007e003e0158029001e009a02cc01f00560034247818d0732000427782e9029212940308059093e14a416e40619122052c445405986ba0094026c899061e2312012c35d02920d140a587410ece1f040df83dd005a0b14424887100ea01bc09e82b2803f00341cc802b0002007c0a7849f002a004e0098806802b005454b804c803f063400f80af010a20e40a58832803f00bc00f835d09de00741a28739012a01c41f5882b106620c4287817903550036015818d07360e64000805f0ed61dbc464889506a622340608739012a009401e80df035a026445d88c1089622cc120833d03d205a42f585a305ba0034401403d805623240608741037e1ce42c487c3005a212c008803580020ba41f688c1010222ca016c2c906b20f72012c0c10e7e00b439c81d30ee21db441a816b031e05141be88030036031c17384ef093e0b8428f811509fe)) (q (ReplayFast.packedGroup 2 0x21dc462835d074e13742f18445020209a41f382c105862194427839502fe01e403e80b304a1001e01580051196002c01a802b000a1f1c465800b0006001c44285e5007e0ac4004804910ee0e7c44882c504d2137427088c505e622ba003c02b000a232c0058003072a219401f83ed00920ba445b88910446) (ReplayFast.packedGroup 1 0x56002c00288cb006a001c01580051196002c001800100920a740d6848f1122)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17934 : (runProg 6 (evenMask 217) (s17934,get4 s17934 0) p17934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h112 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have u124 := (R u128 (R u120 (R u112 Z3307 112) 120) 128)
  have u96 := (R u128 (R u120 (R u112 Z3310 112) 120) 128)
  have good : Claims4 f s17934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4915 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z7158,Z1005,Z1005⟩,(R u43 Z1802 43),(R u43 Z3005 43)⟩,⟨⟨Z188,(R (R (R Z5124 u14 14) u78 78) u124 124),Z188,Z188⟩,⟨Z1162,Z7840,Z1162,Z1162⟩,(R (R Z2075 u48 48) u56 56),Z3522⟩,⟨⟨(R u16 Z361 16),(R (R Z5380 u96 96) u126 126),(R u16 Z361 16),(R u16 Z361 16)⟩,Z1302,(R u109 Z2324 109),Z3800⟩,⟨⟨Z767,Z6800,Z767,Z767⟩,(R u94 Z1494 94),(R Z2650 u56 56),(R Z4274 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5057 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1067,Z7429,Z1067,Z1067⟩,Z1884,(R u109 Z3151 109)⟩,⟨⟨Z244,(R (R (R Z5151 u14 14) u78 78) u96 96),Z244,Z244⟩,Z1183,(R u45 (R u43 Z2103 43) 45),Z3582⟩,⟨⟨(R u65 Z449 65),(R Z5542 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 Z1339 94),(R u49 Z2490 49),Z3861⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6865,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1573,Z2734,(R (R Z4732 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5078 u14 14) u78 78) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z7552,Z1107,Z1107⟩,Z1967,Z3325⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5180 u14 14) u78 78) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1203,(R u43 Z2212 43),Z3652⟩,⟨⟨(R u43 Z519 43),(R Z5755 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1400,(R u113 Z2516 113),Z3886⟩,⟨⟨Z928,Z6898,Z928,Z928⟩,Z1592,(R u128 (R u120 Z2871 120) 128),(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5099 u14 14) u78 78) u124 124),Z158,Z158⟩,⟨Z1140,(R Z7749 u92 92),Z1140,Z1140⟩,Z2018,Z3432⟩,⟨⟨Z336,(R Z5271 u96 96),Z336,Z336⟩,(R u120 Z1243 120),(R u43 Z2250 43),Z3716⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z6725,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1423,(R u113 Z2552 113),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z983,(R Z7072 u92 92),Z983,Z983⟩,(R u113 (R u65 Z1714 65) 113),Z2949,(R Z4860 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4935 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1009,Z7163,Z1009,Z1009⟩,(R u107 Z1828 107),(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z194,(R (R (R Z5128 u14 14) u78 78) u96 96),Z194,Z194⟩,Z1166,(R u120 Z2081 120),Z3545⟩,⟨⟨(R u16 Z368 16),(R Z5421 u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,Z1307,(R u45 Z2334 45),Z3816⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6813,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u94 Z1498 94),(R Z2654 u56 56),(R Z4476 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5061 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1089,Z7469,Z1089,Z1089⟩,Z1889,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z269 u14 14),(R (R Z5159 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,Z1187,Z2155,Z3613⟩,⟨⟨Z475,(R (R Z5548 u96 96) u124 124),Z475,Z475⟩,(R u94 Z1350 94),(R u49 Z2495 49),Z3873⟩,⟨⟨Z904,Z6871,Z904,Z904⟩,Z1578,(R Z2757 u56 56),(R Z4750 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5082 u14 14) u78 78),Z88,Z88⟩,⟨(R Z1116 u30 30),Z7613,(R Z1116 u30 30),(R Z1116 u30 30)⟩,Z1986,Z3359⟩,⟨⟨Z308,(R (R (R (R Z5191 u14 14) u78 78) u124 124) u127 127),Z308,Z308⟩,Z1218,(R u107 Z2228 107),Z3680⟩,⟨⟨(R u107 Z545 107),(R Z5761 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1408 u92 92),Z2522,(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z932,Z6943,Z932,Z932⟩,Z1612,(R u120 Z2879 120),(R Z4774 u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z5104 u14 14) u78 78),Z163,Z163⟩,⟨Z1149,(R Z7755 u92 92),Z1149,Z1149⟩,(R Z2043 u111 111),Z3489⟩,⟨⟨Z344,Z5315,Z344,Z344⟩,Z1255,(R u107 Z2270 107),Z3733⟩,⟨⟨Z618,Z6734,Z618,Z618⟩,Z1429,(R u113 Z2557 113),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨Z989,Z7079,Z989,Z989⟩,Z1742,Z2962,(R (R Z4867 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4967,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1028,(R Z7254 u92 92),Z1028,Z1028⟩,Z1847,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5137 u14 14) u78 78) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1175,(R u112 Z2086 112),Z3555⟩,⟨⟨(R Z401 u80 80),Z5435,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1315,(R u112 (R u109 Z2357 109) 112),Z3830⟩,⟨⟨(R u16 Z785 16),Z6834,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1503,(R u49 Z2682 49),(R Z4566 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5065 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1094,Z7479,Z1094,Z1094⟩,(R u109 Z1924 109),(R Z3235 u64 64)⟩,⟨⟨(R Z273 u14 14),(R (R Z5166 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,Z1191,Z2178,Z3617⟩,⟨⟨Z495,(R Z5611 u96 96),Z495,Z495⟩,Z1361,(R u113 Z2506 113),Z3878⟩,⟨⟨Z908,Z6876,Z908,Z908⟩,Z1582,Z2787,(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5088 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1126 94),Z7624,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1990,Z3378⟩,⟨⟨Z323,Z5223,Z323,Z323⟩,Z1228,(R u107 Z2238 107),Z3691⟩,⟨⟨(R u107 Z556 107),(R (R Z5777 u96 96) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1412,(R u49 Z2526 49),(R Z4116 u126 126)⟩,⟨⟨Z941,Z6968,Z941,Z941⟩,(R (R Z1622 u96 96) u127 127),(R u128 (R u120 Z2884 120) 128),Z4792⟩⟩,⟨⟨⟨Z176,(R (R Z5109 u14 14) u78 78),Z176,Z176⟩,⟨Z1154,(R Z7763 u92 92),Z1154,Z1154⟩,Z2049,Z3498⟩,⟨⟨Z350,(R Z5342 u96 96),Z350,Z350⟩,Z1275,(R u107 Z2277 107),Z3765⟩,⟨⟨(R u109 Z659 109),Z6758,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1433,(R u49 Z2588 49),(R (R (R Z4180 u14 14) u78 78) u124 124)⟩,⟨⟨Z993,Z7102,Z993,Z993⟩,Z1779,Z2982,(R (R Z4907 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5023,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u92 92),(R Z7413 u92 92),(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1855,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5147 u14 14) u78 78) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1179,(R u120 (R u112 Z2092 112) 120),Z3570⟩,⟨⟨(R Z405 u80 80),(R Z5511 u96 96),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1322,(R u45 (R u43 Z2395 43) 45),Z3854⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6857,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R u113 Z2714 113),Z4600⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5072 u14 14) u78 78) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,(R Z7528 u92 92),Z1099,Z1099⟩,Z1955,Z3319⟩,⟨⟨Z286,(R (R Z5172 u14 14) u78 78),Z286,Z286⟩,Z1196,Z2203,Z3633⟩,⟨⟨(R Z506 u78 78),(R Z5665 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1383,(R u113 Z2511 113),Z3882⟩,⟨⟨Z923,Z6888,Z923,Z923⟩,Z1587,(R u120 Z2823 120),(R (R (R Z4758 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5092 u14 14) u78 78) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1135 94),Z7660,(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z1995,Z3412⟩,⟨⟨Z332,(R Z5257 u127 127),Z332,Z332⟩,(R u120 Z1234 120),Z2242,Z3710⟩,⟨⟨(R u16 Z577 16),Z6006,(R u16 Z577 16),(R u16 Z577 16)⟩,Z1418,(R u49 Z2530 49),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨Z960,Z7028,Z960,Z960⟩,(R u16 Z1633 16),(R u49 Z2902 49),Z4805⟩⟩,⟨⟨⟨Z184,(R (R Z5115 u14 14) u78 78),Z184,Z184⟩,⟨Z1158,Z7821,Z1158,Z1158⟩,Z2062,Z3506⟩,⟨⟨Z356,(R Z5374 u96 96),Z356,Z356⟩,Z1281,(R u109 Z2314 109),Z3793⟩,⟨⟨Z724,Z6787,Z724,Z724⟩,Z1466,(R u113 Z2616 113),(R (R (R Z4184 u14 14) u78 78) u126 126)⟩,⟨⟨Z1000,(R Z7133 u92 92),Z1000,Z1000⟩,Z1784,(R (R Z2995 u124 124) u126 126),(R (R (R Z4911 u14 14) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,Z7159,Z1006,Z1006⟩,(R u107 Z1815 107),(R u43 Z3009 43)⟩,⟨⟨Z189,(R (R (R Z5125 u14 14) u78 78) u126 126),Z189,Z189⟩,⟨Z1163,Z7843,Z1163,Z1163⟩,(R u112 Z2077 112),Z3524⟩,⟨⟨(R u16 Z362 16),(R (R Z5381 u96 96) u127 127),(R u16 Z362 16),(R u16 Z362 16)⟩,Z1304,(R u109 Z2326 109),Z3810⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6801,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u94 Z1495 94),(R Z2651 u56 56),(R Z4275 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5058 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1068,(R Z7447 u92 92),Z1068,Z1068⟩,Z1885,(R Z3179 u64 64)⟩,⟨⟨Z247,(R (R (R (R Z5154 u14 14) u78 78) u96 96) u124 124),Z247,Z247⟩,Z1184,(R u109 (R u107 Z2129 107) 109),Z3585⟩,⟨⟨Z455,(R Z5543 u96 96),Z455,Z455⟩,(R u94 Z1340 94),(R u49 Z2491 49),Z3863⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6866,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1574,Z2742,(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5079 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z7557,Z1108,Z1108⟩,Z1975,Z3326⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5181 u14 14) u78 78) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1206,(R u43 Z2213 43),Z3654⟩,⟨⟨(R u43 Z522 43),(R (R Z5758 u96 96) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1403,(R u113 Z2517 113),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z929,Z6933,Z929,Z929⟩,Z1593,(R u120 Z2873 120),(R (R (R Z4765 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5100 u14 14) u78 78) u126 126),Z159,Z159⟩,⟨(R u94 Z1141 94),(R Z7750 u92 92),(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2020,Z3434⟩,⟨⟨Z340,(R (R Z5276 u96 96) u127 127),Z340,Z340⟩,(R u120 Z1246 120),(R u43 Z2251 43),Z3718⟩,⟨⟨(R Z615 u92 92),Z6726,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1424,(R u113 Z2553 113),(R (R Z4160 u14 14) u78 78)⟩,⟨⟨Z984,Z7076,Z984,Z984⟩,(R u113 (R u65 Z1720 65) 113),Z2958,(R Z4861 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4940,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1016,Z7164,Z1016,Z1016⟩,Z1833,Z3067⟩,⟨⟨(R u1 Z195 1),(R (R Z5132 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1167,(R u120 (R u112 Z2083 112) 120),Z3546⟩,⟨⟨(R u16 Z371 16),(R Z5428 u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,Z1309,(R u45 Z2335 45),Z3817⟩,⟨⟨(R Z776 u111 111),Z6823,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u94 Z1499 94),(R u120 Z2667 120),Z4492⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5062 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1090,Z7474,Z1090,Z1090⟩,Z1890,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z270,(R (R (R Z5162 u14 14) u78 78) u124 124),Z270,Z270⟩,Z1188,Z2175,Z3614⟩,⟨⟨Z483,(R (R Z5549 u96 96) u126 126),Z483,Z483⟩,(R u94 Z1351 94),(R u49 Z2496 49),Z3874⟩,⟨⟨Z905,Z6872,Z905,Z905⟩,Z1579,(R u120 Z2764 120),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5085 u14 14) u78 78) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1122,Z7618,Z1122,Z1122⟩,Z1987,Z3372⟩,⟨⟨Z309,(R (R (R (R Z5192 u14 14) u78 78) u126 126) u127 127),Z309,Z309⟩,Z1222,(R u107 Z2229 107),Z3684⟩,⟨⟨(R u107 Z547 107),(R (R Z5765 u96 96) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1409 u92 92),(R u49 Z2523 49),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z933,Z6953,Z933,Z933⟩,Z1615,(R u128 (R u120 Z2880 120) 128),Z4785⟩⟩,⟨⟨⟨Z164,(R (R (R Z5105 u14 14) u78 78) u96 96),Z164,Z164⟩,⟨Z1150,(R Z7756 u92 92),Z1150,Z1150⟩,(R Z2044 u111 111),Z3491⟩,⟨⟨Z346,(R Z5317 u96 96),Z346,Z346⟩,Z1260,(R u107 Z2272 107),Z3735⟩,⟨⟨(R u45 Z634 45),Z6742,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1430,(R u113 Z2558 113),(R (R (R Z4177 u14 14) u78 78) u124 124)⟩,⟨⟨Z990,Z7089,Z990,Z990⟩,Z1754,Z2963,(R (R Z4904 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4969 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u92 92),Z7284,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1849,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5138 u14 14) u78 78) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1176,(R u120 (R u112 Z2089 112) 120),Z3557⟩,⟨⟨Z402,(R Z5444 u96 96),Z402,Z402⟩,Z1316,(R u109 Z2360 109),Z3842⟩,⟨⟨(R u16 Z794 16),(R Z6841 u92 92),(R u16 Z794 16),(R u16 Z794 16)⟩,Z1518,(R u49 Z2688 49),(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5067 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z7480,Z1095,Z1095⟩,(R u109 Z1931 109),(R Z3236 u64 64)⟩,⟨⟨Z276,(R (R (R Z5169 u14 14) u78 78) u124 124),Z276,Z276⟩,Z1192,Z2197,Z3619⟩,⟨⟨Z499,(R (R Z5615 u96 96) u126 126),Z499,Z499⟩,Z1362,(R u113 Z2507 113),Z3879⟩,⟨⟨Z920,Z6878,Z920,Z920⟩,Z1583,Z2807,(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5089 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1129 94),Z7627,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z1991,Z3380⟩,⟨⟨Z328,(R Z5225 u96 96),Z328,Z328⟩,Z1230,(R u107 Z2239 107),Z3696⟩,⟨⟨(R u107 Z557 107),(R (R Z5778 u96 96) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1414,(R u49 Z2527 49),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z957,Z7022,Z957,Z957⟩,(R (R Z1623 u96 96) u127 127),(R u128 (R u120 Z2886 120) 128),(R Z4798 u127 127)⟩⟩,⟨⟨⟨Z178,(R (R (R Z5112 u14 14) u78 78) u124 124),Z178,Z178⟩,⟨Z1155,(R Z7764 u92 92),Z1155,Z1155⟩,Z2050,Z3500⟩,⟨⟨Z351,(R Z5353 u96 96),Z351,Z351⟩,Z1276,(R u45 Z2300 45),Z3767⟩,⟨⟨(R u109 Z660 109),Z6759,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1434,(R u113 Z2605 113),(R (R (R Z4181 u14 14) u78 78) u126 126)⟩,⟨⟨Z996,Z7103,Z996,Z996⟩,Z1780,Z2992,(R (R Z4908 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5028 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,Z7417,Z1063,Z1063⟩,Z1856,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5148 u14 14) u78 78) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1180,(R u112 Z2093 112),Z3572⟩,⟨⟨(R u1 Z414 1),(R Z5522 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1323,(R u128 (R u112 Z2475 112) 128),Z3858⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6858,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(R u113 Z2720 113),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5073 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,Z7541,Z1101,Z1101⟩,Z1959,Z3320⟩,⟨⟨Z289,(R (R (R Z5175 u14 14) u78 78) u124 124),Z289,Z289⟩,Z1198,Z2204,Z3635⟩,⟨⟨(R Z507 u78 78),(R (R Z5671 u96 96) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1385,(R u113 Z2512 113),Z3883⟩,⟨⟨Z924,Z6895,Z924,Z924⟩,Z1588,(R Z2839 u127 127),(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5093 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1136 94),Z7663,(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2006,Z3413⟩,⟨⟨Z333,(R Z5268 u96 96),Z333,Z333⟩,(R u120 Z1237 120),(R u43 Z2244 43),Z3712⟩,⟨⟨Z589,Z6318,Z589,Z589⟩,Z1419,(R u49 Z2531 49),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨Z962,Z7050,Z962,Z962⟩,(R u16 Z1642 16),(R u113 Z2928 113),(R Z4816 u96 96)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5117 u14 14) u78 78) u96 96),Z185,Z185⟩,⟨Z1159,Z7824,Z1159,Z1159⟩,(R Z2072 u56 56),Z3517⟩,⟨⟨Z357,(R Z5375 u96 96),Z357,Z357⟩,Z1283,(R u109 Z2315 109),Z3794⟩,⟨⟨(R u16 Z727 16),Z6788,(R u16 Z727 16),(R u16 Z727 16)⟩,Z1477,(R u113 Z2617 113),(R (R (R Z4186 u14 14) u78 78) u127 127)⟩,⟨⟨Z1002,Z7152,Z1002,Z1002⟩,(R u43 Z1789 43),(R Z2997 u126 126),(R (R Z4912 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4919 u14 14) u78 78) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1007,Z7160,Z1007,Z1007⟩,(R u107 Z1819 107),(R u43 Z3018 43)⟩,⟨⟨Z192,(R (R (R Z5126 u14 14) u78 78) u127 127),Z192,Z192⟩,Z1164,(R u120 Z2078 120),Z3528⟩,⟨⟨(R u16 Z364 16),Z5418,(R u16 Z364 16),(R u16 Z364 16)⟩,Z1305,(R (R u109 Z2328 109) u111 111),Z3811⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6803,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u94 Z1496 94),Z2652,Z4338⟩⟩,⟨⟨⟨Z35,(R (R Z5059 u14 14) u78 78),Z35,Z35⟩,⟨Z1070,(R Z7448 u92 92),Z1070,Z1070⟩,Z1886,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z263,(R (R (R (R Z5155 u14 14) u78 78) u96 96) u126 126),Z263,Z263⟩,Z1185,(R u109 (R u107 Z2139 107) 109),Z3591⟩,⟨⟨Z459,(R Z5544 u96 96),Z459,Z459⟩,Z1342,(R u49 Z2492 49),Z3866⟩,⟨⟨Z883,Z6869,Z883,Z883⟩,Z1576,Z2754,(R Z4741 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5080 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,Z7558,Z1111,Z1111⟩,Z1976,Z3328⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5182 u14 14) u78 78) u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1209,(R u43 Z2225 43),Z3675⟩,⟨⟨(R u43 Z531 43),(R (R Z5759 u96 96) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1404,(R u113 Z2518 113),Z3996⟩,⟨⟨Z930,Z6940,Z930,Z930⟩,Z1609,(R u128 (R u120 Z2875 120) 128),(R (R (R Z4766 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5101 u14 14) u78 78) u127 127),Z160,Z160⟩,⟨Z1144,(R Z7751 u92 92),Z1144,Z1144⟩,Z2022,Z3465⟩,⟨⟨Z341,(R Z5284 u127 127),Z341,Z341⟩,(R Z1248 u96 96),(R u43 Z2252 43),Z3719⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6727,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1426,(R u113 Z2555 113),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z985,Z7077,Z985,Z985⟩,(R u113 (R u65 Z1723 65) 113),Z2959,(R (R Z4865 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4942 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,Z7165,Z1019,Z1019⟩,Z1837,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1168,(R u112 Z2084 112),Z3547⟩,⟨⟨Z376,Z5431,Z376,Z376⟩,Z1310,(R u45 Z2337 45),Z3818⟩,⟨⟨(R u16 Z782 16),Z6827,(R u16 Z782 16),(R u16 Z782 16)⟩,(R u94 Z1500 94),(R u120 Z2673 120),(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5063 u14 14) u78 78) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,Z7475,Z1091,Z1091⟩,(R u45 Z1892 45),(R Z3232 u64 64)⟩,⟨⟨(R Z271 u14 14),(R (R (R Z5163 u14 14) u78 78) u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,Z1189,Z2176,Z3615⟩,⟨⟨(R Z484 u14 14),(R (R Z5550 u96 96) u127 127),(R Z484 u14 14),(R Z484 u14 14)⟩,(R u94 Z1352 94),(R u49 Z2499 49),Z3875⟩,⟨⟨Z906,Z6874,Z906,Z906⟩,Z1580,(R u120 Z2776 120),(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5086 u14 14) u78 78) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1123 94),Z7620,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z1988,Z3373⟩,⟨⟨Z310,(R Z5198 u96 96),Z310,Z310⟩,(R Z1223 u56 56),(R u107 Z2230 107),Z3689⟩,⟨⟨(R u107 Z548 107),(R Z5768 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,(R Z1410 u92 92),(R u49 Z2524 49),Z4076⟩,⟨⟨Z934,Z6965,Z934,Z934⟩,(R Z1619 u96 96),(R u128 (R u120 Z2881 120) 128),(R Z4789 u96 96)⟩⟩,⟨⟨⟨Z172,(R (R Z5106 u14 14) u78 78),Z172,Z172⟩,⟨Z1151,(R Z7759 u92 92),Z1151,Z1151⟩,(R Z2046 u111 111),Z3495⟩,⟨⟨Z347,(R Z5324 u124 124),Z347,Z347⟩,Z1266,(R u112 (R u107 Z2273 107) 112),Z3756⟩,⟨⟨(R u45 Z638 45),Z6743,(R u45 Z638 45),(R u45 Z638 45)⟩,Z1431,(R u49 Z2576 49),(R (R (R Z4178 u14 14) u78 78) u124 124)⟩,⟨⟨Z991,Z7090,Z991,Z991⟩,Z1756,Z2965,(R (R Z4905 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4999 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u92 92),Z7399,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1850,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5145 u14 14) u78 78) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1177,(R u112 Z2090 112),Z3559⟩,⟨⟨(R Z403 u80 80),(R (R Z5470 u96 96) u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1317,(R u45 (R u43 Z2393 43) 45),Z3843⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6842 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u94 Z1550 94),(R u49 Z2694 49),(R (R Z4584 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5070 u14 14) u78 78) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,Z7483,Z1096,Z1096⟩,Z1943,Z3317⟩,⟨⟨Z277,(R (R (R Z5170 u14 14) u78 78) u126 126),Z277,Z277⟩,Z1193,Z2201,Z3620⟩,⟨⟨Z501,(R Z5629 u124 124),Z501,Z501⟩,Z1365,(R u113 Z2508 113),Z3880⟩,⟨⟨Z921,Z6886,Z921,Z921⟩,Z1584,(R Z2810 u56 56),(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5090 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,(R Z7648 u92 92),Z1131,Z1131⟩,Z1992,Z3388⟩,⟨⟨Z330,Z5226,Z330,Z330⟩,(R u120 Z1231 120),(R u107 Z2240 107),Z3707⟩,⟨⟨Z565,(R (R (R Z5787 u96 96) u124 124) u127 127),Z565,Z565⟩,Z1415,(R u49 Z2528 49),(R (R Z4136 u14 14) u78 78)⟩,⟨⟨Z958,Z7023,Z958,Z958⟩,Z1630,(R u120 Z2889 120),Z4800⟩⟩,⟨⟨⟨Z181,(R (R (R Z5113 u14 14) u78 78) u126 126),Z181,Z181⟩,⟨Z1156,(R Z7766 u92 92),Z1156,Z1156⟩,Z2053,Z3501⟩,⟨⟨Z353,(R Z5360 u124 124),Z353,Z353⟩,Z1278,(R u45 Z2307 45),Z3771⟩,⟨⟨(R u109 Z663 109),Z6779,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1435,(R u113 Z2613 113),(R (R (R Z4182 u14 14) u78 78) u126 126)⟩,⟨⟨Z998,Z7104,Z998,Z998⟩,Z1781,(R (R Z2993 u124 124) u126 126),(R (R Z4909 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5035 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,Z7418,Z1064,Z1064⟩,Z1862,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5149 u14 14) u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1181,(R u120 Z2094 120),Z3575⟩,⟨⟨(R u65 Z437 65),Z5526,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1333 u30 30),(R u128 (R u112 Z2478 112) 128),Z3859⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6863,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R u113 Z2725 113),Z4628⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5074 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,Z7542,Z1102,Z1102⟩,Z1962,Z3322⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5176 u14 14) u78 78) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1199,Z2205,Z3637⟩,⟨⟨(R Z510 u78 78),(R (R Z5707 u126 126) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1397,(R u113 Z2513 113),Z3884⟩,⟨⟨Z926,Z6896,Z926,Z926⟩,Z1590,(R u128 (R u120 Z2868 120) 128),(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5094 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1138 94),(R Z7744 u92 92),(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2008,Z3415⟩,⟨⟨Z334,(R Z5269 u96 96),Z334,Z334⟩,Z1239,(R u43 Z2245 43),Z3713⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6713,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1420,(R u49 Z2532 49),(R (R (R Z4150 u14 14) u78 78) u96 96)⟩,⟨⟨Z967,Z7068,Z967,Z967⟩,(R (R Z1647 u30 30) u64 64),Z2946,(R Z4828 u96 96)⟩⟩,⟨⟨⟨Z186,(R (R Z5119 u14 14) u78 78),Z186,Z186⟩,⟨Z1160,Z7833,Z1160,Z1160⟩,(R (R Z2073 u48 48) u56 56),Z3519⟩,⟨⟨(R u16 Z358 16),(R Z5376 u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,Z1286,(R u109 Z2316 109),Z3795⟩,⟨⟨(R u16 Z732 16),Z6790,(R u16 Z732 16),(R u16 Z732 16)⟩,(R Z1489 u30 30),Z2628,(R (R (R Z4188 u14 14) u78 78) u127 127)⟩,⟨⟨Z1003,Z7153,Z1003,Z1003⟩,(R u43 Z1792 43),(R (R Z2998 u124 124) u126 126),(R (R Z4913 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4920 u14 14) u78 78) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1008,Z7161,Z1008,Z1008⟩,(R u107 Z1827 107),(R u107 Z3045 107)⟩,⟨⟨Z193,(R (R Z5127 u14 14) u78 78),Z193,Z193⟩,Z1165,(R u112 Z2080 112),Z3540⟩,⟨⟨Z366,Z5419,Z366,Z366⟩,Z1306,Z2329,Z3813⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6812,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u94 Z1497 94),(R Z2653 u56 56),(R Z4416 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5060 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z7450 u92 92),Z1082,Z1082⟩,Z1888,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z268 u14 14),(R (R (R (R Z5156 u14 14) u78 78) u96 96) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1186,(R u109 (R u107 Z2141 107) 109),Z3606⟩,⟨⟨Z474,(R Z5545 u96 96),Z474,Z474⟩,Z1343,(R u49 Z2493 49),Z3868⟩,⟨⟨Z894,Z6870,Z894,Z894⟩,Z1577,(R Z2755 u56 56),(R Z4749 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5081 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z7592 u92 92),Z1114,Z1114⟩,Z1979,Z3357⟩,⟨⟨Z300,(R (R (R (R Z5190 u14 14) u78 78) u124 124) u126 126),Z300,Z300⟩,Z1215,(R u107 Z2226 107),Z3677⟩,⟨⟨(R u107 Z542 107),(R (R Z5760 u96 96) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1407 u92 92),(R u113 Z2521 113),(R Z4010 u96 96)⟩,⟨⟨Z931,Z6941,Z931,Z931⟩,Z1610,(R u128 (R u120 Z2877 120) 128),(R (R (R Z4767 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨Z161,(R (R Z5102 u14 14) u78 78),Z161,Z161⟩,⟨Z1148,(R Z7754 u92 92),Z1148,Z1148⟩,Z2041,Z3488⟩,⟨⟨Z343,Z5314,Z343,Z343⟩,Z1254,(R u112 (R u107 Z2269 107) 112),Z3722⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z6733,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1428,(R u113 Z2556 113),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z988,Z7078,Z988,Z988⟩,Z1731,Z2960,(R (R Z4866 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4949 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z7170,Z1022,Z1022⟩,Z1840,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5136 u14 14) u78 78) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1170,(R u120 Z2085 120),Z3553⟩,⟨⟨Z382,(R Z5433 u96 96),Z382,Z382⟩,Z1311,(R u112 (R u109 Z2356 109) 112),Z3823⟩,⟨⟨(R u16 Z783 16),Z6833,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u94 Z1501 94),Z2681,(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5064 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,Z7476,Z1093,Z1093⟩,(R u109 Z1918 109),(R Z3234 u64 64)⟩,⟨⟨(R Z272 u14 14),(R (R (R Z5164 u14 14) u78 78) u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,Z1190,Z2177,Z3616⟩,⟨⟨Z488,(R Z5558 u127 127),Z488,Z488⟩,Z1360,(R u49 Z2505 49),Z3876⟩,⟨⟨Z907,Z6875,Z907,Z907⟩,Z1581,(R Z2785 u126 126),(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5087 u14 14) u78 78) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1124,Z7623,Z1124,Z1124⟩,Z1989,Z3375⟩,⟨⟨Z320,Z5208,Z320,Z320⟩,(R Z1224 u56 56),(R u107 Z2232 107),Z3690⟩,⟨⟨(R u107 Z551 107),(R (R Z5771 u96 96) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1411 u92 92),(R u49 Z2525 49),(R Z4084 u96 96)⟩,⟨⟨Z936,Z6966,Z936,Z936⟩,(R (R Z1620 u96 96) u127 127),(R u128 (R u120 Z2883 120) 128),Z4790⟩⟩,⟨⟨⟨Z175,(R (R Z5108 u14 14) u78 78),Z175,Z175⟩,⟨Z1152,(R Z7760 u92 92),Z1152,Z1152⟩,(R Z2047 u111 111),Z3496⟩,⟨⟨Z349,(R Z5330 u96 96),Z349,Z349⟩,Z1267,(R u112 (R u107 Z2275 107) 112),Z3763⟩,⟨⟨(R u109 Z657 109),Z6745,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1432,(R u49 Z2579 49),(R (R (R Z4179 u14 14) u78 78) u124 124)⟩,⟨⟨Z992,Z7101,Z992,Z992⟩,Z1768,Z2970,(R (R Z4906 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5012 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u92 92),Z7405,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1853,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5146 u14 14) u78 78) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1178,(R u120 Z2091 120),Z3566⟩,⟨⟨(R Z404 u80 80),(R Z5485 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1321,(R u45 (R u43 Z2394 43) 45),Z3847⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6843 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R (R u94 Z1567 94) u96 96) u126 126),(R u113 Z2708 113),(R (R Z4588 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5071 u14 14) u78 78) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,(R Z7526 u92 92),Z1098,Z1098⟩,Z1949,Z3318⟩,⟨⟨Z285,(R (R (R Z5171 u14 14) u78 78) u127 127),Z285,Z285⟩,Z1194,Z2202,Z3632⟩,⟨⟨Z505,(R Z5663 u96 96),Z505,Z505⟩,Z1371,(R u113 Z2509 113),Z3881⟩,⟨⟨Z922,Z6887,Z922,Z922⟩,Z1585,(R u120 Z2819 120),(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5091 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1132 94),(R Z7650 u92 92),(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z1993,Z3395⟩,⟨⟨Z331,(R Z5234 u127 127),Z331,Z331⟩,Z1233,(R (R u107 Z2241 107) u111 111),Z3708⟩,⟨⟨(R u16 Z576 16),(R Z5825 u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1416,(R u49 Z2529 49),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z959,Z7024,Z959,Z959⟩,(R u16 Z1631 16),Z2893,(R Z4803 u96 96)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5114 u14 14) u78 78) u127 127),Z182,Z182⟩,⟨Z1157,Z7803,Z1157,Z1157⟩,Z2056,Z3503⟩,⟨⟨Z354,(R Z5373 u96 96),Z354,Z354⟩,Z1279,(R u45 Z2312 45),Z3773⟩,⟨⟨(R u109 Z664 109),Z6781,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1437,(R u113 Z2614 113),(R (R (R Z4183 u14 14) u78 78) u126 126)⟩,⟨⟨Z999,(R Z7132 u92 92),Z999,Z999⟩,Z1782,(R (R Z2994 u124 124) u126 126),(R (R Z4910 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5046 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,Z7420,Z1065,Z1065⟩,Z1876,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5150 u14 14) u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R u120 (R u112 Z2095 112) 120),Z3581⟩,⟨⟨(R u65 Z440 65),(R Z5531 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 Z1338 94),(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3860⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6864,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1572,(R u113 Z2726 113),(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5076 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z7547,Z1105,Z1105⟩,Z1965,Z3324⟩,⟨⟨Z296,(R (R (R Z5177 u14 14) u78 78) u127 127),Z296,Z296⟩,Z1201,Z2206,Z3641⟩,⟨⟨Z512,(R (R Z5751 u124 124) u127 127),Z512,Z512⟩,Z1398,(R u113 Z2515 113),Z3885⟩,⟨⟨Z927,Z6897,Z927,Z927⟩,Z1591,(R u120 Z2870 120),(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5096 u14 14) u78 78),Z141,Z141⟩,⟨(R u94 Z1139 94),(R Z7748 u92 92),(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2017,Z3417⟩,⟨⟨Z335,(R Z5270 u96 96),Z335,Z335⟩,(R u120 Z1240 120),(R u43 Z2246 43),Z3715⟩,⟨⟨(R Z613 u80 80),Z6716,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1422,(R u113 Z2551 113),(R (R (R Z4152 u14 14) u78 78) u96 96)⟩,⟨⟨Z979,Z7069,Z979,Z979⟩,(R u49 (R u1 Z1688 1) 49),Z2947,(R Z4859 u96 96)⟩⟩,⟨⟨⟨Z187,(R (R Z5121 u14 14) u78 78),Z187,Z187⟩,⟨Z1161,Z7834,Z1161,Z1161⟩,(R (R Z2074 u48 48) u56 56),Z3521⟩,⟨⟨Z360,(R (R Z5379 u96 96) u124 124),Z360,Z360⟩,Z1301,(R u109 Z2317 109),Z3797⟩,⟨⟨Z750,Z6794,Z750,Z750⟩,(R u94 Z1493 94),Z2648,(R Z4273 u96 96)⟩,⟨⟨Z1004,Z7155,Z1004,Z1004⟩,(R u43 Z1801 43),Z2999,(R (R Z4914 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17934 ok17934)
