import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s35017 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 211253) (lf 31972686908) (lf 3589)) (node (lf 7394316839) (lf 24199063576) (lf 7394316839) (lf 7394316839)) (node (lf 14114132549) (lf 14042963941428) (lf 14114132549) (lf 14114132549)) (node (lf 16524007557320) (lf 8314938064915468) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 4758337233298133510) (lf 203119) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 62216875) (lf 16517668303900) (lf 62216875) (lf 62216875)) (node (lf 32132931215) (lf 8953350866919502) (lf 32132931215) (lf 32132931215)) (node (lf 32409243311) (lf 14312731080718) (lf 32409243311) (lf 32409243311))) (node (node (lf 27829018247) (lf 13424502794286) (lf 27829018247) (lf 27829018247)) (node (lf 8527424342803602) (lf 6345166727175208) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 111303) (lf 14526160865322) (lf 111303) (lf 111303)) (node (lf 17350255028404) (lf 11704339026980) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 41758355) (lf 6133919832889360) (lf 41758355) (lf 41758355)) (node (lf 17205014647962) (lf 27693980716) (lf 17205014647962) (lf 17205014647962)) (node (lf 54887) (lf 7330049980126216) (lf 54887) (lf 54887)) (node (lf 34290130142) (lf 16789862906918) (lf 34290130142) (lf 34290130142)))) (node (node (node (lf 75403) (lf 205117) (lf 31172120636) (lf 75403)) (node (lf 44388005) (lf 11978407427100) (lf 44388005) (lf 44388005)) (node (lf 31329718921) (lf 27428165686) (lf 31329718921) (lf 31329718921)) (node (lf 65920747) (lf 8315762698642444) (lf 65920747) (lf 65920747))) (node (node (lf 40704651) (lf 217465) (lf 40704651) (lf 40704651)) (node (lf 8468057615) (lf 66649116) (lf 8468057615) (lf 8468057615)) (node (lf 15187876369) (lf 14522662278152) (lf 15187876369) (lf 15187876369)) (node (lf 123505) (lf 11289891981332) (lf 123505) (lf 123505))) (node (node (lf 21242381) (lf 51211318) (lf 21242381) (lf 21242381)) (node (lf 64318131) (lf 24471694376) (lf 64318131) (lf 64318131)) (node (lf 31765065) (lf 32807643196) (lf 31765065) (lf 31765065)) (node (lf 13238136269760616) (lf 14315683870756) (lf 13238136269760616) (lf 13238136269760616))) (node (node (lf 41760395) (lf 12388864649232) (lf 41760395) (lf 41760395)) (node (lf 5696916990821685276) (lf 24204830766) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 100003) (lf 15961199508488) (lf 100003) (lf 100003)) (node (lf 222127) (lf 8386135469876266) (lf 222127) (lf 222127)))) (node (node (node (lf 37032581) (lf 210255) (lf 16793892612164) (lf 37032581)) (node (lf 61166217) (lf 44060700) (lf 61166217) (lf 61166217)) (node (lf 14651005509) (lf 28502960186) (lf 14651005509) (lf 14651005509)) (node (lf 32408721101) (lf 13487841511436) (lf 32408721101) (lf 32408721101))) (node (node (lf 4830535838627795972) (lf 217471) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 45963921) (lf 6556271619103774) (lf 45963921) (lf 45963921)) (node (lf 16520780028104) (lf 16385202773004) (lf 16520780028104) (lf 16520780028104)) (node (lf 32409244369) (lf 8315763772384276) (lf 32409244369) (lf 32409244369))) (node (node (lf 47001235) (lf 66160252) (lf 47001235) (lf 47001235)) (node (lf 48064167) (lf 44101672) (lf 48064167) (lf 48064167)) (node (lf 113355) (lf 31733907564) (lf 113355) (lf 113355)) (node (lf 65922747) (lf 8319476771639332) (lf 65922747) (lf 65922747))) (node (node (lf 29838095502) (lf 8458424870280208) (lf 29838095502) (lf 29838095502)) (node (lf 101059) (lf 27426068526) (lf 101059) (lf 101059)) (node (lf 61196965) (lf 5850382732893196) (lf 61196965) (lf 61196965)) (node (lf 202005) (lf 16790399777834) (lf 202005) (lf 202005)))) (node (node (node (lf 39654023) (lf 220075) (lf 39654023) (lf 39654023)) (node (lf 8245948021818506) (lf 23385365532) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 29715958413) (lf 52490312) (lf 29715958413) (lf 29715958413)) (node (lf 8882779749193900) (lf 8314800894396430) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 10611335695) (lf 42810398) (lf 10611335695) (lf 10611335695)) (node (lf 16516073476240) (lf 8949633572697118) (lf 16516073476240) (lf 16516073476240)) (node (lf 32939281045) (lf 29973575716) (lf 32939281045) (lf 32939281045)) (node (lf 16271074869) (lf 14313548980244) (lf 16271074869) (lf 16271074869))) (node (node (lf 28635902613) (lf 19358824464) (lf 28635902613) (lf 28635902613)) (node (lf 95803) (lf 24204306476) (lf 95803) (lf 95803)) (node (lf 32815693) (lf 7328538151626760) (lf 32815693) (lf 32815693)) (node (lf 34022746348) (lf 12254363280422) (lf 34022746348) (lf 34022746348))) (node (node (lf 84517) (lf 39860248) (lf 84517) (lf 84517)) (node (lf 7473132551373956) (lf 8882977827250222) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62770887) (lf 5851894561392652) (lf 62770887) (lf 62770887)) (node (lf 207141) (lf 16791473518642) (lf 207141) (lf 207141))))) (node (node (node (node (lf 9739) (lf 220469) (lf 15969252575292) (lf 9739)) (node (lf 5299825684776764422) (lf 12802255254552) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5912387943877872648) (lf 32259498036) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16524007542952) (lf 11701117801484) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 27022140041) (lf 215409) (lf 27022140041) (lf 27022140041)) (node (lf 45435533) (lf 16519547359260) (lf 45435533) (lf 45435533)) (node (lf 8389164252632206) (lf 33878505556) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288293583) (lf 16786641680398) (lf 34288293583) (lf 34288293583))) (node (node (lf 7259959083474570) (lf 12531146714164) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15719492147) (lf 7189591663598632) (lf 15719492147) (lf 15719492147)) (node (lf 126675) (lf 16247771682858) (lf 126675) (lf 126675)) (node (lf 126583) (lf 8385584908751908) (lf 126583) (lf 126583))) (node (node (lf 78361) (lf 23123220496) (lf 78361) (lf 78361)) (node (lf 16793237045) (lf 28499290156) (lf 16793237045) (lf 16793237045)) (node (lf 120549) (lf 12250336224264) (lf 120549) (lf 120549)) (node (lf 17347441265) (lf 8319477040074790) (lf 17347441265) (lf 17347441265)))) (node (node (node (lf 99987) (lf 205119) (lf 16799526607932) (lf 99987)) (node (lf 44387977) (lf 14039999593500) (lf 44387977) (lf 44387977)) (node (lf 8177644761352328) (lf 14592988194870) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61707947) (lf 15961736378380) (lf 61707947) (lf 61707947))) (node (node (lf 44899979) (lf 201607) (lf 44899979) (lf 44899979)) (node (lf 45962919) (lf 6415121812836382) (lf 45962919) (lf 45962919)) (node (lf 11829656495362064) (lf 29966270472) (lf 11829656495362064) (lf 11829656495362064)) (node (lf 17343766121) (lf 8174201649253396) (lf 17343766121) (lf 17343766121))) (node (node (lf 38084233) (lf 16517681700922) (lf 38084233) (lf 38084233)) (node (lf 47532693) (lf 25008567336) (lf 47532693) (lf 47532693)) (node (lf 56994457) (lf 29985120318) (lf 56994457) (lf 56994457)) (node (lf 13238136269230168) (lf 16789594470436) (lf 13238136269230168) (lf 13238136269230168))) (node (node (lf 12803069781130) (lf 7190413076100112) (lf 12803069781130) (lf 12803069781130)) (node (lf 17062196791) (lf 7190142224722990) (lf 17062196791) (lf 17062196791)) (node (lf 30724709) (lf 8177086256685064) (lf 30724709) (lf 30724709)) (node (lf 206089) (lf 13491852310570) (lf 206089) (lf 206089)))) (node (node (node (lf 39131781) (lf 211285) (lf 16248968632424) (lf 39131781)) (node (lf 5370334616419582986) (lf 17477328719900) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5984586550283113484) (lf 48820282) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 34020383461) (lf 8600948529221644) (lf 34020383461) (lf 34020383461))) (node (node (lf 27552717451) (lf 99875) (lf 27552717451) (lf 27552717451)) (node (lf 123567) (lf 8878440194268190) (lf 123567) (lf 123567)) (node (lf 16520779501712) (lf 15346760698894) (lf 16520779501712) (lf 16520779501712)) (node (lf 63298257) (lf 14313536387092) (lf 63298257) (lf 63298257))) (node (node (lf 11422411283) (lf 5921439209238544) (lf 11422411283) (lf 11422411283)) (node (lf 64843431) (lf 8882977021943848) (lf 64843431) (lf 64843431)) (node (lf 128735) (lf 5990982246471688) (lf 128735) (lf 128735)) (node (lf 17346914925) (lf 8601226628356132) (lf 17346914925) (lf 17346914925))) (node (node (lf 8141329) (lf 32250060816) (lf 8141329) (lf 8141329)) (node (lf 5840188786643076100) (lf 27694505006) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342725) (lf 9776989740044) (lf 64342725) (lf 64342725)) (node (lf 218393) (lf 14316501770282) (lf 218393) (lf 218393)))) (node (node (node (lf 52252295) (lf 209251) (lf 52252295) (lf 52252295)) (node (lf 6051088909) (lf 47212572) (lf 6051088909) (lf 6051088909)) (node (lf 7754883078391948) (lf 17344184250440) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 15195754063) (lf 11426508327950) (lf 15195754063) (lf 15195754063))) (node (node (lf 4866634042318787590) (lf 13424769657896) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 5514450355327091730) (lf 27421874206) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8599858840176788) (lf 28362997796) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16271059509) (lf 5992772710976548) (lf 16271059509) (lf 16271059509))) (node (node (lf 14592728181394) (lf 6414432739015696) (lf 14592728181394) (lf 14592728181394)) (node (lf 8471209515) (lf 24472742956) (lf 8471209515) (lf 8471209515)) (node (lf 66435797) (lf 7329637663262728) (lf 66435797) (lf 66435797)) (node (lf 34021169372) (lf 12254380581926) (lf 34021169372) (lf 34021169372))) (node (node (lf 5263725831013024772) (lf 6344065068055576) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 101959) (lf 6556824327711796) (lf 101959) (lf 101959)) (node (lf 8671741968485542) (lf 11288800937996) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 202023) (lf 15966836653106) (lf 202023) (lf 202023))))) (node (node (node (node (lf 71301) (lf 219447) (lf 15970863194172) (lf 71301)) (node (lf 8104385361822854) (lf 27688737816) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 31325523593) (lf 16516865122356) (lf 31325523593) (lf 31325523593)) (node (lf 28628523) (lf 8315212942824460) (lf 28628523) (lf 28628523))) (node (node (lf 7048439726935172) (lf 199029) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16241060825228) (lf 54041628) (lf 16241060825228) (lf 16241060825228)) (node (lf 10892384841) (lf 62976112) (lf 10892384841) (lf 10892384841)) (node (lf 32138698415) (lf 6274108103346196) (lf 32138698415) (lf 32138698415))) (node (node (lf 2285640201) (lf 14042975213620) (lf 2285640201) (lf 2285640201)) (node (lf 8201194005) (lf 8456229068233768) (lf 8201194005) (lf 8201194005)) (node (lf 114327) (lf 28364570666) (lf 114327) (lf 114327)) (node (lf 33353271) (lf 12254094844964) (lf 33353271) (lf 33353271))) (node (node (lf 40184457) (lf 7048850952969232) (lf 40184457) (lf 40184457)) (node (lf 8201198109) (lf 34136456236) (lf 8201198109) (lf 8201198109)) (node (lf 120551) (lf 13487288907784) (lf 120551) (lf 120551)) (node (lf 199939) (lf 16377549216806) (lf 199939) (lf 199939)))) (node (node (node (lf 9703941) (lf 200005) (lf 27950882878) (lf 9703941)) (node (lf 31317118601) (lf 21237873692) (lf 31317118601) (lf 31317118601)) (node (lf 20748875) (lf 34139077686) (lf 20748875) (lf 20748875)) (node (lf 16806894125) (lf 18824067084) (lf 16806894125) (lf 16806894125))) (node (node (lf 72205) (lf 215421) (lf 72205) (lf 72205)) (node (lf 62742183) (lf 11566109970462) (lf 62742183) (lf 62742183)) (node (lf 28105874065) (lf 15346491738124) (lf 28105874065) (lf 28105874065)) (node (lf 15195230801) (lf 11702191019028) (lf 15195230801) (lf 15195230801))) (node (node (lf 54862477) (lf 52528712) (lf 54862477) (lf 54862477)) (node (lf 16791892478100) (lf 26887622696) (lf 16791892478100) (lf 16791892478100)) (node (lf 47643) (lf 32807643198) (lf 47643) (lf 47643)) (node (lf 33355323) (lf 15964957604900) (lf 33355323) (lf 33355323))) (node (node (lf 16005645) (lf 7261743893483536) (lf 16005645) (lf 16005645)) (node (lf 8470158879) (lf 8456779629358126) (lf 8470158879) (lf 8470158879)) (node (lf 28625477) (lf 14311938367496) (lf 28625477) (lf 28625477)) (node (lf 203021) (lf 16378081343530) (lf 203021) (lf 203021)))) (node (node (node (lf 51718789) (lf 221525) (lf 51718789) (lf 51718789)) (node (lf 5372024291182003210) (lf 14591636559900) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 27567950477) (lf 17342305202234) (lf 27567950477) (lf 27567950477)) (node (lf 32408705709) (lf 10189557213198) (lf 32408705709) (lf 32408705709))) (node (node (lf 11839114384516) (lf 39863832) (lf 11839114384516) (lf 11839114384516)) (node (lf 63265449) (lf 8878852511131678) (lf 63265449) (lf 63265449)) (node (lf 108227) (lf 29967808526) (lf 108227) (lf 108227)) (node (lf 30729779) (lf 16787446986772) (lf 30729779) (lf 30729779))) (node (node (lf 11416119813) (lf 10877012555792) (lf 11416119813) (lf 11416119813)) (node (lf 48065177) (lf 6415536008748076) (lf 48065177) (lf 48065177)) (node (lf 108187) (lf 8172413332232200) (lf 108187) (lf 108187)) (node (lf 6849983639570143292) (lf 6274522836128806) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 18979) (lf 8882973800718352) (lf 18979) (lf 18979)) (node (lf 30789702341) (lf 28499814446) (lf 30789702341) (lf 30789702341)) (node (lf 29151847) (lf 6273007517968396) (lf 29151847) (lf 29151847)) (node (lf 213279) (lf 8601227433662506) (lf 213279) (lf 213279)))) (node (node (node (lf 5509489161) (lf 207209) (lf 5509489161) (lf 5509489161)) (node (lf 14641550861) (lf 14043220831260) (lf 14641550861) (lf 14641550861)) (node (lf 8318658068973708) (lf 32265789516) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 17074789935) (lf 8385581955961870) (lf 17074789935) (lf 17074789935))) (node (node (lf 21378702983) (lf 12392634017836) (lf 21378702983) (lf 21378702983)) (node (lf 25146254995) (lf 41480222) (lf 25146254995) (lf 25146254995)) (node (lf 61017) (lf 29974101030) (lf 61017) (lf 61017)) (node (lf 34021435093) (lf 6907566392101924) (lf 34021435093) (lf 34021435093))) (node (node (lf 77335) (lf 6133644954980368) (lf 77335) (lf 77335)) (node (lf 5660817894048289818) (lf 7190416834196524) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 65119) (lf 11288281368584) (lf 65119) (lf 65119)) (node (lf 6886012574028577854) (lf 15965226039334) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 24338844293) (lf 7470652178059288) (lf 24338844293) (lf 24338844293)) (node (lf 52792967) (lf 12531135441972) (lf 52792967) (lf 52792967)) (node (lf 16270021193) (lf 8385169370662924) (lf 16270021193) (lf 16270021193)) (node (lf 199979) (lf 8317829383233586) (lf 199979) (lf 199979))))) (node (node (node (node (lf 71303) (lf 215355) (lf 27950882876) (lf 71303)) (node (lf 5513169417) (lf 33862776856) (lf 5513169417) (lf 5513169417)) (node (lf 31325522569) (lf 8457055581008950) (lf 31325522569) (lf 31325522569)) (node (lf 62773995) (lf 12250873095180) (lf 62773995) (lf 62773995))) (node (node (lf 3938827) (lf 211321) (lf 3938827) (lf 3938827)) (node (lf 14910510631) (lf 17345794844700) (lf 14910510631) (lf 14910510631)) (node (lf 10892382737) (lf 66649208) (lf 10892382737) (lf 10892382737)) (node (lf 8460704723606702) (lf 8174064210298900) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 10876100105) (lf 24201982004) (lf 10876100105) (lf 10876100105)) (node (lf 10844766129644564) (lf 24203257896) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 8670640303869078) (lf 31730751548) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64868023) (lf 8597240898675748) (lf 64868023) (lf 64868023))) (node (node (lf 8141339) (lf 8948807059921936) (lf 8141339) (lf 8141339)) (node (lf 11122461266434076) (lf 8954170937243692) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 124651) (lf 16373517940744) (lf 124651) (lf 124651)) (node (lf 205711) (lf 6908391831135274) (lf 205711) (lf 205711)))) (node (node (node (lf 18094597) (lf 209221) (lf 32782739518) (lf 18094597)) (node (lf 44386953) (lf 12529507520540) (lf 44386953) (lf 44386953)) (node (lf 61710027) (lf 13768891338810) (lf 61710027) (lf 61710027)) (node (lf 6561611630829422636) (lf 16236615334924) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 10346570253) (lf 210303) (lf 10346570253) (lf 10346570253)) (node (lf 32123999887) (lf 23126890526) (lf 32123999887) (lf 32123999887)) (node (lf 32401365705) (lf 29967284236) (lf 32401365705) (lf 32401365705)) (node (lf 12956660216680528) (lf 11702208844820) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 13380115) (lf 55674452) (lf 13380115) (lf 13380115)) (node (lf 10915272581735462) (lf 8458428091505704) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 63003) (lf 31197036648) (lf 63003) (lf 63003)) (node (lf 66451131) (lf 13491062736932) (lf 66451131) (lf 66451131))) (node (node (lf 16530959) (lf 27418204176) (lf 16530959) (lf 16530959)) (node (lf 11192967450090526) (lf 25010140206) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 26511909) (lf 16236083730440) (lf 26511909) (lf 26511909)) (node (lf 203023) (lf 14316489178154) (lf 203023) (lf 203023)))) (node (node (node (lf 3936775) (lf 212315) (lf 3936775) (lf 3936775)) (node (lf 25144678027) (lf 12805191785500) (lf 25144678027) (lf 25144678027)) (node (lf 31867642573) (lf 27701320776) (lf 31867642573) (lf 31867642573)) (node (lf 8882986311862476) (lf 11289068849166) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 14041895736452) (lf 24201947164) (lf 14041895736452) (lf 14041895736452)) (node (lf 86673) (lf 8949358694788126) (lf 86673) (lf 86673)) (node (lf 15725791765) (lf 29967843342) (lf 15725791765) (lf 15725791765)) (node (lf 64874163) (lf 16787446987796) (lf 64874163) (lf 64874163))) (node (node (lf 4974933053049678340) (lf 12801165244432) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 92841) (lf 8456229605104684) (lf 92841) (lf 92841)) (node (lf 8811378329097370) (lf 9776435043336) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6849983638762731580) (lf 8174478943081510) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 84643) (lf 11565283686424) (lf 84643) (lf 84643)) (node (lf 30791801541) (lf 45674542) (lf 30791801541) (lf 30791801541)) (node (lf 64869095) (lf 8172963624921100) (lf 64869095) (lf 64869095)) (node (lf 198949) (lf 23907039282) (lf 198949) (lf 198949)))) (node (node (node (lf 4757210232804084740) (lf 207213) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14645746189) (lf 17479207775260) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853485732934) (lf 28508203086) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32409245391) (lf 8315762967077902) (lf 32409245391) (lf 32409245391))) (node (node (lf 23529856651) (lf 14041901471788) (lf 23529856651) (lf 23529856651)) (node (lf 6556824359486610) (lf 8953344424468510) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 60951) (lf 28364535850) (lf 60951) (lf 60951)) (node (lf 34021419701) (lf 8385310030842916) (lf 34021419701) (lf 34021419701))) (node (node (lf 40185491) (lf 7259544870211600) (lf 40185491) (lf 40185491)) (node (lf 25145463962) (lf 26888671276) (lf 25145463962) (lf 25145463962)) (node (lf 114335) (lf 7329775102217224) (lf 114335) (lf 114335)) (node (lf 34291445487) (lf 22313728038) (lf 34291445487) (lf 34291445487))) (node (node (lf 8033879178167428) (lf 7048714587756568) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 102985) (lf 26890768436) (lf 102985) (lf 102985)) (node (lf 6489131342348980264) (lf 6274244468558860) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 208171) (lf 26324532284) (lf 208171) (lf 208171)))))) (node (node (node (node (node (lf 5637) (lf 212277) (lf 32779566140) (lf 5637)) (node (lf 5299825684777029154) (lf 24467500056) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 10890807817) (lf 27696077876) (lf 10890807817) (lf 10890807817)) (node (lf 16524007557288) (lf 11426257193996) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 4758337233298133508) (lf 205711) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 23264578189) (lf 24995984412) (lf 23264578189) (lf 23264578189)) (node (lf 32132404879) (lf 17344989556814) (lf 32132404879) (lf 32132404879)) (node (lf 34288819919) (lf 15962004813838) (lf 34288819919) (lf 34288819919))) (node (node (lf 27829026447) (lf 12805219316782) (lf 27829026447) (lf 27829026447)) (node (lf 92725) (lf 6415535471877160) (lf 92725) (lf 92725)) (node (lf 126681) (lf 14527771484202) (lf 126681) (lf 126681)) (node (lf 16868812368052) (lf 7330053738222628) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 41758343) (lf 6415394811697168) (lf 41758343) (lf 41758343)) (node (lf 17205014647962) (lf 8458428628376620) (lf 17205014647962) (lf 17205014647962)) (node (lf 58987) (lf 8315212405953544) (lf 58987) (lf 58987)) (node (lf 17557085609182) (lf 22313729062) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 83595) (lf 208189) (lf 16386939738172) (lf 83595)) (node (lf 44388005) (lf 12390725860380) (lf 44388005) (lf 44388005)) (node (lf 8177645701663940) (lf 8458292531599414) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772939) (lf 18806765580) (lf 62772939) (lf 62772939))) (node (node (lf 44898955) (lf 219513) (lf 44898955) (lf 44898955)) (node (lf 14914706983) (lf 32243769372) (lf 14914706983) (lf 14914706983)) (node (lf 15187874321) (lf 14527762571272) (lf 15187874321) (lf 15187874321)) (node (lf 15195757161) (lf 6274245542300692) (lf 15195757161) (lf 15195757161))) (node (node (lf 21242377) (lf 26220228662) (lf 21242377) (lf 21242377)) (node (lf 24340417173) (lf 8456778824051752) (lf 24340417173) (lf 24340417173)) (node (lf 23368217) (lf 33596988) (lf 23368217) (lf 23368217)) (node (lf 13238136269760600) (lf 15964957603876) (lf 13238136269760600) (lf 13238136269760600))) (node (node (lf 49102491) (lf 7190138198191120) (lf 49102491) (lf 49102491)) (node (lf 11126790996121628) (lf 8456642190403630) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 8530729332999330) (lf 18287197192) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 198921) (lf 8597241703982122) (lf 198921) (lf 198921)))) (node (node (node (lf 39129733) (lf 216399) (lf 15970869497936) (lf 39129733)) (node (lf 61166217) (lf 16515252375580) (lf 61166217) (lf 61166217)) (node (lf 10891856397) (lf 8458842824288314) (lf 10891856397) (lf 10891856397)) (node (lf 32408721069) (lf 8177086793555980) (lf 32408721069) (lf 32408721069))) (node (node (lf 4830535840239196682) (lf 219519) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 63266477) (lf 7259959066123294) (lf 63266477) (lf 63266477)) (node (lf 8458639374389392) (lf 28356706316) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 63299305) (lf 8597238751192084) (lf 63299305) (lf 63299305))) (node (node (lf 47003283) (lf 66668158) (lf 47003283) (lf 47003283)) (node (lf 48064151) (lf 33866971176) (lf 48064151) (lf 48064151)) (node (lf 128733) (lf 32002343022) (lf 128733) (lf 128733)) (node (lf 65918651) (lf 8389845516341284) (lf 65918651) (lf 65918651))) (node (node (lf 29838093454) (lf 28491950096) (lf 29838093454) (lf 29838093454)) (node (lf 102083) (lf 8458291457857582) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 9776971914252) (lf 64346853) (lf 64346853)) (node (lf 205077) (lf 22850599978) (lf 205077) (lf 205077)))) (node (node (node (lf 43848327) (lf 197987) (lf 43848327) (lf 43848327)) (node (lf 8245948290253962) (lf 17478134029340) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31863442061) (lf 33875359816) (lf 31863442061) (lf 31863442061)) (node (lf 8882986310277292) (lf 8385169639098382) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 10615529999) (lf 51199006) (lf 10615529999) (lf 10615529999)) (node (lf 91699) (lf 26885001246) (lf 91699) (lf 91699)) (node (lf 8600134121530564) (lf 29973576740) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 15733664309) (lf 15962816434196) (lf 15733664309) (lf 15733664309))) (node (node (lf 28635900549) (lf 17336668010512) (lf 28635900549) (lf 28635900549)) (node (lf 8471737907) (lf 8878854390179884) (lf 8471737907) (lf 8471737907)) (node (lf 24418845) (lf 5992631513925640) (lf 24418845) (lf 24418845)) (node (lf 34022746332) (lf 7330603762476070) (lf 34022746332) (lf 34022746332))) (node (node (lf 7125357093) (lf 17337741752344) (lf 7125357093) (lf 7125357093)) (node (lf 8036082504795268) (lf 8953346571952174) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770855) (lf 5992632050796556) (lf 62770855) (lf 62770855)) (node (lf 208165) (lf 23924340786) (lf 208165) (lf 208165))))) (node (node (node (node (lf 34315) (lf 210231) (lf 16244131530812) (lf 34315)) (node (lf 31052357287) (lf 7472851201331224) (lf 31052357287) (lf 31052357287)) (node (lf 31325523653) (lf 47247412) (lf 31325523653) (lf 31325523653)) (node (lf 16524007018664) (lf 6907838048785420) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 5921439234722948) (lf 216433) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 62216869) (lf 26875039772) (lf 62216869) (lf 62216869)) (node (lf 8389164252630158) (lf 34146942036) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288293551) (lf 19092502542) (lf 34288293551) (lf 34288293551))) (node (node (lf 7259959083474566) (lf 13424772803636) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 7126927893) (lf 7259960408300584) (lf 7126927893) (lf 7126927893)) (node (lf 108183) (lf 16383600024618) (lf 108183) (lf 108183)) (node (lf 31780467) (lf 8596691142857764) (lf 31780467) (lf 31780467))) (node (node (lf 6564361) (lf 8456088408053776) (lf 6564361) (lf 6564361)) (node (lf 8202770973) (lf 32257400876) (lf 8202770973) (lf 8202770973)) (node (lf 124645) (lf 7330599735944200) (lf 124645) (lf 124645)) (node (lf 17346916977) (lf 8389845784776742) (lf 17346916977) (lf 17346916977)))) (node (node (node (lf 6836920372497540) (lf 209815) (lf 31977430076) (lf 6836920372497540)) (node (lf 61166247) (lf 14177439071260) (lf 61166247) (lf 61166247)) (node (lf 8177645701663880) (lf 32260022326) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 121453) (lf 16236615333900) (lf 121453) (lf 121453))) (node (node (lf 53288587) (lf 211325) (lf 53288587) (lf 53288587)) (node (lf 45962895) (lf 7048440515153950) (lf 45962895) (lf 45962895)) (node (lf 11829656494837776) (lf 15343538936844) (lf 11829656494837776) (lf 11829656494837776)) (node (lf 15195755089) (lf 8314939138657300) (lf 15195755089) (lf 15195755089))) (node (node (lf 54862479) (lf 16518895689786) (lf 54862479) (lf 54862479)) (node (lf 64318117) (lf 8457053701960744) (lf 64318117) (lf 64318117)) (node (lf 56988313) (lf 31703737918) (lf 56988313) (lf 56988313)) (node (lf 128635) (lf 22045292580) (lf 128635) (lf 128635))) (node (node (lf 7616013) (lf 7471888054907920) (lf 7616013) (lf 7616013)) (node (lf 8471207455) (lf 7260510969424942) (lf 8471207455) (lf 8471207455)) (node (lf 27576901) (lf 8317823746088968) (lf 27576901) (lf 27576901)) (node (lf 208137) (lf 14316489177130) (lf 208137) (lf 208137)))) (node (node (node (lf 43326085) (lf 212309) (lf 16798724450408) (lf 43326085)) (node (lf 5372024291182269986) (lf 11980286482460) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31864494795) (lf 33871689786) (lf 31864494795) (lf 31864494795)) (node (lf 32408718029) (lf 15961742692364) (lf 32408718029) (lf 32408718029))) (node (node (lf 27560057483) (lf 11566787350544) (lf 27560057483) (lf 27560057483)) (node (lf 63266449) (lf 8948808938970142) (lf 63266449) (lf 63266449)) (node (lf 43603) (lf 14522663851022) (lf 43603) (lf 43603)) (node (lf 63296209) (lf 15962810120212) (lf 63296209) (lf 63296209))) (node (node (lf 7121154581) (lf 6132545443344400) (lf 7121154581) (lf 7121154581)) (node (lf 16929599868054) (lf 8953345766645800) (lf 16929599868054) (lf 16929599868054)) (node (lf 114331) (lf 9638996088840) (lf 114331) (lf 114331)) (node (lf 17346914877) (lf 16239841826852) (lf 17346914877) (lf 17346914877))) (node (node (lf 8139281) (lf 37810192) (lf 8139281) (lf 8139281)) (node (lf 5840189336398889988) (lf 8458428896812078) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64342693) (lf 5780426305054732) (lf 64342693) (lf 64342693)) (node (lf 220441) (lf 8319477576945706) (lf 220441) (lf 220441)))) (node (node (node (lf 6977933276680327) (lf 199017) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14641550885) (lf 24190674972) (lf 14641550885) (lf 14641550885)) (node (lf 8317833031813260) (lf 27702369356) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 17075330639) (lf 6274519614903310) (lf 17075330639) (lf 17075330639))) (node (node (lf 4866635141830415366) (lf 44123688) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5516420955310679586) (lf 27690310686) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8600133718083732) (lf 29973610532) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16807930421) (lf 6274247689784356) (lf 16807930421) (lf 16807930421))) (node (node (lf 7471476828873860) (lf 21244165136) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 5658706694147429402) (lf 8456779360922668) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 66435789) (lf 8174062599686152) (lf 66435789) (lf 66435789)) (node (lf 130687) (lf 22296426534) (lf 130687) (lf 130687))) (node (node (lf 5263726380768838660) (lf 21246262296) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 20746823) (lf 7190143030029364) (lf 20746823) (lf 20746823)) (node (lf 119401) (lf 7329638200133644) (lf 119401) (lf 119401)) (node (lf 207143) (lf 16241715608626) (lf 207143) (lf 207143))))) (node (node (node (node (lf 75397) (lf 220471) (lf 16245742149692) (lf 75397)) (node (lf 8104935117636742) (lf 28494047256) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 31327621829) (lf 8882978632556596) (lf 31327621829) (lf 31327621829)) (node (lf 29152811) (lf 8385581687526412) (lf 29152811) (lf 29152811))) (node (node (lf 7048439728771718) (lf 205173) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 89647) (lf 16520352668700) (lf 89647) (lf 89647)) (node (lf 15187877453) (lf 33885845616) (lf 15187877453) (lf 15187877453)) (node (lf 34288279215) (lf 11289874155540) (lf 34288279215) (lf 34288279215))) (node (node (lf 4464141) (lf 47269428) (lf 4464141) (lf 4464141)) (node (lf 15719492133) (lf 8948810281147432) (lf 15719492133) (lf 15719492133)) (node (lf 126663) (lf 29975183402) (lf 126663) (lf 126663)) (node (lf 66973427) (lf 7330603494040612) (lf 66973427) (lf 66973427))) (node (node (lf 56963721) (lf 7189588442373136) (lf 56963721) (lf 56963721)) (node (lf 16793233965) (lf 16515791380524) (lf 16793233965) (lf 16793233965)) (node (lf 124647) (lf 14311925774344) (lf 124647) (lf 124647)) (node (lf 201607) (lf 16789866080294) (lf 201607) (lf 201607)))) (node (node (node (lf 18092549) (lf 202053) (lf 31172120638) (lf 18092549)) (node (lf 86693) (lf 17475986537500) (lf 86693) (lf 86693)) (node (lf 20747787) (lf 16517133557814) (lf 20747787) (lf 20747787)) (node (lf 15195216429) (lf 13487825779724) (lf 15195216429) (lf 15195216429))) (node (node (lf 10346568203) (lf 217469) (lf 10346568203) (lf 10346568203)) (node (lf 62742159) (lf 6133921711937566) (lf 62742159) (lf 62742159)) (node (lf 32401366729) (lf 15346760174604) (lf 32401366729) (lf 32401366729)) (node (lf 17343765073) (lf 11702191543316) (lf 17343765073) (lf 17343765073))) (node (node (lf 54862473) (lf 53577292) (lf 54862473) (lf 54862473)) (node (lf 93751) (lf 27424495656) (lf 93751) (lf 93751)) (node (lf 42571) (lf 55377982) (lf 42571) (lf 42571)) (node (lf 66976507) (lf 16239836560420) (lf 66976507) (lf 66976507))) (node (node (lf 8194894349) (lf 26881331216) (lf 8194894349) (lf 8194894349)) (node (lf 17062194735) (lf 8878992097569838) (lf 17062194735) (lf 17062194735)) (node (lf 28625445) (lf 8319473013542920) (lf 28625445) (lf 28625445)) (node (lf 206093) (lf 16790399776810) (lf 206093) (lf 206093)))) (node (node (node (lf 51726981) (lf 210263) (lf 51726981) (lf 51726981)) (node (lf 25144679083) (lf 45111324) (lf 25144679083) (lf 25144679083)) (node (lf 31863445133) (lf 7262026287585352) (lf 31863445133) (lf 31863445133)) (node (lf 34019330765) (lf 5851894829828110) (lf 34019330765) (lf 34019330765))) (node (node (lf 14038137640068) (lf 42807320) (lf 14038137640068) (lf 14038137640068)) (node (lf 88721) (lf 6556821374921758) (lf 88721) (lf 88721)) (node (lf 124627) (lf 29967809550) (lf 124627) (lf 124627)) (node (lf 6669628066400871474) (lf 19897808916) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 11422415381) (lf 11564209944592) (lf 11422415381) (lf 11422415381)) (node (lf 93865) (lf 6556273498151980) (lf 93865) (lf 93865)) (node (lf 128715) (lf 8594625800443912) (lf 128715) (lf 128715)) (node (lf 6849983639570135100) (lf 11704606938150) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 20003) (lf 8953342545420304) (lf 20003) (lf 20003)) (node (lf 27567426181) (lf 8458841213675566) (lf 27567426181) (lf 27567426181)) (node (lf 27577895) (lf 10189288777740) (lf 27577895) (lf 27577895)) (node (lf 215327) (lf 16240647133226) (lf 215327) (lf 215327)))) (node (node (node (lf 9804456457) (lf 209257) (lf 9804456457) (lf 9804456457)) (node (lf 8199096845) (lf 47737884) (lf 8199096845) (lf 8199096845)) (node (lf 106063) (lf 53538892) (lf 106063) (lf 106063)) (node (lf 6597710796861000750) (lf 11701403538446) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 27821153927) (lf 12530072972332) (lf 27821153927) (lf 27821153927)) (node (lf 32664021683) (lf 33864349726) (lf 32664021683) (lf 32664021683)) (node (lf 45591) (lf 16247770634278) (lf 45591) (lf 45591)) (node (lf 34021435061) (lf 7329778860313636) (lf 34021435061) (lf 34021435061))) (node (node (lf 8139287) (lf 6555857423192080) (lf 8139287) (lf 8139287)) (node (lf 5660817756472759322) (lf 25009615916) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 48671) (lf 6274243931687944) (lf 48671) (lf 48671)) (node (lf 6886012574026480702) (lf 16240104994854) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 30783392389) (lf 22588444696) (lf 30783392389) (lf 30783392389)) (node (lf 60661447) (lf 7190417907938356) (lf 60661447) (lf 60661447)) (node (lf 16270021161) (lf 8596275604768780) (lf 16270021161) (lf 16270021161)) (node (lf 203051) (lf 8319478650687538) (lf 203051) (lf 203051))))) (node (node (node (node (lf 75399) (lf 220475) (lf 16248963387452) (lf 75399)) (node (lf 14103629349) (lf 34131213336) (lf 14103629349) (lf 14103629349)) (node (lf 31329723081) (lf 12806281786422) (lf 31329723081) (lf 31329723081)) (node (lf 65919723) (lf 12250873619468) (lf 65919723) (lf 65919723))) (node (node (lf 11278859) (lf 213369) (lf 11278859) (lf 11278859)) (node (lf 8468059663) (lf 62971932) (lf 8468059663) (lf 8468059663)) (node (lf 15187877393) (lf 34157427836) (lf 15187877393) (lf 15187877393)) (node (lf 8953355324464302) (lf 8314801699702804) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 21242383) (lf 12806293058614) (lf 21242383) (lf 21242383)) (node (lf 10844766129637396) (lf 8456641385097256) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 111193) (lf 31733897276) (lf 111193) (lf 111193)) (node (lf 17487962426550) (lf 12254112146468) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 15481371) (lf 7190000759236624) (lf 15481371) (lf 15481371)) (node (lf 11126790997698604) (lf 6415948594047022) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 120515) (lf 16785836374024) (lf 120515) (lf 120515)) (node (lf 206083) (lf 7330604299346986) (lf 206083) (lf 206083)))) (node (node (node (lf 9710085) (lf 218441) (lf 8177094309748804) (lf 9710085)) (node (lf 31317117577) (lf 12804386476060) (lf 31317117577) (lf 31317117577)) (node (lf 54367883) (lf 7473130642643002) (lf 54367883) (lf 54367883)) (node (lf 6561189211801688108) (lf 16786373245964) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 10346576397) (lf 211867) (lf 10346576397) (lf 10346576397)) (node (lf 32123997839) (lf 8878302755313694) (lf 32123997839) (lf 32123997839)) (node (lf 28105347729) (lf 28356672524) (lf 28105347729) (lf 28105347729)) (node (lf 32409246441) (lf 12251946837012) (lf 32409246441) (lf 32409246441))) (node (node (lf 39660179) (lf 62998128) (lf 39660179) (lf 39660179)) (node (lf 10915272581735446) (lf 28498241576) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 6237280849675981850) (lf 16386969361516) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66975475) (lf 8177090014781476) (lf 66975475) (lf 66975475))) (node (node (lf 5155429569463331854) (lf 8458287431325712) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 11197297449266222) (lf 8457054507267118) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 62247653) (lf 16785839548424) (lf 62247653) (lf 62247653)) (node (lf 206095) (lf 15965762911274) (lf 206095) (lf 206095)))) (node (node (node (lf 10228231) (lf 218459) (lf 10228231) (lf 10228231)) (node (lf 6556273527833738) (lf 14179586563100) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 29717011085) (lf 8458432386473032) (lf 29717011085) (lf 29717011085)) (node (lf 8882986311862444) (lf 11289069373454) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 14041896524420) (lf 26220194844) (lf 14041896524420) (lf 14041896524420)) (node (lf 123561) (lf 25005945886) (lf 123561) (lf 123561)) (node (lf 6128983214411523140) (lf 14522665423892) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65922739) (lf 19897809940) (lf 65922739) (lf 65922739))) (node (node (lf 28628560531) (lf 14038120544272) (lf 28628560531) (lf 28628560531)) (node (lf 92825) (lf 8878442073316396) (lf 92825) (lf 92825)) (node (lf 113245) (lf 7328125834763272) (lf 113245) (lf 113245)) (node (lf 34023009005) (lf 8315216432485414) (lf 34023009005) (lf 34023009005))) (node (node (lf 85667) (lf 12389920552984) (lf 85667) (lf 85667)) (node (lf 28642216581) (lf 33868544046) (lf 28642216581) (lf 28642216581)) (node (lf 61198023) (lf 8313701114325004) (lf 61198023) (lf 61198023)) (node (lf 199973) (lf 13492926052402) (lf 199973) (lf 199973)))) (node (node (node (lf 4758336132710927364) (lf 209261) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 10562741395015692) (lf 14043757704220) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 6020685853485732878) (lf 32266313806) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409245359) (lf 12251159356430) (lf 32409245359) (lf 32409245359))) (node (node (lf 27824823947) (lf 45172268) (lf 27824823947) (lf 27824823947)) (node (lf 8527424343074466) (lf 17338547105822) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 6165082517612825622) (lf 29975148586) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32943483573) (lf 11429478419492) (lf 32943483573) (lf 32943483573))) (node (node (lf 41759383) (lf 22586347536) (lf 41759383) (lf 41759383)) (node (lf 33603544234) (lf 8458016311513132) (lf 33603544234) (lf 33603544234)) (node (lf 52837) (lf 8385306272746504) (lf 52837) (lf 52837)) (node (lf 17557085609182) (lf 14315952307238) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 8034428933981316) (lf 23125317656) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 14112034373) (lf 8458017385254964) (lf 14112034373) (lf 14112034373)) (node (lf 6489412817325690920) (lf 11426239368204) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 216365) (lf 27938290748) (lf 216365) (lf 216365)))))) (node (node (node (node (node (lf 9733) (lf 214325) (lf 33586236) (lf 9733)) (node (lf 5299825134215644166) (lf 25004373016) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 14112033289) (lf 28501387316) (lf 14112033289) (lf 14112033289)) (node (lf 8460291869348008) (lf 6274519346467852) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 27015844487) (lf 209263) (lf 27015844487) (lf 27015844487)) (node (lf 31855040165) (lf 17479744648220) (lf 31855040165) (lf 31855040165)) (node (lf 8389164252632262) (lf 32267886676) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288819887) (lf 16236883769358) (lf 34288819887) (lf 34288819887))) (node (node (lf 6132957785691270) (lf 45696558) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8201201189) (lf 6556272961281064) (lf 8201201189) (lf 8201201189)) (node (lf 111255) (lf 15971283161130) (lf 111255) (lf 111255)) (node (lf 8883330578753716) (lf 8174478674646052) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 48053911) (lf 6556132301101072) (lf 48053911) (lf 48053911)) (node (lf 8202775085) (lf 8880641096588332) (lf 8202775085) (lf 8202775085)) (node (lf 6381115388755739682) (lf 8596687384761352) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17347443321) (lf 8176265649489958) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 99979) (lf 197951) (lf 16799258171452) (lf 99979)) (node (lf 22726658697) (lf 12528165338140) (lf 22726658697) (lf 22726658697)) (node (lf 7614145052117128) (lf 27696602166) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772907) (lf 13487825778700) (lf 62772907) (lf 62772907))) (node (node (lf 53287563) (lf 221561) (lf 53287563) (lf 53287563)) (node (lf 14910508559) (lf 17349552955420) (lf 14910508559) (lf 14910508559)) (node (lf 6056784125626454032) (lf 15352396292104) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 17343766125) (lf 11427313110036) (lf 17343766125) (lf 17343766125))) (node (node (lf 19499129481) (lf 48842298) (lf 19499129481) (lf 19499129481)) (node (lf 32930883237) (lf 8949360036965416) (lf 32930883237) (lf 32930883237)) (node (lf 31765017) (lf 55377980) (lf 31765017) (lf 31765017)) (node (lf 13237654830239832) (lf 16239836559396) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 49100435) (lf 24465402896) (lf 49100435) (lf 49100435)) (node (lf 8471211567) (lf 12392891181102) (lf 8471211567) (lf 8471211567)) (node (lf 117349) (lf 7331836686534664) (lf 117349) (lf 117349)) (node (lf 200969) (lf 12254917452842) (lf 200969) (lf 200969)))) (node (node (node (lf 43324037) (lf 203089) (lf 16245747406928) (lf 43324037)) (node (lf 87595) (lf 22580056092) (lf 87595) (lf 87595)) (node (lf 14651005453) (lf 8881055292500026) (lf 14651005453) (lf 14651005453)) (node (lf 34019333837) (lf 14312475238412) (lf 34019333837) (lf 34019333837))) (node (node (lf 4830535840238408708) (lf 221567) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 89769) (lf 23395327006) (lf 89769) (lf 89769)) (node (lf 16520780028048) (lf 29967319052) (lf 16520780028048) (lf 16520780028048)) (node (lf 63299281) (lf 12251964662804) (lf 63299281) (lf 63299281))) (node (node (lf 76309) (lf 66684542) (lf 76309) (lf 76309)) (node (lf 64843443) (lf 34135407656) (lf 64843443) (lf 64843443)) (node (lf 113307) (lf 32807649396) (lf 113307) (lf 113307)) (node (lf 8954181570909370) (lf 15964963917860) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 15277104901262) (lf 8458837187143696) (lf 15277104901262) (lf 15277104901262)) (node (lf 104131) (lf 14042158635054) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 8313288797461516) (lf 62245573) (lf 62245573)) (node (lf 206101) (lf 13491868043306) (lf 206101) (lf 206101)))) (node (node (node (lf 43851399) (lf 200035) (lf 43851399) (lf 43851399)) (node (lf 88621) (lf 12531118139420) (lf 88621) (lf 88621)) (node (lf 31867640461) (lf 34143796296) (lf 31867640461) (lf 31867640461)) (node (lf 122479) (lf 11289086674958) (lf 122479) (lf 122479))) (node (node (lf 10615537167) (lf 12392097146920) (lf 10615537167) (lf 10615537167)) (node (lf 7933291059) (lf 8458014432464926) (lf 7933291059) (lf 7933291059)) (node (lf 7755433910044820) (lf 16247770109988) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16808995413) (lf 16237694343188) (lf 16808995413) (lf 16808995413))) (node (node (lf 12389946041476) (lf 6132957760207888) (lf 12389946041476) (lf 12389946041476)) (node (lf 8471737899) (lf 6556823253969964) (lf 8471737899) (lf 8471737899)) (node (lf 32815645) (lf 11288263542792) (lf 32815645) (lf 32815645)) (node (lf 34022742236) (lf 8175028698899494) (lf 34022742236) (lf 34022742236))) (node (node (lf 5262036981152760836) (lf 5921852599843864) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8036632260609156) (lf 17340694589486) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64868007) (lf 6274107029604364) (lf 64868007) (lf 64868007)) (node (lf 197927) (lf 13492926053426) (lf 197927) (lf 197927))))) (node (node (node (node (lf 4650039322884967428) (lf 213303) (lf 16381571008572) (lf 4650039322884967428)) (node (lf 6415535501558918) (lf 26883428376) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 31327621831) (lf 33870116916) (lf 31327621831) (lf 31327621831)) (node (lf 120427) (lf 7330050516997132) (lf 120427) (lf 120427))) (node (node (lf 7047339141565572) (lf 218023) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 62216845) (lf 53516316) (lf 62216845) (lf 62216845)) (node (lf 8389164117101710) (lf 16521160089684) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288291535) (lf 16786641681422) (lf 34288291535) (lf 34288291535))) (node (node (lf 7259959083209862) (lf 12806024623156) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 15717393957) (lf 7471066642406440) (lf 15717393957) (lf 15717393957)) (node (lf 114375) (lf 16385210637354) (lf 114375) (lf 114375)) (node (lf 33354359) (lf 11704356328484) (lf 33354359) (lf 33354359))) (node (node (lf 9857674860046344) (lf 6415532250651664) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16793237037) (lf 45150252) (lf 16793237037) (lf 16793237037)) (node (lf 117443) (lf 8175024672367624) (lf 117443) (lf 117443)) (node (lf 26405626247288) (lf 15965232353318) (lf 26405626247288) (lf 26405626247288)))) (node (node (node (lf 68101) (lf 222127) (lf 32782739516) (lf 68101)) (node (lf 44387977) (lf 41434140) (lf 44387977) (lf 44387977)) (node (lf 8177645701662856) (lf 47771702) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16805844525) (lf 16374054811660) (lf 16805844525) (lf 16805844525))) (node (node (lf 44906123) (lf 212349) (lf 44906123) (lf 44906123)) (node (lf 62742187) (lf 22590017566) (lf 62742187) (lf 62742187)) (node (lf 28105874121) (lf 14519710525452) (lf 28105874121) (lf 28105874121)) (node (lf 17343766097) (lf 11427330935828) (lf 17343766097) (lf 17343766097))) (node (node (lf 38083209) (lf 25007288378) (lf 38083209) (lf 38083209)) (node (lf 64318101) (lf 8949634914874408) (lf 64318101) (lf 64318101)) (node (lf 48733) (lf 31733897278) (lf 48733) (lf 48733)) (node (lf 33356411) (lf 13491047005220) (lf 33356411) (lf 33356411))) (node (node (lf 7612941) (lf 25002275856) (lf 7612941) (lf 7612941)) (node (lf 17062196783) (lf 7471617203530798) (lf 17062196783) (lf 17062196783)) (node (lf 27576869) (lf 8388192490790920) (lf 27576869) (lf 27576869)) (node (lf 198925) (lf 15965762910250) (lf 198925) (lf 198925)))) (node (node (node (lf 51714693) (lf 214357) (lf 16386944457836) (lf 51714693)) (node (lf 5372023466279846922) (lf 12530044393500) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 28105348749) (lf 34140126266) (lf 28105348749) (lf 28105348749)) (node (lf 34020383437) (lf 16236620601356) (lf 34020383437) (lf 34020383437))) (node (node (lf 27552717445) (lf 12391421077520) (lf 27552717445) (lf 27552717445)) (node (lf 88745) (lf 6415946446563358) (lf 88745) (lf 88745)) (node (lf 58963) (lf 15347297571854) (lf 58963) (lf 58963)) (node (lf 16593399697616) (lf 16237689075732) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 11416121877) (lf 7188076613873680) (lf 11416121877) (lf 11416121877)) (node (lf 93877) (lf 17339889283112) (lf 93877) (lf 93877)) (node (lf 108235) (lf 6905775927597064) (lf 108235) (lf 108235)) (node (lf 17346910781) (lf 16377280781348) (lf 17346910781) (lf 17346910781))) (node (node (lf 7614993) (lf 33860679696) (lf 7614993) (lf 7614993)) (node (lf 5840189336935760900) (lf 8880641365023790) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60132005) (lf 5850795049756684) (lf 60132005) (lf 60132005)) (node (lf 218397) (lf 15965769224234) (lf 218397) (lf 218397)))) (node (node (node (lf 70153) (lf 201065) (lf 70153) (lf 70153)) (node (lf 8199099917) (lf 17341499861020) (lf 8199099917) (lf 8199099917)) (node (lf 8318658068976780) (lf 8458432923343948) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17075330607) (lf 11701385712654) (lf 17075330607) (lf 17075330607))) (node (node (lf 21378702987) (lf 51204136) (lf 21378702987) (lf 21378702987)) (node (lf 5516420955041973266) (lf 28495620126) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 45651) (lf 14522670142502) (lf 45651) (lf 45651)) (node (lf 6705727369736931380) (lf 11429460593700) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 14592727393412) (lf 8455126335372304) (lf 14592727393412) (lf 14592727393412)) (node (lf 5660817894048293930) (lf 12530061700140) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 33880910028) (lf 8314800089090056) (lf 33880910028) (lf 33880910028)) (node (lf 17347436095) (lf 13491315439654) (lf 17347436095) (lf 17347436095))) (node (node (lf 5263726381305709572) (lf 8455127409114136) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 54366919) (lf 24474840116) (lf 54366919) (lf 54366919)) (node (lf 16270021223) (lf 8174063136557068) (lf 16270021223) (lf 16270021223)) (node (lf 208167) (lf 23924341810) (lf 208167) (lf 208167))))) (node (node (node (node (lf 83589) (lf 210235) (lf 16383181627452) (lf 83589)) (node (lf 8104935922943110) (lf 32252157976) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 28104297097) (lf 8954172010985524) (lf 28104297097) (lf 28104297097)) (node (lf 32298539) (lf 8596687921632268) (lf 32298539) (lf 32298539))) (node (node (lf 7048439728771716) (lf 207221) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8468059687) (lf 17482429013020) (lf 8468059687) (lf 8468059687)) (node (lf 10892384785) (lf 34154282096) (lf 10892384785) (lf 10892384785)) (node (lf 8953355324476622) (lf 11289874679828) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 10876100109) (lf 51210292) (lf 10876100109) (lf 10876100109)) (node (lf 15719492117) (lf 6415947788740648) (lf 15719492117) (lf 15719492117)) (node (lf 102039) (lf 58489916) (lf 102039) (lf 102039)) (node (lf 66973415) (lf 8175028430464036) (lf 66973415) (lf 66973415))) (node (node (lf 14863981684872) (lf 23391656976) (lf 14863981684872) (lf 14863981684872)) (node (lf 16793233949) (lf 8882977558814764) (lf 16793233949) (lf 16793233949)) (node (lf 118467) (lf 15961199507464) (lf 118467) (lf 118467)) (node (lf 201987) (lf 12254899627050) (lf 201987) (lf 201987)))) (node (node (node (lf 5511685) (lf 204101) (lf 31708993598) (lf 5511685)) (node (lf 44386953) (lf 11979749609500) (lf 44386953) (lf 44386953)) (node (lf 54368971) (lf 26892341306) (lf 54368971) (lf 54368971)) (node (lf 16805829165) (lf 14312462646284) (lf 16805829165) (lf 16805829165))) (node (node (lf 6047408653) (lf 219517) (lf 6047408653) (lf 6047408653)) (node (lf 23533014671) (lf 6415396690745374) (lf 23533014671) (lf 23533014671)) (node (lf 28105872017) (lf 14522663326732) (lf 28105872017) (lf 28105872017)) (node (lf 17343763025) (lf 8385582761268244) (lf 17343763025) (lf 17343763025))) (node (node (lf 14313150027912) (lf 54101582) (lf 14313150027912) (lf 14313150027912)) (node (lf 8470160935) (lf 14041353328680) (lf 8470160935) (lf 8470160935)) (node (lf 63059) (lf 58523710) (lf 63059) (lf 63059)) (node (lf 66451187) (lf 16377276038180) (lf 66451187) (lf 66451187))) (node (node (lf 5119330265992800268) (lf 8458012553416720) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062194719) (lf 8949360842271790) (lf 17062194719) (lf 17062194719)) (node (lf 30722629) (lf 8389841758244872) (lf 30722629) (lf 30722629)) (node (lf 208141) (lf 22850598954) (lf 208141) (lf 208141)))) (node (node (node (lf 6907426824589445) (lf 214359) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 25144153739) (lf 12392873352220) (lf 25144153739) (lf 25144153739)) (node (lf 31864494789) (lf 27432884296) (lf 31864494789) (lf 31864494789)) (node (lf 34019330733) (lf 5992632319232014) (lf 34019330733) (lf 34019330733))) (node (node (lf 7189451020506244) (lf 39880216) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 123565) (lf 24469072926) (lf 123565) (lf 123565)) (node (lf 108179) (lf 16247764342798) (lf 108179) (lf 108179)) (node (lf 65923827) (lf 15962810121236) (lf 65923827) (lf 65923827))) (node (node (lf 4973805503337735172) (lf 12388846811152) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 93849) (lf 7259960945171500) (lf 93849) (lf 93849)) (node (lf 104091) (lf 9639013914632) (lf 104091) (lf 104091)) (node (lf 6849983639568037948) (lf 11704607462438) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 22051) (lf 17336668057616) (lf 22051) (lf 22051)) (node (lf 30791799493) (lf 14591914453038) (lf 30791799493) (lf 30791799493)) (node (lf 29150759) (lf 10189289302028) (lf 29150759) (lf 29150759)) (node (lf 217375) (lf 16378086087722) (lf 217375) (lf 217375)))) (node (node (node (lf 9808650761) (lf 199021) (lf 9808650761) (lf 9808650761)) (node (lf 14645746213) (lf 16517131430940) (lf 14645746213) (lf 14645746213)) (node (lf 14919441995) (lf 33876408396) (lf 14919441995) (lf 14919441995)) (node (lf 6597218146260130862) (lf 12251142054926) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 23529857679) (lf 12804950881324) (lf 23529857679) (lf 23529857679)) (node (lf 25146779283) (lf 34132786206) (lf 25146779283) (lf 25146779283)) (node (lf 42567) (lf 16385209588774) (lf 42567) (lf 42567)) (node (lf 34021427925) (lf 8174203796737060) (lf 34021427925) (lf 34021427925))) (node (node (lf 14430743) (lf 7048438636105744) (lf 14430743) (lf 14430743)) (node (lf 25145726619) (lf 8457054238831660) (lf 25145726619) (lf 25145726619)) (node (lf 114383) (lf 11425702497288) (lf 114383) (lf 114383)) (node (lf 6886012573489609790) (lf 16377544472614) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 6345029317903492) (lf 8455814603886616) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 54365831) (lf 25011713076) (lf 54365831) (lf 54365831)) (node (lf 15194165801) (lf 11288818239500) (lf 15194165801) (lf 15194165801)) (node (lf 204075) (lf 15966842966066) (lf 204075) (lf 204075))))) (node (node (node (node (lf 83591) (lf 198973) (lf 16386402865212) (lf 83591)) (node (lf 14103629321) (lf 11566088993820) (lf 14103629321) (lf 14103629321)) (node (lf 29180138121) (lf 8949636793922614) (lf 29180138121) (lf 29180138121)) (node (lf 62248651) (lf 7330600272815116) (lf 62248651) (lf 62248651))) (node (node (lf 11279883) (lf 214393) (lf 11279883) (lf 11279883)) (node (lf 14914706987) (lf 61468) (lf 14914706987) (lf 14914706987)) (node (lf 15187876425) (lf 17349552959600) (lf 15187876425) (lf 15187876425)) (node (lf 8953355323415726) (lf 8385170444404756) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 4463113) (lf 13425310200886) (lf 4463113) (lf 4463113)) (node (lf 47539877) (lf 12392085874728) (lf 47539877) (lf 47539877)) (node (lf 31765077) (lf 31999188028) (lf 31765077) (lf 31765077)) (node (lf 17345866345) (lf 22027991076) (lf 17345866345) (lf 17345866345))) (node (node (lf 15482395) (lf 7260369503938576) (lf 15482395) (lf 15482395)) (node (lf 11126790997698588) (lf 6556686083450926) (lf 11126790997698588) (lf 11126790997698588)) (node (lf 120483) (lf 18287196168) (lf 120483) (lf 120483)) (node (lf 207763) (lf 8175029235770410) (lf 207763) (lf 207763)))) (node (node (node (lf 18098693) (lf 211277) (lf 14319991431236) (lf 18098693)) (node (lf 86665) (lf 13766462820380) (lf 86665) (lf 86665)) (node (lf 8247326714725514) (lf 27429214266) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6561611424266754092) (lf 18824068108) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 4829408839209325572) (lf 213375) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 16378768215182) (lf 8948671500015646) (lf 16378768215182) (lf 16378768215182)) (node (lf 32401365649) (lf 29967285260) (lf 32401365649) (lf 32401365649)) (node (lf 32409246417) (lf 12251947361300) (lf 32409246417) (lf 32409246417))) (node (node (lf 40708755) (lf 63014512) (lf 40708755) (lf 40708755)) (node (lf 10915271640894486) (lf 14591109146664) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 114397) (lf 16799286225004) (lf 114397) (lf 114397)) (node (lf 66975467) (lf 8317827504185380) (lf 66975467) (lf 66975467))) (node (node (lf 21381328527) (lf 8950868644239376) (lf 21381328527) (lf 21381328527)) (node (lf 99907) (lf 8879266975478830) (lf 99907) (lf 99907)) (node (lf 64344805) (lf 5217064030575628) (lf 64344805) (lf 64344805)) (node (lf 208143) (lf 16240641866794) (lf 208143) (lf 208143)))) (node (node (node (lf 10231303) (lf 221531) (lf 10231303) (lf 10231303)) (node (lf 8245948290520738) (lf 45636636) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 31864494733) (lf 28506630216) (lf 31864494733) (lf 31864494733)) (node (lf 8460567284127916) (lf 6907426000357390) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 73231) (lf 83484) (lf 73231) (lf 73231)) (node (lf 63263377) (lf 8457052359783454) (lf 63263377) (lf 63263377)) (node (lf 6128983214411523092) (lf 14522669618212) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 125557) (lf 13488915253268) (lf 125557) (lf 125557))) (node (node (lf 28635900563) (lf 37763088) (lf 28635900563) (lf 28635900563)) (node (lf 86681) (lf 8948810818018348) (lf 86681) (lf 86681)) (node (lf 32815701) (lf 5991532002289672) (lf 32815701) (lf 32815701)) (node (lf 34021432029) (lf 11704624763942) (lf 34021432029) (lf 34021432029))) (node (node (lf 87715) (lf 12802238986264) (lf 87715) (lf 87715)) (node (lf 30791797381) (lf 34136980526) (lf 30791797381) (lf 30791797381)) (node (lf 61197991) (lf 8595176093132812) (lf 61197991) (lf 61197991)) (node (lf 202021) (lf 15966836652082) (lf 202021) (lf 202021)))) (node (node (node (lf 4758337232222555140) (lf 197999) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 45438629) (lf 14593515615260) (lf 45438629) (lf 45438629)) (node (lf 6020685853485730830) (lf 54063182) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288819943) (lf 19075201038) (lf 34288819943) (lf 34288819943))) (node (node (lf 23529856647) (lf 51206188) (lf 23529856647) (lf 23529856647)) (node (lf 8527149196461202) (lf 23129511976) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 111315) (lf 28364536874) (lf 111315) (lf 111315)) (node (lf 17350255036628) (lf 6274522567693348) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 40185479) (lf 8455813530144784) (lf 40185479) (lf 40185479)) (node (lf 33603544218) (lf 13767012290604) (lf 33603544218) (lf 33603544218)) (node (lf 54885) (lf 11700580406280) (lf 54885) (lf 54885)) (node (lf 34291182814) (lf 15965226040358) (lf 34291182814) (lf 34291182814))) (node (node (lf 8034429470852228) (lf 7048852026711064) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 9816541705) (lf 13768086032436) (lf 9816541705) (lf 9816541705)) (node (lf 31333388969) (lf 7329775639088140) (lf 31333388969) (lf 31333388969)) (node (lf 197939) (lf 31165807676) (lf 197939) (lf 197939)))))) (node (node (node (node (node (lf 5639) (lf 219445) (lf 14319978842172) (lf 5639)) (node (lf 5299825683971458054) (lf 8457051554477080) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14114132489) (lf 8458842018981940) (lf 14114132489) (lf 14114132489)) (node (lf 16042568028328) (lf 11701117277196) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 27017945737) (lf 211313) (lf 27017945737) (lf 27017945737)) (node (lf 31855040141) (lf 52465692) (lf 31855040141) (lf 31855040141)) (node (lf 7825252091006094) (lf 55636052) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32409231023) (lf 16374323247118) (lf 32409231023) (lf 32409231023))) (node (node (lf 7259957204161670) (lf 51207214) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8201201173) (lf 7048854174194728) (lf 8201201173) (lf 8201201173)) (node (lf 108231) (lf 16246161070122) (lf 108231) (lf 108231)) (node (lf 17350251358388) (lf 8315216164049956) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 48049799) (lf 7048713514014736) (lf 48049799) (lf 48049799)) (node (lf 8202775069) (lf 8951009841290284) (lf 8202775069) (lf 8202775069)) (node (lf 118501) (lf 11700598232072) (lf 118501) (lf 118501)) (node (lf 17347443313) (lf 8177090283216934) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 83603) (lf 201023) (lf 31708993596) (lf 83603)) (node (lf 86695) (lf 13765120637980) (lf 86695) (lf 86695)) (node (lf 8177095005538440) (lf 28501911606) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65918635) (lf 14312462645260) (lf 65918635) (lf 65918635))) (node (node (lf 40705675) (lf 199555) (lf 40705675) (lf 40705675)) (node (lf 14914706959) (lf 17486992433180) (lf 14914706959) (lf 14914706959)) (node (lf 11829656495364112) (lf 16247762769928) (lf 11829656495364112) (lf 11829656495364112)) (node (lf 15195757137) (lf 6907564244618260) (lf 15195757137) (lf 15195757137))) (node (node (lf 38084237) (lf 51213370) (lf 38084237) (lf 38084237)) (node (lf 32930883221) (lf 7190416297325608) (lf 32930883221) (lf 32930883221)) (node (lf 56994505) (lf 58523708) (lf 56994505) (lf 56994505)) (node (lf 13238136269754456) (lf 16377276037156) (lf 13238136269754456) (lf 13238136269754456))) (node (node (lf 49100427) (lf 8949356815739920) (lf 49100427) (lf 49100427)) (node (lf 8471211551) (lf 6556823522405422) (lf 8471211551) (lf 8471211551)) (node (lf 28627557) (lf 8598474091169800) (lf 28627557) (lf 28627557)) (node (lf 201993) (lf 22833297450) (lf 201993) (lf 201993)))) (node (node (node (lf 51712645) (lf 209233) (lf 16795503224912) (lf 51712645)) (node (lf 7931189803) (lf 17339889242140) (lf 7931189803) (lf 7931189803)) (node (lf 14649952781) (lf 32261070906) (lf 14649952781) (lf 14649952781)) (node (lf 34019333805) (lf 8319473550413836) (lf 34019333805) (lf 34019333805))) (node (node (lf 4830535840239196676) (lf 205185) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 89745) (lf 8456227726056478) (lf 89745) (lf 89745)) (node (lf 16520780026000) (lf 15346492262414) (lf 16520780026000) (lf 16520780026000)) (node (lf 63298281) (lf 19880507412) (lf 63298281) (lf 63298281))) (node (node (lf 11416119827) (lf 10464695169040) (lf 11416119827) (lf 11416119827)) (node (lf 48058007) (lf 16515254509608) (lf 48058007) (lf 48058007)) (node (lf 114379) (lf 5779876012365832) (lf 114379) (lf 114379)) (node (lf 129661) (lf 8390120394250276) (lf 129661) (lf 129661))) (node (node (lf 8141337) (lf 14587887921168) (lf 8141337) (lf 8141337)) (node (lf 13578310213) (lf 8950872670771246) (lf 13578310213) (lf 13578310213)) (node (lf 62245541) (lf 8594763776269324) (lf 62245541) (lf 62245541)) (node (lf 211225) (lf 8317828309491754) (lf 211225) (lf 211225)))) (node (node (node (lf 43855495) (lf 207203) (lf 43855495) (lf 43855495)) (node (lf 8199099941) (lf 14042952394780) (lf 8199099941) (lf 8199099941)) (node (lf 8318658068976836) (lf 16519549476936) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 15195756111) (lf 11426507803662) (lf 15195756111) (lf 15195756111))) (node (node (lf 4865508142411944966) (lf 12529536101416) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 15449483827) (lf 13765133242398) (lf 15449483827) (lf 15449483827)) (node (lf 8600134121530516) (lf 16385209064484) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 16808995381) (lf 16787450161172) (lf 16808995381) (lf 16808995381))) (node (node (lf 14588969297028) (lf 6344063994313744) (lf 14588969297028) (lf 14588969297028)) (node (lf 8202774059) (lf 7190141956287532) (lf 8202774059) (lf 8202774059)) (node (lf 58043085) (lf 11288264067080) (lf 58043085) (lf 58043085)) (node (lf 17419646130396) (lf 8315766188303398) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 5263726381306497570) (lf 6132958833949720) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8036632797480068) (lf 8954171205679150) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60657319) (lf 11288800413708) (lf 60657319) (lf 60657319)) (node (lf 200999) (lf 14317562919986) (lf 200999) (lf 200999))))) (node (node (node (node (lf 69253) (lf 214327) (lf 26340263996) (lf 69253)) (node (lf 8104935923207842) (lf 27420301336) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 28104298121) (lf 34138553396) (lf 28104298121) (lf 28104298121)) (node (lf 29153899) (lf 8174475453420556) (lf 29153899) (lf 29153899))) (node (node (lf 7048438653193348) (lf 210291) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31855037069) (lf 16520084232220) (lf 31855037069) (lf 31855037069)) (node (lf 107089) (lf 8882982927523924) (lf 107089) (lf 107089)) (node (lf 34288291503) (lf 15962011127822) (lf 34288291503) (lf 34288291503))) (node (node (lf 74257) (lf 13425309676596) (lf 74257) (lf 74257)) (node (lf 15717393941) (lf 23397948456) (lf 15717393941) (lf 15717393941)) (node (lf 126687) (lf 16795916888106) (lf 126687) (lf 126687)) (node (lf 31780407) (lf 12254094320676) (lf 31780407) (lf 31780407))) (node (node (lf 40185481) (lf 6556269740055568) (lf 40185481) (lf 40185481)) (node (lf 16793237021) (lf 33868019756) (lf 16793237021) (lf 16793237021)) (node (lf 117411) (lf 18269894664) (lf 117411) (lf 117411)) (node (lf 199555) (lf 16240110262310) (lf 199555) (lf 199555)))) (node (node (node (lf 3412485) (lf 198981) (lf 15969252575294) (lf 3412485)) (node (lf 61166247) (lf 16513910193180) (lf 61166247) (lf 61166247)) (node (lf 104011) (lf 33870641206) (lf 104011) (lf 104011)) (node (lf 16806894157) (lf 16786373244940) (lf 16806894157) (lf 16806894157))) (node (node (lf 53302923) (lf 213919) (lf 53302923) (lf 53302923)) (node (lf 45960847) (lf 8455815409192990) (lf 45960847) (lf 45960847)) (node (lf 32401366733) (lf 15344344246284) (lf 32401366733) (lf 32401366733)) (node (lf 17343765097) (lf 6274520420209684) (lf 17343765097) (lf 17343765097))) (node (node (lf 28089588361) (lf 26221277242) (lf 28089588361) (lf 28089588361)) (node (lf 32930876053) (lf 7261747114709032) (lf 32930876053) (lf 32930876053)) (node (lf 63069) (lf 32002333758) (lf 63069) (lf 63069)) (node (lf 32831035) (lf 14315683871780) (lf 32831035) (lf 32831035))) (node (node (lf 16005653) (lf 7191375148781584) (lf 16005653) (lf 16005653)) (node (lf 17062196767) (lf 24473267246) (lf 17062196767) (lf 17062196767)) (node (lf 30726757) (lf 8599298724896776) (lf 30726757) (lf 30726757)) (node (lf 199949) (lf 16240641865770) (lf 199949) (lf 199949)))) (node (node (node (lf 43330181) (lf 218453) (lf 16799261321324) (lf 43330181)) (node (lf 5372024290913567754) (lf 12804923349020) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31863445189) (lf 16517670428730) (lf 31863445189) (lf 31863445189)) (node (lf 34020383405) (lf 5780426573490190) (lf 34020383405) (lf 34020383405))) (node (node (lf 27560059533) (lf 51191824) (lf 27560059533) (lf 27560059533)) (node (lf 45437585) (lf 24200636446) (lf 45437585) (lf 45437585)) (node (lf 109267) (lf 28357195790) (lf 109267) (lf 109267)) (node (lf 124531) (lf 16375128553492) (lf 124531) (lf 124531))) (node (node (lf 11422413333) (lf 20438855696) (lf 11422413333) (lf 11422413333)) (node (lf 48065193) (lf 6345167264046124) (lf 48065193) (lf 48065193)) (node (lf 128723) (lf 7327988395808776) (lf 128723) (lf 128723)) (node (lf 16807942717) (lf 16789597644836) (lf 16807942717) (lf 16807942717))) (node (node (lf 83491) (lf 34129116176) (lf 83491) (lf 83491)) (node (lf 28642218693) (lf 8951010109725742) (lf 28642218693) (lf 28642218693)) (node (lf 118375) (lf 5991532539160588) (lf 118375) (lf 118375)) (node (lf 220445) (lf 8390121199556650) (lf 220445) (lf 220445)))) (node (node (node (lf 9808646663) (lf 202089) (lf 9808646663) (lf 9808646663)) (node (lf 14645746219) (lf 12806265531420) (lf 14645746219) (lf 14645746219)) (node (lf 8318657665534092) (lf 28507678796) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 15195741743) (lf 8315213211259918) (lf 15195741743) (lf 15195741743))) (node (node (lf 27821153931) (lf 11980317154348) (lf 27821153931) (lf 27821153931)) (node (lf 25146780339) (lf 32253730846) (lf 25146780339) (lf 25146780339)) (node (lf 48729) (lf 29974100006) (lf 48729) (lf 48729)) (node (lf 6705727163172169780) (lf 11429461117988) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 14592728181380) (lf 8947707548285968) (lf 14592728181380) (lf 14592728181380)) (node (lf 5660817894048293914) (lf 8949360573836332) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 48719) (lf 8385168833792008) (lf 48719) (lf 48719)) (node (lf 6886012574028586078) (lf 14315952306214) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 30783394469) (lf 6133646028722200) (lf 30783394469) (lf 30783394469)) (node (lf 60658375) (lf 8456780434664500) (lf 60658375) (lf 60658375)) (node (lf 16270021221) (lf 8314800625960972) (lf 16270021221) (lf 16270021221)) (node (lf 197931) (lf 8177091893829682) (lf 197931) (lf 197931))))) (node (node (node (node (lf 99973) (lf 212283) (lf 16795500060732) (lf 99973)) (node (lf 86569) (lf 39907352) (lf 86569) (lf 86569)) (node (lf 31329718981) (lf 25012237366) (lf 31329718981) (lf 31329718981)) (node (lf 28087851) (lf 11701135102988) (lf 28087851) (lf 28087851))) (node (node (lf 71179) (lf 203659) (lf 71179) (lf 71179)) (node (lf 6319525391) (lf 55617564) (lf 6319525391) (lf 6319525391)) (node (lf 15187877449) (lf 66123896) (lf 15187877449) (lf 15187877449)) (node (lf 8953355324476590) (lf 7329639273875476) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 4464137) (lf 16516876394548) (lf 4464137) (lf 4464137)) (node (lf 15717386773) (lf 7049266491058216) (lf 15717386773) (lf 15717386773)) (node (lf 126615) (lf 31193878588) (lf 126615) (lf 126615)) (node (lf 66973367) (lf 8315765919867940) (lf 66973367) (lf 66973367))) (node (node (lf 79387) (lf 8456225847008272) (lf 79387) (lf 79387)) (node (lf 16793229853) (lf 8953346303516716) (lf 16793229853) (lf 16793229853)) (node (lf 118435) (lf 16236078462984) (lf 118435) (lf 118435)) (node (lf 203659) (lf 12254900151338) (lf 203659) (lf 203659)))) (node (node (node (lf 9705989) (lf 206149) (lf 31977430078) (lf 9705989)) (node (lf 61166245) (lf 12392068042780) (lf 61166245) (lf 61166245)) (node (lf 53843595) (lf 8458018190561338) (lf 53843595) (lf 53843595)) (node (lf 6561611630829422668) (lf 15961736379404) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 10342375949) (lf 221565) (lf 10342375949) (lf 10342375949)) (node (lf 32123999911) (lf 6556134180149278) (lf 32123999911) (lf 32123999911)) (node (lf 32401366673) (lf 28356671500) (lf 32401366673) (lf 32401366673)) (node (lf 12956660217204816) (lf 8596688995374100) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 75283) (lf 55658068) (lf 75283) (lf 75283)) (node (lf 10911423350197270) (lf 27692932136) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 63051) (lf 29985144912) (lf 63051) (lf 63051)) (node (lf 66451179) (lf 22045293604) (lf 66451179) (lf 66451179))) (node (node (lf 81439) (lf 7262018771392528) (lf 81439) (lf 81439)) (node (lf 17062190623) (lf 7260785847333934) (lf 17062190623) (lf 17062190623)) (node (lf 30722597) (lf 8601222870259720) (lf 30722597) (lf 30722597)) (node (lf 197903) (lf 13491852311594) (lf 197903) (lf 197903)))) (node (node (node (lf 69127) (lf 210267) (lf 69127) (lf 69127)) (node (lf 31590275755) (lf 12530312829980) (lf 31590275755) (lf 31590275755)) (node (lf 28105345677) (lf 8458294947518536) (lf 28105345677) (lf 28105345677)) (node (lf 34019318445) (lf 6274107298039822) (lf 34019318445) (lf 34019318445))) (node (node (lf 14041896524426) (lf 51195928) (lf 14041896524426) (lf 14041896524426)) (node (lf 63265425) (lf 8878989950086174) (lf 63265425) (lf 63265425)) (node (lf 109141) (lf 16385203297294) (lf 109141) (lf 109141)) (node (lf 64349875) (lf 16375128554516) (lf 64349875) (lf 64349875))) (node (node (lf 4974933053048890372) (lf 12526286288912) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 48059033) (lf 23398997036) (lf 48059033) (lf 48059033)) (node (lf 128667) (lf 5780013451320328) (lf 128667) (lf 128667)) (node (lf 6849877879488034876) (lf 6907841538446374) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 26147) (lf 8954167179147280) (lf 26147) (lf 26147)) (node (lf 28641168005) (lf 32257925166) (lf 28641168005) (lf 28641168005)) (node (lf 62771943) (lf 6906326220285964) (lf 62771943) (lf 62771943)) (node (lf 218399) (lf 16790402951210) (lf 218399) (lf 218399)))) (node (node (node (lf 9808654857) (lf 203117) (lf 9808654857) (lf 9808654857)) (node (lf 14641547789) (lf 24459111452) (lf 14641547789) (lf 14641547789)) (node (lf 14919441935) (lf 34144844876) (lf 14919441935) (lf 14919441935)) (node (lf 34288819947) (lf 8175025477673998) (lf 34288819947) (lf 34288819947))) (node (node (lf 27824824975) (lf 13425307579436) (lf 27824824975) (lf 27824824975)) (node (lf 32664020627) (lf 16513912332318) (lf 32664020627) (lf 32664020627)) (node (lf 42519) (lf 14523744937002) (lf 42519) (lf 42519)) (node (lf 34021427893) (lf 8314941286140964) (lf 34021427893) (lf 34021427893))) (node (node (lf 14433815) (lf 7189176125509648) (lf 14433815) (lf 14433815)) (node (lf 33737762475) (lf 8949635451745324) (lf 33737762475) (lf 33737762475)) (node (lf 130783) (lf 11425703021576) (lf 130783) (lf 130783)) (node (lf 6885977045520137278) (lf 16789862905894) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 8034429471640226) (lf 6133920906631192) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8106588688450694) (lf 8879267780785204) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16267907625) (lf 5992769489751052) (lf 16267907625) (lf 16267907625)) (node (lf 207147) (lf 16791476693042) (lf 207147) (lf 207147))))) (node (node (node (node (lf 99975) (lf 203069) (lf 16798721298492) (lf 99975)) (node (lf 14103628297) (lf 11840967949340) (lf 14103628297) (lf 14103628297)) (node (lf 31327621769) (lf 26891292726) (lf 31327621769) (lf 31327621769)) (node (lf 62248619) (lf 8175025209238540) (lf 62248619) (lf 62248619))) (node (node (lf 37558923) (lf 215971) (lf 37558923) (lf 37558923)) (node (lf 14910510607) (lf 66123804) (lf 14910510607) (lf 14910510607)) (node (lf 10891858449) (lf 15343269451784) (lf 10891858449) (lf 10891858449)) (node (lf 8953285932850350) (lf 8596276678510612) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 10876099081) (lf 47793718) (lf 10876099081) (lf 10876099081)) (node (lf 47539861) (lf 6556822717099048) (lf 47539861) (lf 47539861)) (node (lf 23374361) (lf 32002333756) (lf 23374361) (lf 23374361)) (node (lf 6777925770117435480) (lf 13491047004196) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 41760403) (lf 24196966416) (lf 41760403) (lf 41760403)) (node (lf 11126790997694492) (lf 7190004785768494) (lf 11126790997694492) (lf 11126790997694492)) (node (lf 124611) (lf 14311925775368) (lf 124611) (lf 124611)) (node (lf 209815) (lf 8315766725174314) (lf 209815) (lf 209815)))) (node (node (node (lf 18106885) (lf 218445) (lf 16244136794180) (lf 18106885)) (node (lf 119465) (lf 14178781253660) (lf 119465) (lf 119465)) (node (lf 105037) (lf 27697650746) (lf 105037) (lf 105037)) (node (lf 34020383467) (lf 8176262159829004) (lf 34020383467) (lf 34020383467))) (node (node (lf 4830534739116168196) (lf 215423) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 89773) (lf 6415534129699870) (lf 89773) (lf 89773)) (node (lf 32401363601) (lf 16247763818508) (lf 32401363601) (lf 32401363601)) (node (lf 63299309) (lf 8175026282980372) (lf 63299309) (lf 63299309))) (node (node (lf 47000211) (lf 99960) (lf 47000211) (lf 47000211)) (node (lf 10915272581729302) (lf 32256352296) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 113363) (lf 31708993619) (lf 113363) (lf 113363)) (node (lf 66975419) (lf 14315696463908) (lf 66975419) (lf 66975419))) (node (node (lf 29838095510) (lf 27686640656) (lf 29838095510) (lf 29838095510)) (node (lf 35395) (lf 8949635720180782) (lf 35395) (lf 35395)) (node (lf 61196997) (lf 5780013988191244) (lf 61196997) (lf 61196997)) (node (lf 198933) (lf 16378081344554) (lf 198933) (lf 198933)))) (node (node (node (lf 37556871) (lf 207763) (lf 37556871) (lf 37556871)) (node (lf 8245123388097674) (lf 16516057685020) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31867640517) (lf 32264740936) (lf 31867640517) (lf 31867640517)) (node (lf 8882986311850156) (lf 8174063404992526) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 6316368399) (lf 99868) (lf 6316368399) (lf 6316368399)) (node (lf 123537) (lf 12803060560926) (lf 123537) (lf 123537)) (node (lf 6128982939130169364) (lf 28362962980) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 16271074901) (lf 8177087867297812) (lf 16271074901) (lf 16271074901))) (node (node (lf 28628560517) (lf 16512031143952) (lf 28628560517) (lf 28628560517)) (node (lf 24474898584) (lf 6556685815015468) (lf 24474898584) (lf 24474898584)) (node (lf 24422941) (lf 10188751906824) (lf 24422941) (lf 24422941)) (node (lf 17419646130396) (lf 12254362756134) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 91811) (lf 14039194286104) (lf 91811) (lf 91811)) (node (lf 8036632798268098) (lf 16516059815982) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64872167) (lf 10189306603532) (lf 64872167) (lf 64872167)) (node (lf 204069) (lf 16241715607602) (lf 204069) (lf 204069)))) (node (node (node (lf 4758337233296296964) (lf 201071) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 45438605) (lf 48788508) (lf 45438605) (lf 45438605)) (node (lf 6020685853350202382) (lf 34145369166) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32409243343) (lf 13488094214158) (lf 32409243343) (lf 32409243343))) (node (node (lf 27824823943) (lf 12392902453294) (lf 27824823943) (lf 27824823943)) (node (lf 8527424074368146) (lf 11842330056744) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 114393) (lf 29975149610) (lf 114393) (lf 114393)) (node (lf 17350255036596) (lf 11704338502692) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 48050839) (lf 8878025998356496) (lf 48050839) (lf 48050839)) (node (lf 33603540122) (lf 27425544236) (lf 33603540122) (lf 33603540122)) (node (lf 58981) (lf 11700580930568) (lf 58981) (lf 58981)) (node (lf 34291178718) (lf 16377544473638) (lf 34291178718) (lf 34291178718))) (node (node (lf 85543) (lf 23393754136) (lf 85543) (lf 85543)) (node (lf 14112034313) (lf 27427641396) (lf 14112034313) (lf 14112034313)) (node (lf 32407669449) (lf 8174200575511564) (lf 32407669449) (lf 32407669449)) (node (lf 202035) (lf 31703727164) (lf 202035) (lf 202035)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf89ad201b81626cf83b686b9b522eea0f66c58c86181a1b6828a1b26d28b5e6d5a1c22dd842e36ba1c63278dfd871cb763014b5f1df83e26b48fb201ba0a210b90ea4178c22331888e2d78d421e49b5e1fc8b7a30261b30f885222ee83b60f89ad286ca1c36d7a1bf1899b2586ecd7630261b32df87821818dae86c61b718183e26b48b4a2d98b6e2dc9b566d79b4a36b878286ccc8e37f4c872ee83b60f89ad20e883da0f28b4a2d98b6e2dc842e6d59b5e6d28dae1e08b463218c0583de1ae6d48bba0ed8fb20f89ad201b83a21b4a1b20f683ca2bf8b4a2d98b6e2dc842e17585da6d59b5e6d2866609c84266b0801e83d8ca230161b30f89ad21829b2586bcfb20f89ad201b83a22d6a1a60f661ab0348425869c6060ed83e26b49b264da860a1899b166d7868236ba0a5437d12e43761a30d3834a0154f5f4548f5d867cad63b1619b6d58e9e31e619745d9131864cfe63f4936d863cb3234b618b0d286f93c8cf22006618736b9b5d860cb8e32d617f44b903d85ed12e43b617726b89b26d2912b1e088c61f34ffb1df8b6a26c87993e5ca4e273489f22f889e2ac4f434538ff93cecf423e54ed32a988d9377cdde0ab8f3a44a4ec33b08a863b461732ee8c0585ac7821f34f333cca16985bcbae302616b41083621d1506b1df879a377906a4419125859c35e1d14cc730883aa04d888e33161630328421857c41a10780322c884c562bcb960ec86560fb4cc7331849943dc3b262b4f3f3cf90f5856d14e3f261570ec80a62e683f52d7cb5e1df8072223879a3758c79854cbae301614f10280ba6ad4fd33cb8fd1434cb0a3cf90d10f9cc3630e8ab10f8c3e20f9614b3f3a1474548fe13c7c4420ec855285083f22c38b123c7614300780221088b2212f613f15484b984ec272174537714a9b021498546150937584dc36604d84da1cc8492629903984cd8a63d6612f1e080a62e687c53e2c7820298b9a1f24f3b3ce8f89629d14e3f74f1f10888e300c84bd235c8e22a088d50f8c3b2145851213e9b566c99a9e6c083e26299b4a2e68f1e11983f53c7d8a66d28b9a1459b566c985126a784fa6c083e230884ca18186526b08f1e18e9b1584ac18a3dfd0f23d9d0be3d94f1f01a83661e081360ea86ce09c849e3f78f1e3d68f7e06282ae21f89ae1f358a71449a9e13e9b0204d85166d58c220ea9b261328b622238072629a12a6c586ce1278fde3c78f5a43a818a31e83663a79ac21979b5d84ac0721df86461929ac26d7836626c818a1e6a1273d8a12344b9065629c5126a780721459b562238b621df9b2613e9b020f8813630883aa13283b211983f62c58b966d78e9e31e90ea43b8f1e3cb8fde419849e1e686c21b389b26c598a66b043e304d8c220ea84ca0ec802601680a60f8809e6d29ac21df8b6222383660628f5a3d88f1e3cb8fde419849e1e686c21b389b26c59b5e448cdae17f43e711983b28479b4a448805a025809e6a79ac20f983ee181863a1959b166d79b260eb827236889b20d982ae8488f7d0f9c09e6b080966a7805a00980221df83b22c48b162d28b822e38b960f99b526d59b5e22389b21e6905e4198f1e3cb8fca4318f628499b0204d84e206283666c9612712f852615685561549b5a6ad9af23078ba202e83a62c28412368866617e9b15448c4668479b4a0ec83ea0fc8606194863a1958b4a2e39ac26c59b5e6c99b5609c89b20eb8da23a78dde448a1233c78ffa17686c66cf611f0ec80a62e683f1846c512845c096068611343b9b4f44b8fb9636cb6601d83d962dcc5205784c162bcb9636b85fe00983f9629c27e17f53776ad9b5a0548c4a12f4cc731d8fde45390e932fccbe2c48cc54dbc3aa02e852e10242172e28ebd084c21200c82154dadad26c986226b053634d893764db893a24893814d8d8a64db936a2499361629d8a662b892a62d58a725089366295377251893e24c98d94dbd36e4dd892e4d755ef38e95ed633c0b62e984095bec77e01f879a1e496fa20089b26b056fb6d788026d355ff57f8bea5be55ef3578e9264e55cf35a880e63355cb0578ab1558cb4633f8cb9555d56255595ce2f995c9558d5ee5588be255755ef2fa8bee57b4c173058b0e30460e32baa0e1843c3a60e883aa774610b05184fe068610720b881628c61033128d3165dd97665e8a3183fcc4e12f60fb3a18e822d160cb832838a216c342015484f2168a0221360f71e089c22e487cd2d4cb5238e8bf583ccc463108ab1425d15e42560ef2ba87da21a895a24360eb39ca0e712986fd838c7da24560df39f8efd836c86a2334d3b31284c534dcd3a2c88d351bdc3361c386dd1bcc6f62ab86f1835cc2231c60d316c858e0fc802212f60cf2e88c2633a60cb0c0833e0e260c73448d1608360c315d842982fcc8a82ecca62d14c8f3238caa2d160b70d1837d485c5ca19d521337c8dea48592122d160b32928e45296c9962778a5a26e60af050814a2ac60ab0ea853a1b28495829c27e17e60a30e883d1) (ReplayFast.packedGroup 6 0x6d6a0de1538eda5ae42af6c980161b083e26b48cbe0ab8e8e3ae8fba6d7912e189903e1cd4f8330f82860ef83e26b483a2149855215685566bc9b5a6ad8baa02e859232e8b162d28b8a2dd85fa6d29b52181807e10d83d61028f2f8568fb10abc2ae6d4847e3c9cb7632e8ddb2c88c050abc3e26b48b5a0e882ad36fc6fe00542af0f683d28698c850a1c04200982860ab9b2613280160f89ad2651994a13984ce13a9a9e6c09b561bb81b2205c8a62328ab117bc3e26b499466528b722d69b4a6d4889e3638cb90abc3e26b4827e6b0807600585ee178828609b805200986c20e899466529b264da8dbe6d5835e3769b5e2e18dfe3a38e721d0903e44b8fba3e083da0ab8b7226b8815376c3e26b480760e88b6e0f68fba44b903e1cc4dbf09f83e24da9ac26c98016178826e0ef8dbe0c486be113858a1669b3e6bc93765a74dbf0f89ad20e898da3ef91063e180760d782a9321c4366bc4b53149852a6bc844e10640170059b251a7c44e10940170f89ad20e880160ef8b5217d8dae6d78b6e1a785f209f9ac201d862e0f68fba44b903e6d88e968594c1362984992d4c0160ef83e26c98b526d7912209f936a1aa8c125344b536c983e26b486261a09af26cf868a1a1869e00586aa1a99b62304946e2d484366d44c130d783626b09a9e09f8bf702482c92d4c3e26b483a2651994a2db8e961d1903e40e912e4538fba43e83da2d4807e305a1066d24b533508d863639b5a6d59b622ea8c1e1518eda339469f0ef83e26b4869e6c084ce6c9469f6c983e26b484e613a869e6a740170ef83e26b49b2600584e613384ea6a79b021a7db56104c14630fa1b1005c3e26b486426d78b6e18f9ac201d9b2618183be0e883da3ec914e3f28fde37680161a7860219986826cf9af220b9b0213f814686c84b64dd8c4a1559b5a6ad8baa02e841120bc52a1b284961248b0200384111a7c3e26b483a22db860601d83da3ef91063e183be09b82861a7835e0ab469f0148026010994665289ae26c9b4a20b9b020d7869d20bc4fe86c98b62c48c4e1f388c22ac469f26c9b4a0f89ad20e88b6e01d83da3ee912e40f90ee1a78b8a2fd469f26c9b4a26b805200983e26b48b6e1f3a17621f9b563a7840f3088c79005cdda0f89ad20e886426d78b6e181863e6b080760f68fc242f906e3ef91063e18fba44b8f6243b8fb24538fde6c983be651994a6a78366005882e6bc840e10d9b523c98b521808026014826e0a082ae26b89b26d2869e2df87ca8418bb22d1469f2c4869e21f87cd2d4c3e26b486426d78b6e18f9ac201d994665286861a28c161fca106321482f0ef8682180803610685621549b5a6cf8b5e6c0440f6a7801618f9ac26c98dda0f89ad20e886426d78b6e18180760f68fba44b90ee3ec914e3f283be6528b5220b840e2e78ba62ea9b526d68f26156a1021318876054890e1f68c11103c3be0f89ad20e88dbe131804205486026ad866602e840d36fc3e26b483a21498556853482f6c983e26b483a26c08dbe20b86ca6cf4dbf3cb9b012d4da9e18f9ac26c9836637683e26b483a21909b5e2db860601d83da3ef91063e18fba44b903e3d890ee3ec914e3f78fca306869e21f8b5236f9b021268f2f14a9b3d36fcc3e2fddb563a787452d4cb362c483e26b480760ef83a2003801204d82ae6c089ae26c8c4a6d29b5a1f38baa009840e19986011a7cc1a0f89ad22db818a04d9b0230fa199005c63e6b09b260d98dda0f89ad20e886426d78b6e18180760f68fbe4418f863ee912e3d88fb645490da3ec914e43183be10b847e113869e6d49af21808ba6009805209b82ae26b89b26d28b522c48c1a1f387ca21f87f20628bf60058dbe2c24b5326c9b4a26b8ba60d983e26b483a22db80760f68fba44b8f623ed91524368fb24538fca86d818a21f87c21fc8b526d84ddb1909b5e181863e6b09b263768f2e11fa1ad86dc3e26b483a204b800e04d840a6c0852613161b313f84c12bfcd462bf4f2f181863e6b09b261909b5e37683e26b483a22db80760f68fba44b90ee3cba1af6d48e3a6d851271f88055376cd9e0f89ad20e88b6e01d83da3ef91064498dda3a59b6182ac1360624f2f2c98b163018f270f89ad22db8d423618d8e6d69b563a78afd321db4a1e5c77e26c87952d7cc2682a4aff3078c7120bcfde3f284961248b020038409205db4a22787cd101c1360f89ad26cf83a210184921b29b25101cfb20f89ad201b9b3e0e899466528fe63cb8ffe2d79af210183da0f28afe2d28b662db8b5a2dc842e6d59b5e6d49b4a3638c163019b26205882e2c98b2e2ec86ca28c8c866c5866a1754c8719086860a085f9101cfe63cb8ffe2d79af23f88f263f38fb212283e26b4806e0589b3e14886060f89ad20e88c866d7a1ae8288af6101866619a9b160ef8dae829936986bcb8618183e26b49946652842e10d9b523639b264da8c06305860a2c98b2e2ed8bb26c5a0a6381868683dca4e28c4c870f8a1be6b44b5f3ec848a)) (q (ReplayFast.packedGroup 6 0x891c9960a6a2450aec2c60ae8055899c86a2ac62634579135897cf9a4309169896ce5e373a2571c48ea5894ce2e886caee886624f2a18a8a1be624b265a24737289b96cfcaf26cf617f2a28a7a85f6243425913588fc67688ec6de406d01a88dd15e40b5b5f3969b5d88cc08206a501745d901588bcd168886197865901588ae16644c62271f590a745d90a627d62233898e2a2d1621f46090874469085886ce663be621737c8ad23b162133738e45485ce1e485620f17286f5273c2c2273620b2908be239362072698ab1880cbba30261ff2e083ed82dcaf282d61fb2878a2e82d61f72ab8ec587cc62678d61ef19d901f44f901d87ace723b161e72bb8efa2ab837d878ce7a39d8b45877c0920b2a1db01081b13c1caee39f8f05875c1ee24361d32678ace27361cf26789cd872c79e27161c3258886a23461bf2dd8cb586ec99e27161b709f85f104acaee3428f01049c126007812986ccbae2dda1b986bc1ae05b9c61382cb7a38261ab17786f9869ccee33e8b45866caf285fc30a0df5027416902585dcc3e12f616745d9171853ce72841cad63268ec96d8c3462bca0b61be83020c285f96d7cae2388876a3b85b5b45791596d2d1626d289b9426d09a3a9913e4585b5717286316d2d13e4265b3f0c2a0b56c0d15e45e5af32eb8ef53ebd0c23eb5ac33968ea56adc2f682d5a9f0d0837d0f4c07e0f459472b3879e2724fcb03e8fca4538f455b1cbce2f28a315a7cc4a34b53ef39f937738b8ef94dad6fa36b80522d151230ed8bce86a506f2ce8b220318421414c09206c4f934308f91413cbba871504b2de8c05410cb7632e4fe3089817d3f7ceda3548ce53eec24e0684f832f18d2d36fcb863b141b716f81af06b802206d4b5f41491063fa4af785f8fb9238cbc631288e210a482f30fa13d1f3cd8e2dd8bba1158c050a1c3be0a147732e48dfd1d0cc32148473f309853e04e84991a2c55e2ee845685845ef02e852e0e885ee1028af62c083ce2d4805917bc3a23f28fce45391523ec8fe20f38afa01645eb3ef8736101d10641042af2eb8d2d0a1c27e1939121016c13a14b8499005d94a005805a17786861a085ea6cf9af21aaa0b617b82ae15f85a60a1852a1509b026ad84aa082801e0b242870ab85a615f85ee1f3994a01680161a1a0b66d886aa6c986826bc9b3e17a85de19986c21019b0214084fe12a9b566a78e9a0d8873e40e82ca453801e412820a0a144076cf83e26b483a21d0914e1018bf66a742af1f3994a01680161a1a0b66d886aa6c986826bc9b3e19986c20ef93761a29b0220b82ae3f8915241387721dd83723b69ab61599b5920bd3ee559838e525468b0ef805a1a09af26cf93761f3994a005868682d9b621a286ee3be8b5e0dc9ab615587325ae8c4a20b4b5f559957a156882f3b69b591ccc1525a745ef1f39b2601686826bc9b3e19980161b083e26b483a26b0936a01d835e1cc903e40e912e4538fba1d098da0f69b026d58b4a1ba86ee1408c3e17b47cf6c980160ef83e26b4994665284ca85d84ea1339a9e6d59b020518c3e1ba86ee12f881616381ad1d0cfca3f7882d0abc3e26b484ce0e88b5e1249b5a04e85666ad42876ad83721dc405b0f89ad20ab9b5601684ea6c9405b6c983e26b4805a6a7806e0ab9b560a196fa6d78b6e00586c20e88dbe3a783da3ee912e40f8f81016c2ae6d583e26b482865be9b5e2db80161b083a201684fe6c99b0236f8e9e30887ce0f68fb23ee914e44b8fde43b903e1278c7a1d0812e04e887e6ad824e06980920d79ac11f3c2ae6d5805a13f9b0230882865be9b5e6c98e9e36f83e26b480161b083a2001849e3f7914e40e8735016c2ae6d582865be9b5e0ef83e26b4906e016807e01d9b4a6b0878218fa0a62c58db66c98dbe3a796c63b38ad62b487cd228cab282b88a141bc286853906d228c8a206c506f0ab9b560f89ad20a196fa6d78b6e00586c20e883da3ee912e40f9b263a787352d4d8a63ec42af0f89ad20a196fa6d78b6e00586c20ef83a241b82ae0d386ea0d19b266c09b3e36f84ce2d4a1060f68fb24538fde2d784926d6813604e9a9e6ad851a0938566068801e08261070f89ad2016807e01b9b4a6a788c614681b15bec3be1908dae17e4b5314d852a2d49ab60329af141bc28600586c20ef83e26b483a230d8db61bb8e7217e9b266c09b3e181863e19084ce6b09b5e01d8b6e0f68fb23ee8fc2453912e42f8fde40f906e2d79b5a35f96fa1469a9e0d987315bec3e26b49b5e2db8cb632f8b8a2dd887e6d296fa6d442af0a183be0f89ad2651994a0ab887e22788166d29a9e2dc807e841a17685983626c9618742f906d85dc3e26b484e66c961670f89ad20e8818a3d8912e3ee83da853cdbe6c9610704b813604c9b026ad850230f969f15584bd0abc0160ab85021bf4f830d8874136fc3be0f89ad2181862686185f90abc0160ef83e26b499466528dbe30f9b266cf8f8212f8146054815e6a79ab62ac84e601b82ae35f9b62) (ReplayFast.packedGroup 6 0xe247ef1fb8a318e2c2a676963872c98dfd45bc6de40d916d8e0c13e068637f1f689098dec5728404c7f3248c7d8ddc09a1f063731f28b8a23641fb0e281f307c81fa015505b03290598dbcbee8aa636b8ce8ecd836c95e8366367388a1398d8cb9a85a635f07283758d6cc3232e635728989198d4d0864608ee989ae26a26e634f02687c58d2cdb6829634723ca21e3b7634328b837d8cfc9668a5633b2a988dd8cdc0da21463333c58e5a8c6ce1a8c6632f00d82c98cace7e3be63274218fa98c8e2ba2ac4ee73368ee58c7c9f2391631b3358edd8c5c08e02088d58c4c092068630f82b81a98c2ca4a8af4e873a187318c1ce5a3868edd8c0c3460e262ff01082c98bec03204662f783c890621e62971f6890d8a4c86e23461cb02387c1857cb8632d61430c0805584fce1a84ece5a3b84e0f21a8909380ce0e2c58e0184dce663bf4f373cd90b5834ce2e3be60cb2b28e5e1c78ea5830c0a62e683f9636ce663bd58cf21888f1558c0a21f1536b21a890d484ccda1d98ee9463c8962ac5177021808e272515f02789d1454cc32558514f3c4a29141acb6a41a513f0eaa13544ecaf2832512f3789211447c5a6834511b388a295442c3be4da4fdf2e88fdd331c4e233143d32dc83d120bc3b620b51070eea15d2bfcb4e2bf405b0e980591a7c3b61a748e30ee88e10ebc3ae84e50fb10e98cd439c3ba85050cf0eda13d430c3a2636505b0eda0c1175c3ae17545db0eb85d9174c3ae174440b0e98409126c3aa12644930ea8491127c3aa12744970ea8495128c3aa12847931df87911e6c77e1e649bf26589bd0f3c3a20f343db0e883d926ec99626e49b726589b53b8cae23b843772b983753b9cae23b94edf2b88edd3bbcae23bb48ff2b788fd23ecade23e48f32b788f123dcade23d43d70e883d50f2c3a20f250374169035404d05a40450af43090ad3e6d0c23e650774309075006d12e0064f4f44b8f4d42cd15242c4f234548f21418d1524184fb74548fb53fdd11a3fd49f744f89f5432d13e44e500b44f90093cad15e3ca50074579005369d17636950ab45d90a940ad17640a5057415910942fd056439508f415908d41cd05641c4f7742f8f753d4d0be3d450c7441918d3e1d1063e14b0b4538b0942ed14e43e4f6f4538f6d369d11e3694b0b4318b0942dd0ce2c250b34328b0929dd0ba29d50af42d8a7542ad0ae29d4f2b42c8a7527dd0aa27d401b3ca8019304c4de30883aa3a6a0d630490e91a1c64236b82821a185f986dca4e2b3a1c9858c2f60df4eeb2b88ee982cce1e82c49c72b489c56bccaee6bc5a9f2bc9a9d83fc3be86d4ffb01e8ff91cfc3aa1cf47330ee873143dc3b6858464b19290f5837c3ba83f5b172bba0dd34ec3ba34e43fb0ec83f90fdc3b20fd47bf1e087bd1f2c7821f243ef0ec83ed0fcc3b20fc43eb0ec83e9109c3b6109442b0ed842912dc3ba12d44230ed8421107c3b6107441b0ed8419275c99e27549cb26789c9274c99e274487b1e288791f0c7821f047c71e087c5243caea24347ef1e187ed131c3ba13144bb0ee84b9130c3ba13044bf0ee84bd244caea244490b2ba8909245caea245491b2ba89193bdcaee3bd4eff2bb8efd6b4c3e26b440170059b1517fc3be17f46030ef860117ec3be17e45f30ef85f117dc3be17d60a70efa0a50e1caf20e1437f2bc837d3becaee3be4f032bb8f01104c3ba104468b0ed868962dc3ba62d4f1f13e8f1d0bcc2f20ca438b2bc83898bcc7de28c62ef1f6896a21562eb21a88d98b9c1ea8b8c3460e0caf20e062df88a8e458b6c08204562d72c98c05271c99e37a89c56bcce2a6bc4c7f31fa2216d2cdd66d2617b31d906785e906541fd0c241f5b4b2658aca1ca9b498b4d09e45a62cf2e08c096d2cea60a99b498b2c4027bc62432928dca89181e38908e49076c1da0788055891ca4a2b2a245053c14e0d462c7213884a2de8bb630162c33878e458afce1a3c28e5a2b2872a373a2623a961ff0eca1fd8aece6e39a8b458adcc928ad4f9f4168f9d4c3c0ee4c362b731f8b4545cce4e44c91762b891723b84fff44b8ffd8accc9a3b05b033988ae21d48e223b8502f6c0902d8abce621d4a20d875caf21f6896a87562ab3878e4d273ca5227353772bc93758a9c19a01562a330ca2215bdcbe62fb96f5204c7d6204511335c913a44f91115b3cd7632e4f3700690be3cd49cf37c89cd4c1d30605b96cd4fbcaee4fb628728a83296bdce4e335a286450509f430909d6b7db6a6b784366bd508345d90818a7ce7286a53f303880ea4fc629b02081a18a4cae2386a2918a3e28e35b61770eea1758a5c76689e62933368d6e3baa28f859910d19fc9e6278867d8a2c99628e82a63748abe26e61cb267a1c9651c99e651628735b91174469115271c7aa2714f972678ad237c8f956adcaf26ad62837b9888a6fd49cf2678ad2273627f2b58ec989ec40219f6277259a0e189cc99e2736263391915b898915989bca4a2b289960a68dca26ea26b8908e45))) (q (q (ReplayFast.packedGroup 6 0x2ec8e353a1c3461be86f23a18381299cdea3af49f73bf8f0238aa1e107fca6627d41f707f81f6015653b026a53704f81a594cc74a1c7a00994bc09e02989c994acb2a2cd8d31949cb1234c521b1bc86fa0d384bd29bc3be0ee86f248648f329b88f1946e1ba946a1cd948c5f636d8db23be651f5bea1ce86e827e946c0a20b265172a18a8a1bf65133428f023bf8a0638a8a86272a1ce2e4a1e1943c87601559472939945942dc120d99f4d941c09202689c9940c6b21aea501076c302076650316ca4ff93e94018d2c6fe8d286f193ed33e0e694d1076c1da216c3020e183820c1885993de2223c06437025a43593cc762746648b04f820d88be1e23bea22e3bf4e831ac86ba3a094023a086b292294d193bca0a28a8851922c6b23a0839a16c933d079c7ea079890d904cb32381639b0bba40189bce1e89843030cf83020df5daf34f87663389dad3a0e26e54ea26e54ba26e93b8e82516839616c92b9424e39a1e44e8389b86a6539a4ee0a78dd289ba4121ac90923a094fe46e834687e8e728869b621be954236b9db21d9858a52e4e83424a4ee0a78dd289ba4121ac86a6380859a1199d3e76894fe18283469389d860e085fa2cc8e821cc86fd902d53e3c29541424e4ee0a78dd290486b21a986c217290923809d8617c82820cf837d424c6c293b82ea0a786ba912a26e90486b21a9909293c858a922874a52e50933748ab626e9092405a47e90264f317d8db636b8ec593bc6ba89b93c193ac33a1c48e5e92364e71d382ee485833a4088fae0dd64e30c0a0b5391ce464568eb1902d4e6550a40a53f626f89b86ba0e3839216c929d937c5fa01084bd934c38e50b60bb30ca0b989be26e93485b2936c39a4e564d72b58cae3b264d389b86ba50b500f374a28a0a9870e172900d933cbf203e8f5243864cb39fa1fa3be64c78ab902e6c064c324089898fac08206948f721888f589be26e1ae85b292c942589be3ea1ac86a693085b616ca26d930e3ea1aea4121ac85b69128dd22af82a6930a26a7738e128868e01930d3d650aa47e3c5a3b250c626f92e8e1e0e692d64e4a47e89ba3b24e664bb0e693498fac6ba1a9a4ba6138dd20a985b6909a44a2afa3ea89a64bb1aea44a38785b216da4ba5098dd22af82a689aa4bf50d8f1250a64bb387829692c8dd22afa26a0e6a4b74e48f124e764b30e6938592bcc9e3b264ab0a99da1929c4a61bc64a339c86f9927caa63bf649b0d285f98ece21a3998e263b1a3b23b2649736d85f9850c306850649307a8381923c5ca1d3a23a485648b1199d2a763860a75e64873878e1a53c648307a8385903ca06282a1e54ebe40e18c53a34e893ad91fca8a2a1a3423be53a33c28f124e853af4eb8f164e962272b7a225890ce1e890626f3c5a26d078ca3a07889b991ece5e3178ea991dc2060e052170bb921591ccb3232e48fb07288fa0dd52171d3921542bd0ae45a646f1d2848e7e1500f403863191ac57212d64676d38f61918cc6a3aa645f1d2848e7cb6263373a261916cdce3729809915d8963c298991fec7fa62664537d18e3a7ce55c302795a72e583f955fd14a453d14e1db875a569514f55f875e5d3514b29687521da9581429ccda81b4f8f2f8914d296c7621d2876657049bf50d95ea0e5939d1ffd84e37497d91fec74e57a47f726587f642490a242590a63ce91360c687fe39247f72658a5a26f87fa0c68f8e3ce90a645287f51fec7fa20290a644c8e49913cf12623644b28e8a4a509481b20d881a28c64472ed8bb228c643b50aa43a57763eb6188f126154af72dea3e91d1c3ce2bd8745462d18a87ce44687c9fc5911c6121869e55462de9e462a05980be02e240a05190dcb8e90d644350195aa0e5934990fd5b650283964d6643b0e5939190dc51e0fe64336048f12607642f4cf959e0e59401908e4224e55a8b6a08e9e6a2642b8b49ac18b7cdce396a2de3b864273868e1e618642350b8396578641f6438f0a645641b1bea0de1bc641700884bd904c6ba1ac82d17fbd4320e595e5143c50e85d518b1829fed409d026462640f4049149403d09e403640b1d492156d5c7126d5640788a9b01898e26289661ef6c087520ba85ca388a1ed900ce1e6c08752172a1ef87b917d406c5ca1d48e228ab901a19d63ff37b8ec18fecc9a83651533b18ec22a98e6a32691515a8c76a1db96a18fdcd0a3bf42df2b58c9a23342d30b780260b4530f038930d454d15224263f33728e45046c02204663ef3368ee98facb763b063e708189198f8c9022634b0b2c2905d8c9cc4a15b84bd860cc3e86048fb8c988f98f7ce621d68ee18f6d0ca82c63d705184bd8f4c0c68b663cf1e28ab18f2cd0a6c547f71fd8e498f1cd0624263c328b83893b9c75a3b963bf8788ef58eecf125c863b73868e458eccb863816257397a25542dd0b68618791346ce2e346a3a18ebce7e1be63ab15d8d318e9c56234c63a38788ef98e7cf165c7639b41c8fc58e5cd1a3448b458e4cb8a1f1638f0d081f6) (ReplayFast.packedGroup 6 0x3bfa21a166857e16a85a648c85223128d3a491c04a88852338868e2a532814e2b585c68938a8a28ba10a069813e487c38a1ada42290e921e48bd2f6488d4820e693e5487cbe6480a43d47fd486557838e4fa513b2b58ad2011802a0ec83ba2998eba14885a60694a670ec804e00a87ff19886b60b3414f171a252053a24e1ff922648f85ca49247ff171814e89387fe8948a6616a96c25b485ca5b94a670538ad23a08a6544bd3065264a6744b85c6053a24e8868e2a89494ca299920247f85ca44e870e95e94ea2f9947144ed21e299912e8868e2a532920247f85ca171814e89387fe389a252802922238ea0063ae913a7ff522395c92465b68d5e3239ffd487ca6644ba21a38a94ca48091fe17285c6053a24e1ff8e2689486d21b19f6a487a57249196da3578c8e7d7521f7da85c6053a24e8948e3a7d98eba7d7913b3579139480d2021b486c67d652037fe86ce7dd51ff171814e893a25295b98122f99631299c5c6053a24e47f988629951ff171814e893a5bd299e21a38a94ca171814e8938ad22ad87fe3898e123998efe89486be620920247f94e280f8eba299520362091fe078860e5fa51ff36e8dd23b096be4878c8d478c56e107513b62385ca615512f171814e8938ad23998efe8868e2a28ba25295a855a169859a13e85aa34e841e5328032008804201281520b6913a44b91cb4cf91b396194d1466d7e258a8be65f7512f171a24e44b85ca615919a5908be695b519b466860e1859e45466ddaa1b19d9544bd88e624973e538860e1829d31053c5c63998efe3b2814e140a5b295a414f17186f28868e663bf8eca30c8a068ec8216894814e8a8a54e4b985ca490414f053a21a3998efe3b28c32281a3b2085a53e3b187fe38aa252011920244b91e248c8a6e46c919a3278cae48b81a6488816e166857e87191ca47f8be61d29c6d480c5c61bca25248f85ca4b9414f17186f2169a21a3998efe3b28c32281a3b2085a55238a8a262848a2e2bb814d1ffc5c68868e2a2898a1228b8a063998efe2bb84ca96c87fe8ec8eca0858c329549202053cd7e1638cba34c896221a8ab2243a48205352038868e663bf933613287fe171a5b23b2a59a969935652a94f67d3a252480a2a20ed9ea619a923d480e21a3998efe4cd84ca1ff85c696c8eca966a5a64d594aa53da2524909f4e17297d619a92021589ea553dce663bf8eca30c83ba130804a8a8535713286c61b39356139a56a7045357132a56a780535371884d27da533717184ca96c87fe4b9d24a493a2a14aacd7e32e50132e583ed24cd2aa05d816a4d447ff132965696993361ff8ad62b4a5c2171a5b28868e2a3898a26281a2523a084ca3998efe9718d0635f8d863628ec236e8e062e488465fa92e6404817261f986a24c9c4d404d4f6593901261d52e74ac93564b990130f19011971c5c2532856253898875cf988d595d3361ff8ad297085c6132a5b28868e2a89485b216f858e10797ea53294e25cf950259598860f1975337490115cfcbe659454e37b89ffa19a982d532caf630153371ff85c6132a5b25fa92af1c894fd4aad2b205c94f51ffcad617184ca96c8e663bfa21a894a56a1ffa5a64aa93363428d26159856226292ae52a9f4e19a9ea552ac4ca1b49c4613884d27ffa59a78e52af52a86d27119cfa4ab9ff552adc0e7369f564abd34608a92ad4cdd2aa4cd85ca52a9c0e4d192ae05c94e14d1c17605a934552ac6d21239c4652b81765d453374aa93361b4848e71194aa05d973d4cddf4e70394ca05d816a4cd54cb52a874a53252ab1c286c61c586ce4aa94ce05c9c111ffce663bf84ca171a5b295aa5c28868e2a3898e1289485b216f858e10787fe17297421d2848e5f59eaa1c5840251b57d71d2848e7d347ff2b587fe53297365f587165d6c17697147ff2b48ab61c2975a123a5c61ff9f663ae8e062e59f5e972c4ee77f575b581975a5d88be637481e20a994ad971c48e7d39c0e7a9824e1509cd9970c5c6132a5b296fe25295b65bb02583e996dce821af62a38868a063998efe8ec8eca085a2a196cce663bf86fa1bc834e96bcc4a96ac55a12f65a78868a122818e662bb81ae2b5a55a8ec65a394086bd967c02a068659b30c8b8e94f83f9085cad237a821686e659748d923a86950138a282a6428901218d659392e9405963d74212397e9962cc4a12e65870e4959d960de6e19a9df595fd35a0e495b595ed4d654185ca53b657711a83e995cd86660885ca627656f6059892172985995acc4a15684b9710e56a95b84d61349c4195bde2e1389bc995adf3e77e84ee702656701082d9299ce2a28b8a0639983b61078426345801e00d803e031a2220ca82da2b48a65958c2a6078655f7f6837273d655b82ba5060685c3b2898a062e28ca606b898a211936270e84d2789435330c88160688352955e4820e165530138052888654f48a9226888648392081ee34c654b37481e1951cb8e0fb654302482d994fc02a00ba221416cbc64164bb3)) (q (ReplayFast.packedGroup 6 0x8948b021bc87fe480982d474df9a1339e891ffc66a1ff86d21b19dfe10d96411ffd63e48d923a60d8c7e2f99831127cd76871449312787fe1248e663bf8c32001814e171a21a38a8d7e2c091d294f9231474caf62e391d1124ce663bf8c32053800618185c63a38b0247b8af62e38b8a1249f7547be21a3998efe30c85c61bc80060538e2a3898d7e32e91ee48086b287151ef47a91ee82e47ff127800605385c68868e2a3998efe8948eca3b0a24e37b913a48787fe16c85be16394ca57e92025b284025a9521f8868e663bf80061718eca893814e3b08dee44e8ad638a8e2617581ae473921e06c804686992331ac94ca0fc91d1487c5d68868e2a3898e663bf802a025a1a616c94ca474df7679884ce7fe51cf012802e06c513b0ee8c4a49184c11ffc0063998eca2b581ae0538ec237b85c6893849e181a21a38a8efe44ea56a47387fe70451cf95a8fea1b39f76361a502301513b127814e181a21a38a8e663bf9ffa94085d336194c9127c0060538606171a21a3898e663bfa2523a385d23b28ec22b5a24e37ba56a12781ae175913a7ffa00a7d39c462d38d5e308813644ba0d643a98a6940849a10095f944ec1ae44e91ce71e9c1235786ce5ba91ea47ba1a5473c6063fa86ce940865657e8436780513b06b9f7a71c86ce3fad30a527816e5b845d71758fea7de84da71c4feb13784f270445d77ff9f4e1389c45127ce663bf800617185d23b2a24e95a814e3b085b216f858e175849e1959e6678e84de78045d757e84361959e6678e9e6e7808d5e1b396e9174c006171a21a3998efe30c8b021bc85d617485b210195fa10d9e3a78087ff1b396e5174ce663bf800635f814e17485d61718e663bf800630c8b021bc814e8868a2e159858a10195fa10d9e3a78086b61b3838690f45d71718e663bf800630c8b021bc8d7e88685d63fa8d26162858e1019e3a79b9e0213686ce6f4913a35a87fe797513b8868e2a3898e663bf9256494a0ba06b4feb3998efe171800630c8b0217586f235f8bd68868e2a2818d323fa85b21019e3a79b9e0213686ce6f4825a098a2ee6b39e5e2038d6a61b4feb3998efe35f8006174814d2c1d27e2f892612c0c55a486a569175ce663bf8d7e05385c68868a2e1bc85d6349856616383861ada43e90e85c61bc8b028029f4e35a84d27fd87fe7114b030f084ce4d59f8635a9f721ffc8ba262474700e803e88845d73998efe35f8006053849e174c6b2170449f127a00a7d384d2711824e0989cfa7fd852e35a97ad127cbd68868a2628184e61339f86704825a09888566bf9f722038d6a62f44072e3a53e0fc40132e383f1001ce661ff8eca1408005002c07601f806e6eb4007894a21a3898e2a39987fe3b2814e1ac913a327a1c63b1865632a8cae37c8efe30ca53e85a84ca1818e8e001800a7ac9eaa7a99dd23fa9ead002c5c61bc8eca3b184ca1818e8e00280127809f4e2d684361d1865a759851a942401319a921e1b19dfe10d91ce4748c8d002c5c61bc9f764809231001c5c61bca2528868e2638a8e661ff8eca05386b244e8c9e8718ec61958caa32b8df23bf8c3294fa16a13286062898a063a3800a2118406004930600184931249e61001d30632784ca3a3849e1b38006487a5821749e59127cba64c184ca4cd849e2d684363f190be7fca00a2008d6a2fc401300485d62bec6ce1b49ed5175c5d60019df61749de1001cb5a00145d77bc9eda174cd6a200986d004df0a7b8801277a400b17186f244e8c9e30c84ca3a385d20029202487849219a9f0a0049ee1124dffa81780132dc8005002cb5a001849e3ec98a63d0800a1b49ed610d85ee73e89021598d31002c00a2c185d61768012124852634c89022be866a10d85ee73e4afb7b58536733449f2d683da0f3807e10d9ed9002c49e125813a1498d322409cfa14a9ccd001c6ce1cd800a40f903a6d398a60f6800612745d344e8c9e30c84ca3a393361b387362c0903e40e8ffe629849e125801204e85261748d322408afa72d533778e9dda4c1c6d248cc66a487d23648e8c8d44ec3b6109803e3234b032c18b021b3873640f903a3ff8fd262985da1758012124852634c841e2408afa7779cb6100936d2bec66a14d9ca5101c6b219584ca181913a1018b062be9e421b3873640f8ffe17682721969d2d2becb062be84ca002a00e7fd807e1b483da3ec857e3d0841e175866a7b7400b2c18afa1b3873640f9b4e3ff83da00285d944ee0768089e7601f8b720f6920217a4feb1b187362d6807e40f9b4e0f6440719584ca166857e146841e181865a48786d244e8fe63fa9b4e1018736764a00e790807a2d583d9487de5e71a9ff67bd8b5a0d884361d1513b127849604d852a6fe47ff05387fe19587fe1458ec11ffcad205385c63998efe886913a30c8eba32aa53e95487fd44ec5c6053913a8938a8a8868e2a3898a2e3998efe3b08dee48c801e008802e94fa1a6312859a16994ca831921d48cc14e3b08dee171913a8938e66) (ReplayFast.packedGroup 6 0x3c6d0c647f8f1a7d684e670751ff7d984e670a50c76be84e66a44f1b018843e0f58fb23efa15a4318f1a7ae9f86739854243e4f1b38e8f1940fc90e09491fe47b923248d84e66be9f6a7d9903e7d6523770b9a92707903e70a52337869e0a785903e6b151ff40e91fe13684ce6fa9bda6a3903e6f951ff47f9e527919e5640f9ac947fc4d24d49a967179c5240fce3a573503b47f9e421349c4d074e2528868e263998a06085912e2e38b863b18b122bd8b8a03fa5163a08a8a13280062898a2e3bf85c23498566262838a211936240f903a47b91fe074a02147fc4da1339bd547bdf5670684e6781503f2e384ca70e9f3540ec27e18040ff3998ec62a28a82132a21a38a8e262898a2e3bfa2523a38b02156a56a1cc84be34c86c20e2804204b814624385fa03f873b3a085c103fc606239821e1ac896a099863e1ad80fe0749ee27fea012791a03e7659b2a741854226c843258641d355581d272c837278e41d31ce83727b59ff28019d8e074a0091cedd127339ca27459cfe074c43638e89b259e40ff47b84e60d8873a40f903a3d38f6e03f9ad67989cbe77a80b60dc81d103fd55647f83726b39e5a77780fe74a51ff6ab9c9e72e9ca603fc05e02d880a10e831603f51ef47b91fe6f69b7e46d9bd147fd1fe71f9bb26ff9aa226c831610c93e147fd55647f837271e9baa7198e3a26c990d47fdb826de9b9210d835e38e948947bdc9271d9b8e46dc372555512f1328b12001a21a3898e663bfa2523b28ec22a08dee2e58d1644b8b02156a4dd44be5169489c41345e21a38a8a263998efe969858e16f87ff4878d310f3c492001a21a38a8e262898a2e2818e663bfa2523a3a2228e5a1a63068c323128d163b28ec29458a8a2b48ad638187fe30186420f350c3430912e70384d66f3512f138a5c9430dc5679284d27d74f333cc84da1399e0d3ccdc221339bdd31cc5c206985210f3ce061958606125912e0f3816214896e61cd90462d9806e0f68f323ef44977f19fb27ca9fba7879fbe7af852a357843658843cf381865644b91b647b83ce7f49f3a7fa9fe67b286ca14a8d665dd43cf18184961cd8b4e31c90ee6d3904643083ce1969d45411de221b29df90f3c4360f347377f586ca7cf44971cd903a41198a63cf8c727f59ece7cf852a1254c732d38d6231c51ef7f39e267b19fde7cd852a10d86ca58251b7262826216996e670d86ca702512f1329c42170825a0938262215838a1ad91ee555a55e44b8d5e46d9fe144bd1fe623912e2fb871654451ef7ce84de7f951b75558d6a957512f627986691797bd1ffe21a3998efe8888c3234444938868e663bfa2521248b1230c87fe344ceca2becad23a04a671b28fe9124e21a8888e668868a060858efe8948e2a1588e82107414f2e38ec1001e21a38a8e663bfa25246d8006158841d001c14e3998efe17180063448c322c0414f3998efe8868e2a34491b6127800630c84062be912e12485c63898a2628186f20538d0a3498a6648d9232496989e497a22282e8bea2e291ee61c523746d8afa59452333498d0a30c8e2a3898a262818bee2f9986e4959252888a0ba2e291ef211858e2624a677b89dea1339eb1053c5c61bc8afa49385c61bc8e663bfa21a38a8d1246d849e0018c322be912e124814e8858a2647b8ec62998c7e1ad8d32170a47e594923254195be0e3941148cca8291f921e48c8be67b89eb21369bfd48cd50256e838e503521f093826224351ef17186f23998efe8868d1230c8afa0538dee492a22146dc6b20534afb3998efe3448c321248006053a21a38aa2521b091b61d1913a2be86b210951b71b08e663bf8d1230c8492053a2160018606171a21a38aa25237b8b8e198a5021ad91b61098afa130802201082cd46dc01e00d82cd44bce663bf8d1230c84920538006171a21a38aa2522c0912e2be85621ac841d44bc5c63998efe0018d1230c8b021bc96e5344ce6600185c63b2a24e34496e605380063998eca894a21a3bf84923b085c68938dee44e91b5344c0063998eca2b5a2528868efe05384923b085c68938dee344913a44b893246dd1b62be512f0018e663b28ad6894a21a3bf814e1248ec2171a24e37b8d1206b913a44b91b71ac87fd44bdc026fb84de6fd4d1344e86b21ff8afa5b98d1216f988e3199879344deb67b984de133865677b4afb2be9eaa1b19ea51ffce2a10784263458745124ce660538006171a21a3898efe894849219a87fe3b28ec22b5a24e37b913a3448cee96585be44b4d1344e866a38a91b63448d1647b81ae262982e1b486c67d79f6a7d59c0e359888a61151ef19a86b2301982e19a83fe1b486c64809f5e7da8d5e5b598465d8975a53a51b719a8e2a48786d21b19f5e7da865677f86b230192023578436591512f1b186d206b91ee70383b244b934646da221487d23648ea22147bc1ae1b486c67039f5e77f84ee44b47ff053a21a38a8e663bf87fe1ac849d1ffc14e1aca21a0018e663bf8c32101849219a85c6)))) (q (q (q (ReplayFast.packedGroup 6 0x43184923b2835232e449300a80462b581b10e7e21a38a8e663bf849217484920ee83be1bc8b3a0ec839e2c780068868e2a3998efe10b859a12590c647a8a6e7889fca7ec9c3601f8b720f48fc28618b0247c888e5b387352c0c87e84187922adc7f23004a6f0ee83be1bc91ea89491e61d2858a4774493124859a12483ba0ec83be00184961ffd0c647d44971aca5a5124c3ba0ec802a01183be001803a13281a2431403b00183ba0ef86f20ec83b6475803a77e9e1e7889dd614a9046124403b12583ba00a83b60ef803a10d85ee7a89ec27af81161b286b60c88b0229b44970ee83be1bc83b20ed9e2a7b29fba7f49f3a13386ca14a849347a857e48143cf2e28b923b042175448be651e41e35218be251e41b758d8be258b40ff2e586563814017312a3d5002c492001a21a38a8e263848a063998efe89483ce2c48b4a2bd821603f81b612587fe0058c8e166857e1698eca3b08d322ad8dba37b8b922e585220028caa304963259d94820a98d1644b81e259a512f05b92f5345dc3e8299bb132adeca7b89bfe77a9f127c2a0a62239d520d986225334c132ad8c1232a97b2100985932accaa100974295897a132ad7da958984d304d4e610094b9002ce663b28a8a8868e262898a2e2818efe8948c121bea0a60028d164668bea2f9912e10d8caa46d82a653b840253051b761484025ea512f44b91b647f938e0a99d563579d5947fc16e63951b753b92c254594c221189020df91b6518519b3998eca2a2a21a2898a2e2818efe894985646692be52f95461008bee5448846240837e51791b71d881be734519b46691b610098e205b938a0a99d562239d4d46dd32e05b9785466d12e10d84026e582a65e9512f6f09b9a1889bf5345d19a6048be653598024d0974a05b84027008d5e701400b58c967e59d94820a98caa002a0a23f0a1863458d623579dc276e9bbe264888e3c6c7f21e44d1776683626ed4cab74d8d5e7504c133998eca2a080063bfa21a289a2529488d3a008804205482da24389921fc8caa3048ba658c8d1678b9e1e6f29e3674883663579485345c00a8288fc642f8bf234586227ef8d5e7f14d177608d5e7624c137759ebe7518c12188963532ae2521ce8c1210d9e2e3579e35304ded23579ecd1ced812615873a7759ebe2c0c622751473b10d84027879bca0d894bd005ce660f387fe1ce80151ffcad63298ec91cec4920f380fe06d8496399a21a2818af62c4800638a8e263bfa25216c858e57e8d321cea2a21af87fe8938b025c68a665bd810e8bb4a677ce9eca7ee9fd21b2852a5a947ff17e85f601084be945473b3998efe8868a2e38a8b12125a5561638d3216c95fa2bda25237b8ec22e28f1a1ce96d25ab84027be9ee26ff87620d8943d1ced5fa5bd95fe5c945ef17b843e10d9ae517bdeca10c9b19048c086048401712483ce03f81b60058496399a21a28182162bd80062898efe1ce8b922e585ed1cece668868a060858af60018a263bf8ec22e38b8a17bc73a349858a26295fa21193627b19fde10d9e25005c5ee12483ce03f81b6125a21a389a252005a2a294585f5005ce668868a060858af60018e262898efe8948dee3b1a5161808e8200d802617095fa1ad8d26045898a215936200593f24c445ef12483ce03f81b61258e668868a060858efe1568739125ce668868a060858af62d28b120018e263bfa252350a1063428e8235f85aa16f95fa3b28ec237b8b922e596c2125a4de2c04497945a52217b84966f290463fa45ef7ca9fbe7ec9c327af9fb614a8cc5125c622125843610c9d7e6c683220b444977b09ea22999bf106dce66125a10616a81b5125c0fe399a21a28183ce0858af62d28b12124800638a8e262898efe89487fe3b28ec22a08ad637b8b922e58d16166857e16984fe34ca516948849632a890226488520208c72010812e0b68c1217b9f2e73a9fd27b09d7a10d852e188960117be2523998eca945a52200185ee7ce9eca75f9cee1b28542188973917be2523998eca945a52200185ee7cf9cd67d29ea27578d5e15086225d145ef894a52200186ca623912e3579ece73c85ee760512f7b49cf676285ef10d862217b4c1377e9e2e72b9e2278d9e2a14d8d5e3044cab3998eca2b58a8a2a0a21a2898a2e243813e31c801e0df82091ffcb1232aa0ba2e181ae3b1858e09382622a081d32438d3103fc3ce2c484928868e2a3898a263998efe132912e82e8c7e2e18ec62a080fe06b858e1ff40ff399912e2e18ec62c48af68868a060858b8e2e280fe945800689481d294890c743191b67ca84e670251b713384d270c50c777e9e1e1369bc940fe4527d24f1b2898a0640f41d3399912e2e18ec62c48af68868a060858b8e2e280fe2a28a822d28e2a2898a2e3bf8ed63a38e82074858e34c8f1a40fc96a2114f1b163860640f8902099838a3c690c613384d27119b8646d9c51431d0c647f853648cc37256251ff78e84da6f450c76df84da72c4f1b8438f1a7829caa46d9e01) (ReplayFast.packedGroup 6 0x67f99c605184c2025961b2c483f1585c14612d56032e095ff02583f1573cbba10745db36885d956fcb8211d959702283f155bd56e13b84e668d55833d48fc155fcb2232e556f67084f267249f315f89f1557c8ee4e055132a58a9283954f70d8835e65754eb54f8af2538d5e60e39431535ccd6697533720f811d495e1321cf523791598a147fd3360f64cc72ee842531ecb623314c2f308849927ccaea2a58a922bb8af248d8c7a16985aa0848d3669799ae27c84fe68686fe1b28c2e47f512f2f1841d31ec6b61a6925644b842e1818c7952acaee2bc97ce564876a5d94c7b2ba8aee2bc85a616a821231e99b266993a33b689bd31ec4ca2a48a1a2878aee2888af229e89fe52a854e14f854a6789a6a67f841a90884fa14084fe03199c63b2997631e82224e852372ba8aee2bc85a616a821234d9a2a69399a268f854e3b6923531ecaea64f994e01b8c1e2d983da3f18f3e31e887e222898a65254ab2ba94a9527c63a1be547b0328419495c5aa4958aea2bb8af234d947a169821266899ae66c8e9a66a8502666853a669548b52797c551ec5a65eb8aea2bb8d362bc821266b947a33597b951ecaea5e452572ba947a68a948a4959a5e16985aa52ad23652a94cf335979152acaea2bc932e56381c25e5549f3c397ad495caea2bb8d3635f9255522d47a5229a29526cc1e31d548b2ba8aee16a8d36697853e67f8502495d256696547b2ba8aee51e854e14d85aa34d9a1a13f89f151eca962a4947a1bf93ea13f8aea1699236522876a5d581c24c6548b2ba8aee16a8d3616992362bc948951ecaea2bb8af216985aa51e91fe48d8d3613f875e522d5865638cd627c547b2ba8aee2bc85a616a91fe48d8d361d795865638cd668f86ca68652532bb8af24819596494976950fc8ee83354130dc9595503caee5ee93f33c297b14faca962a4a1a94ecd3b267553e303184214ecd9c23a699c94e3c0c6106538b2ee84214d5d3566909a4e3a49a354d5da8a3a68e9669e53533c296814d1ccda335961544bc6b244b4eaf08880b203c4c2f14e853666b4c2b30a8c2e42b8ead4d0cf2e497533791981794c7c35a05e530b02d92394c1cbc610852e72ba8af209482114b0c53604e84994afc83e26352a32e88bf1497c0ba1529239496caea2bb8d36350a0d6495ce9a69a52531d3977d491c24e084523b2ea840948dcaea2bb8af2565979e0709331481caee2bc957d47fcaea2bc95825db81c24c7512f1ad912d47ccaea2bb8c4a2f18d3d479c15234e51b72fc919b42f8fd944bd12e44ed13a520513f55693e60e592f544ec38e4f9512f2bc9559442c6b64ec50c72f190f540fc06e0f249f368f99822bc8372089836216992a119cc75a1db956d19bc67227c866d3b9c15215a84bd35ec0721e4a12605f4d17018a0a1344c0d2032890d33fcc3e140873132acb663048c8f8448c7531ccc322f18d7a240a3a9304c06e8284b0303e90723d54a6f3868f123b747ff36b85f91f2c082092a5351f1c92624b98a91ceccfe1f989091cdcf0a84f46eb2b5a3211a7c8322df808e1f245ef3988ee5125c30a0e144930238b7e20c87c50e7cc3e2e3850a32e43532f98be2598403b578a4d254e400b16a857e34b40078948e668868efe3898e2a001803a00283523b28ec22b48ad60e78d0a2c6802e2cd804a44280fe8938d3a16a81b2125439f8868e260d48ec200e800a2c68e663b28ad22b58b360018e2a3bfa2520e7910a03fa24e00b8b36012849206ca5aa125dc4247e449315f85a634e8c710e7c3523998d110d4c3522b48e820d48ad600e800a2c68b361248cba15f803a00287828868a062898e663bf8e2a12784920d48ad62c68b3632e803e012878a0e78a2e2a2837e34c85a6082890e2648852014a25238985029458602145851a1098eba00186b60c8927e40f91da1259e2a7b29fba7f49d7e70f924210086ca188913d125cbe61ce44933998d7e3bf439f0d48ad200e800a014802e0b38eba2b58b362c6a21a3898e663bfa2523a08d7e1af8cba14085169458602198435300e800a00b8b362c6803e001a21a38a8e663bfa2523b183521a7910a35f8cba146859a1408516169849e0e786061ad865a476811617b9dfa7879e227489dd66f2852a411913d0e7e21a38a803a0028b1a3998ec68948b3644286f200f869e2818782001a3b21af89ca0c892e612491d90d4ce662bb803a002878a8868a122ac8b1a3bf8cae0d4913a1baa5b10d4ccae399803a0028ec600b8b1a0d486560fe435332b8e668418aee00e800a8868a123b1802e2cd80520128b1a38a8a2e3bfa2520e7910a1bc8351124c5ee4119e1d0e7ce6600e800a8868ec62cd8b1a0018e2a894839e44290c50e7c03a47e800900ec00639983be0ec83ba0e7803a12584921ff45d32b48ad685a449300a804606a84922318ec900ec5a6132a21a38a859a16a94ca00e439f0e785a6125d1f616f83ba0ef86f22ce83b2013802a0118b1e001a21a38a8a1228b8e663bf8aee)) (q (ReplayFast.packedGroup 5 0x67f867227c9a2a669924665e84da0d894a519cc5ea27c8a962a48a1a2878a2227f86721bf99fe68a84da1339976671846658a51f35ee97b23c497ad40fcbba1108b820fc801e108467327c85ea2ba8aee67f9a2a19c99c640f853e14b9a5e6788bc6110842234f801e586503f2ba8aee2bc96aa55996ba070930216f8d3647c467327c86726968c2204e8aea2bb8af22d9903e5aa95665ae849a0708ff24c08f3e16f925a47cd4d65ac503f2ba8aee14f852e69799e234d85b61a6912d19cd6da47c853e69745eb27c86062a4935633f8c3e5b684ba48684be1b093ea1798032008804a051940e19c99c668a99a6697997a13991f215299e210a841a2c3842e16d8cb640f8e8e17a51f35b69a5e2ba8aee5aa96ba23b8cd66948d925ac467327c93565b68c3e12e8a9248685e612f8022012940e0518cfe19c91f24ec998e13999554ecd3565b689f230f84be05184ba2a4921a1798022012940e19c91f2527854e4ec549f66084e667353b32bb8af24ec8eda50453b32bb8af250483724ec540f2e396e211b83f14ecd3562ba8af256188ee335958e3649a6d47cd6da33f99a268f91f24ec8eda69353b32bb8af250453572a48a7a3b2949e55e93566689a4e4ec91f3153854268f91f2677535755e949e4d599aa503854e1509a7647c99e5503da8229e8a923b293b350394a94d5d57a527867229e8a923b289f213c84ea55d94aa4d586564ec557b527867227c8aea2bc81521cc821a4918b121ac801e0fc956d55dd57666399563c78016664854666b5577153854255d801647c996555dd9ce3c799e952acaee2bc94aa56497ce4fa875e5de549f29e8a923b289f22a59a2a6969a6a3a695765b584ea05199c652784b555dcaea2bb8af25ad97325c2957633881ca69799a655acc4a1cc467327c8aee2bc867255996ba5a8875e4fa96a519cc9f22bb8af25b7957a55a93ea19c56df27c8aee1db87561d896ee4fa96dd5b5d97a5b59a2956ccaee2bc9252296920656c56eb19186f955acaee2bc957a559876655a56e330f83ba2868a1e3c78b8e2f48b455b6caea2bb8d7e34d56d713c9a595b3c4b612e8022586556f55b997265884ea65f56cb0ee8b8e30f911d491caea2bc9245143c14614356bf5af99f61359a355afc4ce13a9a1143ec3a643e567b2a58a92527566b096a3d1595c0c6045564f2c884bd591c25e06856370ee84c22cd805558bc02a06c562b58a9a5a10499fe13399c6004c096004562b13784ea) (ReplayFast.packedGroup 3 0x68a87fa27c8a962a48a7a27f8a2258a86fa1ad864269a9a623b18e9653a4a2319c85ea27c858a2889a2a65e96d61398c3e6718b8e0fc802259e84c1288da2a2a58a9267f86fe58a84da65e49ff164858e27c8af21ad9a6a9088f125c547fb17a858e1fe467317a85921638aea2a58a922bc86724fa86fe15685561fe89fe57795d633595e23c49a8527fcaea1da9856612934a33581c266b47fb2bb8af21ad89bd19ccaee2bc86721fe869a61846732bc867256d87521a695a919cc75e1da869a60b45eb2a58a9217a86721bf869a2bb8af2481925256c8a5a1d5983919cc5ea))) (ReplayFast.packedGroup 1 0x9ff3408cf62d149f32a38a7a20f883223447fb68984ce69346733c495dd17ac5ea1628672)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,130813),(2,17486886587565),(4,16309645560461),(5,16447354001037),(6,7154040715702963204),(14,41496696),(22,10492233063878159),(63,32946890917),(70,7047339142091398),(72,7048439730082438),(73,13766483845257),(74,34290131631),(83,34021165733),(107,27425579149),(109,2217218513295158569000),(116,1135576565281500757056654),(118,13353363513988),(120,4330504077833424924),(121,14321487258247),(124,3500961729889246852),(125,3735817413582200452),(126,1792492405704369972356),(127,7588219999860067350),(132,14179607584911),(133,4330504077833441308),(161,32932193941),(171,8953355324478126),(174,3843905110712587398),(180,28501422229),(183,8918235503498436),(188,14863981160072),(192,81555),(212,13766475702889),(221,10066995192540174),(223,41759894),(224,41759886),(225,41757838),(226,21381065870),(231,16524537583269),(235,10770410850248213),(242,10277415978813956),(243,66439877),(244,10278584209918498),(245,10280715587439108),(246,10280715588487684),(248,14315832778760),(249,8354875116201114),(250,12392635386500),(251,15692245061797),(252,15691170269828),(253,15692244011652),(254,15692245060228),(257,4602378477791957157),(258,10351220965264902),(259,6561611423455139883),(260,31858448013),(262,12530342776454),(263,15829952975015),(264,15828877659782),(265,15829951401606),(266,15829952974470),(292,31326309001),(293,48053902),(294,10492233332577802),(295,16455825738920),(296,10492234943714826),(301,12805221734026),(302,16105367754923),(303,16103756617354),(304,16105367230090),(305,16105367754378),(323,31855302285),(372,17416687291012),(373,16240650255405),(374,10774465836246546),(378,114357),(379,13449243306260015),(380,12806297577106),(381,16655125670067),(382,16654588274322),(383,16655125145234),(384,16655125669522),(402,16861283309733),(411,21311373730854),(412,8455124326085150),(415,21314999447078),(417,64317079),(418,61165199),(423,31328406153),(442,612804715951486085588665498),(444,49112234),(445,5660817893912503325),(460,31452124815),(461,26267918594622),(462,16592452820682),(463,20493313791503),(464,8425237270579340),(465,17556679805063),(476,17350255020724),(484,11406618723912196),(485,5840788570236004868),(486,11406619798702596),(495,15696548434117),(496,14595962014340),(497,14045646463567),(498,27417975433),(499,62247591),(507,1163827537165161588665478),(509,293118359199330689163209748),(510,15347293903397),(511,16860746704530),(516,5912387943879447048),(517,4511953607518925965),(518,4439755275993715350),(523,16311525660327),(531,15970888681608),(534,13353363512452),(542,16108059989642),(551,4511953607518947994),(552,1182643179879544151153284),(565,16245767637132),(568,8421595273057959),(572,11760047558270534),(573,11759150178277902),(574,520199608483264574796822),(575,11759150042745870),(578,16383207118022),(579,14321487285390),(580,16383207117966),(581,16383207115918),(582,16383071587470),(588,7190413071374861),(621,11970670340647492),(622,11970670340647444),(623,17475993411710),(625,17416820206281),(626,15147331848340),(627,34013014681),(628,16796599290004),(629,16797136160916),(636,8213310707406985),(637,17555470255266),(639,4367980327575576226),(665,561821585367793008491127852),(667,13449173917819502),(669,7786519121491432474),(685,16524007557193),(701,66441957),(702,66435753),(703,12815647582245420),(704,5857215541300956164),(705,26894721641),(706,5858697831980762146),(724,153381),(727,163627),(748,17487962428086),(765,12389946041485),(772,10280714513697293),(773,32273436840),(778,302780247470704457541506586),(779,10492439491008010),(796,16455819415183),(798,3948149370017293),(799,4602590272175834274),(801,1921456566119264700936),(803,5282166917628467244),(810,1034984972337306159629),(815,17349582624940),(817,16036109831814),(831,62215823),(836,14321487269511),(837,10280714513697289),(838,4602096380721852066),(845,17487022103726),(846,16448965138058),(862,923708835992394799626),(873,7444247202308596786),(879,17419644291804),(886,16524276779176),(887,300367173411734900641637380),(896,33887201460),(898,8883330580064436),(899,16383207119558),(913,605618015213882967109692),(928,108713),(929,25145464991),(939,4757210232670917124),(944,66447596),(948,8847524773337740),(951,13449243308649582),(952,13449243308649534),(953,16103487917711),(954,13449243307596862),(955,13449173917031486),(957,34291182830),(958,66974966),(959,66974958),(960,66972910),(961,34290130107),(966,11413562613336580),(967,44912293),(968,7081983121665035268),(969,8460567143602344),(970,7516303143849202714),(971,151333),(972,4257390680305859117),(973,276136600307031751799606276),(974,221977),(975,208749),(976,199475),(979,203529),(980,207625),(983,201485),(985,207629),(987,199439),(989,207631),(991,187149),(992,8953355324447911),(993,204565),(994,28506688165),(995,2292093695784418351),(996,219929),(997,17414668774036),(998,219933),(999,221981),(1003,219935),(1005,201509),(1006,11838980166788),(1010,5316783586016496644),(1012,203559),(1015,6597816280586419758),(1016,4830534738981950468),(1018,3681493428235425805),(1021,217901),(1022,22280833894933),(1023,203571),(1025,213813),(1026,215861),(1027,4263158111562269),(1028,16860476166309),(1029,211767),(1030,4472477100292630),(1031,215863),(1033,196407),(1034,211771),(1035,196411),(1037,222011),(1038,7329638200138283),(1039,16035037138597),(1040,8460567285438636),(1041,3212555556139852836),(1042,16868545252520),(1043,16524545183911),(1044,14041897835146),(1045,208751),(1046,32125832847),(1048,201541),(1049,187205),(1050,1145809833996674426884),(1051,16172475043465),(1052,208709),(1053,219977),(1055,219981),(1056,211791),(1057,217935),(1059,208721),(1060,10315903189158404),(1061,213845),(1062,6147422097700337724),(1063,219989),(1065,8382693725469743),(1066,7444245549811274778),(1067,6867784797507851290),(1068,7083676930625537058),(1069,276136600307386213720409092),(1070,199535),(1071,208745),(1072,8315216172447789),(1073,16447352950415),(1074,215929),(1075,16105367230119),(1076,7335878509758284834),(1079,203625),(1081,6133923488812677),(1085,15828877659791),(1086,20217631100425),(1089,6556823552086183),(1090,12460784367640),(1092,13273319565480016),(1093,217969),(1094,10915890115400214),(1095,8248834104050833),(1096,26757124263),(1097,3627909143811658884),(1098,8354392731622020),(1099,16448428265639),(1102,22588444703),(1103,11566118412328),(1106,4582213493045624375),(1107,3357093656912494134),(1108,313789925936394844847158679714),(1110,195449),(1111,8599858836490885),(1115,6867782594183586842),(1116,1182883750152432037950),(1117,15147331818117),(1122,16791486136373),(1123,2310120247737570400922),(1126,185127),(1132,24200636433),(1133,5318195439232651304),(1138,24200683572),(1139,27431622797),(1140,4185333084656269869),(1144,8424894881419431),(1145,16448965138063),(1147,3752987522033015338),(1148,17487005024814),(1151,472717057570163450450948),(1152,15965762909747),(1156,6886012573490376239),(1157,10915478337514015),(1159,14252095644301),(1160,22588444689),(1163,22588497960),(1164,11978411891727),(1165,8954172817078330),(1166,10351839440555526),(1173,18500448966159),(1175,20218434833935),(1192,6489131755068493864),(1194,8425382912039084),(1195,12790025185837),(1199,8460289044979849),(1200,10492235614279183),(1209,29976239753),(1217,16447352950406),(1218,10351839440555529),(1219,3608941315416666633),(1223,4829408358172988420),(1229,4204719950711295108),(1232,20149715357199),(1233,3717099735644167720),(1236,11562219534888),(1240,8458432946446417),(1242,14321488071822),(1243,10351220562611727),(1245,34291150495),(1250,16035036089990),(1251,12530342776457),(1256,4581226816920149567),(1259,13272487803773972),(1272,15828877659785),(1275,66942647),(1276,11974536395310),(1284,4581790176757177359),(1295,3377775690813640562191),(1310,12530342776463),(1314,4584113445245607982),(1318,6561189349643294764),(1330,17418301066408),(1331,7259954914582062),(1336,17338554447901),(1341,15344344267293),(1348,29979664045),(1365,8458015786717726),(1367,2217325329199181078543),(1368,15695473642133),(1370,32123213455),(1371,16247770126381),(1375,8460566881474732),(1376,150281),(1381,15691170269833),(1385,16860476164740),(1391,31317904009),(1392,16860476164757),(1394,4511425704489727115),(1395,16036111405223),(1403,8882971785615977),(1407,15691170269837),(1408,16034767653517),(1413,12805221734029),(1419,14041901505162),(1421,3356741605425482884),(1425,7365372477510276),(1427,15897598187146),(1429,5922471102452356),(1434,11567326370441),(1447,8953355323399339),(1455,16247771650597),(1457,8142874722520726),(1458,31854512785),(1459,6556273527836837),(1466,8808967901099157),(1470,32931145362),(1492,4263158245247005),(1577,199467),(1579,32928518309),(1581,27295045803),(1587,11759150178277958),(1590,34291969262),(1617,28642218644),(1703,41757835),(1709,49102489),(1712,6849983777411741756),(1716,14311925762056),(1719,2199347737119679861256),(1724,34291176167),(1725,605636461957749980307535),(1728,26268053304887),(1733,66968763),(1743,49114783),(1746,2310249451334429213),(1747,203557),(1749,5552840766824147476),(1750,213885),(1751,13449243309403679),(1752,8812748281562271),(1899,315003635309511657254333210132),(2043,17338554447889),(2059,4402806243819298876),(2088,10280714513697284),(2089,16654588274325),(2090,4830535842255608324),(2091,8811378329066123),(2092,13238136269205017),(2093,49102486),(2095,4566173758384342178),(2096,26488166565),(2098,13378874294433309),(2099,6597218146119605291),(2100,66974903),(2102,8495681052187332),(2103,17271987721866),(2104,16383207117454),(2105,17205013863066),(2106,17411172293274),(2107,27836912270),(2108,8425243860378778),(2109,4439367629423348886),(2110,8847113526539938),(2111,12806297577109),(2112,8460704180427947),(2113,34022744781),(2114,22989052548),(2117,11841933744778),(2118,22183746186),(2119,26486067365),(2120,203589),(2122,6577932495658161156),(2123,27432946341),(2124,153357),(2125,66976494),(2126,13449243309435966),(2128,6836922120737924),(2129,201515),(2130,153383),(2131,34020367035),(2132,16524813650088),(2133,26488164517),(2134,199463),(2135,8883330312688812),(2136,41759897),(2137,211839),(2138,15696548432516),(2139,8460704588861608),(2140,16524007002279),(2141,16309915047562),(2142,5858627669931890732),(2143,58027679),(2144,8882986295580325),(2145,207685),(2146,33603544211),(2147,8953561618435246),(2148,10527142423055887),(2149,193335),(2150,48053914),(2151,34022746317),(2152,6838640511356036),(2153,4602202831495201954),(2155,1884671447418029488657),(2156,16455825723560),(2157,32805067465),(2158,16797136956100),(2159,8882986311865004),(2160,7754814357316236),(2161,16524545215656),(2162,14595962014345),(2163,16797136956052),(2164,16796599294612),(2165,14252096437905),(2166,14041897310852),(2167,7190004537305741),(2168,8989294401258658),(2169,34290089622),(2170,34021161147),(2171,4512334934207001),(2172,12254112180789),(2173,34021161115),(2174,64845471),(2175,16035842445477),(2176,8460291593556135),(2177,8812821709165722),(2178,13238136269759049),(2179,5660817893913029149),(2180,6777926045398511669),(2181,34022730421),(2183,196431),(2184,8989020060222626),(2185,7444104398663094806),(2186,196473),(2187,8987851014889122),(2188,7189451020506249),(2189,213819),(2190,5606774698519847962),(2191,577218187818277337052182),(2192,2256064280956516889),(2193,11971292707437081),(2194,6129301867162806804),(2195,58029746),(2196,66976439),(2197,6849983638758520373),(2198,6849983639429609013),(2199,195357),(2200,1182847685961388684853),(2201,4511425704499190426),(2202,1182775522676795550228),(2203,1182847684174137814581),(2204,8600134121515673),(2205,16593392079502),(2206,5588619561847771670),(2207,34022742221),(2208,4257248285623089190),(2209,14870156486792),(2210,23380884744733),(2211,13484425798537296),(2212,7754883076790411),(2213,14321487286926),(2214,11839114384521),(2215,17411174394522),(2217,1894291770786889143430),(2218,13238136266076215),(2219,11056628142729757),(2220,34021171917),(2221,4566174034208326818),(2222,8918925657080994),(2223,4477021453314589),(2224,13238136269221943),(2225,2264057218816747327624),(2226,5849409927274025),(2227,8460291861991589),(2228,195413),(2229,16731106298024),(2230,5921439235773062),(2231,1182883855705544096821),(2232,49102478),(2233,25144671889),(2234,8318658069502604),(2235,8177645567419016),(2236,4439684908055106198),(2237,1130697148568463250890378),(2238,7047339142091396),(2239,12389946037892),(2240,25140472974),(2241,13449243309437550),(2242,4477021444127257),(2243,1182643179880025184868996),(2244,11839786261130),(2245,16245767606917),(2246,6886012574029374031),(2247,13238136269221911),(2249,16447085301386),(2250,66972859),(2251,12389946035844),(2252,13449174320472655),(2253,8177644761352201),(2254,8847524772546700),(2255,16589230019214),(2256,64831130),(2257,605636479971939107771462),(2258,6592008729212053),(2259,15695473642125),(2260,11795577819421758),(2261,17005708940430),(2262,8460705125734572),(2263,5154901806030795798),(2264,14595961211524),(2265,13449243309407287),(2266,4566244057066866828),(2267,6777925766079606313),(2268,1040879735324729639508100),(2269,14595962014349),(2270,8460704180426383),(2271,16383207118025),(2272,11839114910340),(2273,17350252153012),(2274,5216094586432029),(2275,27824827531),(2276,16313948932740),(2277,4602202692574348450),(2278,2310319747458951711),(2279,8878298862248492),(2280,8988950803874978),(2281,8460704723606695),(2283,34274632858),(2285,13238137075853400),(2286,8948667606426156),(2287,4602343361617167522),(2288,33193538702),(2289,8988604248200390),(2290,34288793263),(2291,8811378329093786),(2293,16103756617357),(2294,14821433013202457),(2295,13449243307570735),(2296,8460701360267407),(2297,8388132652801695),(2298,14038137640073),(2299,6886012573490379823),(2300,6777926045398511701),(2301,34291180207),(2302,8918237114636996),(2303,34019068597),(2304,2310319747458951702),(2305,25924455921207),(2306,17488603836956),(2307,66957983),(2308,16867872843956),(2309,16103756617349),(2310,6591733046523018),(2311,17483235129940),(2312,21246320760),(2313,34139075191),(2314,6147422235541944380),(2315,12390752133172),(2316,8953347378049588),(2317,31856872077),(2319,12803068993594),(2320,12528191086646),(2321,8213862748890262),(2322,28494066265),(2323,8457048471433786),(2326,14592721089141),(2328,3507191623456684013613),(2329,150285),(2330,8421869882252938),(2331,5990147281411629),(2332,8566326961477804),(2333,27829026458),(2334,3507191622838208723003),(2335,66960031),(2337,17479206497820),(2338,7259957204163206),(2339,1127433245840100310554),(2340,23529862289),(2341,17273063564946),(2342,8527493062551195),(2343,66968779),(2344,34006197402),(2345,25145466541),(2346,4400728506266315293),(2347,17419645335725),(2348,14587878455833),(2349,8953342546211344),(2350,12526286289433),(2351,8953343619953176),(2352,8460701361315983),(2353,4512334934207005),(2354,66942623),(2355,271296174662301883736263684),(2357,34022726317),(2358,19358824985),(2360,49102483),(2361,4261370867760654),(2362,4406369501080095),(2363,15969947823752),(2364,4400517396003831310),(2365,8988401584932002),(2366,24196966425),(2367,24199110708),(2368,86580),(2369,15147331820165),(2371,3736136272356904068),(2372,4602165716924056724),(2373,58029738),(2374,4403268670215762066),(2375,2033040464988504666258),(2376,17548478867635),(2377,8460704186473646),(2378,16524806555310),(2379,15147331832453),(2380,4512197495250461),(2382,14045251968653),(2384,14592727393421),(2385,16310720352421),(2386,2183901134749723156),(2390,1182643180091755000307853),(2393,14592727389828),(2394,32126884011),(2395,12806297546803),(2397,12392634585732),(2399,12803066852381),(2402,16448965138603),(2403,6556686081874475),(2404,12527383637021),(2407,11841665309322),(2408,24474890292),(2411,32123213450),(2413,28501960856),(2414,12392635386509)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35017,get4 s35017 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35017 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268a3cd6f7ce2e87487b22829bde8785cd721a8911734ccae3b35cbf374a2c16a4c86a6a489196dace5e3189b6972ecaea8995caf1ed89c9728c8ba2298909727d0624365c9321a895a8df5c7f2ba873a71bcb4683ea20571ac86a257a3c52ffcbfe2115c5f25ba3c5710ceca3b18c923815b536d49e7610c9f0d1b8c6e245e5c3f1f98a31633ccd68d498cd70ee4463015c373989171706cbe68aa404f0a689b900ac02a01382c9702e0ae06c5c0387389d6293a12d5a9d6a63be5bff1ed89d51b8e2361b85bfb2e2a1696fce39a5505bef4158fd945cce1a45c5be702783e902aca560af80a96f7c3be0ed86956f5c3be0ee86f16f2c1e68685bb769891366d697656e6c2ee1d8a2796e5cb8a2e1a1b96e4cb8a32d536b25893696e3cb2232d5b830bb83752cecb3a32d5b7b1c98a5d6dac71a3aa509b2ae90996c6c9761e788d16bfc0be0155af7290a36d6bce3722345ae722ba3756b7cb5a0f65ad728ea3f1297cc622975aaf032820902ac7ae45da50694b80a9652caba6525a932838ab1042c79e293912604288496a3e4ea5395a8b11f8c151dcc9ca1dca1cd696c9e6696597731795350bec2fa65d5a5f6978ab169eda7a91698196a1ce328bc47bf2e287bd6a0ce1e3915a7b181a45a374991169dcdee3798b4569bcfd23d85a632f989e1697ce7e57286fe3148879696d0ca8c7591f803888e71358272c38d315dfd91e5df9825449c7864495a532e28b7621157bf3d78f493cace2e04a49eb27a8f29426c29e4264fcb2b097bd3cdd0fa02d8fc9385ce163cd5a4338a8ef568ac96a8385a27218908242a89ea63358033419801686c09660e5a132c3a38567fd16e89559f72c68b3e37f591f5df8dd264759eb5b1842538dcb1a2ca8c05085cb2a2cf8e360854c032c68b2a30055932ca87862cd878a5644b2f2c78b2e30159e728ea26966cc13e66c59e361887625ee59cf11a9879672e4ea61359b302f8209029c0a68d859af6bc94c9376cb1237659ab19499a702783f5666c83e30559930279845663c13e082598309f85fd65fc41a10780ce5b1597b29282e60c659771f896a165ccb1691c596730f84c1658c76e1da975d657e22a88259573508be606d594f09f863e17e594b28ea24964fc50294558a32dea3863014dab36a8e89627c0be04558872c48b3237e587b2e5851257f587738b8f0161cc51a32f586f2e18b8a275586b6dd8316773586728e8a4262e585393a9651612cc3e12e58472e383f9454c9661f6915160ecb960fd583760d875e1db977160dd89a1d597b960cce1a8b7580f8f69161600c96e24447eb1fa89195f8ce663b257df0e593995f5caea1f696a15f3c3c679557bf39797bd342ca863bfa51634285aa00557bf1c6a4615eacc6a05c88915e9c7da077579f031811d5e4cb9637f5787244891a1f68991572caee39f95ca1bf577f3728dce603577b2c4a4115ddc48e1b8576f45d8329456d15a27848f733788f55dac01e0088209444d11239357673738c5e29757637e8a04a1339e915d6dd0a73084ce73757575d59f7a7f586ce7ff57575d59f5e1b19f3d5d5c6d21b29fbd085c7862688a31078c2162fb81e10bcca520ad82f15d2c92254857472c48b22303573f95183ee2e58ebd5ccdd8e7fc89b280154eb280a2854d5c10e4d594e95c2c0be020811d394c942249937d390d17a88d86dd041ce1a6bd4103040800204149e339089e239456f73868cd63baa21e23d56e325aa2955b7ce1a3988cd68d14feb38b8e2617e4cab13b8ca924cc9323fa56db2b0a4795b5c33a923511f0ee911d486cc3e48652133889211453e44a643514b4538ed64524da7292a2a9266c99a369566b1149669127cbae12751e32f191e15aec08a95d56b7054a4690f4c3a20f4482f140882d238c56e23855c319795c1271ca4e27156b339ca2155aace1a3b8491724589121faa50d5a9ce2a389a1e28698efd5a8c99e83d567b2ac81568bd562b0d18af239c8ad62ac53572ca8b1a3039356301509b375909a26e561b45e9b5a6b055675599ade10e843e77c55b31e08b3e2c68a52272a1ba0b08dfd564cd2e246558f00b8b1a561c46a0fc557b2ab8ec955dc69a38155676da9f1610c9e852c1cb0649e535725f93551b6cea25358b2a16f8b36012858e16984be2cf80521ad86aa17e80061bc8d2e48386da49f922a493a4e649054eb1e0878647bca56214503b40e91ed535d1be0e4919d52ac19e527c39a46742df00b804a06881b225e82dd503c3c243084ea3cc4f9f3e783694face723b2524738b92454ecc95e0b7c7821e282dd4d5c7821e193030438a56212525b1e287868f1525311b9601491c2fe28c521b1408cb9481cb4629c927d3acc3fa16683f53a8d1ae0e391bd29ccf124a28f16001928121dc6b648a46db1e2878606e81ca2469269077c1de21d890d1b5c6da29c86d5297cea22978eb144aca4a901a2a9340c0320684cf755c93f60e394a52a3d5720e393f5296c01e00c81a9288c09a2e29129) (ReplayFast.packedGroup 6 0x20280662d89e5a43e8c6646d407b01e8795030c0c20c78115899c48220c9d3d880c45688045db09c85d93eec13e3ee50433639041561c08a561625f023a3914d7c88608f935d377c656119a545370cb32330499b26c807a09c8da21878ddd173ce1e37085ce26662573d98181892c55e6ab621f07a84955eac8625ea621b407867d881caca1cba461878cad632b93e9874c3462ac404f2af804d753e49e7535b1b00c81a56a4cad22ac47ff2b59a911e9e25e0da42bb1bc86fe0d287fd09eca863bf410b1e98aaa2a289766519b1a0ad827a775819204282b91e9caaa2a289761e9819a2344eef1d68ce23988eed86acad632ba369524c90234d465f2e5865d51cc6b63fa546b5a2875a594543b51d949251a876e1d9943a6cf9471864cf1259f613f1518eda5895d5b2d59d59849c34639f86fd003cbaa309853200348232868a0228a8a0e91184822088c09844c47e3025de77d69ee214b9d0576addaa779843a6d45dab0f0843e6d45a43107912e6904fab2b3879e2334ae78159f6a14c9ef123fc2063bd8aa62ab9daa24641ff3ea90863e98ae61f581ca07f88fd843c0ca15a8419679cdd2679410724d81056e3e1321265a5b38786de88f9a5a40c40f741c8f5603d52472bb924564ec4360f551ff13b8b6647f591b2c39b8d5dfd77e64e982237599195d3c6d214a866a5d357073368ce25c160ff4fb9de29628ef583ec24e0e260f707b8495652cdca832a2d265260d70e69329831c3924ca605f817932982ec02618059af39999ad829c46e87f6077562838e4ff605f0e494b9803ccfe3b05ff32bb8e2e28c8a9e3be5fef324a3fd33cccf28df5feb0c8808611e82526275fe72d984ee3045fe3072a4f173dcaca1cb9cf57f7c0860b65fd7115938923ec7d623e502f1d6977640ba3dd390c5ca3909b0131fcc7e35f98d9699da6665f9f055ddce5e1c697757f4d3767f3caae8665fcb034842145bce5e45b8ea567fce5e172871267f5fb78139e567e8c4d67da5f7b88898d97ddcc962d14edf3968f0e3b75c371d69c3542dc77e42d5f73864805961bd86e275a1ce2318a4e8d352c330892c1794c882201879178ccc162de86861908dae301a4462938e05787cd8e14688c63c95d871328cb975dc8c64865a8735388ee252481b365881a3055123282868e44853430bf8a566a1512344884260338a310f5d3420f55d3f00c8022047462b363a1c5186c62a7dc861a189860a7615d230d6835e6f3462b748862a794861e787462b183862a78c5d237489d261849d3d186df7275d861a7685f7318b86221859fc17cfd5e25798f0a57a5f3b50d94323c2942d26fc9be6f1d39e3c2939926fc9be3c29fed430c03200881153ccd0c23cc84f21379bc57cdcd4e5265f2f0969f2b020a109210c32621081257c5c8363055583019958203e5f130758f763fb5f0f2d683d53f6cfda3fc800f102800e1265f0b2ab83895a3cf0e5a3512702fa4890adc10e2958ace1e7994625d80aa21282b644981928a4440f135840d7bfcd8e305506b368906978dc2720aa5d8b7bf9d8a750860e78d5d8b188860a7625eff7959da61859fc57bddb3a202a01d7b4c04a00b81a9193c64e8295ecf21c8919416c5764168bc6084a52a34d8d324dd8b1287858cf24998cd5bdc9265bd4f9f3e790a10a0c5f283f82820ca5ebb7ae985d6edcf166ed558356083d17b2cf161ca9bb73739bb57b1c1521315ebb3c598557accf165775eab0d1a32a6c58a2e55a83897a4cf0a3c599296b5ca3a6024ed77aa8a0660596b61aa82f60df8aa23b58af25f69ad6149874a940997e7a49f057abc4027c15eab0bda1e56b5c2f60df8a8a0c0981e48a9226534974200181f260698165dba45a38796b6602a0ca45890ca6b55ea30228b820fd57f7100874a7c156b71aa97f65ad96c216a981290c8f1600198195addab65ad8ed690c97ea5f68752132859216d99569639e927aa56b713282f60df8aae6ad97ea5f6981e3bf96b6159a5025d0a58e7a4874a7aa5e935f6974210096317a1e50258c595705484b55fdc55e7a141b765581b62fb97f57a1c0ca1aaa502106576f29482be5db59a70ce82ee1d38375197c65e6695e7702c805e08880f9797cb4e2e9880e3588bf1796cb5643e9e2f1e49e2b4188fcd789c34639f8aee697567b59ea3c1788ca5289c5e0f37ca2b1313cc4e1304c3730f8c361bf5dfb00c84213acc08a3ac5df301a836605e583b195983977ac6221859ee21a09fb9778cc4e12e5dd709e82c976ece1e6e65dab28a8389764c2f60e15d831d984027bf5d7f2de9a123035d7b0178b4e2239d5b2028791314cc5212f570b8689cb9080c2021fa48f724988f5299c24a5c24a471bc8a651fdca461fd4c2b3088c29755c99e9565d5338ba3a16d8dbd66d85b936e488d1753e3563c05d47293885173cc9c273c5d3357099923b35d2b1e287822375d1326a89a617e47eb21a87e973dcc623aa5cf385788dd5e9c96a5e95cef1db873573acc6a2245cdf)) (q (ReplayFast.packedGroup 6 0x46b8a4a69f836a0018d2a4a28e623868cd68c6917a45f9096300a3620b392720a6804e36e9d9e1c591fa52aa1a9300d0ca292927a29c8b06393436b49a940e69f91ae46f833649e8a724a08e5e1c7a34249c8ace52792821e0878a2cd8b1a0da88ce234819e32d436b2b2927a29c891e25d8c022c192623698162067825e22e91fa73d8c6245a9b663e683160da4da72928a721e0878a2378c563aa916a4589076432881236980ee49086a64765a7f46f83362cd927a29c8b1a49988622498ac6867928a001928232c871e3179a7e42b619f2b78e62867540f50391be46b839a16f919d8d8ca4e2b4878200b8052272a35686e540f16f940e012803e0bd8386164820d864e1925a2635737c82c942bce5e2b7886242b63532b395b18d1c9a21e18a5249163430a699498c7c6da471630f3a891c5503d4d64714f335038f317a8c71e5b6590339c9901737ca5227259032bc834673742c329482c157cc4767a84a932a78a9228c41c34e995f207099018c0ca8a55e62f339ca24e3b2537b2b4a1b92d7c17605a93791ddc7762d784a18b7c37257c62d315790f589ccfde4158ff1875cc1e89c40033d98f7606080020735ec30f9a1bd040c246203810160ce01e2239c614fec4fa561447311c98394f7d3fa4f780e658353fb03880ea4fe570f3c29831053c65605383f15c1c3166ce51df47796ef16396ad477d5fa19991de1499ec2100887a7c1874a1d9a1d65bba2e207b970e16f970634d9f21875e4ca5b951eb07ba1d62aa8381477c58e47795fa0ed887a8b497f647a62d301183be8b9834690662b30ed9ec18abc3620d79bb129bdbda0d89e4523cc1ee8b847d71f5892e33588f229b62ab0a9a2a9226cab2226a30d8aacabe38699e50fec0220fe42c30b089d107ac1ea764623b3968e1a24988628cc8cd627aa345867ccd68678a6d42bd0ae5b661db45596d9867d6de27ac9ea45e5a8328e8dca6a04f2f3cb8d155cbc09287682cd5c1c8e65c18cde5cb60bb2818ef5803e52e5695e0f7168d4a7155d5b2a08aa63b25d532b5a3f96a8c3924c4464f36b864d65cc2ea446572739aa19e65c530f0199d59480d87633e9d513e5c4023e5515302887c124cce720d186fe1bea0b68b88686803487b21e95fa24c971a2f99716164887a57e971a454957224c8be65c585be4c48392529515321e95fa24c971a2f997168c0887a57ea2aa5b496ae10091f64548006932971e5b99ec2529874a1c79ed5454d4a621e95fa24c971a2f9971638ea2aa5b496ae5c8876657e840247d83027b09f020e696fa4fd8e861ad915104ae3f604a8aae8d04eef88e866d37dc41e44b8bca3c0493324c94a5291c41e44b8e2a63649333bba2d224c85925c549333bb91f647e97265c4899e8b78aee8aa96d28b4887a57e89325ab84028d493f61ad8a5265f95721d8971a5c796c25c59efa93a8dce5b99f0239f8b7a5a949333bb91f647e97265c4a2d28b7887a8aa830278386b64fd9ec21ad9fee932a47e291a1e60df8a062898e262aa8aae1808efe24c82c68738df65a9971524cd95657e81da3ee989e24c4a477b0a4ca7fb995691f95fa2828a2a28b8efa3c08aa639d860282e81da3ee80c224cc5c235f8d8a36188da2918856480930e24c9aa182ece760b1a1ce37da1a65c55fef0e1838228b8aae3be5ec3107947a1068b2a0078859783c87a3bba2de93297265c4899e2bba2aa1afa522294997e8b7a1622ab8efe93282f66a784b691f95b25db81da1708d8629192025b9572b2948af20bd9d925db821607c4f971d29ec13bbceee21ea2aa57e93f61ad80068ac96d23e59ab616491535b097225b996ae8bca2ae172840240c901e19b4f978ac95720e4a3013bbe2aa5b4887a8aa83121af972657e82ea5c691f647e97122928e1e2b496b237ca2165b98ec22ab8e6a399a2b25c89fee7838f960a2839a0e3931255ca4925ab911a408901e3e4917e0c68eee03b970245496f13e5cdf22b48f962759c028e4a0ba19857275caa2aa8c797258bcc76616496ad5cae2aa4fd86b65b4971a387a2f25b057278ac80068b496d25caa2425c963530e395718d3c3924e162f30a9a2f18c8e5464048ec18aae2aa89494a68ac86aa4fda31f0e6a30316f93118bdc39a4c462f32afa5498aac6aa8b4a2de38b8efa2aba2aa4fd93120e5a19a55c62ab16f971521ee2f294086ba1a98e822678ad233d80068aca2aa2bca14e39c834687a8eca30d86fe2ac86fa057868612f887a081a3018bce2d216d97158b7d71a5c88f0a5c762ab4fd96d25b997220baa2a98b4e39e5c662b35c6a3ba5c562ab40694a58a8cb7635d8cb58a4c52e02e936e0738f763f552ab30c92a9844c826844628709888ae06b48a302688a189ecb7e8d35f137c484a14c1c5624c1519b2e99199435cba22fc90d6856853243e519b2fc919a4db62733538baa23b81d633a90563de40f702c80662d88806794823203d626b294a1b91e5c43a1e551b7020825a8e041ab72481a91e5cba6) (ReplayFast.packedGroup 6 0x66593620909969040c10211f99420188aa22a78a122db868a67699fa10c83ca3eca15a5688efa1bf946a5874b6f65086262a88a1666585a60e299fa08b83724b547bf08b83724b641036509a0a0408b6e48d87bd2dbda0a0409942018843e0f28fc642f8b5a1898b9e6818b6e6858ba22fc8d46683851a1ef4b9f0409942018843e0f28fc642f8b5a189823e08c996a665851a6838d627978bf26768b9e454c44e8b44b6f68281026508b6e08b99952dbcd8a6828102087994210fa4c22db87bf08e9969040d942018843e0f28fc642f8fc23d48f662d68626132976668187be685810203e80b202d9996676844e15d410336299421fc923665a810221f818204c9996095a3e1040d9422029a0248d87f22678a1627e915266d832a0c581011efd9420188b5a10f83ca3f08f523f190be5d99a0618983c25ea92361ef85215eacba22fc8d52688576720380fa02c80b666599da113a2d215d8b9e6858d562fc4b6f18984ca21f88ae3a89a011efc99e1fc880a68088aa1ef43cb18984ca82883ca2db8b5a1819a1e66c9a09568c526159855e685930a676523726797a9416c80a41646275d98dba2a88a9e2a68a1229f99fa3be86fe29c9a223b199f23a5862648d95a260a875e5fb523726989aa1a6860267b86c648d57672a88a9e68799f25d9865a19099b667b870267e835e1b194fd5d9da1e5d98b86640c9a62678e055d9d9025d999f167ddd3e06859b3269899e56c590321e9a214a3cd7e2b0cc3234c410365a8ac266599b60d6823a040928e0959a055eac7f2202880e6809ae668147c32a6899e29f9af21f0536302089a226a813e6bf49872619362681576713a84ce683526308c926152ac22a52a5263220926133acbaa4979bee33a56f72c38b1234b56df62a89424d956475919c8281e888a81f535f201935d591d64682288867265647220888e72255cb00d8042082474334b969e1d055b32de8e05564cc2614c930a8528499535c05e08f80f952ac0ba52a4e4f1148e4d498d262201a1224229a8552ac54a04ca1d5527dc5a79384ee811540f2008ea14ecc3468eb535760483c659f5293362a4c1448ca2e44851ff01b91fd416c0667964eaf0ed90593a8c07e3a84ac30178ead21dcac221d40df3c480dd266cb6a266526b38ba0fd498cb62794440f2d9840d1e6cb721e6461f142a181176c61e176525b30ca2a1494c24a66c4cf321c8cf1210c486210407b2da8079491cf0a8c15243564804d11cc08a11c451f1449251004c51e0044c530578c51479d25a01351934ec804d3b9c56a43d8b223b950c71e09bdd42bcf125b74d1b3469875428cac273a5093292a21141dc34e5724f9b3c496f53e5cf165d94f3b28e9cbd1e6c07e1e64eab02081465914ea32dc90920f44e4f031930538fe0927a5843e6dc4e1702786520fa457715d90c5369cb668284cd3333a4667f94ccf01b888a08a818132cd39a0e6953d300d39250a839a54d48ff23f92b52c1d2224a44adf2b39cad29ccaf22ac8a160df49cf0ee8022012815221649b70fb83ea2c48022130499765584b60d0838123fc39a4dc48eb2d98d1521dc92a5ea48672748ad9204c39a520457315c91e51fdd5da5798dca578478f2c5a2d51abcd2623f42a3223a01d086c5261078f95013c2a20139282535821a1e3927e2ca8b1a1ad86ba67d922a4d591da3738c0e4988bee825421b1e382a21ab804e0db927e49a8b362cf8b420128b2a2c6803e48186da4fb9282490927a1ada3ca67d922a086920e3739fe11e3cea201346db4a08f0a4a2436b27392810c6cace73c42a31b6804f013924e1e391ae46f91c60c682a249c829a00b80520b3926a2cd8b2a001928a6cf92420e6919e8b99dae483431b46f878e46b91c649f926a2b792820da92720a68dca89190a23ce8a4a1e087866cfa0b64908a0a0b88e1e89087f60c68bd68cd92610dac78e0da91c51e3d1c66ad86af013924d0dae0b62829b3e1e080520a8836a1ab8782274a1ba1dec63e89346af1ab865a27246af5bea24d0dac78200b80520b299f627442a32b499010a3e1fa3c1404f013927d037ce628c6404f503926a2b7927a46f8a720cd804e0da92823978aca1c78c024a288763348cce32c92722658a3a372994a832828e0a8915645a916242a907642790ca21988ea26d80de8b09241037ca3a49e8a72464877a268878649186ae29591da2c192622048e3e1e380de3854cb34a0927a2cd8b1a8d1a35256c92424998cb22a290ae317a162695874e471487746f836a4a0871e2b28e5e0138336503927a29c926a2b7887649ca3524998926689a1d921dd1be0da9282397804e503927a29c8a3a6d28875300d28229c8ade8cca23a45e92666d6a3523a989cf37292710dac04e503927a29c91be49a8782001928a0da8e628c6927245f8a522738ad2432a1ba48a8dba9319a6249086ae476436b46f804e503927a29c926a4a28e628c6917a425a28a21d404f46f8b36503927a29c926a1e0802e0148b2a))) (q (q (ReplayFast.packedGroup 6 0x1c48a4a0ba85ca387874a8988a6288f46270a7831252e9fce16286bd0b9d0d23f6429f1888e763998e7e54e945a53f82e693a8712539829e37f8b922e1862654d86a65208be63c58dce5168aa62a189e244d9b5a6de8f96529951a237819e1a5c3964ae462739f94fe0ce8f2a61d94ba341875654881ca0dd8fa288d9776105c5aa529429f0a7862239f94fe54e945a93a94e638b82e637391be46e831239d8aee105828a66087b254d8f2a480987652e8b0e341875654886260728a0a1a99d1a43d86951ecd4fe93a94e61c487b21a994811eccf163739a626ed91465468f9286d997a03b950d105c62239f94fe54ea4ea5398e2e1c48dce39d8e662a187722758a02293950e1ec95363c58be227891366d68f9654690c681c875652e84163478bd21a98c151ecc33a46f91ba944920261d94ba1ec8cca341875654695225d288f90a7c62239f94fe54e945a93a94e61c48a4a37383123998e560b48e0254b829e4269db23c5875654d8f2a52e47ef0c4a5a11e9caae2a1837e0c08a0a94646231888e6654f46232ab87ee85887ee1888e6639f8e561aa87a5268cb7e2dea1b91fbc9a21fb8e660e395e5268c6221fb8e6639f8aae395989664b870e0cd89a2924a19a0df97b661782e21d285ca387a23d268ce6632c47ef39994311e9d896579992e617870e5b546272c38a9e2a1a51a86e803609d87aa1fb46233999819185d64217296510cac32a7b844870a793c1116ca521dc444b2b283361e9a0c90f2c52e14f9ee90d9db9232f432b10f9dd90b5c2d28e242ab2d48c2d070c44a4f8410321f8ff901edc9e2fc405701599ba119805666e8aa22a789a626a807a18e86fe17f407b01599ba040851668399f2144996a01e99422a78a9a2678a7e67b81c2194865666d9a1e3b383663a7899a68080a63e2823a23689764b141c301599ba04099f267b81c22a78aa21c08516683851265a8a9a29fa15668088de22397e61b199f9070c05666e860e18499b61979a1d040c05666e810262b805611999b9040c05666e9a1e04084660158e1666e410301599ba2a88a9e26799b6119a11e68089b20409a0a580a0a665a863a67c99ee1c0836626694fa1c694a1040d9b601599ba119a11e68089b201e8a1627e832a28389fa01e8bd62149942680880a2678316505407b01599ba022846a2a88a9e2678a7e60e9a1e01e99b604095865aea11e2e3863a6809a0e3b399f267b870226c8e9e266988a1c5971d040c05666e807a66d808a11a983a6878a9e2a6899e29f8512145996a67c9a0e3b38e9e0d9953226c9a020298f8a20a88d901ec08a26789aa19483220b5405701599b648d8101015c0566878102189807a676857e031847a269899e108938e2c3957501ec07a66580761219a0a10d8ba602e83ca3eca15a2db41973b681c101ec1020159a1e09480be1219a0a269899e01e819610b843604599da157a2d24e38b0e1a88e05065c10211e80760f28fbe3e1807a0408056687825202f81160c481964d8996a0d699f2188946e78d864267b419701d83ca3ef8f860ef99ee09c86160aa835e67c407b040805668782522a88a9e008808265a835a01e99f2188847a51b864267e870667b86c651d407b1219a0a2a88a1610d99da0dfa249015c10201582526658056087862613280761219a0a2d6862e0f68fc23d98102096996a04c931d015c62613280761219a0a2d6862e0f68fc642f8fc23d98fb2856810201e9a0202392da06599da10d8ba611e845a4658b9e040862613289a226a80be4d8805665a812e060445b1219a0a2e984361168b9f66580ba2dbc40a15099f9116c1020238486682899e02f811e1fc882a0ac9a060908d6265a8a226834197040808e0ed845a031811e20a9a0606582362db419726889aa040808e0ed80c6015812e116862613284866828b5a0f68fc23d9899e060996a065a16a2c38b9d4b6c1020238486682899e21fa1ca85a9bfa1fc882a2c39a0e6818d620ac99da1168b9f04080c610989871aa81150accb5a10d8ba62fc407b18984ca01d84866828b5a18b83da3f0a1863ef8f8604089b23fe807a1fc847a21f899e0ac9385121c48626199b50acc12674f83120ac816e8fa9969121cb9e040899e1a79a022dc807e121862613289aa0c880860b5812618187f220f83da6818fc286187922208886683851a65a498767c8b9e040899e1a79a022dc807e121862613286220f68fbe3e18986681883e04983120d79e360ac99ee26c9a1e19099b1261c91e18984ca040899e1a79a0201f8b7267c86220f68fc63cf8fc28618f662e783c22a68a7e26192da65a852223483662218d8e4ad8792251951d4b6ca9a29f8082146813e23381a5261c91e68084ca2a68a0e29f999624392da65a851a68388ce22087927cd87f26858d8626152db08a813277c4b9f040899e1a79a022dc807e18984ca0878b9e65a923666d99f2188825209983da6659a063f08132221a25548dc99e26a832202182cd2e7c25a0404b6f) (ReplayFast.packedGroup 6 0x2e08c05560ce2a3c1557f82e997d0d0c0be084820e0d0a16243055330d186fd547e1925a0549b2c9a18d51dce5a58696a951ac6f292586fd4ddce722b59cd1476d476556516f02799822c583f544fd1da5a48f125a64b070cd916d184c612581960a1d49625184c6121d6874a592461358f8766596460f1838b0615f85a6166961e18486be44f955a1d8964144fd61e6ad946a001832e5a146131aa913e6cfa19a51a8aae4dd460f169859a18386aa48b460f52683022c185aa166951e6ad94fa17ca00a7f69632184860e182a07276d865e79b551f2c18e55526c59a526955953ed68286480065a194a33c5967d526c59a169947752083924bd4b0716685a61ad8b0616685a6204c8124bd54172c38b2293d53db721835a76f51db3c2968d0cbd4824d893da0bd8386858833e0cb8a8a59096525a0967e3c591da1ad9631476d1da4758aca0bd8dce40399fe59d874a5db81f258753db4d882f6858833e04aa1e638986021ad96521c79642594961e185829d4f3c5ca0a753635568e8e0db94825a093620e393cb1ad93e54d8d632590968661495594c7ce7e5a952db295a2ed185c61658c523712f8c5212e834e2ac4cd313b8cd1480ca1259e51bb3519499465cb6201c8791456c152083514f2d6843e82850c73098532126509b2c3957d3f6c13610c84d25644f372bb8aea34d4ecf2b588d939ec05e3cd4e77093a489399cace8ba4b9f2e0846e3024b932e0846e30148fb2b588d11e9ceca2b581a5188c432560431b0138d3288b8d29086c7a63f6845a23e821a1888b920c690c63b3803a2b28a4a0e38f1689b95a928fd14e9128a3e50b431b0c68b921e98fda116821a18888fa1a9858e2e74e5716686bd2e4caae866831a162845a1af463337386311e9c7a61168aae2e447a7116821a17fce56567431b1e985a60c6845a93f431b1e985a617f831a3f6845a086862223e8b9f300913e9088be63738f163e54a8f6cd9b3a3a49b2d1e9ce7e39e84ba3f685fe0c6845a086862223e871e2a387a62e793d24f693ce4f28c6212383c67d7a54677f4b9f39f8e7a12e871e4ff848e1d59f4d1e9c21a0e38fda116821a18888fa1e99eb200e47a756795e2577955a3738be63e547730e395dd17fcfda116821a18888fa1c78e7639e8e6639f85b216684ba17fa15e1dc86a611f85f65d58b9e30047731668e7a39f84ba086862223e871e39d86a617d86d117fc31a1a98e7e39e859a12e845a086862223e871e39d85f6113a50217f8dce00e45ff7f09eee801974e7d9431b2ab831a86690990c6cfda116821a18888fa1c78e7639e8e6639f8aae2a98a86903830286683821e9877217f86be7b197922708dfe0b2859a6e580920c697563cc887a60c96fd1b4e00a1b49fc53f6c45a39d8e662ab8a863f685927f3a40e0df838228b83063c08d0616f820e2db877296d514739d8e7a869a4f5434e382007a489431d3d600ea4ea501509b116a5b5400c61a93f4fdb16f845a0868ca33bb8ca13e9c01e8cb4eef0e383924a74e570e394011b4c6d27da4ca34f5839a4b546df1d284023bb419f328819e236445b1b7859211698162aba16256786de08688fa2a997421aa97da0e4933e39599a63e9901e76e9e85395c1ba0729802601445b2a18aae85888fa086862239d8e66395828a0a9845a1aa9099395c6de23e821a1888fda2aba1625788e561aa95a9395cdce2aba1623959b56400902a883874a16495893f6c6de086862223e871e3958fda5b5839216f93953f6c6aa1b7821a0e485be4d24f97456a0c91b7c62208688fa3e58fda2a18aae858871e0cd8e763998e7e39586aa17d90c611690d23c5a56e61695e21d383921b7939640c901e16c968219b840216397b1434c28a1c783362b290d295b985a578874e0e486de4e5902a4559b6a1699719434caca37389fa458900a4329a624349b5656a50d393a86ba59050c7380909a37582a64318f1665250c71c7a56e7f050bf1699395426d90e67295d93f6caae85886aa3b34fbf1aa98553ecc3924cf4fa316397413e5c62208688fa2aba1621c786aa56798125f6874e6058f168024f930e48f8b169933d3e1cc168104ecf648985693a95dd2e7cf16357a56e7ee432b0ca9ae92e4e19a9684b6f008a2fd27ecf1689648fb23e8e7e27e988d2d4c38e56d49fb0868e7e27e85be298c39a4d649fb39f940a39f8aae85895b616f83924d648fb39f97ea188821a2b28e7e395872a23e98923738f163a991624329a62269c6ba59448fb1ca8aca39f8aae39588fa3738f163a9916243289a6502a0b260ba19a56d49a739f838e50248fb39f9891086ce7e53f8aae086a16223e94d2188953a6a39459086c21a4f048fb08686aa4f047b38659db90a7c74a7ec421b534862239d8e7e0a7953a53f8dce1c4821a7f385f653986271729fc1086c29e39d8e6639f8aae68486261eca19a52094fe17d94e617282191ecc7b216d95351ecc6260a7953a39f94fe1888aae3958f161eca19a53947b3)) (q (ReplayFast.packedGroup 6 0x23cc8f26444adb0079b190bad52e5099a860ba48f33c5990d0ddd78626242eb0dd82ea5f981fe637990a92c80066458346924a2e26cf88f25e8990e06e984e63c87663e642eb50999120ba83765ce81fe2b6920260297e264542eb42197a25098fca61382ea64483765ce834607f8ada643839a8b8837e4e18a161ac81ee59d98f27899916446902667650870dd973a5098346924a4b13f2d73a6cf83753b8caa62aa86f92ffca821e8caa63b1437754b83761e8990e64494266b98f1246148f7086a0d10ddc7a262099120dd990a16f9a050ddd52e07f98de643942623d980a00199166849a0a92ca0f60dd98f2421918203748f700199161a69a211e8c7a254b990e3c5990a6a194251e8d88254b990e5098e8e28f81fe63787a223d869a6139a8e3f2915685996a66c0991523dd90e5099a9254b47a31c79426637990a5b691564589082432839a4e1838e57683766139c1a6854377887a0f612597a263c81ba23d41ff0dd8bfe54b926e6ad95da0cc990e49c8ee25c487a263c990a62e986685399123c299164fba32a6c5a3ca6138e1233297a20bb81fe1d8a35d49bc3762ff952e6208336643926e64480066458f12398990a16a86aa21e984e1c586b660285ca16497a21b79a1549bcbfe0dd952e620990e1c78f0a3c5991664286aa613926e57682f68589fee04aa1e60cf86b65ad97a238986024f3526f2ff86aa689984d2ffd52e0dd94266a1990e5c499091e8d26e5c4990a85389726448f0a645a32a4c78a0628987a22ff57133c58f12644918700199153b8cee2644800685399163c499093b8cf0a3c599166428d066c546272579d520f397910ddc6266208ee20dda14e1ad990e6ad95da69e8e021aa984e4619afe5e851878f2a0721da99150ddcee254b8626620990a1ad980a6bc990e0019ab657697125ea97a26458332386a3ee45f91864328fae1aa984e0bb837688281ba07298ba83b98f15c4c0066459ab6576857e5c487221aa984e1daa0096bcd90e6bc97a218998823b886b66ad95da69e8e021aa984e6bfc76281c5af354b86266208ee264386b660299121ca990a6ad95da69e8e021aa984e81c876a6458e7e6bc9712129a0e63a086f20d2967617e8be61e3a03d6bcdb7a45890ca6989a153b8c62662094266bc9a0a853991293299163969b3e6138e2216497a21d98ee245f901e65c9a156bcd90e1899882682990a509952e9129b3e613a4ca6458e8259d9c1a44c901665c839a5e8a2e64e15a930b4980a3809a7a0a59dcd189da9254b991669586256b9da866425a9354b862600199121c7990e1ad8e0269ea0596a3c5aa5c446275098626642952e6a1c5be92c56a713286c20e395da04a97a2265a46e7f4984d451d1465a9432f613952e602a4c664599121b09a7a3e58be63a0832d69fd8f2683c2060e157e38c2990d189d7e25c4952e683990e1aa984e695991618995da0019912689e4ea689462764386aa61387161b080060c086b66028e0269e85f21895a571aa984e9319a271ad9809687e34e5765a0f5c49a0e6139a1e6458a3e643952e1c580066449a263979cf645890ca70686b259d5a1f5099a1e6435a0f54b97121c59a0e645a2521a69a25683d90e509952e0cd97121c59a0a38686e25e8a21e92c57e3683952e3a086aa1ad9676613980a6438be693199165f8991269e8f95689d90e54b94260b48e0269e980a0a59da1688d426643984e687d12a2f99a173a096753e3c9463e35a13509991687b984d683c5a66815a0b50997e654b5a074e194260e6952d680c30207c838567ece221b857e32b58cae5f859f33209f7567bc91a01359db3389245064c1928a959cb7aaa12566ec51a17059b705a99b30f19bcd480ce7e0d18af28ca92026c552db04392d942bd0ae66c9e4613c9bd966cc4ea13b9c5142bdc8e7a084e680d49eb037886227a90ad669caf217e85f27448db687459976e99d9a1389d61660db3a795843e810597b718a04e1389f6965ac1e621a9851652d7769505943267a50670255a761195a63b0588b00486b290d58370189835614c01e00c81b160dc0b62e9a4cd25bc78a25b58331e1878a242804d178c5e2862582b05184123138ec94abd2ae1c3870a52952af4ab96e5600c59212f57ef0ee89fe96257e70e395d95f4d84a7788ec939acad239a8de23b1496f1e1896e0134d0f2bd8e063b049ff343804e27f57ab5e8876e645562f011962d5aad6aa60d958a1d695e95e4caa61cea2b95ddc04200981b15d9c5fe534574b2679a915ced5da0e394255cde07652e496f25b890d5b5c39a4e74f9f0a98abe3e7a2895aad83656d569307c88595a3ca5235d567b0cd8e1a1b8565b0cd86e10e2c4b6655815a0e246e3398848e1d686e28f74d772b4a0c28039379275cad227543fb12e84b62c483f90abcc3235d82ad592d64a5ce87525cd564b1d687665f442ab04d82aa7f9563f0108026068561b008a565582c08a0fa56070f19559580c60e57e5583301a15256055a3) (ReplayFast.packedGroup 6 0x5788a4a395a00a15f96a9395d5e257a93ea87a8dba4a485c614086f11bdc21617d8e565c886f6802a2f624ca21e3e396e51bdc21617d8e560c486f639c83461bea5b62b49179395ce566cf857e80285a65b5839a4d6875a4ca4e570c48e554ddce720d186fa45ee0b69388a0a1a1a5190a6c3120a641ff24981fd17dc21617d96c2169a4f93e3c75a5ab4db31d6876660b45f7085839a17d971e269c5a64e645f70e685f68c290be5c645f75c882fb169939d0a6c12a0b4829a76942173e399da085957257a86aa5788e1a471959e47095aa9318abe56d812a39c8a522b4a4ae57785f656282bf129a4a683a95125a98b1636c8de24dda1ce4de82be0be956117dd5e21d9921245f90ca40782ea0fdc6ba55642171aa821604a9ab617b86f6645a42628e83f607a9d9208185aa46086ba2af9632601947660443f704a8a3a2af974259297da16a981262e85f5085c6aa0bd8ad25db8a526ad8af248f821617b86f668083f51bdd7225b9833662045ef64c9892605a4c661643f716a9ab60fd981260797425fa964a5f685ee45f90ca40782ea17dc6ba58c43f790985aa0bd8ad25db9ab617d995e2698e62931985660f975e17b89c61d6917a45fa23643286f61ae85c659083f687c9a61269dab65dc982e6238766484917e432901e0ba89a5657d9ee93198565d7995e17b59ef5dc982e623995e48445f7626986217285f519bc66e1ae920117dce6a17d9fc5676cf8e4f593f650d942e676940a15f94364ff99e71d6a009676ce1a5008fca39c83461be8ad282da19a9388a0a94754772f981053e3cf8e5c893f655c9ab65b983361aa988126ed5da8588a8a0cf923e5ca812a645896e26e97ea5f698161d48dca51d49bb2b282a626e985a9319891645d89a6079862403993148fd24a48f928693192253e3c57e3e3590f2b29ac13f2cabe04a4f8f3e38fca1aa986750d940a50c94024ff875a63c942d3f2c6aa6cf93d53e3d90e2c18f8e61797da5d7982e1d698f26164f8f2c18fca64498162b297ea38897428f7917a6d69ac236e964a91685a64cf85aa6049ea23e398665ff59132b2a4c65dc87668d9917a6d69ac237398912c1d936626981e61897ba172874a2c18dce64c55db50d94065769409643d90e6ad959e57995ea56295aa2b287668d9917a6d69ac237395e1643d436501943250093fe3888aca1d9a13a45e9b5a6b08dce50b58f337394750b5c2d604a54772b2947562ece1a8fba22a70652437d69ffa14a9ee125bcfca61741ef01381ee25b9241620d6d25b08e425b9586786d97f1613cbee62f5843011a59d49bc16a49b580b06b8ace75557e72b2a2595e8ce5a73d543f4ff965a50253af223a04d443c2c62b39bfd1f5c92e2f887d526eca3a37289b9420d9f22334abf2af82a667947d73358d6e443908285987d54a4d3ae8ed414f05383e9390ce62390491760c891546ecb4e46e42ab13582a9498c0664984cd304c8cd1333c4ee3335197095929145bcd5650f51232df97a1285ca16448514f10e9e5d27fc78627f470739f8705191c64645b4ddf018914d33ec88e4654cf31458ddd2b7ca522b749672598cf133bccfa33b8d060138b45041cf1204157e369a9a652aecaba6a050d710e90d5390c7523904ccf04c8ccd5eac13a8a457275c98ec150fc53e50f57a3365a1112bac0da76a47ff2ba87fd5cedd960d69c510bec2fa868571323b854a33a434f0d3886e71b56db19086f138ccaea38c9c3d27fcb1a2cf89fd31fcc7e36491e55adc7861e299ed000c0023fb4b072b28b05067c97a0674adf0af8add5a9c6f292686fd34fc56e34f56773b69c45576e4c65004fcb3f2989554bcd8a80c47af1eb89d14f3cf3221e536b61597ae100967d4d8d7826108402599515f830915d1eac7aa274531f62697ba123972149cc3e632d49ff27f878a8f9804d49bc1764dc5203618968a10097b9461e02279084367b7485f2178911460d33e4d2a4c64d650872b5a1c140dca325b19fc9406c3468394fcb93198193e6cb7e30249bb90a89b93b5cb768804a7712f80220fc46af1ab830201396911abc6ae0818a2e0e149ef2eba52685447070d187051e9c7a614849eb57e887a66048f37b88d5e7b946df4d8968519fc1ee4da42eb100867e70641ff3988ae227a412b54b82ea04a9ab607f85be687429f1009f0107fc2ea04a9ab6687812a07f80060ba99160a7984e642990e16397a26ad95da5c4921245f901e76e85b259d432f319971d07fc2ea07f98de1ad8e826429912643980a7b2967504ad8820ba88f204a86aa07f98de001991661387523988ae20cd82f62b18e821ad9676602870e40685ca88389ee1b7903629d97a22189a7d04ac2ea0cb88f204a8ed690799113b5c2ea0cb88f204a9a56645429f1aa82e904ac12a858833e1aa82f68798e261809fee644984e5e8871e1ad829e1728ed523cda1e16f832d116c6b6116432f64298820cb88f23c4990d23cc2ea695832f46188f20ba86aa0ba990e1ad832d)))) (q (q (q (ReplayFast.packedGroup 6 0x79584ee134a04e125e1767da42f37da858a85d42a73188c6a638428b0a283120e3803a8c295e50a2c38e57a40df03780a907acb6e8c440df0e696d632ca30a4e540ab0a294021aa82160a282a65fa8336037940202a97da67e974207a849656742a70a294021aa828a5009ab656780de12580a90a2c2a61aa82a60a280aa08584ca17b8e1a1ae8abe0bc812a0f18a52795901245783e90bcd6520bc96410a9c28a03780aa085942e386858e50f428b03780aa085828a0a986aa02a942e3868fca037821602a828a0a98e721328ad213da0c274c89d61a9901113dc0de0a2821602a82a61a997ce4f942a713284f66ad86360f0968e04a82a65d495e2616876a76386ba38546376ad863604aa2aa1e746376ad86361e7c49657846372948ad26ad8e7218d86ba12584ca55695d20f1817667099426f3463716f8e726ad8ad21258ade26791c247195de0ad889257187d657544f716c86bd0a2c28a1aa942e02a9432037828a63c9b3e4f5876e16393fd0fdcb16370428b02a80de0a29ab60fd8497802858e65843f703780aa57995e256a98f21d9858e562428b50b943250198f21d9876a4ffa2e64f541ff068814605086fd037c0de1aa828a3ec828a07f80de02a821612584ca0fd81ae71843f71328ad60e493960fd9349125c4ca05a926e4e5934a2b583f73868abe1da812a07c86ba4bd83c678e428b03786aa08583f649b84ca06b81fe03780aa0a2959e5788e1a2af812a2b481f21ae96066f3428b085926e13281ae03780aa6ad828a5f697ea1d49c450a2c0aa0379ab617b8e1a085926e13281ae3f280de6ad923e17b81fe02a82161328ad207c828a93186ba66c96510fdc0de1aa80de02a83f64b59ab646043f703780aa0fd959e5f69ab65fa875280243f708580aa03781fe05a8ad613283f657895aa386a4c62af95b604a8e7229481f21ae955a0f199c26029bcd0fdc1fe2b580de02a821613282f66ad85ee48f8e1a0a2a4c62af812a1ae8a522b781f259487ee66c428b3869ab660b8336596975e0c0972a3e7812907fc0de02a81fe0a282fb0e493990a2c3924e5933e12598f107fc0de02a81fe0fd95e507fc0de1aa80aa396821607f926e03784f602a82166ad828a26e82fa5f644f756795d231aa2064598ff61ae955a0f184f50bece225fa965a5d041ff03780aa0be93964cf939a63c81fe125c76a1aa9349112c3c618d41ff03782fa4cf81fe4e642fb03780aa0be83f60e495e50fddab61aa896d0bec0de0e480aa08581fe56798166ad8e1a5fa833640b97421aa89b907fc6aa02a82160a295e23868abe07f81290a2c0aa6ad85ee26e98f26448db25d741ff5788dce8af990e2909162571900a651828a18d83c60fd41f3294a0c2803a269037d29e0e480de50793d60be942e02a8e1a07c80aa3868ac60858ad24dd95da502943e0cd8496081942207f859250a42fb4f580de507929e02a821650c8e5a881915645aa16641f887650882fa576830a68398650bec3466cfa47650193fe1d9a365037d29e0e493d602a942e38680de07cc2fa04a40df4a7942e07c94322b580aa38682164dd95da50f940a12582061a994224f9859250a80de33589362f9a28d07cc0aa386821605a91a650091ae2b298f2373990e45a916242790ca8a2812a2b383021e794066cf830a50f940a0e181f211287b60a2a26228d89c91e7c3022b3940237391a646b86668af87665768a3629089e24ffa0b68b8941a2f581f21e7917693b4893258886a6f29cb91fbcaf2602a3827c246d76529dc919bccba30ea37d0bcc33639042d77939c5a1349f6102ac2d650d981e64c80aa04aa28a42591363ce8b0502ac2161b587ee0e4939e1328a522b48d763e298ee2b1817664a98ee319993260784ca39586aa04380aa61882f219b81b205081465e998fe2498862224907a405921651a989919bdbce0f1866d3e2c4ca2948d764a1981e0ad8e571ae993264a98ca2f8968a30583c67914b071aa98611fbc5be1fb46d70e4939e607993264d8dce08585be64a9b7a45890ca698866f1ae96890b5d81e57a94366ad82d604a86aa64542d7085943657a82f64a2928613286aa0b58ad25db9a021aa98626ad989a172931e5ee874a1b59032407866d0b5d5ea50d9ab626e8b050afd5c27954217085838e08582be5c893f61aa96d20e4931216f97161ae95fa0b596ed0afc2be04a821639586aa50d94028aa942d395c12a395839242f4e579098abe3e446f70e49395129c3924d242fb2af94010afc2160af85f61aa839216991824e742bf08586f61aa82fa0e484a60af8ad239ca4ae1ae85a64d2836e4e4932a0b591d9129c2fa15f83923e28392129992e61697b24e58e226d7917e4079b9a16c9681129d96263c89a50afce721299bd60af8b3e5a942bf39c8ad229482bd1fbc3924e742fb0e482f91bdc21617dc5a63bb42d738892124099b99085c2160b5959e60796c21fb9b3e5faa00a1d6857e5d042d708585f60c482961bd95720b58ad2) (ReplayFast.packedGroup 6 0x8164d8313f8d767bc843211f95f935dc4fe1a28552745a00a153949533ad40e8074cdf4979a6e05f4c5f46d9d15306c8323054bb320f80c62ee811e25e8c090a6c83e0a641230c88121118c0c6118825d2dbc05e04c9e765ef817d1d7def64c39c9e1d74b07146825a06b4ac7098851a06b41a704780be069497f0c9831e03196c61aa842525ac4ca11983f10a6cd820a646a32d6a03274580326929a4e815891235588ee309853e833910243f90de851873e25a842e10d83c604790c27bc8a560c799ea08d86a24ce496b2e88cea2fc9ef21fc845274f487323b8ce9072cd9620f81c9097c0820979335205c8823a847c77959b3a6929a4e10b998210c8d967bc898a264868a2ee9f1628587da28c86921e3997e2ec8562753475f35192a11d3c68241291891c0c1363089da631d806a84a466f2e3851656145a313e9569167d8a61c0849911dc24280c433b08e818d0a9c23e2218d790a8c8021e4429b2eb84768b34167200816509dc18e3df9f35072c26626441672218b5635e416304d81322059f69044c112058825a05985ba52081ca363874d072c16205985ae5298112098a03254682a68138c6a220953e8078e723b2809a0f38ad285a41670448162098a032096824e5469a4a693953624e892654395225b88a822a98aaa21c81661469042228884d059e04e3b28275044d51a0599c6207289ba8138162099825280c9d160448d7e815a0e223b9521044c1ca718951a058826680c88868078492810816604494820a89535072c16605882a60a6897e25a8256745858e54894ba0ce81ca93294590a6dc62546816280c888a221a04e807829a16b85ba363948284799810a6d51a718a032222a04e221a01e2e281660589536249952216992aa19b4167718951a05881660a6888a221a04e897a01d0a6c26680c416771881666ce950e546816216e94820a6a032365a042660a12e7bd429b222880e8138d8e81041676ce950e718951a05882a61b0953624ea03226088e616794a60a68166319a04e1688cba8d68c1a815821e0959d1602c921a7da853e7c445a30f38b761d7459f54d950e16794822fa8f850afc8ee549416305882bd069c2267454163058858654692ba52e87c61688ac671887ca0209d1606981c6052a33e5484ac726ea04e35f850281587027da49bb222888e80c894320aa01d168c16254692ba1689482543893e80c8d968108bee54e47c7168948216194ba25087c6718494313f85127da9982361a0561c0c53a802416354d951a4ae82be250a03226489ba520816220fa0420a8cbe654e4163520951a54d894280c9b3a058851a1459c6279599820888432745868a7bc4163520951a0a99a4a693a04e09d8e723b0a3024fa8ad20a887020589c621449e32660416381381622238522029a01d0a8c4fa13f998271888260a849bb16682bd25bdb3a795998210c8b768809ef105ec132088817921dce7e697481733f9d151fbc9028de47c708e9b391edc2364e442a71ed85be0a947b70af85aa0a9479f10c95f91d7def6810475780793ae71842a70a9951a1d5858e54d875e80c893a249950e47a95211d7c75e0ce82567fb475f52e94fe83d875d1d5c2be15f953654692ba250a03253f82a652e8756930a05633695427f4875f802874a539475752e94fe7fb99e655046e31f198b224e98d518dc93a4dc433b0ce8d3681584171058cda533441763f8cde5ee433b63d992a34da05633897ad03bd32203b92e10a9c6360a9945a54e9542386859255094fe0ce94ba1b884151d3c01266046370a994fe51686363caa00a1d594b918dd4e61d3a00917bd45e5188be251344f755394c63379529125c4d2718432f0a295f90bcce4e7bc42bf529951a4ae81ae05c9c610a9d45a0a9954253f875e80242a7001945a0a9953e53f953a1aa94e693a86b653442a7516829a4f0839616992b90a6ccbe085a04d0a1c4567bc427f4ef94520e592b5085c216649832e63a427754f997654642170a9971631796fd07acb162cc8cb502ac9ce659402b08584ca02a83120378e8e6939a4a07a82760a182d22db8fa600a89ae2b4922a0a6a1de024887e06495a6775827e7959fc60a288c6205a01e3ad807e41aa0590a2c4ca4faa04e60a9fa10a1c27602a9da60a1825a5c14287769835a71842770a281eb03780aa0c482160a59da62db82860a680920b29dd609d827e928858e83e81e90a6c4ca718829a6649e56134858e125429b132a04e3b084ee0af42870c4829676982d22b48b6e132a312718816a0a1999279583c613482f24bd428713293ea3b08eca4d6828631386d10a2e4fa02a41eb02a8312085838e00e973657a967a56d40e73b898b5037c0de02a829a08580e6607981660684ca16c858e16f96325d098122f98cda318a042815925a81340e70c484ca4cf816a71881ae03981ea65140e74cf83125fc80e66ce80828be81a1037c0de08580aa0c482967698b6e16384f60a2831200a81ee07644f713280920279c62)) (q (ReplayFast.packedGroup 6 0x1a434f22e88a6160808209686a206842cb044887e3778fc23d9a186161930e0b24287795826e8108b5a09d800e815811233f9d160a19ef210d925e3f38fb60f48c120b2e01e2319c610a1de568108b5a044887e6929a4e154850e85d9c6200c8022010812e01b818a3d89b4e8289ade10b998218184221068bca1a0868e40d9d8a0c982c909bde5609d800e815811221f8d8e09b9f6a309828610b834e7bc8ae610c9b3a0e89c620589b8e16143a309685c246d85790d3c00e2dd8d8e815811221f868a8809d161fc873e3f98fee8488f661619c62231a01e01f8b721e442877daa05657e84821159b3a7bc8ae63f6930a7188fce2318fb60f4a01d09bc00e795a056044887e33f9d160a1840a7bc80ba1529f2e718816201b818a3d88f5a3db801a80788aa80c88ee08a81d5006e1226d383a21df8b721e6801a0f689ae09b82921819fde7694287044800e79582763638c3e86f8ad633f9d160ee8b768159a4e6ce80620f59c6205e8f623f4828610c896e7bc9c9220b85522ee804e0d3a1750a1d5fa49782850f5c00e33f9d1602ca05604488ba2318d7680ca01e7bc8232201862109dc00e815811221f84ca14685027189f6a0588c2601ac5861678f59003e056044887e8138c1e00384ca01a82767da83aa13884d67189e5614799ce11a96ba561a042816a11e2d28ba20f5a01d09dc4ca8138c1e21f827611a95be5ae95863c7a11e8108b4a2e59ef28078ba281683a60f5c77e0afce1618e874e76942778139e5613b9f2e718427302e8b66307887e48e8fce09ca01e09d88ae353a03109cd0622ea83a21df807e1e690b20f589ae3718d9e1818e0a816406b00384ca815a04e307811221f9b3a01a82727da83aa1389c62025851e8108b4e2e88d460afa01e7bd875e01990b610b987a0faa05a18e8da27f142bf147a04284788ae110a0327bc880e43542736cea04e044887e3c79ef209ca0422d3843a1d7846684742733c79ef202d83a6044887e1478b8211ba1fe71883f2847805e027a01e2359da61df8d960a29d16088813205f8f62848801a3fe827281686427f1428b1558256170406b6ce800e132a0568138c1e044887e7958b6613b9c6201a9ef210c828a8108d461d7827722b827680c9712745428b8158baa10ca04e00384d67da84ee71880622d984ca30781120af9d1615283d64978fce0a2a01e22ba03235388710a2d062181a04e13b9c622d983a2307887e1df92621e690b280c89ae3718d9e22da05a0a28e090afc3ba044824e15599561cc8c521b08b222cc8b3609d847e1708d964208d0a50ea00909dc09a3ee406b813800e79584d67da84ee7188b66132a056044887e01aa0426608d4609d9d161d788ae80c9cd636682bd1d7db3a1d7a01d09ddc62051855212f8b22454406b00384ca81384d67da84ee718814615484be2c88b1281581121a2845674584221fa8c06365a03223b94b6153a009003e056813811221f806a81091ba43a90ee629a12200382766ce8bb27bc8d827da873e4319d1604d9c6214491b5360c46a4fe84fa2e58b9a816a01e3fe8e167694bb3022846a6929a4e3c780c67da873e74582528b4855e627811e4e382fe29596c509dc00e815811221f91ba43c8f6643ba12243aa15a4c3a01e09d9ef243e8b0b151a00909dc11221f84423c7a11e7da851271881360178189003e056044887e46e90f23d990ee6d390ea629a15a7958dde6ce82767da873e745858671885827bc8436003458701ba0a9160c55e11480be39d9c922994277044887e46e90ee6d39e563779b3a43c8f6643aa15a09d9ef210d9fe64979c6274584fe46d42777958dde6ce811221f8452154906e4e38126718806e6b7818a04c9d161a09fea762412713fa3d501ae04e815811221f82761478b8211b9c622c29b3a02295be57c93fa7da81361609ef24318fee3d9818a061806a01c821e769a01e197869e20c8ace7888125160e0561a28bba4f88bb27458582161a0327358d4e23b822a4e04b0b1479c62815811221f805e360846e2e08c1e3c784fa7bc83f287fa11e0e98baa027a01e769877e2d8865618ea05a1d3dfc60cecffa3688b0909de04e815811221f9e5609d9b3a0ce9c6201b874e360df6a04d818a3d698a61cf8c2e745868a2b9474f044a05681382766ce833a71884821029ef23609d1652a874e80c4d83120825202f85564569c92047a3161d3cd96666440b1208bba15493e10cec4827958b66307887e7cb9f6a0ce9d161cf8ff23cf9f3631da03235099990cecb6602f8a6609787f220ca0328079f3601f90661e442777958b6681580621029c620ce9ef21a282767459f6a49581790cec062044887e10c8d163f08f660ce427779580622d9811221f868a11585522ee9d16573813208891fe09da032365874d102cb6681581123609f6a1039ef22b980b610c8baa3cb8409103c0622d9887e1a28456745873e3f98ff26d3a1223cf83da7cd840e181a0323a388ae807879a1e48dd61fc9d7e) (ReplayFast.packedGroup 6 0x69433b05e842e0628112003a04e016a04201a9c6221f805e10e9ef215d8f1e7459f6a80284e20f6a1324b0417b0628112003a04e016a04201a9c622d3887e05e9b3a393846a0229ef22e9833a80c88d63588b9a84793fa1329f6a3089f7231d9d1643b825202f90de04787f22fc433b3939ef211a826636282b274582f27da8c221389f710bcc4fa15685c10acc26615989020d0417b016a04205e9ef2044800e813806a718805e21f82b27458132088817e3d88fd243e82bf150a0090acc00e044a04e016a04201a9c62017818a21f85a27da83da3d88fd243e818f14aa00905ec112003a04e016a04201a9c62017818a2d3887e110807615d8f1e1329d167da822205e8c222db8f6a3cf8c762f89681062c05a810800e795818a66084360bc418b044800e813805a810806a718806e13b887e7f98fc23d98586062818e7da812e04c855a34e9d1611d80af1568d8a1fb94922efa32901acb4e21f82767da83aa308806a795809614480ae10b987a0faa11e816a01e1df82b26ce8e4e7bc8ba60af42b310ba11e807930e4178e1618e8f427699fc61b485d902bc06a795851209d9f6a3088b4e21f80ae6ce825a393846a7bca11e2e9a01e0ac85c23508d8a80c88024668c5d0acc51211aa11e80799ce8168e4e7bc82767da852646d9d1604e936e3f3a14641884a23fe86c21b4864676940af01a9e56144809621f80767bc80ae80c914e4369062119930e0a6e11e80740af09d9f6a21f88ae807905a14b8fba745407703685622f1844215d84228479d1602ba01e7bd930e01990723d580fa087823254b85c101ac2767da8c2221f84d601a9b3a3939ef210d8e4e7bc8ba609d9f6a1358c222d39f72745856602f8e76240a0323588c7643b9b4e36980767fa9da501acb4e21f8dde3f08fc68618f3e4c38c768078d6222ba031016c05a0038bae3618b91016c29a10b8112003806a7bc82867188d86813887e79584ee10c9b3a0ac9f6a1488c2204d85863d698a60168c2e745852609485c10acc06a7bc829a79584326ce81120038286718806e81384ee10b8bae361887e156a1020ac9d1683b80ba04c8c0a0628b7e3d8833a80742b3156a10221a969e09480be1fb8152082a47e236429b044800e01a9ef20a19c622eb8d8681382b27958b8211b8b9e1609f6a0eb9b3a0a6883223543af044887e02d805e0eb8f620f6458313e855a3128a750f6c13613881890ebc7f28488f4e33e94d6807882680c42b3044800e01a9ef20a19c622eb8d86813887e13b806e7f98fc23d98586063818a7da8132156a1027458902399a032235823e1a79b390a1cbae361a04e21f851e79582767da8c22135828610b84326ce825e74580ba04e805a3f9833a0aca01d0cec07e006425f096808215980be2999252627825e39d8832858886a2a288cd0a1c51e79582767da84d60a142b320c8f990a1c47e58042771568c4a049406b0038bae36181126929a4e158845644b84220338c062c496f634c8e2e21a8d127c59035003c11221fa056003806a19b9b3a09da0420a19ef210e82a6718816201782b27458cfe2b9905a4c2a01e3f388aa3d7a03208f817d0acc05e0888cdd0a9cba26ce887e22e88c680ca01e7bd8d562d5807b01e930d0a1c276810800e01a866e6ce8516044887e11080128479c628079ef60588b5635e82a6087822280c9d16364855e1704277003806a2e38516815811221f846e87f83f2847809e8079da61df82767da83aa30982867bc8baa33c863a8169fc62da83390a1c7ce003427701a800e1458b8e11b83f20088d8e044861e6598ad639c8cf23b1406b003a0560449e5601a828681082767bc83ae7458cfe7da84d271888ba23182a280ca01e8618d5620090e20ac43af795828681082767bc8436003a056044887e4978fce3d790620a89c62058806e3f842a32d6887e22e88c680ca01e01f82a109de0560a1a0422e89e562d6806a003811221f82767da84d271888ba231a0328078d5601f88021e4905e86190ba438916e2fc9d16160998109dc286810806a7958276003a056044887e6929a4e33f882e1549d161b0850e85d8c52718803204b815a01b83d611493e24e38bce199891a0f6a03208a8d5605988ee05fa01e3d88f6a227947e3ff908e1bb83c62529fc60eb87f20489da50f6cd9209985c10f5e042044887e6ce99820888b6e2039ef622aa0310a1c06a7958276003a056044887e36387ce7bc82867da8ae61349c6222e88c680ca01e0d39b3a12083a10d3cb7201f843202d880678b92390a1c1120039e5609d87ce7bc8d8e815887e30f8cfe86f9d1602e854a0a19c62058806e089817e3d88f5a3f48f6e49781d610c88e623b9b3a80c82664af4287044800e33f9d168159a4a22e88a6104a032735962a23ba00a0dc945509bc0b208c81d501ade56003811221f826e8108b5a0a19f6a01a9ef210d834e71885869198c110d3c87e22e88c633aa03101ac00e0b29b3a8158c2609d811221f834e7188162))) (q (q (ReplayFast.packedGroup 4 0x2e982a278a936d062cc3235f8b762eb925a20880062438d29059c51a46d412f016800e0449a4a693850233f855a143a17605e9d16718812e2b588be08a925a80781668104187016800e044887e6929a4e22a88ba22ca01e718817a7da84d2161a4660f4417b30c8d7e140855a612923639c8e7e5bd8cb501cde56003805a35f811221f80da01c9ef202d817a80c81867da818a71884d216182ca3d8a0423d38b762eb8ab6535418b02d806221f88c68078b72201879241c8f5609180f9061c05a00381126929a4e0ee850233f855a143a1763149d16718804a05683d62dd8bae1ba925905ec0da795805a044887e22a88ba8079c622dc817a7da84d2161a466345417b016811222e9c6222c800e30c8d7e6929a4e1408cfe156a1766129236745815a39c9ec20f54073036800e01681121588bc64a3886a01c8d12113842101cc05a0038bc6158928e35f811222e8c722569c627458ed60f5405b003811221fa04e016a0422d3806a718818a05e842e0ce9b3a01ca0322358d622e6a11e4fe99aa13287027da4073003833a6ce8e4e7bc818a022817a10b8112813805a810806a718887e0998d8a0ac82f27459f6a04c852e1388c2e3fb8f660f6818601c8942) (ReplayFast.packedGroup 3 0x2e39b3a04ba04201d842e10e83f27bc801e4c14077003805a35f8072145812e810866e6ce811221f988a718816201780767bc80b606188aa80c823e203817e5ef80f9061c11221f800e016807219b9b3a35f812e810988a71881628079ef62d5823a35e412f2eb8b9101cc00e0168112795807210b812e6ce8e4e7bc8436127a041059c08209680c104bde5630c8d7e0368432660896e7bc8bae1a2a0ee8e94073795805a003811221f80726ce818680c812e7da8166718806e13485863d89b4e82883d22d6a01e810848220ca1b1059ce4e7bc9e56229851a0599d16062a042)) (ReplayFast.packedGroup 0 0xf003805a35f807219b8516))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,1412689384865332425660938),(3,33585180),(4,31853726349),(6,491794046436001567232477367300),(10,17478939867165),(19,105667),(21,55399466),(26,4312663746699121212),(30,529875341137587553456137),(41,28507736741),(42,16311525660319),(43,16452055553679),(48,11565176787588),(55,8954172011477021),(57,27292948651),(59,1847814833587901177865),(61,3840672102620681),(64,22292655802901),(65,2292093699009584657),(66,3844293517493483153),(72,13766483055238),(73,31452649101),(74,108628),(83,17409157188228),(88,16303711590923),(89,22588234377),(94,8425381299332267),(99,8804158428711),(100,3699788614818142854),(101,615269587186110321638800911),(103,8494579525966481),(106,2198898609160803652740),(109,4330504908779606580),(112,15828877396617),(114,31327623305),(119,14321486209675),(120,8458015777018396),(122,17349986081452),(123,17480965242513),(124,7755223312452249),(127,8808966687627908),(128,16383072362119),(133,17349573957741),(134,66975412),(151,2208645526925304732297),(155,4866742897996469257),(156,41946424837680996144210570945421396495),(157,62740109),(158,66968797),(159,7188490022328348),(160,3897666902407590536),(161,2208645526921676879911),(162,8458634802319503),(163,34288006815),(166,6063279050885180),(167,4401361821875592745),(169,1121094192531736604473384),(170,3838263435479565),(171,17486887375534),(172,16452050558601),(173,7508385767961233),(174,8812954440525994),(175,8804158426639),(176,16796192172697),(181,4293419477325346861),(183,17418425292941),(185,141381939357200680925007990306),(186,1778471352998503454105129),(188,8460696251615888),(190,17336668012061),(198,4331880818492415138),(202,4185192348230111782),(203,612832975461204931506098213),(208,7259960425651849),(211,1025256141130255059465),(217,1192254240632731811272844),(218,17345813475957),(221,4331843912636899470),(226,6556273527832214),(232,2217902779107305396873),(242,8385296055686671),(253,17349985278124),(254,6556686113396389),(258,31317642889),(259,147935477082902248659662177847817),(261,17482441613935),(274,5552520258376716820),(278,66975385),(280,16039733435017),(284,64309897),(289,10456782878741),(293,4934616250340901),(295,32140284584),(297,12526286290461),(317,4584115650308922908),(327,61164173),(348,32126883471),(349,32122162831),(360,32122948239),(371,14539545719369269),(376,33603545747),(379,8458014430608412),(381,23259528733),(383,12390752086045),(387,88616),(388,4582214044959669800),(389,6556824356546088),(390,16791486146613),(391,17349582608037),(393,4566490689524040866),(394,31870799016),(396,5552841110555223060),(397,7187522698646032),(401,12805891771029),(403,32931145365),(407,32927468181),(411,62212745),(415,14252498304657),(421,19335493657),(427,17546997218948),(436,12254917457979),(437,1116437526111371101526036),(438,17488621142649),(439,8879268060806184),(440,14183645110865),(445,19358826013),(449,17548612031647),(464,2347068377897196931212),(469,8316999654480444),(471,474542345725666185742153768),(476,16513910192665),(477,1164056623494137927178),(478,29711231637),(483,32677941928),(485,1967268544432590345),(486,22276404709925),(487,6063262787193353),(488,34021161163),(489,1197068820671882902705284),(490,8600752596816532),(491,8599858837792901),(492,13272830728491551),(493,16512031171087),(495,4329024683719269897),(496,7438223057164420),(497,1931365473149496883241),(501,4512343270923849),(506,16383072345223),(509,17345803774494),(511,4566455298993501326),(516,22586347545),(517,1966424328747634725),(518,4439755275993698454),(520,16524007018121),(523,31858448039),(528,31329689737),(535,16383207087179),(537,4548228627228100756),(541,2355966820887724914330),(542,45154860),(548,605503771077880293263745668),(550,605513308098748817856338564),(552,2309849960702234670221),(568,16448427742887),(570,10281332988987913),(572,4259572247339235366),(573,66940596),(574,8915967357323404),(575,14038120542736),(581,4294759441364491396),(588,66418335),(601,32408182473),(602,30644963373),(607,7825384286270089),(609,6450304327683204),(613,12805221734047),(614,4370911592200213),(616,16042431721685),(617,33868281872),(621,6556685844697253),(622,3625723170125019149),(623,4584534561291043449),(625,34017225417),(627,44908171),(629,17418832677012),(632,25855734900840),(634,4185403733118580780),(635,8460704583081128),(638,6849877810361693749),(639,16587612308639),(645,15835320110743),(648,31865277069),(655,55652441),(657,8989425383592103),(662,14041896524423),(663,6849983638764025901),(664,12801165244953),(665,13766481484425),(667,8174063136557085),(668,17209450118810),(669,4223403268374352037),(675,8601222872594440),(676,17281662946454),(686,2310249385299310647),(687,4511930544056861),(688,8460705126259886),(689,31864494221),(694,27418237575),(695,28642194053),(697,8385585181915183),(698,4186670233060135433),(705,31863151241),(706,8811006942759),(715,32273420451),(718,8882986310260899),(724,12803044293145),(727,4582844745842440717),(740,32273452197),(767,66447563),(768,32252174448),(774,16523998875785),(778,591367652369285510092314),(781,31871301274),(787,17273598334602),(788,27291900075),(799,17557486951074),(808,21246320669),(810,2021455024095250957),(812,33860679705),(819,9436913024114189),(820,3840668213714445),(827,8988677405264034),(828,64346789),(829,23126945836),(832,11839114382980),(834,17555871069837),(835,8918307988416692),(838,8987710757367458),(847,4584082397619377831),(874,8954181571695802),(886,32273978024),(893,17547939893415),(901,23129574037),(908,8142461599575702),(909,32273434280),(911,4259572110843762729),(915,62738057),(916,14175569224269),(922,66447061),(925,14179603651206),(926,969752721797568010761),(936,2678969353654309),(938,14385500985993),(939,8460700948963471),(940,30648912521),(947,8917891906114700),(951,13449174319686254),(952,53311154),(953,11842745355919),(955,20438859293),(972,16240656586797),(973,32275021486),(997,2310249386378032669),(1000,24197228590),(1001,24199113351),(1002,8318177032639689),(1004,12388846812701),(1006,23123008132),(1007,32252420150),(1014,3908425483557385),(1018,17556665624210),(1024,4401858677408082064),(1030,17205013863071),(1037,2272956331814239162006),(1038,7330053753970733),(1040,16317984118956),(1046,3699591022661129),(1053,17553049613963),(1057,8915898636247692),(1060,6777926045398493721),(1062,16524544678060),(1064,5985183859571448332),(1067,8319476780027949),(1072,11565311006345),(1076,7259960962522765),(1077,1035020967602979360265),(1091,16796194531973),(1092,1182775522472788799568),(1095,16111004109457),(1096,31333130949),(1097,7259957204163209),(1098,2310319753499799065),(1103,8882977023262248),(1105,17555872908450),(1106,6556823548657215),(1110,7259960828305030),(1115,12885122160547343),(1116,2310319824512790590),(1121,4186670233060145193),(1124,34020367043),(1125,32132929679),(1126,1034912703362023575055),(1133,23123008137),(1134,12814753959548972),(1142,22590070824),(1143,6063278250028588),(1144,16448427479207),(1145,34288804035),(1147,8176613566001800),(1152,8949360853318695),(1153,4367733418487251569),(1156,13449243306257967),(1158,16524543891627),(1165,2310066204542032763051),(1168,8174478943090735),(1169,26267918594670),(1172,11978432912009),(1174,17349448422060),(1178,17548074113195),(1179,14038112418317),(1180,1192254240421764630403226),(1187,16455824940206),(1194,16455824414892),(1195,25009617461),(1200,10492441772709391),(1206,15970754441873),(1216,7332188635869841),(1219,22279223282185),(1232,8142873914863257),(1237,8456641385093669),(1239,3681984076846471689),(1240,7190142248851495),(1242,8456779644067879),(1245,4565398047153012376),(1260,34274632863),(1266,24337469464),(1267,8315354423040129),(1270,4186668992894640157),(1271,3609013347925107209),(1274,34019063995),(1285,17555471041698),(1308,17556665348754),(1316,8953355317894287),(1318,17487425035950),(1319,4295741645883209773),(1320,8455811520328232),(1322,3912966606691853),(1333,4758656093816885766),(1338,26749511816),(1342,32256361000),(1351,17487003451944),(1356,33603540127),(1369,4295601049061874729),(1373,16868812368055),(1374,34019063963),(1375,1206513591393204647317671),(1376,8988538889664168),(1377,30646815369),(1379,26217630345),(1380,2001149307240846345),(1384,16524007526565),(1385,17410231978628),(1388,16868813678772),(1394,11978433962127),(1408,44062760),(1410,12392635386505),(1414,28501420683),(1419,27425588877),(1423,23124058253),(1425,8317831807565901),(1434,22454278793),(1437,4934693979715596),(1444,6837815878689924),(1448,8670639898856598),(1449,8812748282095786),(1452,34013017781),(1453,62490254),(1454,24204364425),(1461,17474107488793),(1462,32932457130),(1463,7191375158485576),(1464,14252096430734),(1469,17487022115502),(1474,605503771077880293263740036),(1475,4477021453319221),(1481,17418840563884),(1483,7473128781458061),(1484,8598475693653052),(1485,23395381294),(1486,8172963624941597),(1487,4566454058410397861),(1489,31602348200),(1490,8918855859934362),(1491,3357093644141876775),(1493,16241731885115),(1494,4257390680574286350),(1496,4403828452479785005),(1497,24200687668),(1498,11978433175173),(1499,15146913442949),(1501,27425580685),(1502,32945055924),(1503,8882982942206576),(1505,4331843775197945998),(1508,2338043234479824012450),(1511,7048441742037636),(1512,6849983777410931229),(1514,1838984329988415503),(1524,8916789433555115),(1525,16933634019990),(1527,17336668012057),(1528,3897525613539392550),(1529,6849983639420955165),(1531,4367980327573477547),(1533,5849409793056297),(1536,16592846018186),(1538,4511425430014730381),(1539,13414058129649177),(1545,8460704723344558),(1546,8916789433030285),(1548,62496963),(1549,529875304121149777256457),(1550,32927468164),(1552,23128252557),(1553,16310720350852),(1554,16311526185131),(1555,8458009466425897),(1556,27425577607),(1562,8595175559456793),(1563,8601302889474189),(1564,17349582624909),(1565,66968759),(1566,32927468173),(1569,33887213268),(1570,62212749),(1575,5921439236297348),(1576,8883330311612584),(1582,605636461780104487132713),(1587,1182883608859946290238),(1600,32943220404),(1606,17349582638764),(1607,3753900662279150140),(1614,1025689329950241594884),(1615,31867631277),(1616,2309849961116707412109),(1619,32528492181),(1621,12805221734031),(1625,16311525660298),(1626,7332597449693831),(1628,10915890115400217),(1630,8315212948076589),(1631,4006810749039628455),(1632,8174062605989929),(1635,6132957785692806),(1637,4257389580781640212),(1638,16524002021513),(1641,3970287446398942866),(1642,30645766805),(1643,17557486686888),(1645,1515157144546018867729),(1646,8460559215304845),(1650,34274629791),(1656,8949360842276383),(1661,3608942978132152964),(1663,605617924223379307260442),(1670,16860475116173),(1674,16383071298190),(1680,8989219225161895),(1684,8354461990884038),(1686,310062256652127414140036122),(1688,13238136269234729),(1693,4566279105339288226),(1694,17345809543797),(1698,63034056),(1704,11839088901661),(1707,6133578140294794),(1717,14592720024116),(1725,13238136257932841),(1748,2143575159334322085929),(1752,17212398987423),(1758,6849983638764022317),(1760,10066998415078414),(1773,2256064898359388713),(1777,8954167179932176),(1781,95907),(1785,12392635386517),(1788,2345046601741194509852),(1792,8600133716494996),(1798,6777925769438981673),(1805,2310319753507403311),(1806,2217814681019461750934),(1808,4566455578438772916),(1815,8988604112669841),(1818,17555867409094),(1819,566865534806481813436712090),(1823,298910405483810527054027113626),(1828,31998188233),(1832,8390194910039181),(1845,16383207119502),(1847,15146924716692),(1851,13449174320438815),(1864,11288794118677),(1866,16247378249356),(1871,13766481745545),(1873,8177438602922120),(1878,66443467),(1885,8460566470678157),(1886,11407241090701833),(1888,4293276193175395881),(1889,8460567284127789),(1890,12254117429301),(1892,41759374),(1902,10915477798539807),(1912,17273598859435),(1913,4185333223974271023),(1914,4185786348241177109),(1918,15828877659787),(1923,4295739995140159500),(1927,16317840445581),(1932,4421987925613962920),(1949,9293627406424585),(1956,17486993226361),(1962,17548610459295),(1963,5849410195709481),(1966,8882978902307382),(1968,1192254240597686490847386),(1969,16105367754383),(1971,16386830994574),(1972,14044990873741),(1981,6905499985678908),(1983,31870783656),(1987,10281059184822788),(1989,16524004139688),(1994,22989052553),(1995,44898953),(1998,17488609870360),(1999,17488611443230),(2012,1913118077396995599),(2014,4602589652758660258),(2029,8315216169302061),(2036,66940575),(2037,31318429318),(2041,20080727443981),(2042,39132809),(2043,66928270),(2044,17552509595286),(2071,23391656991),(2089,31320004773),(2097,11976528379421),(2101,11976528378393),(2115,12529940123279),(2121,34274628767),(2127,2345876922556001046567),(2168,34010920621),(2182,28942861364774),(2194,11497396838026),(2201,16038116791945),(2204,5390851580451126830),(2206,16039071025805),(2209,28103235725),(2219,8172963624942109),(2220,12530342776479),(2228,30914203279),(2231,4584112345327894031),(2236,34019047090),(2240,66443419),(2243,51199128),(2247,66422430),(2248,17410231980197),(2260,17345950353049),(2261,4566277651749479556)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8d8a37182de31b407b06b887e46da3820ca8e2202680790b7c27a36285aa21e8dc63618ef661081ae164a14e8c0a1060b78ad62a9862623390d20268bf234481a239090c236ca1621aa914a504427b16485aa09e8ae68139f6a79584d65ab427b16f85aa06b859221e827a365895e30290d20f2427b16a887a16f85923e28e6606ba382434809a09ea0d93e2c5aa21e8dc616f90da3e28c6e46d8e21436c5aa21e983216f81ae610859284186264348e65302c1ae3508d9a25c88ae21c8c0a02099f51fac98e1fa8991435c83e74f4f57323956a3d550c74178f0238a8b9142fcf924658da26e19bf61509c4541ad06a4175067156905e3c1906653e50b72f191e242d842142ece4e61d938d42dc0324fb8d393d5cf5634f50b309087ed427cf165794ab709d8ab5425d8163c59819420e4223c5943141bd06e64c8f0e64b506f3c48f1664d505f417906d41eda363529a3d41cd6be670506f80d8d4a80e506b3c190676668f992addb162ad505f3548d5e811503761d957d311cff635e88374e295ce20d80ce1a49035310cc46074cbc615d912e1088e2e0348efa2a98c4207443d70f58d7a59f50332db818940bc25a020979d404dafa6ba9b1e5d39b113e4cf863598f91311cbae34d8d2e5bd8c468a5a16d3ffdd6274984d67664ffb08b8e213fdd13e5a24f873e19b253fbd3963c593993f9d7b23c597b53f8cf063ca8bae532858a34b4fd32f0890d3f2dede7d5853280a4fc7359852e7d74f9f25196dd3e6cf8e3528f937929ee610c9b2d3e3deea79384326cc4f2b3caa026357a0213cacd6635aa0353c1cf0680a8d4a8094f073568d66811458325085825278f0634f81a61538d153c1c0ca4564d132fc8c5e37584363ca4c6f2fc82360b24c5b21a8d11202cef63c1859216d887e3508d9a25788ae39d88722fc930e202905e86190ba43c8f8e10f9e4a7938b9a78e8c6e3168fdd3e3d60e59781c64ba4c6f7929dfe3088c6d399cdc62fc83ca3994f8b09182c9395dafa14a9b1d200c8023954b9f6be8b9e6cc407b3bd8c5e21c8f062e9880a01e4f8779084327b74f7f79384d67d84f6f8069eda1529cfd3dacb0e108422b6c99a9608a9ab11fbc7ee7b74d7b35ea03a741854e7fe40ef4f780ee4a5473f1cf9b3139dc0ca39d4c0b3bd8c5e3da8c0a2029b2d3dac796382ce0a6b2487321ca0153d7e0367d684e27144f5b200a012395c80e6c84ddf3958ddd0f8c84e18898aa20083e2808480320088066ca43e30f8843a7b7417f8478e1618e817d3d5c5423454f435a193525a248eb23a8f2e08a8f3b741843672c4f2f6f384367144f2b08d92f53c1cb4e2d69e493bdcc1280d4ed73178bf27798dd614b8b5a6be823220398353a4e022790843e6c94e6708d9329395ce56733852a7364e5715085367a94e430ca92f608c8e236b29b2e382c4d66be4ddf73e9ed614b9f4d375ddfe776852e72c4dc7205a0252bfdb2e6cc8afe6ca4dc380e9f5a14f9d0536cdf4e78e84d67ff4da73d39101368c22608e9ab1252c94a6fd4d9f7169c0e14f9b85360c41e1068b0e00783f10cec186587833a4d848e37169bf614c9c0d188cb720ce86227b94887238a0262219c5531ee01671284e27d4433b2dc833a10ea0362239c51061dea67b99bf631e9ed905fcb7205f8d8210ea03680f9d960619fb9360dee67bb9d4a0619ebd35ecb9a10f9b326ac854e6c74b9b7939cb21539e391d1d106106841e12b8f062c387450cacb9a0ca499b266843680e854a7414d776fd823a6ba4d3f7429b8613b9cb1345de3a7ff8cfb13b9c4533ac41a10780325934cdf3bd8f067784c8f6c59de23bf4c7725b9ee531cd8765058425317c74e7b94c1379184d67d64b9b2e6843610e9ac9302e04680d9e4a7d79b2e7b98b5a4354bf37428bb372c84d6736473f6be873e6ac4ba36be9b3214f9ab12e7c5326ba4b9b7919b2a10c9ee12dce0126c8843a7b64b6b2dc8b6a7ba852a7d84b737d3a00214c9ed52dbc3da2bb98763c08a0665f4b6b151853a7a94b577fe9ed610e9b1d2d2e0522279eed2adcc4e3bf4887221a015266de4e1529cb125bdbf613b9dd9252dc5a1529b85250c5224f348eb6fd822a73348e3647888a2209c491c0d8ee1c098e5236c2466ba48bf7b79aea08c9ccd227c5461529cf90f2c3ca7ba9ea614f9ccd0f2c89e0f28532743489f7d8854a736487378f84d67d448177d584d679047ef80a854a740474f77684d67a9473326c81291c0cf0a63a46a348892a51a7cafa4fa46232239bf5176cb82854459f00c84bd161d26a23845833128bc634f456b022965511dcec2195a1562b58ec23b29a1a8ce43db2848a9e3bd43d752297c10f4ca022818bd28ef407305480710ebe40a54e43ab7bb9eda26c9d490ceda966cb888e6c842cb6f193950a8cb8285c417f05f9b366af899a6c441a75ee93f25ed418b6489e9264941873a4899905fdb2e3a49b3504bc80220541132d98c8e23a40772028ea101cc56a6ab405b89ea015) (ReplayFast.packedGroup 6 0x9f96ce17484be39fa32a05696ea2818a12219887509fc5aa21e8492847806631e870247983b24518b823668d0622188d616485be59983e25ae83421ad8dde7fb859609f470301985aa124a11e22188d609c8701174c3ee0fa8b1290545af1518542527956a34f449316a887a0198c76250827216485be34584923238f56361a5ae95a961e0ca804205690c239fa32a51c86f9124c2ca06983ae05a8f421518f2e361949d09cc5aa164806609ca106853832e778a11e25042733b085aa03b85aa21e859216f80662508c7609c8d8a365949e3458c8e3b6854684f94ba2d78f2d09cc006019894216a85ae22183ce09ca5ae95a802217493e909cc06622185aa21e85be09c8d9a4bd9482124816a71387930919a9516bc5aa21e806631d894216485ae55a8d3e34585425e045af16a887a0198c76164949e34585463b6978d15eca863b4432f2a1a339023cad69358aa63b388de20a808e1fa811d097c16e09788866fd84923cb42877489d2509ccd9a2218492097cf868a0825e10c9e4a2229bcd097db2e2229a95059ce5610e924104bd73a10e9a960d69abd03bc6568c8406703b806609d84fe059a04e7bca05604b824e098858e745a032314854a23b8d4e244979504be04e09da0567bc814613fa10a17081ae845809a0208526155887e04b9e568079b3a745905a10c8272810416701984fe09d80ee0598262096858e3c181262c48b2257f967e3018329059c06613f81462ad80ee06b81663fd81fb2b593ea60a4167019a10a020814613fa11606b8ab609d80ee0ca8f9a30086b62b7818a1e38d0d019c066093826209681668139ef27da9d1680c9b3a16981fa795851e847a0422d3843a3589ef646641fb135879d059c066096826209380ee16385a621e81661478f2a37797ad059cc5e2fc8dc6388816659f8fc658741673e4843237597ad019c0ee0199ef27da81fa144857e795a00a14a8166587843210d9b3a810834229987ca0a19c91059def2802852a15f85121839d168029e567bc84326ce81660dc838656241fb7da9ef281385c206b85260979e5607e84d646d95fa10c9b39097c87e7bca04e147a11e810a01e416806a0e89b3907edf6a7bca04e79584d657e8436810828615e412f3b08ad661e812e0cb9e5504bde567bc9a4e692843210d9b3a81081662bd884270e406703b806615f812e02081fa16b8a661f29126627895a72489063ea812a7fa825e1ad8f2a38098125dfa4aa54d45af07e806615f80ee377827b3f997ad07ec12e020806615fa30207e989e858925107ec0668c0857e37794ba4ca83820e4958904bc06615f851203b81fa04b860e0ca827a3e68f9224089ed09ed3925eb8c022da86b61aa992660499223328bae27b936a373904a236a02d04bc0ee019851204b41fb15f8dde04b94ba16581a504bc57e183832a2bda1522da906a5eb406701980960faa1160b780ee170806614780963ee987a3b0857a0628d2653e83f22c5a11605081ae21b804a0faa11e58f984204b898e93b81fa1ad8ca205f41ff7b99ee257b9eed062d06e062412f2dc852621e963e06b8f2a233818a4e48a863be88be07f8b5638b8602615866a7ef9b121e59fb9019c0ee21e81ae317907204b88b60198082068814274f90c2435a162256883a2078ef6476808210d83a205999be28c889a83c8bbe3bc8d29019c87a04ba28621c81ae21f80ee170852609e856636c94fa3178e224168ef601984323e38f9a7929dfe3098baa3b68b6233991026a2a1223c6427b21e812e8a1887206b887e03b85c253e8bf21498c5e388905a3bd806602d84323fe9e4a77f8db22d8813a0dc81ce3dca1221e487f2305412f21e80ee371812e46d8bf209e8f2a1ed427b03b85c204b91b602081a243081ae21b963e89988ce2a18ad615e81fe8548b162de86aa18086b60c8861a425981104bc87a3718e2209192f63e4939103bc0ee04b9ef216f8276815a04e05184fe06ba116068887e795809a0208b668079b3a10c875e8108d9680c8b0a0d3412f16f80ee05184fe09d81ae84581a2020812e366832a257859258590d28b891d904bc0ee13f814606b812e0688082026801e8c4827636585922ad81263148b122c888ce2b3812a09e915a2598c0d09ec2ca069988622f8b4a3db889e26c9d9d04be1068538c4d03bc12e14480963ee80ee7bc9f6a745852e16f8512847a01e147a04281381ae845887e01a905a3669b3a25c9d3d03bc5be04b8512025987a3b08fba164827a03b8d8a0f294ba165dfee831958903bc12e14481ae847a11621b88ce14780963ee987a3b083ea09e8d0a03b82df1ad90c103bc592213863a1ad869a37780ee404427b1648dde069412f09e8d8636282de8139ef27da9e56810a0323088ba6135843601a812e57e9f7280785ae94e9d150b7c27a3628d8635082de093825a16585ae0ca89ea3718ed658742df09e8d8a3618d4216485aa21e8ef6371807a2fc8d1236c82de7fb92310b7cd4209e8d8616a887a)) (q (ReplayFast.packedGroup 6 0x188cd204ca03107fcad24fa4183051850684540a73b09a76569407b006807a7b9859a21e81fe006859a21e85b216d807a7b980a606041ff119896d060c4661d3407b00685b2097801a09f807a166858a21e80a6060905e95a846600681fe1a78189060c01a09f832d029c59a05180a62ad818902bc0ae15c413304c822279d81821fc887e264407b006807a0bc40bb52f816a4cb407f14b9c0d01ec25e006807e04fa11a166858a434807a3ca8902417407b01e887901fc27e097801a10b83e280d9f5e7428ba614b936e3f39062166858a06b887e01f846a6cb930e805a2863caa02608c932d01fc1ae21f963e21e9f5e80d8ba6742936e3f390623ed852e02e813a0e99e4a11d8f2a8a1a0161df905a01f879a6cb9f0e3c889ae02086060a482da3ff44777d79d0a14b97ad0f8c27e097801a119859a21e8ef6357832f1ae8c010bcc466250427f16d801909cc542152a00108fc23e7138222740423f08f82326e1425f11f801907fc9421328f560018fe5061c24616c939105fc262159890243440ff416a01d029c1fa06b406713281a1006c01a029806603f818607f9c62169817e00341ff718a04e003860e57ea11e05a81764be92ee318832e89f92fd061c0a60068066718a04e79584ee58040ff029a04e0199c6200680fe0619e5503fc4ee16a95f9006c0660299c627bca04e00380fe07f81666ce82520999d1680c835a769801a1698e15006c88a04c9ef202e9e5613b806e10d8cce8108f62305801a20ca01d03fc0fe061c18600341ff01980a67189ef200381666ce81fe022835a76986520c88fa604541ff01980a67bc9c620599b3a813800e7958436810999a305835a80c89ba20c9da609088d60c888fe4a64167003843210e8166795418716a817f38580bd059e0422e099aa02f40ff7bc800e795843210d9b3a8108d96361a03281594aa7459fea02fc35a76940a709c94fa09c806609f80be169a11e029826656f88d62218f2a63840a709f80be169a11e385887a16380a6001827201981664318fe617680fe23c85d204b865605f416709f80be169a11e385887a16380a6001827201995365eb80fe32385d2176865604b81fd03fcc7a3778b6a09585da23583e102fc27e029800609c806605980be03f90c63ca82f20ac9fee3778fe615f887a5828f5e1ad8be600e40bf0298272097808a061857e5eb8dde2da82b202f989e0d085da04786b60c987da8558845061d60a1ad8c01059c27e029800609c806606190c63fb85da0bc88f211c85660598fe511ccda26e1822e6a5418709f80a609c806609795364e4818630086aa4da8d75061c52615f8e168478186300812e1ada0a509fc0a60018272019894209f858e169887a31d8f5609e427f11c806625080a6001827211d906a4198fee131827e3ca88f20ac8f2e0899d0a3579d0509fd99a305827e20c88d62219361131c6aa4fb90c234e4477019894202982720974473019894202982720ca8c1611c858e1698c8e314956a5b889ed11cc2720ca8c1601989420298006097906a4198f923fb89ee3f9895a42f425f300939254d86b60e4821a5778efe93289ce1568d3903fd99a1768f0503bc60e17040a709c80a606240c354d817663840a7030847603080ee13e857e1698ec2097827201980a6264898a1f684c611c862252685da75180fd188cb6a783932a52e816e5e28f125e344c70308ec202980ee13e857e2e58272019847218398e25eb86228548b690a2d8e254d816e4e440ef3b080ee030e302097827201989420a285a615f80c2935a1e239b832e13187421e78796183479f169879d1d0c82a74f40c30a2857e16980662508ec20978272264898a1ed860e1e5883e20e905e1d096f65268bbe1f28e062b497d645d80c11f2cec21ad8642430a2f234e47970ca87963e647b70a285a609ca3021e7cc024e4953685884930e495dd0a2c06625083ba8c0825e09c887a0a2956e1248ad63b293ea74a8a9e2a9832e5f4a56a0f3858e52786ea3458eda64a905e2098bb616bc91a263449321e8066250825e09c828a34f8c768c084921638d160e085ae48c44930a285c21569d5a0dd425f09c825e062427f7b98d667b7425f09c80663b0827e15f849209784fa1e780a622198e21768f29029e15637c80a51e7cf062da97ad097c06609f84921698272183825e3ca8f061e5caf6854425f4e4953609798e115ecf2e6fd449315ea4d509fc272019827e84788d622198e23f88f2a2c88b9109fc87a8c08272019894231d8d1616b849209f949e3c185973b697c5124cd16250855a155949e3c18d3e0e08eda8b7433b4e497ae3f28242238427f3148d365a7956a3f442730198d4216f859216a8492847827e3628d9609c98763bf8c8e086832e2da94ba0ce808a1ad989e165427309f8d8a16a827221e859216f80660b281a60eb816a6fd9c461519c591c0c2ca06983ae05a88e109fc5aa124a11e0ec8272164806623587022bb91e64518b122e58b823668d06) (ReplayFast.packedGroup 6 0x15a9342047417f3098526126a2727ff40c3006805a250844205f887a01680a601d81c27d7a04641780c25eb853a175410311095862c393e1030c0a67d7a0463098076417887a016801a25084428478c7a80d81c2715813614985d63f7910243fa12285184a21b097561928646812999604080c1070c5aa09740a707085a6016894200684420298bc615d85620aa83fe568842a11d8d5e0bc44777149f5a74182223fb932e14d9ff910ac3fe006805a25084420298bc615d95a23938ec219784724e492ba35797390ffc5aa07043e360e8ec10aac1c2169801a0298e4e01689421108bc607085aa5689b2a35785760aa41c3006805a2508442029817f1588bc6108801e061912d029c0a6169801a0168942110817e16380a7006805a250844201d80a607083fe15f83a70e9947a61d818a006805a25083a63b0a302110947a60e868e0df97690e9c05a41782f34e480db0368471070c0a6006805a25084420ff82f2031856a022811e295857e070938e42e8b0e2f38bca0bf8eb22a4818a17a83a50bcc3fe02984ca01d905e006805a25084426ca9a966be81360f882f251e98760629afa6cc8e8e2bf90ea6298c2e14e9b1d0bcdb321cf8ba23fc932e52f8f3e0bc43e3149855e0f843ff16a80a50bcc16e46e40a701d905e006805a2508442029825e170855e0aac4724e4425f016801a2508442164817f360817e108801e061c69a0fa417f2508b0e1a683ed029c4420ed80c6022958e5618b0e2c493e20298c72164818901dc01a01d805a2508bba16a8b9101dc05a250801a2ee903e1648b91016c01a05f9f5e01d821e096824e0989b2e742a026016825e11585ba3ca8185097c01a098825a6cb824e74280b208785a61588bc6108a026614887e0bca0363ca880e255908a8488f4e4c3a0168479e4a018843e03e405b02c813a809a0463c1853e23b81d63de908e4158952253916e1fc880621f805a80d4077006844e05f825e1449e4a132801a16a82aa2f18e4e15884226cb8ada0bc887e13ea03622b843e01da0150aac17e0978512792801a0aaa036183857e10f9b2e59a82db1aa938d0aac17e8119f5e09785aa144801a0ed8bba1a296b6742853e15f938a00780320aa8fe60b6430f38b8a45097c01a01e825e0c38bc6158842a1a985c10c3c01a113801a0ed807a09785c215796b631c817e8119ffe3b6830e41799290c3c17e7d7801a09785c21579d0a04e807a8119ffe3b685263098cc619987761a09755097c07a006825e2f1856216d8421097c17e09781ae21e801a16d859213185b6366897240b880a6cb425f02b801905fc01a097847605f8bc6158830e16c8262169842213e98510c3c01a05f85620c3844214484c50c3c01a05f85622f1825e11d83fe0c3859a44b84221508d5e79186aa1a68fa693f9dea76545430068562166912e1aa8c0113ecbc610881d23168d350c3c01a05f8562097847613e417f006825e11d905e05f85b2096824e098858e169887a0c3987a3608ec2141d876062430f2ec8c123df8e0a205880e23b98f668a98bd05fc01a09784760ed817e110987a8468ec200c804a31c818905fc01a097847605f859a15f850659a902e42e93e24e38a560bf8bce2f28a920628eca29e830d141c01a0978476417817e183857e1668196032947a663868e85f837e55e9031065cd7a5eb417f41784760ed887a06b8f7e05f8e2259a80c6114902e46d9c925ad8bb27648c72065417f21e8c12417817e13ec44e170417f21e8f7e30781ae21f85261578db205f8fde8a1910221ca1224c3447716d85be16a859206b84c611d8bc601e8421131e11a57f80323da447716d8d9a25c902e16a887a16f880a38243e36be9b2a1cf9b326c78c2289c43a73b2830f29f96c5097c01a0ed8bba1a2845614782f25ad825e59a825a031902e4f884627648c72838859215f8f0621e8bb23df81970658db10bcc4561a28d86158912e4e2830e0348c420988ada0bc9f167fc42f35bd8d3683ba16d097c51e00684561a28bba0ed96b6097887a16a85a615f938a573801e00c98760aa81890b6c01a11590310aacaf68ae87a5097c51e00684561a284ca2ec8e223df8d4a02b825e098858e205938a23b996a63d425f13280ae1478f7e35290721a28bb21158bba36c8a160e187bd05fcf7e2ec8816735823255740af11585be164938a01ec01e340401b01e9ef2813801a10b85b6166858a16c825e810817e7da827e71882da3518d62815a03202b9d160bc82a90cbcad64fa42f310b813211e9b390b6c42e166858a16c827e71885b60b69e5611a82f2168a0565c58b0a02e42f37189b3a74582220af932d0b6c4ee5c5427f2d3801606ba10a815887e02680821d7417f7bc8ba6166842e09f8d46358a05680c817e0aac466795429301a81ad05fcc221359f7205f9d1509fcb4e16c859a16d842e5c584d61389e56718846a025827e8e0919a745417f05f9c6206382a909fdb3a7bd880e8a1a03104cdfe63f08f523d984ee))) (q (q (ReplayFast.packedGroup 6 0x6a411302b80023648112061c59258741133f28b9e09192f502bc0ae044858e169887a2da81860ca811216980ae1638b6a0488001061c25a09982d640e8d5a5eb41232dda1c647c8b2266b8cb5044c11202b812215e8b6a06180063c08efe28b8aae0df821a1ad8c0290890823c58cb1061d1f215f887a040816a05bd5365508f1254e412302b80022dd8b2e38d812227d8189048c11202b800266b816e666812247c8fca0ce81023568242716412302b800204499ae05b999a15f887a0b5812240e416f2da91f23e39efe15f887a3c99c9204081861ad819605b954266d981d065d5364d5816a6f341870408c0204d816f3c48cd663e413750d839a5504123356939264a824259d411300080ae1468112048413322e8ac5048c3a20ca41131468f267bfa1c678788ba1f783a2033410392d9395033cf863e3884a3568a5630040af00080ae3638d9216485aa16f832a4618b6a482932a090857a069808260c91463c08c962818a262969a5204740af16f8c9a3638d92164832a4618b6a4ca82422c18579029cc9e06b408f15e82424ae405b3ce9ccd006cb7620881ca20f889616b400b7baa03a10d9e4d000c01a0008f1e0169e56000801a154800a0238bc616685b6161969d023c05a0068456810842e0008552813a0563078d46033859a16c8101002c01a0008552002801a00085520169e56813800e8158c1e02380a602ba0423518112588969633896720489c6213b8caa57e816e16992f9048c55213f827e3b98c520988911044c5aa16f95fa040c27e03440af0068002154805a813868a1029d166ce80ae85c8b120228126169813271840af16a80ae57e80d313b9c61029c01a00085520169a4e692800e0299982031897e4f8938e59a8bce2f2868e1a69c620d69da604896a20b440a72ee868a4e295ce28586821a686aa0e185fe3e99d8901ac38e073400300080a6350805a7daa04e0068442034a0562f1856215d82a244b8422810801e00f806a580801a0ed8be61aa885a00e40d31108d4235182a281040030169e560298d42813801a000842e11584528109b3a3518d62815a03216685b20a49c6204c9d162408ead000c05a7daa04e79584d658080a6350805a6939a4a00680028158bc6393856215d8a1666081c210740030169f6a8139e5613580a60068d4635380d2810a0327188bba1a2912204da00a745a01e0dc822614e92c22238001034c05a7daa04e79584d6029801a3518d4e810a03211882621f1840e6ce40a700680a611180a6016a04e7da8c220069e5613580cf10b800e114859a16c85b66ce9316044887e86b40a7029805a7daa04e00680ce0348bc6393856215d84221079b3a745801e06185a61449c62088932e14da00901ac4ca1389c6201a9851034c01a016a04e7da80a6033a056034a04e7da80ce69384ca1389c6202595fe3ee83ea2c39d1618e8a160e1a00a1b486f20dc95b9033cc2216485aa16fa11e40f8102131a01e8109b3a7189d7a2d884e2223a179029c05a7daa04e79584d66939a4a00680a68158bc6393856215d842210780ce06581b266081c31a4881a31041b30169f6a8139e5613580a6815801a393967e065cd8616a89e9029c05a81384d602980d3802853a5c5857e5eb40a716485aa802853a5ab408f0239b1661d9105023c56e42d407703182da8b6407308f8229016c05a1138019016c01a016855201d819601d801a0168f1e023855281180721698ee621e8cea0229d0a49aa17241780d206c407301d808e68c9a36006805a3c7855217084fe01c9c562ee868a102938a5739d0a6cb987607082223018f064ca8af631187e9002cbc642d8c4a00280a5023c01a016855201d808e065cbc6030d0b65a7408f01d80c207e85a601cc01a01685520238072843408f417801a016855218384fe3c781fe61d81960aa818a02382890aadc5a6e1817e71141ff417801a0168f1e15491064e3841a1d183d600d8ec25bea2f107ec0c2169801a01685524e2868a01d81c2352907a3c19a3a20d87e9070c01a01685522ee94ca40c40c301d801a0168f1e1548ee621e8cea61d80c241780d234f949e06ccd1605fc54e16540d3417801a016855233a987617090e63b98f1e05181b209681fa0f540c3154808a85c407716a807501cc07243d8b226cf9ec501dc01a016855202985be01d40a72f19dfa8c9408b2c38b12167842101dc01a016855233a926a31490e621e8ee63c7a10a01d80a610880d202240a7006805a01d887a3c78552439a10a3b98cea49a8c522f3808b246858101dc55233a8ec28c08076108803212d84be07fa29e5de40778c08ec22c38b222c990ce07fa29e381405b03085a6029801a01d8e4e6cb805a71589421108576742822215881c27d7808a3fb932e14d9ffd022c01a016894211080761588bc6108801e0f8407703085a6029801a01689427d781c20308076715813680d84ca811817e0229b2e11083a5097c50651e408b68c9a36110938e4f885a602280c6) (ReplayFast.packedGroup 6 0xf68aee169858e61d9036074841e2a18aae2c39271092c1ce02b800a00085a6163887a1f3818a54791f208f8b9a35e83c64e3869a033423f36081ff1a6a321074c30e63641cf0008d7e002800202b817f2f18c321588d2e44b928e169a252074896232f40c32f1856e03040af1138009016c1ce6a5400b00280ae01640e703982421e4412f2c0930d046c52e416408f092912501fd8be638892263d405b000800a016812e07f807e09d851a61c88c6170925a22e827a11e9242046884e35a880262f407f07f812e016800a000807e170850214594fa127827a044857a05f832901fc1fe04b805a02380020028c32166887a32f8cb62c38b8e4a3886a09e811201f836608acace3a0407f2bb890222c807e05ea56a284a32904bc05a02380020028c3216c85a604b822a07f8cbe4968cb62c3928e21a823e0d9825a0ca94f908fc5a600081fe32f800a0168c3232d8b0e4a3886a496822a023812e16c8a8653e8efa0ca8a26094890d08ac5a601680020028c3207f8cbe32d896260941ff001808d04bc5a630c8b8e0018cb5016c08e000800a0018d2634781fe162858e159857e496812e53e81120168236461412f0238006000857e32f800a4968566163858a3498d1e07f88ba53e812e04441ff30c83b22e3831901fc1fe01f42278d689c626440e7713823a6c940cf90c9815023c00a039808e1628002062859a21e82ae34d91f216c810230c8d2e2f0909a033949233f86ba490811a35a8c01046dede7d5852a7fd40cf21a8ad683b890e22e811a1628f3601f816a16c859a11c81fe05ea5ae95a999e68b80ce6ad81be17b41ff37584d20899cd901fdbf665b9b8605e807d073dafa1349ac9039c08e0028002547818a1278c3203985a61638d3634b87e6426896221a890e4878252421a11e0ca40e7547849e04080e61468502145857e0ca857a47c817f37782b20909185039c5c215980e6046812f016822615e40e7004805a08d813246140af35f8001023c00235f800b002800202b8c3e0ee850233f96b602380e62e39b1613084ba16285921638efe53e832a11690c1039ccfe5ad83ba27d408f2dd8d8e7dea1bd006cc3e04b9849002c0e602b800233f808e00685b216396ca54791f2002899a7b89cce7b58d5205f40e7023818a039808e040800202b988a33f811b19b8471039c00202b8502039858a6128e7285d815a30f812621e8cfe023810247c894a05a817204687fe54d81ce7ba827274341cf33684f5046c0ae0008cfe140808e00681b263881c21fb40e702b800233f8502023801a039887a04094fa002857a05a95360898d5274140e702b808e00694fa7ca8329023c08e119800202b808e1428b8e30f859229d40cf00c8119023c5be16d80ae0008cfe364808e326801a30f8f420b28592461812623a408f16d800202b808e1408cfe364801a3d085be0ca918607e88ea0b2408f000801a02b85b633f8d92327887a30f85be1648126033918615e926e02340cf4bd961e42c8949006c0ae000801a1428b7630f8d8e11ba0a60fca11e027951e44781a5006c1ce03380022dd80ae30f8482140904232d8ad67cb801a16382663148c1a234401b02b800214081ce033848233f8c3e410801a7cb8b7632d8c1620c89f204888fa2a69e3203941fb051a23104bce7248d40cf073818a0008b7602b8c3e0ee850233f90425ad8ad603381fa225812e16c858a47c97d285d8e7205687fe2638bfa71b99de68f854a668412f07e8c1625d812d07ec07209a8101033c1ce062800202b850230f90422b5841214388ba231a1ea162858e4128c165478bb603341cf3638001048cad61e888f9044cfee4e440af00080ae2e383b204485be048825660c858e27d8b6a47c41cb92f942d048c00202b811216f866e1458b8e0ec96b60f285b21638012847827a04891f263683d22898406214826a3229ece260411302b8466044800202b85162e383b20fca11e951802e02794fa27d81a70628102000866e33c86b6275812a5cc8c0204d8f123b6942e0389b3104bc472040411316d800202b8d9260c8b8e0ec89f600080ae0448516164887a1c080ae000811206985162e383f2027801e00885929518d920ec98320839792885812a19b8d8e8478cf22da83aa587812e52e41a700080ae0448d9219b83ca01c85924ca411316d801102bc0ae16c81ca06981120018b6a09e411302b81a60728112166887a0b5859a21e91f223881ce3548cda4e7823a2e784827b885327d641cf47c88e24e4816a54d411302b81a60728002073813247c859a3f2811204041cf06981ca0f291f1072c58a02b41c335a8d5a80e41b30dd81b22a08aa636f41b332e8c3a0dd41ab610a0be06b41a716d80ad044c24646d8b9d02bc0ae04485be16385a621e961e0f2824e09582d640e8d5a59f411302b811253e41977919c521349f59061de3a7d384d2711411302b8002364859216a887a044818640e961e23882424bd418716a859202081860f28a66449813e)) (q (ReplayFast.packedGroup 6 0x45b8da6018405f02980b657e800a6ce805a745807281580ae810800e0008132718805e01a81761638272589962258489624d140b715f85a64b840af1f3800101cc0a601683b6002800230c8bc615880c201c817e34c842244b9f6a170a00a00f851614d8d1a4b88b7666040a71138059027c232088a03204c9c6101ac00a6ce9d1602c800202b887e22aa01e7bd812d016c00a6ce80027bc805a16485be35f8d9216d8d8e815a032810843a01a9d1633f9f6a2b980b60399c6101ac54a08c92e1016c00a7bc9b3a000805a027a04210e80a6815806a7458cfe7da8ae602d9c62093851a03640b710e800a00380020588fda5649e56132817684780fd01ac43a02d800a497806a3f5a0323d482322038061029c00a6ce843a02d800e00080a633f85667da80ba80c880e183824657e85c2018824e3d29c6241884d205d930e0a69e5502ec5660028002095890246585c2263887e22a84ca14587f28078ea279540a70029b3a10e8ba602d800274580a680c823220380623d1a15a43e936e1499f6a143850209a85c1029c00a000813271881620af800a6ce822210e80b600090fa39e8fd61fc9ef63dd88aa07588e6260409f016800a6ce9ef200380022dd80ba33f9f6a029a0562b980ca80c809e039c00a000824e004851a3ee81ae795809a21f834e80740cb002800233f9f6a2dd800e04c809f7188fda79585160fc809e02f40bb0008b76016800a7bc9b3a74580ba81580ca80c80e610c9e5687185161478cf22c8904286fa11e04840e723b823215280b600280024c28fd63d48f7601881d6201813a058a01e7da9d7671840cb002800204c9c62059806b00280020038132718805e088816215280b64c28fd63d48f7601a80f102ec002016849d018c00a00094d603e9c62018801279540a71278001016c00a7bc9b3a003800210b805a33f858a16c859a7da847e81080a68158ae60399c62058959205a80ba0328d5680c40e70028002036c2a606b40cb0029b3a003800239e81767bd88aa4c940a70029b3a016847e810800233f9f6a16685b2162842e7bc80ca80c80a6063887e20380b6002800243e905a3f5a01e3d488c65359c61032d4922408006646928d016c00a7bc9b3a745858a16c805a80c82320af9329029c00a80c9b3a00092aa06b8b8a718a01e213935d016c59a16c800a7459ef26ce800211fa042029a056152805a02bc1b232f40a70029b3a7bc847e8109d166939a4a00080a621f88b222a817a807811a7da40a716685b232f82263a0405b21f88aa03f400b00280a6114805a15793e22f3938e0008e4e09480ae36480ca0d080da1ce40af002805a029825215784524f88bce4e38e4e02b80ca0d0890a036caaa86640cb1578212892815624240af002805a0298252157845242e818a00085c232b80ca4e380ae4f88bca2f38b262c392e6262899220e96a22a48e3229f95763b140af0c282fe5da8115029c05a000800a15780ca02980ae16f8d7e36485b616aa2d251e8b0e2c88bce3308e0e084820e0c29a9d02bc0a6002805a15780ae15d825d029c1a6016800233f800a0ed80da16f8d7e36485aa31f8c9a21e80a60b581860398eda4e740db069805a0008cfe002855e1a280ae15da2d251e81d22c38b262f2951e1aa869a1a0868e07085c2036851a32b80e626289925f58e060b49001070c24e09585a63a4887a070992a0b58eda06141a7002805a00080c71108516951855e01dc69a360407330c8f81016c072002805a114938e000866e08f80c607390ba06285aa06984524e38e4e01d828908fc00a01c805a07380021148e4e19b938e074823e3268c9e06b824a0a2c87a0b586aa1a381860e193a108fc00a01c84520168e4e07480c64e2938e00081ce170851a1408cae54791f23678dc21aa868e0e1828a2f9a421069d0e6261407301681ce002800208f80ae06987ce2db8f420b2818a364829200480710a4ce9209182366ac41a702b823e01681ce0008d7e069811108fc1ce00082923268c9e06b80020a4800a36481ce01682a23278d7e36380724bd932a08f8d790a8c5b60a4c05a073800a00080ae03681a766e8471036c1028948a45016c2a2073859215f858a01681a6002902e59a8a5600080da23188ba2118a0e286897d036c6aa03641a700285620ed858a5ad805a0318c72000866e15f887a16485520a8819606182d63548eda64a405b162857e164800a15882a2000805a32f81a600488c622e884e0a494f9069c05a16481ce11c8111016c58a164800a15882a2000805a00494fa06988c622e884e0a441a70a88002162805a00481ce16494fa15f800a15881b20368e921aa81c230040db4268a5a109405b001857e21e858a164800a15885520a881ce000805a2e3a5460fca11e02781a653e405b016819606182d63548eda03693a50a8c00236382a2000904e00242a311780090a4ce920708f5a62f427f1dc9535092c82e33aa17639c868205686f9073c5be07380ae00280020928273) (ReplayFast.packedGroup 6 0x95870e5674307095870e4cf42075428f1254041070e18c022f992ba4f095422929c3604194ba08195210b6d4d251694e66fc95390b1c00602e42b30bc875a52b41d71d4a402279970d06cc2f252b875a53c40bb01c85aa15f82da02e800a0a486b602f871e0b140bb0b681b21ad869a02e80be075871e0c140bb10b80024e3a5928b280b9075d35a4caa5324d241b310b82920ac800280288f6948938e06c9fc67bca56e19a936a2f9982e07597d90b6d53652e92ba10b953a09c8be60c386b61a693c20b694e60389b46819840221097e10c3c27254e953e53482d6373a042628a0590c1c39a50242ff3a69b6d0bcc2f21d2876654242f352c875253142e354f95363c395410b6d4e652e874a53f42d754f94fe1c494d10b1d88e3c598910afd54254f94e652e80e64f042b309582930a498961c398190a4c72a1c797e906cd8965ed874a61740f31e395b101cc5a601c8e7203c869a16a85e287882b25be8dee1bc921a8bc40f303c9b3e0a440f315f807239c82b20ae85028bc8dae6d880720ac8e720ae85028bc96fa16695ca0aca1e218385aa39c80063b2a2f22a08ad2945829e36b864e13f8e065bd978606c825607382aa03c41b354e828a06c42b387a993e3b040f34df932a4e780f24d242ab0e4825d0a7c41e1068b2600d85f9059d7de57940ef1d8829d037d31a1db92d102fccb250c407315f80de6cf80be0379ab601c94320e689a501cc0ee02f80de6ad8072166816616a85a6062860e96480e602e41676ad942e50193e64ff8766059873503bc0de01c9ab616980ed02fc57e037807216694ba6ad93c2550953e52083ae03980bd0a9ccb24f1429b3869091037c57e03742570028029039d9721d990268d940df03785a609f40df01c859a1ad86aa03980de16a8189037c0de0aa80de169839209540e752080e654e427b1ca80dd036c0da54e42574cf872a4e640e751694ba54f827a550901e45f9ced01ce32a28ba0b615f8072039859a01c93ee39f9a4254e992e0a68256605429b5a095e261682a65ec4073932857e01c42931aa827d01cc5a601c826f1ad827d01cc5a616691da166807216985aa09b427b539945a76e94b909bd3ee39fa32a38996a612b9a42380812a28e9a7a09e829a09b82920e481110a6df268258be64da427b8ca8e1239f8efe33293ee6908bd65608b7e1278e4a44c9142405911609e9f26820a09e4da8d6e247888204988d64d8427b7ae829276e827909fc27e0a641a744e955901cdbd639f859a01c9ab64eca12640684aa6cf86be179864218f85a682da2e20a38a0a0c189d2069915901cd3ee01c42ab567872a579427f3bb86964f0423f09f942901cc57e16a8e7e1669a4208f86b629480720aa94fa09b9eba0a4827a3bfa32a1d8840238a8e267be96a60e48be62fba10204492da62f42ab166823e294807239f9a421ad82aa0ac944a566985656b95521ca8be681042b316685a647695de2f9958a1009f190aac2aa16984a653940731e38072560994e89389a10aace7e1669a4216982aa47642af54d83924e442ab81782a71d89ead0a8c7b2706423f16a823e09b85f60a4d09e577423f169859a1af823e15f82920a6cca251642939108c021838be681987625cd423f08f8c150a2d5423c4953509cd53a09bd53e3c5953506cd54253994ba06c9535097d5e219c95e9095c72a00241b706d963a6088bea5fe424b1cb8a5d01ccc165608b0e01c423f29386b25608b0e268877a01cd582412807108cc6b64b342230888009089c9aa22442231c88879084c4ca06b41d73738f95074caae2a2973d073c35e0d89bbd070c72200241b31d990a5069c78285087ba8e5418f2a2a1f505fc4021d99f0505ec716002416745f901e82d82e24464163002872e21e40af7aa80ad055c5be5474117045a10501ac4fe01a407f1b8807d04ec21e3e741373c397a104bcf121f5407b65a8079048c55e39d411b2d089fd045d19218940ff1638c0103ec76662e40f33389d8103bc1364e740e71ad8039036c6f657840cb53984a656a40c72989409030c8c222840bf6cf94e502ee0d64ff40b72f9912902cd80e83240af962838a28b8cdd029cdba372910e04a409f0b1808b29387ad01dc92621890a101cca4e1ea406b0518ab5017ce1e2af405b9628c8d003c3025a440030029b3a000805a00385be35f8d9216d8d8e16aa05680ca042203806a57e805e33f80c67da9e5613480da718405f8159d1608c88ee017406b00280020038d8e16a85b6164805a6608076951405f4baa2764bc400f016800a6939a4a00080a60189f6a003868a15780c6795998203b824e1699c6213495f9003c00a6ce8002745809e0029d160009a4a693805a02980627da813a6ce8072017a05614f800e80c88ee09b8f7a415916e413a041003c0a6002800e0008132718806a6608516951865202f406b02b8059018cc3e1408552022921a32d8ad6006405f0029b3a01680a6745807281580ae81080b214f805e80c880e)))) (q (q (q (ReplayFast.packedGroup 6 0x198162f88a4235080ce6078e1a44440531c597e9013c272012c00605b402f46f804e00ba31d00fc72200a402f013800600f807200b804a07b81a207c404f04680528d4804d014c072017803e2cd8b1a33091ce4a091be4998c6a05d9c99013c072013802e1e1804a01481a219fa30d014c11a01387821e28b362c68ace080403f2cd8b3e2d08b2a2c6920649e828e464807200f8b1a4aa827900fd19201c85be7b4811a2b4802e014804a2c6803e4fa963616d83f2250428f4a0804e00b878a2cd8b3e0148b421e1804a2c6803e3a3927e3c5927a1b680720179c5e71a8cee4679ed24998cc26c5817231a924e58d9c221238592483427b3649831046d1be01c811a4a0816201c805e04692821cb927e0da8b3e2c68dfa816411b8c78006046802e012807207b81a246f81f34678072017816a07c924e1c59c6107cc0722cd804a39c834607c86fd07bc58e07b411b46f827a16f919e0a38e720468392471411b01c8b36012811a12f95310a3c072017817a493427b2c68b2a2d08b3e2cd920649e420374a88d22578cb507cc33a12f41bb0dc97a9042c5223cc805f529887a0f6810a5c7827a0f694a60a3887a5c696c20e393f606e812a01781f106ec28e04294a60f6838e4fd821a06e81f31aa96d106ec99e5c7971a5b0838e4fd872a37391f647e8aca21e82ee387a4ea5b981ba8fd97161ae95fa6ed9a625bf913244d8ade2b39b5a3a98a6a07c96f2290a2265c08d26080970907cd1f60ad9aa106ec87a5ab8762802410b001828e529838e4fd86ba529828e5c683da5b0887a00a97220af96d21da838e4fd805e04a8ad207c8a520bb92ae39c8e1a47d91fa57e83920d8931216f97162f9810a19d9022405901e3eb913245f830e6bd8eea06e96f23328cd668a9701042c5c618286fa6f49e6267199420428c150afc2be1aa93f50afd4a60e3828f0f694a621e828e0af96d25b09572894802a6cf92ad0afc3da52983fe0a383da23d96d10a3d71a0f8971e52983da19983fe5b0887a38795720c0828e5b985f20af428f1ca887a6ada2e20a393f655a8296424870644d85c640186310ffd71e21e827b09e96c10f8c3da529887a5c696c255c805e001812a00a8ad24ab9ab64dd43db1a696d21ad93f652983e20e683da4c443e31ad8cf50f6c6b247743d77ed83d67a584de78643d713384ea7e943d30f49dd214f9ca50f4c54a14c9ca90f2d9d669c843e65443b72ba9b523219ad10eadaaa6fa843e72543a71379ca90e8c3a26df84f273043a313a84e66e2437f0e0827d0d3db9e26c9c150d0c75a7d3433b15685565ad43377a2a0421399c950bce1663968ede42a8cca21741b306c82f253740fb03e93e50ccc1ca0e3825d0cad7ae61580e659f430f0cc9b8104ec13a4d986364e442ab04082aa05b420708195050c2c30e62440df03783090c6c32a604413b04e98be24f98e10bac2ea54f42c70e593b5037c2c64b28766037430b4d392de1d8933103ed3fe50a940610092121d980fa886917d0c1c3061d9876a562430767895e902ec2e202e42fb5dc935a06f95b50bac2fa57942e7510945e51280fa51942db39fa1a21bf42c71da80dd0afc5ca1c49fc5059c16650c40731698071075cb525024107002a04102ec2be52040b70b986a61ae9405027c6ba09f407316a80b602786a601ca4ba5394073027a5021ac80b602e807204182c62984107027a50202d80ba01c94fe001816e87b9541027c0b602781060e692f5041c0b602781d502dc09e041807202780ba02d82da94086ba0b194090b9d3e61aa96410b6c09e02d80ba027807259496320b1c70e044c00609540bb027807213282c602e831220486a6940a5929368a4a387839a044939a4d68aca89842c7132807202780ba16681d70c486a102ec0ba041c6b24f240bb02d81061ae86aa02e9682594968658c964244f81d5041c2924f991a246a9432500942a50286a62b28e5e0cd942e5018dce38789fa3c585ca67f8f9689891561d28bda2f789de27989da405902a173867a1b98c2a0b940bb0a486ba1aa968259486de5a191d65a2963259f86165908dce39783360bda1624038f166968a8a04a874a5db86ae58740b74f086ba520409f16a82c6041869a02e807200182da0278a620e681024e5939202d9349027c69a1ad81ca4a7940a398940650a91ae469942e1d49b022f9917245f8a3e29090ca4078df250682ea0e4809e4ff800e4f542db02e81060b180061ad96d650d42c704180ba01c85aa1a686b600194fe05b95424f08c0254e80b653941070b18072041833a54e41070b18072041831a01c82c616a857e04182da10b86aa0c1a2b2095870e90c97da5fd97410b6c2da1aa83190b6c42e0c1a2b260b988e62697721d98f127ab410716a82c610b807205b94fe0b686be09f830a04142db0b185aa05b857e02e80721aa81b280282da85883028c085f21409fda1b39f850ced892605832b1c382550c6c256031870e93f430f91398990c1e57e0c18392) (ReplayFast.packedGroup 6 0xbcd5de08f804a0ab42ef0bb80fb6238072017953605e80fa1c5800664a823e300858e5eb8996123834103ed536012816a03e42ef54d82ee0129ab603e42ef08f81560d182ee5eb85560e042ef39c8ad601c852631482a5044c072017981254d8722044416b6ad988e05a86b60c6416b01c805e6ad988e1c5804a4e4816a2bca16200199222a28aaa2ab833e1aa99266158aca38786b660499a6172900e8989c326428a366024267096a299094c07201785be08ec16e1c880cd081c48653441ff00e8be608f41d36aa9c82701905a725414f01c805e000830a1c5816d04dd8921c59539004c07262b8072053801201c813600899663b0413704d863a893a1e904dc13601c83ee0fa81d22c5802617ea4a1004c0720048e721bc86fe18e81d1004cec201c8e1684781362e3a546004959618e86b62758006000807201781fe0819c2a6ee9c760949aa5081c3621369d6e6c29f827d183161b193b907fc12a01c805e07f836213682ba08189b27599aba75781b208e86c616392b1081df6e7cc81b21b1859208141ff04a834e07f9bae7199a9a094c35e0c586ca4ee41ff04a89b26ef9ba26ea86c607f9bb238e989107fcd8e0c2417f476804a069415739c953104dc07207f40fb1249391039d84a7788ebd031c0c653f40bb002a04d028d53a00ac0a264c992e163804a01c805e00a869a616942e5ec86b20399681021c17e05580861638f0a3868ae2012807201785b216f869a02e80fa2b2872e0ca8002691813609982520969156718a1660d592460bc841505fc15602180a207d858e1ac97b65a1869a617a2b205f41f754f804a538402f00b81f5003c02e00341ab00b81a90adc02e224419300b81910a6c02e8ad428700b9c7d0a0c02e1ba427300ba1a1076c02e076426b00b8859092c02e888422700b8b45055c086012807201781563c2802a4f08226534402b1cb8029089c0860558f0a01c805e00f8dce3c28072017829a44d9b5a6de85be54d415701c805e54f981a1c88255043c07201780b70899f6a70b84e6786408764d954202d802e01c805e1cb9286012943600080860e381da57a40b75508072017872e0288002769835a0969c61028c5be062407701d85be6384077350818a350807208598ea01c8d4232fa04e017872e546404b1ae80a21ad81ee16f804a0c4807201780b6520967e58c96825a18c621c994a23878dce2b28aba0928e4604a916a4588a36290907e4329662278810e0ad8bd6599a2ee05d807659b40a31ad804a01c805e0289482001815600f42232c78b39012c6b601240c305b817a0c2404b03085be01c826a0288222012426b09c80c31ad80c106dc1b67a084ce7e541b713a84de78240c30a1800210b80720bba5ba0bb826209a828616385be01c805e06d8a561aa884e2158a0e28694ea1f880c258582820f58a2223189c232f918a02840c300b809a07ba1a28d2814683780c241441b709a833616f807206d805d0bbc26a0cd828616f807201782ee10b8072017a11e6f994ea47b81b50bbc42e0f283aa08980d21399ae26749e1a10e806277d426b0a185be10b8072017a0a63058dda0bb82260348f2686f8976028826a0f18cfe78642ef16f842e3768072829858e01782ee04983d50cdc58e10b807201783360cea5ba7a2433b0f084ea474850e824433710b80720179c9613c84e6824a5467a2428716f842e01c805e096810e1ad960a0a18c160cd833a1ad827316f8072017800a09c872205898190cec25a16f842e0438c1601c805e1ad960a0a1800602883c629b816e7a2430f1cb98c5078c1e22fa8be663042db00b82d9078d84e64841b710b81b61c881e10a1c42e043832206d83c607887220a141e310b81e25518bea54542ef8718f2630587de23188ba4c0403f181803d0afcb322c5807239a8cc10aedfae75c89b27e242a78b88a720dea0b50a8e43e1c2a42d0a3c7161c682a509ede121399c25089c2261338495089de561369be9034c0d27959bea13c9e95034c226034a04d089c4ea1399c99080c07208041bb2e981b9080c3fa16289b507cc1f263d820224a98e1080d39207cce5207c89364dc41f339498d507bc3ba0ef86f2492922601c805e1c283ba0ef800a1b441e72c3a525066ce72778412f474a041046c00a80240a302885be60440a301c805e534800609587165fa80a26ad959d028d81602897f20018d42033922604682b66b586aa5f698161ae96320a88fa1046d81602897f21aa97da5348006607876a01c805e09587165fa8d420338e1e5ff8c6605d811a2b4812e726835e1b5412f2a297fe0438a5601c8d4230d8cba0f38af621492da1f498ce601411b1aa94d2001807201782561c597ea39c80723508eca87a8b8632e8c3e0ae40a300b811a2b587f2350922601c805e00180ce53482561c597ea39c812e601896221a81e602881920668225028d08607b80a2073412f607812e60541ef00b8e722b5889225887c242141a31399e09046d7fe24e80720178c66)) (q (ReplayFast.packedGroup 6 0x13d803a0b38a3e041a2ae05b82e6747837281940cb0138c3e0db85be03286b6273827d032c04e30f836e057815a16d8072032814e1648199032c17205e804e30f836e16d8022324819616f800604c812a586861a2738d7e1648d920a7818603284b612b827e09086aa03740cb01c81c2138827e1aa80da5168dd203280ee52e418701c84e209f83c61aa9bd26f09be26fa8eda48041730138c3e0db815e05685b63ad814e3ae8eb601c85920cfa4a236b9c41053c3ba01c82be5d2829a2878a1a35f8592363833e2f4a4a21a0845d013c04e16d804e06e814e04c807200480b6164800a84d81721ad86aa05e81c255094ba5398766061417316f807209f815603184261c5817a550951a4ae94ba1a682b205c848e70441bb01385be01c827a06e84660a586b62e3847601c821e000427b06e804e04c810e09e86b60a4800909ec5be01c800a087c28e03141bb01c814e013813206e85be6c5810e00281e20eb816202f41e301c86b66ad84d106ec0720fd86f22e38196009807218e85fa1a98295065c96a01c414f35f804f013807203f813204480b5013c072013811203f404f01c840e03f81320538006013819611f8c05053c13201c80fe2dd8196001804f04c8072002804e00a8d5205383ce163858a068414f09e84da1339be1013c07203f81320448006055810e002830a01c8716013413301c8212096807208485be01c840e03f988a084821e111813216385b2093842a001850e10880020f3802a244833a053869a105825213b9faa81b9f2255981ba04b414f01c844e05386f294596fa87a414f0018072084804a112814e04b84f60e0838609a818e282809a8b1807e0788612818433b01c821216c83390d4c66218681790bcd5560bc8352078968113dc1fe06944ef73184ce73843030c0802e09a430f13b89460c3950d13bd39a1cb92b90f3d6f60f342a77999c721399ffd06bc34e10089ce06b82a5138c4d610091d9135d1da6ad922d07cd2ba24d952104ec91e07ca0e204e44d347284cb1c8872654f40ab155a2e202a43a75d68bb213a83a5131cdc613184de13a9e05131df8e1339e79121dac61379ad90e9c3a65d641a303691da2f98029065c19606884da12144a77e7a0461339e8d121c4ce6f6442b03f8c3a2ff8b86761405b121805a3be84a628490750e2d76213784ea78541b706d8ef50b1c07204285be08441a30689c1d061c07216d8d7e0a582c606184e61339c110bdc4de77442c77809e6a14f853272d947a777417b05e91b210a417b0b1807210a821e5f694d2164974293f9ab60bd97ea0e2817a91b42c701c82c623d94d209587166cf97e90b1c6aa13184ca0b18429131c4c6132c6aa4f4842a0e69445131c39210ac5be4cf430719983050dbc42a01c42f30db82f110dc4366bb42ff2a384c60bf9b75131ce963a79b710a1c86a3258285130cdb63a244bf7a29dc618ba0950a7c6820a744bb22c918d12de07279b862e76d44af79fa08e18b9dc112ac04a3ec42d72e380a50a4c2920b544a731280b10eac3aa000436b548892e543405f25e805e0da88cd128c71662542671328265126c4ca62b40e713280e5066c4ca066449713299c90fdc4ca0fd42231328221067c4ca96e405f067805d01cc07201741631328161016c4ca01640af13280ad124c4ca8a644871328c8d120c4ca610401b132801906ac4ca06a41fb13281f911dc4ca565447313295fd118c4ca360445f1328ce907ac4ca07a445b132a311115c4ca5cb40ab13280a9114c4ca85d444f1329775112c4ca58b407b1328079111c4ca614444313297ed10bc4ca5f4442b1329801109c4ca4ab440f1329099102c4ca48d438b1328389101c4ca58f440313289950ffc4ca86f43fb13296150d9c4ca0d943f313290d10fbc4ca65943eb1328e150f8c4ca3aa43db1329ec10f3c4ca8d643cb13297250efc4ca3ee43ab13295850dec4ca46d436b132a0c10d6c4ca313435713299550d3c4ca314434313298450cfc4ca612433b1328f250cdc4ca56f432b13296cd005c4ca005431b132a5690c4c4ca96b42ef13295690abc4ca5ae4297132a54508fc4ca3a14217132a11d076c4ca62d41af132a0dd05dc4ca170416b13284b503fc4ca32f40fb1328cc102cc4ca12f40a71328cb500ac02a615869a01c80fa03f988e017992654d872e02c80a650a802a61598120a599225f98dce458900a1a9844a59f40ff00a98566cf82f102cc02a61580fa6498072017818a4fb988e1c68009029cfbe00ad53603e992601c805e49d872e03f942a08f8c0200a98e232f821605d9c5607680820249b2e0c59d9900ac0fa64980fe08f8c0205a942a01c927600a99ca076988e64880b237380a6604402b021802905ac07205840ff03e992601c804a0ab95de058816903ec2f20bb807203f81ae03e824e8b840ff0bc807201782ee638953605d80fe711871662381560d181126f484ea71c8cfe0e04113119801103fc112001992a1ad869a615876603f97ad) (ReplayFast.packedGroup 6 0x6c80cd038c0722b5842e01e40cf16f825201c821205c40c7001808b022800a01c87160eb409300280721c2a50101ec112018c07200f80ce0188c9a16fa302120859204583f21ad837d018c03e2b580625b6a1e9018c07200f80ce001807a0f588ba02b88c62298c8a015802a17a8ad61ac86b60248de63ad8642196a0ae099800203880c605d81aa1c5806234881f1038c02a163824e0388d3634b8bc248740e3735806253f835e105828d024c07a1ad86b20f5802a06383ca038866202483be0e0827e037814e04b849e01881d653f40e31a683d618f860261b829a101812a05384ce0ae40cf001810a326807202d807b030816e055825e0e4838e040804a072406301886c61b39f7e3569f85018d0461339f4a3569f41015c0e2015403f00f806205594d256784aa17f406300f805300180725348052095403f01e80620338c9a00a8ca607b807202d88ba22980ae00f94fe1c280026939a4a05382660de81f20509cd62438bc20a0403f0188072001803d01ec06203380722b58e7202d88a6039807a1c88002692a0ae099407b2b5807239c80ce326815601880b622980e622e80ae87a802a3298c8a07b99022aca0ae0d2815a089807a07d845901ec8c622988ba65189ca0da8a02728807a487890e3488209056ce060928dae762406300180ce326806201c40cf001807289f8e720f5800a056817a03340e72a587fa03940f311f80f26518c15056c1c21c294fd053c00a000825a02d414b8d582cd04fdda613a84e61339dca6ef850e75c413702d803a16285b60d384520cf815a048829204f81361bb918a940413f08a803904dc0b630f836603984e6662998612e412302d8452056833e0d38ad639c80e6139998a6618019047c46601c811e3c7829d047c01201c83ea12681ce04794865238c620bf8726772946e0c59109047c0f613c9c966aa843a70140f76dca09210e9f1d03ac49609f40e367484ce69240af79fa0321339f91022c00a001828a020800654f4083128807100bc13601c401f007810a1648ec2034800a00c802e100403309b84d100bc0ae009c3460a5401f00c81463b0802e1648d9616d827601a83fa049834e2cc97468dfa10a00780260268092020808a0838352000a2e2011a42205989be827986a03d40471ad86aa17e403300c83d6002838a3a58ec200b8d96131808206982464e6403300b85923658d863b083d6002838a3a5806606184c600c8022010804604f9fd624583a623b979a0f4854a14f84ea7ad402f03881b616485b63b083d600281220e280320088042011813e0528e3a3a583a65f2969a4ea81be07195f6641802e04798d203a81a5048c0e20f58ec216d81b600282120e28e3a3a5969a12481a60f5800a05381960b2822e09183a6131895e048419716d859237d9fd21aa869a4fb82a1053c14e06d40e30518ec216485b609d806a0fe81263668b2211683520ac85de1ad841e0af88b607e80020388f4258782a6087854677d84ea7c740e33b09566065815e0b29f3a3b680e20bf9935057ce3e13a815d0afc1ae09f42b33b0817a0f884ca00042a77a684ea826426b09a829f7e984f270b426b13684de726408f4308491003c082003826a0c0808d0a6c03a2319e7275088ca61b87327a7424b09284590a5c3ae0b283920e69f3e8589f390a4cb86029428f74e9d6a1339d9d029cc3e02941d307484e605742273788dea089427b0c194e5059c1669088dca4e1827a1fd428b01c872e1c694fd09ec39650942533268039092c04a0b4424305e981107dc04a2fd419707d819506edb163be8c32092402f00ba33d061c4a606184de13a9e11069ce2212184ea1339b05053c1ba05381a612140f713a9e7279f9cca03d9ae1087de6e04684ea81a406f71880b67958556154806e2d69d1664e9ef107dc1f67be84326d041f710f843506ec4ea13383c206d843e6c141a710e82f5065c19679841a326c98dd065ddde10e9acd061cf7e12941730a9817213c84ea6f4417333e9e39057de8a77d843a6b8414f77b9e8210e9ad904ec096065413316c821103fc27e82d821d03ec072002800219b80b503bc07294081c20eb40e767499d62ac404f07d82e900ec04e30f807200e80fa2e28b862e380fe16f85b6164845227380e6476827e0b0817a13483c60029e55039c04e01c803a03f859211489ce30f80fa04a8072164833e16f8b860ba827e0368dca07880cb002a059018c1c205b403b00e80ca01c804e30f9d862e1858a0cf8afa87a403b01c804e30f80ca7618b86063842a00e8b760e7800604c8cfe0e080e629e8a7e2b4806203b804a0b481a604e976607f84bd04ec25200240ef01c817615680ed039c04e032813201c839e30f9d862e1818e33f838210a8b76001a1ea039882e0c6858e03bc37604e817e09f83b60c881a203693da0a2a085037c4f601281a100ec6b601380ca01c8c3e7618b86063813200e8cfe0df403b1ac8b7633f800601c858e0cf845224c869a5ac8022010817e))) (q (q (ReplayFast.packedGroup 6 0x1c8006051802e02c400700080120038072001800a00585b216f851e096824e00f802a062869a118a2e201c804e05f8c6203d40170448001002d88a000400700083b200480062e38051001c01239f86fe2aa807200080960ec82da111a5161bc800e001863a017400701c801200080960ec82da1118e7e1bf8aa2003a5160ad80361bc801201ca32a6c58fea07986b211c4003004800e01c85b216f858e000849639f80068ca9b164fb8df66f58a0628b8a2638a800a01a825a098824e1bf80d62aa834a09c921e064809a2b0884a01f84c5002c00e16385be0048072002810a1bfa51600e8c324a38aaa2588365002c00e16385be16c80720d383120bba10207796e22588c1600e82f242b4003003858e16f8072005800200e80622b5850e006816e01c800e1638016000803a0188ad6004a1ea32280b2010804a008814a143801a0028e720d894f60d7995a1024003005800e163801201280724fa832e2b4802609684560008032007835e04f9d4100cc00e009825a000807200480160cb844624c858e16f85b205f80321a6841a05b815e0f58dda049403300580124fa8ad2003893201285b205f832e01c8026115826204a85be00a97660f182067509d363599d2d009c00e16f8072034816e01c80d2005801f004800e24c85be0128331005c00e02180a1003c0161648016162800e0238072154855a155801213584b26c5a2e200a827e1ad80de007802603482127ca845a000815e03c8ec200c4027005800e15580128b8827e16284d615680260009a4a69381060c783269118629009c03a315827e03686b6004807200c8ad687a8dba69891424458d722479cd607c8722472401f08e8009005c08e01c8026004801600780ba034817611e8136000401f00380720078452273809e003807200784522738026023807209f817e00c86b60029e560f18179007c01600480260238072034801e00281e209f80fe1a1823d005c026003808e01c81461438212116806612480b20268002005801e6218ace73789ca28280fd005c08e0098072101801200380166c5814602c8b122cc81761aca5021a980ee37f85fa4624027004807200380260238006011803a11482522b589ce0aa801b0068122693404700180720038026066808e034a3023b0869e05da4a205c8d421908dae0909b62070827e1aa8279009c19a143a27e084400f02380a600e806201c809207a8222004802623288ba231840602f805602b86f2011827e3008af20d1a0b600383da93b830e000402702380260434093029803a004808e018807202f80b616485b602a84d600c9e560f1809102fc0a600e808e018802502ac48222e88ca32083468b882860fc4027002801201c81e200c80ea00940a7023807202a80be00780a600481e21bc868603f40ab023810a02a807102fc08e01c83d600480bb01c800a07880ea02f81620b840ab0188211006c062006812269240a7023807200280020f59f2a034408f00f801201e80721ad823e09f405b89386f239f8059022c6b200f408353b94621d894c101ec63a00f406f032a01e7698756068405339f81b900fc11201c82ae00084ca606872e534402f2c48139004c03e0228072014806e00b808e0a2807a00480825ed848e53f401300b805200f808a01c806e02a8012038813101ec03e022807201b80aa02985b2084807a022806e01480a611a9b0e16c803e01c80aa02583be739808e0a2808208b92c5029c08a00f805201b808e0a28012029408f01c80aa00082ae096846a023402f014803e022807201b80aa162858e067802e000808f1ad808d00bc052162803e022807201b80aa0048592147828a020802e552948e2f99f9a137a09102ac26a65e406f014803e02280720c6806e164858a00480aa02e800281583368108d4600a40c381a84f271e406f014806e0808072122803e022832a0f785b611a846e04783a901bc0720fe858e060405300f808a01c83d603481460fe82660d6858e00082120a2a27e029403f014806e181808a01c800200f833e0fb80220548342795858a16383c64309d9205f403f022805201b9a4a6938002181803a01c80fa096849219b88ca00f814282b83e60868daa130918901bc42601c4053022805201b809202ac28a029c08254f409300e807200080fa0de866e22e9d1602b8072000825a12481420dea502023838204682360dc823101bc05200e887e022807230f84120cf83ee20b831a1498592162858e02982d60ff8b8a024a04201ba055024c08a01c828a02094da52382de07440830a28081014c03a01c8112024806216380aa09b8051022c00a0a2808a53f8082044800a0a2808a53f808201c87220318ec25fa8de637b80c216f935a16480e25dc82c608481da110816a0d583a20be81c661f891a28aa38d030c08a53f800a0a2808201c800603040c7002828a02294fe02082520018309024c07200e833e018408b0318092022801200280721c5870a03094d216480e21a68592) (ReplayFast.packedGroup 2 0x800601e8112004800e01ca24e1bc8ee200285b216f821618788dd002c00e16f800201c800a085803a001807a00486f2893803e044800e012858e016802a1a681ae0fa849a0629c0201b807628f817e07380c25918c6607f8082921891e444400b0228001001c00e1638002)) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  intro h16 h48 h78 h88 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u95 := (R u96 (R u92 (R u88 (zu 31 1 [30,27,23] (by decide)) 88) 92) 96)
  have u94 := (R u96 (R u92 (R u88 (zu 31 1 [29,27,23] (by decide)) 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 (zu 31 1 [27,23,63] (by decide)) 88) 92) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35017 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 25 0 (by decide)),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),bk1.1.1.1.1.2.1⟩,⟨Z941,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z941,Z941⟩,⟨Z1849,(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),Z1849,Z1849⟩,⟨(R Z2675 u124 124),(zp false [5,18,53] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z166,(zb 54 2 (by decide)),Z166,Z166⟩,⟨(R u88 Z1125 88),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2032,(zp true [38,55,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2820,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩⟩,⟨⟨Z345,(zp true [22,25] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1306,(zp true [19,22,25] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z2995 u124 124),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,21,22] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1517 u94 94),(R (R (zp true [21,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R (R Z3262 u95 95) u128 128),(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 29 3 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u94 94) u128 128),bk65.1.1.2.2.2.1⟩,⟨(R u88 Z1016 88),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1883,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1883,Z1883⟩,⟨bk113.2.2.2.1.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 59 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1165,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1165,Z1165⟩,⟨Z2065,(zp false [3,20] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨Z2840,(R (zp false [9,17,63] [] 0 0 (by decide)) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1337 92),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3074 u28 28),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1544,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1544,Z1544⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,30,51] [] 0 0 (by decide)) u95 95),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3339,(zp false [20,24,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 38 0 (by decide)),(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.2.1.2⟩,⟨(R u88 Z1034 88),(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1955,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1955,Z1955⟩,⟨Z2763,(R (zp false [5,33,63] [] 0 0 (by decide)) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z270,(zb 62 3 (by decide)),Z270,Z270⟩,⟨(R u88 Z1230 88),(zp true [14,22,28] [] 0 0 (by decide)),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z2096 u112 112),(zp false [5,54] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2872,(zp false [9,24,53] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u92 Z1388 92),(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk109.1.2.2.2.1,(R (zp false [53,63] [46] 0 1 (by decide)) u128 128),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(zp true [7,38,55] [] 0 0 (by decide)),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,6,18] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3415,(R (zp false [20,30,57] [] 0 0 (by decide)) u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 10 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1093,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1093,Z1093⟩,⟨Z1987,(R (R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1987,Z1987⟩,⟨Z2785,(zp false [6,17,53] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z309,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),Z309,Z309⟩,⟨(R u88 Z1250 88),(zp true [14,28,62] [] 0 0 (by decide)),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2201,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2201,Z2201⟩,⟨Z2950,(R (zp false [9,39,63] [] 0 0 (by decide)) u128 128),Z2950,Z2950⟩⟩,⟨⟨Z501,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z501,Z501⟩,⟨Z1466,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1466,Z1466⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z883,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z883,Z883⟩,⟨Z1779,(zp true [22,55,61] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3495,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 25 5 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨Z962,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z962,Z962⟩,⟨Z1862,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1862,Z1862⟩,⟨(R Z2679 u124 124),(R (zp false [5,20,30] [] 0 0 (by decide)) u95 95),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z186,(zb 55 2 (by decide)),Z186,Z186⟩,⟨(R u88 Z1133 88),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2046,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z2046,Z2046⟩,⟨Z2827,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z350,(zp true [25,26] [16] 1 0 (by decide)),Z350,Z350⟩,⟨Z1314,(zp true [19,22,37] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk107.1.2.2.1.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2999,(zp false [17,20,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z565,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z565,Z565⟩,⟨Z1526,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1526,Z1526⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3269,(zp false [18,51,53] [] 0 0 (by decide)),Z3269,Z3269⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 30 3 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨(R u88 Z1021 88),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1887,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u88 Z1175 88),(zp true [14,19,26] [] 0 0 (by decide)),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2074 u48 48),(R (zp false [3,63] [46] 0 1 (by decide)) u128 128),(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨Z2845,(zp false [9,18,51] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R u88 Z385 88),(zp true [28,55] [16] 1 0 (by decide)),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u92 Z1347 92),(R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [30,39] [46] 0 1 (by decide)) u95 95),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3078 u28 28),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,28,37] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1585,(zp true [22,26,37] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.2.2.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3357,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 41 0 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u128 128),bk65.1.2.2.1.2.1⟩,⟨Z1063,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1967,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1967,Z1967⟩,⟨Z2771,(zp false [5,51,57] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨Z277,(R (R (zp true [47] [16,32] 0 1 (by decide)) u48 48) u112 112),Z277,Z277⟩,⟨(R u96 (R u88 Z1236 88) 96),(zp true [14,22,61] [] 0 0 (by decide)),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨(R Z2101 u112 112),(zp false [6,18] [46] 0 1 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u88 Z2882 88),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z469,(zp true [7,11,19] [] 0 0 (by decide)),Z469,Z469⟩,⟨(R u92 Z1395 92),(zp true [19,55,61] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3169,(zp false [17,53,57] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1754,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1754,Z1754⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,6,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3437,(R (zp false [20,39,63] [] 0 0 (by decide)) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 48 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1101,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1101,Z1101⟩,⟨Z1991,(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),Z1991,Z1991⟩,⟨Z2793,(R (zp false [6,18,30] [] 0 0 (by decide)) u95 95),Z2793,Z2793⟩⟩,⟨⟨Z322,(zp true [19,26] [32] 0 1 (by decide)),Z322,Z322⟩,⟨Z1275,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1275,Z1275⟩,⟨Z2205,(R (zp false [17,63] [40] 1 0 (by decide)) u128 128),Z2205,Z2205⟩,⟨Z2962,(zp false [17,18,20] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z508 u78 78),(zp true [7,14,26] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1477,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1477,Z1477⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R (R Z3210 u94 94) u128 128),(R (zp false [18,24,63] [] 0 0 (by decide)) u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z906,(zp true [11,14,25] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1784,(zp true [25,26,28] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2626,(R (zp false [5,17,30] [] 0 0 (by decide)) u95 95),Z2626,Z2626⟩,⟨Z3501,(R (zp false [24,30,51] [] 0 0 (by decide)) u95 95),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 4 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z985,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z985,Z985⟩,⟨Z1873,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1873,Z1873⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z191,(zb 57 0 (by decide)),Z191,Z191⟩,⟨(R Z1146 u94 94),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2050,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z2050,Z2050⟩,⟨Z2832,(zp false [9,17,24] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z354,(zp true [25,37] [16] 1 0 (by decide)),Z354,Z354⟩,⟨Z1324,(zp true [19,22,55] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [20,63] [40] 1 0 (by decide)) u128 128),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u92 Z605 92),(zp true [7,22,35] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1536,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1536,Z1536⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3319,(R (zp false [18,54,63] [] 0 0 (by decide)) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 1 (by decide)),(R (R (zp false [30,39,63] [] 0 0 (by decide)) u95 95) u128 128),bk1.1.2.1.1.2.2⟩,⟨Z1025,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z1025,Z1025⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2749,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z247,(zb 61 2 (by decide)),Z247,Z247⟩,⟨(R u88 Z1181 88),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2079,(zp false [5,17] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨Z2852,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u88 Z395 88),(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1358 u94 94),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z685 16),(zp true [7,35,38] [] 0 0 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1589,(zp true [22,26,55] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3375,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1068,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨Z1976,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),Z1976,Z1976⟩,⟨Z2776,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [11,47] [16] 0 0 (by decide)) u48 48) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1240 88),(zp true [14,25,61] [] 0 0 (by decide)),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z477,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z477,Z477⟩,⟨(R u92 Z1442 92),(zp true [21,22,26] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,5,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3180,(zp false [18,20,24] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,55,61] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1769,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1769,Z1769⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3462,(zp false [20,53,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,(zb 51 4 (by decide)),Z158,Z158⟩,⟨Z1105,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1995,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1995,Z1995⟩,⟨Z2807,(zp false [6,20,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z331,(zp true [21,25] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1286,(R (R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1286,Z1286⟩,⟨bk43.2.1.1.1.1,(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2978,(zp false [17,18,33] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z512,(zp true [7,19,22] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1490,(zp true [21,28,37] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3234,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩,⟨⟨Z926,(zp true [11,19,41] [] 0 0 (by decide)),Z926,Z926⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2645,(zp false [5,17,54] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3519,(zp false [24,39,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 2 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u128 128),bk65.1.1.2.1.2.1⟩,⟨Z992,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z992,Z992⟩,⟨Z1879,(zp true [26,28,55] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 59 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1161,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2056,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z2056,Z2056⟩,⟨Z2836,(zp false [9,17,51] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z360,(R (zp true [25,59] [16] 1 0 (by decide)) u124 124),Z360,Z360⟩,⟨(R Z1330 u28 28),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2241 107),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,22,62] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1540 u32 32),(zp true [21,61,62] [] 0 0 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3324,(zp false [20,24,33] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 5 (by decide)),(R (R (zp false [30,57,63] [] 0 0 (by decide)) u95 95) u128 128),bk1.1.2.2.1.1⟩,⟨(R u92 Z1029 92),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2756,(R (zp false [5,30,53] [] 0 0 (by decide)) u95 95),Z2756,Z2756⟩⟩,⟨⟨Z263,(zb 62 0 (by decide)),Z263,Z263⟩,⟨Z1190,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z1190,Z1190⟩,⟨Z2087,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z2087,Z2087⟩,⟨(R Z2866 u24 24),(R (zp false [9,20,63] [] 0 0 (by decide)) u128 128),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1382 u28 28),(zp true [19,38,55] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [51,63] [46] 0 1 (by decide)) u128 128),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [17,33,63] [] 0 0 (by decide)) u128 128),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1593 u32 32),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,53,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3385,(R (zp false [20,30,39] [] 0 0 (by decide)) u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 44 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1082,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1082,Z1082⟩,⟨Z1983,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1983,Z1983⟩,⟨Z2781,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 (R u88 Z1244 88) 96),(zp true [14,26,62] [] 0 0 (by decide)),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨Z2175,(R (zp false [6,63] [46] 0 1 (by decide)) u128 128),Z2175,Z2175⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z485,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z485,Z485⟩,⟨(R u96 (R u92 Z1450 92) 96),(zp true [21,22,55] [] 0 0 (by decide)),(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u109 Z2328 109),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3184,(zp false [18,20,51] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1774,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1774,Z1774⟩,⟨bk113.2.1.2.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3488,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z162,(zb 53 4 (by decide)),Z162,Z162⟩,⟨Z1115,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨Z2017,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z2017,Z2017⟩,⟨Z2816,(zp false [6,24,53] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z340,(zp true [21,37] [16] 1 0 (by decide)),Z340,Z340⟩,⟨Z1301,(zp true [14,55,62] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2991,(zp false [17,18,54] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,19,38] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3248,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z932,(zp true [11,21,35] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1837,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1837,Z1837⟩,⟨Z2651,(zp false [5,18,24] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3525,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 25 1 (by decide)),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),bk1.1.1.1.2.1⟩,⟨Z958,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z958,Z958⟩,⟨Z1850,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1850,Z1850⟩,⟨(R Z2676 u124 124),(R (zp false [5,18,63] [] 0 0 (by decide)) u128 128),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z167,(m.conC 3 (by decide)),Z167,Z167⟩,⟨Z1127,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z1127,Z1127⟩,⟨Z2038,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),Z2038,Z2038⟩,⟨Z2821,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2821,Z2821⟩⟩,⟨⟨Z346,(zp true [22,28] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1307,(zp true [19,22,26] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.2.1.1.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z2996 u124 124),(zp false [17,20,39] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,21,26] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1518 u95 95),(zp true [21,38,55] [] 0 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R Z3263 u95 95),(R (R (zp false [18,30,63] [] 0 0 (by decide)) u95 95) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 29 5 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨(R u92 Z1017 92),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1884,(zp true [26,37,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 59 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1166,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1166,Z1166⟩,⟨Z2068,(zp false [3,39] [40] 1 0 (by decide)),Z2068,Z2068⟩,⟨Z2841,(zp false [9,18,24] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1341,(zp true [19,26,55] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [29,63] [40] 0 0 (by decide)) u94 94) u128 128),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3075 u28 28),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,26,37] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1545 u32 32),(zp true [22,25,55] [] 0 0 (by decide)),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u113 Z2521 113),(R (R (zp false [3,30,63] [] 0 0 (by decide)) u95 95) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(zp false [20,24,57] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 3 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.2.2.1⟩,⟨(R u92 Z1035 92),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1956,(zp true [28,41,55] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2764,(zp false [5,39,51] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z271,(zb 62 4 (by decide)),Z271,Z271⟩,⟨(R u88 Z1231 88),(zp true [14,22,38] [] 0 0 (by decide)),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2098,(R (zp false [5,63] [40] 1 0 (by decide)) u128 128),Z2098,Z2098⟩,⟨(R u88 Z2873 88),(zp false [9,24,57] [] 0 0 (by decide)),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u92 Z1389 92),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk109.2.1.1.1.1,(R (zp false [54,63] [46] 0 1 (by decide)) u128 128),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,37,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3417,(R (R (zp false [20,30,63] [] 0 0 (by decide)) u95 95) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1094,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1988,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1988,Z1988⟩,⟨Z2786,(zp false [6,17,54] [] 0 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨Z310,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),Z310,Z310⟩,⟨Z1254,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1254,Z1254⟩,⟨Z2202,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),Z2202,Z2202⟩,⟨Z2956,(R (zp false [9,51,63] [] 0 0 (by decide)) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z505,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z505,Z505⟩,⟨Z1467,(zp true [21,25,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.2.1.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨(R (R Z3207 u94 94) u128 128),(zp false [18,24,39] [] 0 0 (by decide)),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z894,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1780,(zp true [22,55,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3496,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 26 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.1.2⟩,⟨Z980,(zp true [11,35,41] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1866,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1866,Z1866⟩,⟨(R Z2680 u124 124),(zp false [5,20,33] [] 0 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z188,(zb 55 3 (by decide)),Z188,Z188⟩,⟨(R u88 Z1134 88),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2047,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z2047,Z2047⟩,⟨Z2828,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z351,(zp true [25,26] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1315,(zp true [19,22,38] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk107.1.2.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk43.2.2.2.2.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,21,55] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1527,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1527,Z1527⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3275,(zp false [18,51,54] [] 0 0 (by decide)),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 5 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u94 94) u128 128),(R u65 Z34 65)⟩,⟨(R u88 Z1022 88),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1888,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1888,Z1888⟩,⟨Z2734,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 61 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u88 Z1177 88),(zp true [14,19,35] [] 0 0 (by decide)),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2075 u48 48),(zp false [5,6] [46] 0 1 (by decide)),(R Z2075 u48 48),(R Z2075 u48 48)⟩,⟨Z2846,(zp false [9,18,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u88 Z389 88),(zp true [28,55] [32] 0 1 (by decide)),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u92 Z1348 92),(zp true [19,28,55] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [30,53] [40] 0 0 (by decide)) u95 95),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3105,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z673 16),(zp true [7,28,41] [] 0 0 (by decide)),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1586,(zp true [22,26,38] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3359,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 41 1 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.2.2.2⟩,⟨Z1064,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1064,Z1064⟩,⟨Z1972,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1972,Z1972⟩,⟨Z2772,(R (zp false [5,51,63] [] 0 0 (by decide)) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z283,(zp true [7,19] [16] 1 0 (by decide)),Z283,Z283⟩,⟨(R u88 Z1237 88),(zp true [14,22,62] [] 0 0 (by decide)),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,20] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u88 Z2885 88),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z471,(zp true [7,11,22] [] 0 0 (by decide)),Z471,Z471⟩,⟨(R Z1412 u95 95),(zp true [19,55,62] [] 0 0 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3171,(R (zp false [17,53,63] [] 0 0 (by decide)) u128 128),Z3171,Z3171⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1755,(zp true [22,38,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3439,(zp false [20,51,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,(zb 51 0 (by decide)),Z139,Z139⟩,⟨Z1102,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z1102,Z1102⟩,⟨Z1992,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1992,Z1992⟩,⟨Z2795,(zp false [6,20,24] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z323,(R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u112 112),Z323,Z323⟩,⟨Z1276,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1276,Z1276⟩,⟨Z2206,(R (zp false [17,63] [46] 0 1 (by decide)) u128 128),Z2206,Z2206⟩,⟨Z2965,(zp false [17,18,24] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z509,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z509,Z509⟩,⟨Z1487,(zp true [21,26,55] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk109.2.1.2.1.2,(zp false [3,17,51] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3211,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3211,Z3211⟩⟩,⟨⟨Z907,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z907,Z907⟩,⟨bk43.1.1.2.1.2.2,(zp true [25,26,37] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2628,(zp false [5,17,39] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3505,(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 5 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z986,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z986,Z986⟩,⟨Z1875,(zp true [25,55,61] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.2.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z192,(zb 57 3 (by decide)),Z192,Z192⟩,⟨Z1148,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z2052,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112),Z2052,Z2052⟩,⟨Z2833,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1325,(zp true [19,22,62] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [20,63] [46] 0 1 (by decide)) u128 128),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [17,24,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z611 92),(zp true [7,22,37] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1537,(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),Z1537,Z1537⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3320,(R (zp false [18,57,63] [] 0 0 (by decide)) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 2 (by decide)),(R (R (zp false [30,51,63] [] 0 0 (by decide)) u95 95) u128 128),bk1.1.2.1.2.1.1⟩,⟨(R u92 (R u88 Z1026 88) 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u92 (R u88 Z1026 88) 92),(R u92 (R u88 Z1026 88) 92)⟩,⟨bk45.1.2.1.1.1,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2750,(R (zp false [5,30,33] [] 0 0 (by decide)) u95 95),Z2750,Z2750⟩⟩,⟨⟨Z257,(zb 61 3 (by decide)),Z257,Z257⟩,⟨(R u88 Z1184 88),(zp true [14,21,22] [] 0 0 (by decide)),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2081,(zp false [5,18] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2854,(R (zp false [9,20,30] [] 0 0 (by decide)) u95 95),Z2854,Z2854⟩⟩,⟨⟨(R u88 Z398 88),(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1360,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1360,Z1360⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [30,63] [40] 1 0 (by decide)) u95 95) u128 128),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z688,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z688,Z688⟩,⟨Z1590,(zp true [22,26,61] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3378,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 42 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1070,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1070,Z1070⟩,⟨Z1979,(zp true [35,37,38] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2777,(zp false [6,17,18] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u96 (R u88 Z1241 88) 96),(zp true [14,26,28] [] 0 0 (by decide)),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,30] [46] 0 1 (by decide)) u95 95),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2916,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z478,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨(R u96 (R u92 Z1444 92) 96),(zp true [21,22,28] [] 0 0 (by decide)),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨bk109.1.2.1.2.1,(zp false [3,5,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3181,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,55,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1770,(zp true [22,41,55] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3463,(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,(zb 51 5 (by decide)),Z159,Z159⟩,⟨Z1112,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1112,Z1112⟩,⟨Z1996,(R (R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1996,Z1996⟩,⟨Z2809,(R (zp false [6,20,63] [] 0 0 (by decide)) u128 128),Z2809,Z2809⟩⟩,⟨⟨Z333,(zp true [21,26] [16] 1 0 (by decide)),Z333,Z333⟩,⟨Z1287,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1287,Z1287⟩,⟨bk43.1.2.2.2.1.1,(zp false [18,53] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2979,(zp false [17,18,39] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,19,28] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1491,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z1491,Z1491⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,18,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3235,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3235,Z3235⟩⟩,⟨⟨Z929,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z929,Z929⟩,⟨bk107.1.1.2.2.2.2,(zp true [25,28,37] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2646,(zp false [5,17,57] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3521,(zp false [24,51,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 5 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z993,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z993,Z993⟩,⟨Z1880,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1880,Z1880⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,24,30] [] 0 0 (by decide)) u95 95),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 59 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1162,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1162,Z1162⟩,⟨Z2059,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),Z2059,Z2059⟩,⟨Z2837,(zp false [9,17,53] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u16 Z362 16),(zp true [26,28] [16] 1 0 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1333 u28 28),(zp true [19,25,55] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2242,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2242,Z2242⟩,⟨(R Z3047 u124 124),(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,25,37] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1541 u32 32),(zp true [22,25,26] [] 0 0 (by decide)),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3325,(zp false [20,24,39] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 35 4 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1031,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨bk109.1.1.2.2.2.1,(zp true [28,37,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2757,(R (zp false [5,30,57] [] 0 0 (by decide)) u95 95),Z2757,Z2757⟩⟩,⟨⟨Z267,(m.conC 6 (by decide)),Z267,Z267⟩,⟨Z1193,(zp true [14,21,61] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2088,(R (zp false [5,30] [40] 1 0 (by decide)) u95 95),Z2088,Z2088⟩,⟨Z2867,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1383 u28 28),(R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2312 45),(zp false [53,54] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z750,(zp true [7,37,55] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R Z1594 u32 32),(zp true [22,28,55] [] 0 0 (by decide)),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3388,(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 44 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1089,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨Z1984,(zp true [35,38,55] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨Z2782,(R (zp false [6,17,30] [] 0 0 (by decide)) u95 95),Z2782,Z2782⟩⟩,⟨⟨(R Z299 u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u96 (R u88 Z1245 88) 96),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨Z2176,(zp false [9,20] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [9,30,63] [] 0 0 (by decide)) u95 95) u128 128),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z489,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨(R u96 (R u92 Z1451 92) 96),(zp true [21,22,61] [] 0 0 (by decide)),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨Z2329,(zp false [3,6,39] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3189,(zp false [18,20,53] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1775,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1775,Z1775⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3489,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z163,(zb 53 5 (by decide)),Z163,Z163⟩,⟨(R Z1121 u24 24),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2020,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z2020,Z2020⟩,⟨Z2817,(R (zp false [6,24,63] [] 0 0 (by decide)) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z341,(R (R (zp true [21,47] [16] 1 0 (by decide)) u48 48) u112 112),Z341,Z341⟩,⟨Z1302,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1302,Z1302⟩,⟨(R u43 Z2225 43),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2992,(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),Z2992,Z2992⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1514 u94 94) u95 95),(zp true [21,35,55] [] 0 0 (by decide)),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,18,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3258 u128 128),(R (zp false [18,30,39] [] 0 0 (by decide)) u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z933,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z933,Z933⟩,⟨Z1840,(zp true [25,35,55] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2652,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z2652,Z2652⟩,⟨Z3531,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 25 2 (by decide)),(R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95) u128 128),bk1.1.1.1.2.2.1⟩,⟨Z959,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z959,Z959⟩,⟨Z1853,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1853,Z1853⟩,⟨Z2677,(zp false [5,20,24] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z174,(zb 54 5 (by decide)),Z174,Z174⟩,⟨Z1128,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z2043,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z2043,Z2043⟩,⟨Z2822,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2822,Z2822⟩⟩,⟨⟨Z347,(R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u112 112),Z347,Z347⟩,⟨Z1312,(zp true [19,22,28] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2997,(zp false [17,20,51] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,21,28] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1524,(zp true [21,38,61] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨(R u49 Z2505 49),(zp false [3,20,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3265,(zp false [18,33,51] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 30 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z1018,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1885,(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 59 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1167,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2072,(zp false [3,39] [46] 0 1 (by decide)),Z2072,Z2072⟩,⟨Z2842,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2842,Z2842⟩⟩,⟨⟨Z380,(R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u112 112),Z380,Z380⟩,⟨Z1342,(zp true [19,26,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u94 94) u128 128),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3076 u28 28),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1583,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨Z2522,(zp false [3,33,39] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3352,(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 39 2 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.1.2.2⟩,⟨Z1042,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z1042,Z1042⟩,⟨Z1959,(zp true [28,41,61] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2768,(R (zp false [5,39,63] [] 0 0 (by decide)) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z272,(zb 62 5 (by decide)),Z272,Z272⟩,⟨(R u96 (R u88 Z1232 88) 96),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R Z2099 u112 112),(R (zp false [5,63] [46] 0 1 (by decide)) u128 128),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u88 Z2876 88),(R (zp false [9,24,63] [] 0 0 (by decide)) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z459,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z459,Z459⟩,⟨(R u92 Z1390 92),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [57,63] [46] 0 1 (by decide)) u128 128),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3153,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),Z3153,Z3153⟩⟩,⟨⟨(R Z776 u95 95),(zp true [7,41,55] [] 0 0 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3418,(R (zp false [20,33,63] [] 0 0 (by decide)) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1095,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1989,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1989,Z1989⟩,⟨Z2787,(R (zp false [6,17,63] [] 0 0 (by decide)) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z320,(zp true [19,25] [16] 1 0 (by decide)),Z320,Z320⟩,⟨Z1255,(zp true [14,35,55] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2203,(zp false [17,53] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z2958,(R (zp false [9,53,63] [] 0 0 (by decide)) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,14,22] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1468,(zp true [21,26,28] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.2.2.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨(R (R Z3208 u94 94) u128 128),(zp false [18,24,51] [] 0 0 (by decide)),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z904,(zp true [11,14,19] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1781,(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3498,(R (zp false [24,30,33] [] 0 0 (by decide)) u95 95),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 26 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z983,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z983,Z983⟩,⟨Z1869,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1869,Z1869⟩,⟨Z2681,(zp false [5,20,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z189,(m.conC 9 (by decide)),Z189,Z189⟩,⟨(R u88 Z1137 88),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2048,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),Z2048,Z2048⟩,⟨Z2830,(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),Z2830,Z2830⟩⟩,⟨⟨Z352,(zp true [25,28] [16] 1 0 (by decide)),Z352,Z352⟩,⟨Z1316,(zp true [19,22,41] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.2.1.1.1.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z589 u28 28),(zp true [7,22,26] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1528,(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1528,Z1528⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,24,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R (R Z3287 u32 32) u48 48),(R (zp false [18,51,63] [] 0 0 (by decide)) u128 128),(R (R Z3287 u32 32) u48 48),(R (R Z3287 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 11 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u94 94) u128 128),Z35⟩,⟨(R u92 Z1023 92),(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1889,(R (R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1889,Z1889⟩,⟨Z2743,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2743,Z2743⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 61 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u88 Z1178 88),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2076,(zp false [5,9] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2848,(R (zp false [9,18,63] [] 0 0 (by decide)) u128 128),Z2848,Z2848⟩⟩,⟨⟨(R u88 Z391 88),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u92 Z1349 92),(zp true [19,28,62] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [30,53] [46] 0 1 (by decide)) u95 95),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [17,30,33] [] 0 0 (by decide)) u95 95),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1587,(zp true [22,26,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3372,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 41 2 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u128 128),bk65.1.2.2.1.1⟩,⟨Z1065,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1973,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1973,Z1973⟩,⟨Z2774,(R (zp false [5,53,63] [] 0 0 (by decide)) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z286,(zp true [7,25] [16] 1 0 (by decide)),Z286,Z286⟩,⟨(R u96 (R u88 Z1238 88) 96),(zp true [14,25,26] [] 0 0 (by decide)),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [6,20] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2887 u128 128),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z472,(zp true [7,11,37] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R u96 (R u92 Z1440 92) 96),(R (zp true [19,59,61] [] 0 0 (by decide)) u124 124),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,5,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3173,(R (zp false [17,54,63] [] 0 0 (by decide)) u128 128),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1756,(zp true [22,38,61] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3456,(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,(zb 51 1 (by decide)),Z141,Z141⟩,⟨Z1103,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1993,(zp true [37,38,55] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨Z2796,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2796,Z2796⟩⟩,⟨⟨Z328,(R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u112 112),Z328,Z328⟩,⟨Z1279,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1279,Z1279⟩,⟨bk43.1.2.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2968,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,14,55] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1488,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1488,Z1488⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [3,17,53] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3220,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z908,(zp true [11,14,55] [] 0 0 (by decide)),Z908,Z908⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2633,(zp false [5,17,51] [] 0 0 (by decide)),Z2633,Z2633⟩,⟨Z3506,(R (R (zp false [24,30,63] [] 0 0 (by decide)) u95 95) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 28 0 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨Z988,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z988,Z988⟩,⟨Z1876,(zp true [25,61,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.2.2.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨Z193,(zb 57 4 (by decide)),Z193,Z193⟩,⟨Z1159,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z2053,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),Z2053,Z2053⟩,⟨Z2834,(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),Z2834,Z2834⟩⟩,⟨⟨Z357,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),Z357,Z357⟩,⟨Z1326,(zp true [19,25,26] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [29,30] [46] 0 1 (by decide)) u94 94) u95 95),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,24,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1538,(zp true [21,55,61] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3321,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 3 (by decide)),(R (R (zp false [30,53,63] [] 0 0 (by decide)) u95 95) u128 128),bk1.1.2.2.1.2.1⟩,⟨(R u88 Z1027 88),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2754,(R (zp false [5,30,39] [] 0 0 (by decide)) u95 95),Z2754,Z2754⟩⟩,⟨⟨Z261,(zb 61 4 (by decide)),Z261,Z261⟩,⟨Z1186,(zp true [14,21,26] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2082,(zp false [5,20] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2857,(zp false [9,20,54] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1371,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [30,63] [46] 0 1 (by decide)) u95 95) u128 128),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [17,30,54] [] 0 0 (by decide)) u95 95),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z696,(zp true [7,35,55] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1591,(zp true [22,26,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3380,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z87,(zb 42 2 (by decide)),Z87,Z87⟩,⟨Z1076,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z1981,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1981,Z1981⟩,⟨Z2778,(zp false [6,17,20] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z296,(R (R (zp true [11,47] [32] 0 0 (by decide)) u48 48) u112 112),Z296,Z296⟩,⟨(R u96 (R u88 Z1242 88) 96),(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [9,30,51] [] 0 0 (by decide)) u95 95),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z480,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z480,Z480⟩,⟨(R u96 (R u92 Z1445 92) 96),(zp true [21,22,38] [] 0 0 (by decide)),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u128 128),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3182,(R (zp false [18,20,30] [] 0 0 (by decide)) u95 95),Z3182,Z3182⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1771,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1771,Z1771⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,9,30] [] 0 0 (by decide)) u95 95),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3464,(R (zp false [20,54,63] [] 0 0 (by decide)) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,(zb 53 0 (by decide)),Z160,Z160⟩,⟨Z1113,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨Z1999,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1999,Z1999⟩,⟨Z2810,(R (zp false [6,24,30] [] 0 0 (by decide)) u95 95),Z2810,Z2810⟩⟩,⟨⟨Z334,(zp true [21,28] [16] 1 0 (by decide)),Z334,Z334⟩,⟨Z1292,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1292,Z1292⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2989,(zp false [17,18,51] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,19,35] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1509,(zp true [21,28,55] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3236,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩,⟨⟨Z930,(zp true [11,19,55] [] 0 0 (by decide)),Z930,Z930⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2647,(R (zp false [5,17,63] [] 0 0 (by decide)) u128 128),Z2647,Z2647⟩,⟨Z3522,(R (zp false [24,51,63] [] 0 0 (by decide)) u128 128),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 29 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨Z999,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1881,(zp true [26,28,62] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,24,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 59 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1163,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112) u124 124),Z1163,Z1163⟩,⟨Z2061,(R (zp true [55,59,61] [] 0 0 (by decide)) u124 124),Z2061,Z2061⟩,⟨Z2838,(zp false [9,17,54] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z364 16),(zp true [26,28] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1335 92),(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3063,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3063,Z3063⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,25,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1542 u32 32),(zp true [22,25,28] [] 0 0 (by decide)),(R Z1542 u32 32),(R Z1542 u32 32)⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3326,(zp false [20,24,51] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 0 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),bk1.1.2.2.2.1.1⟩,⟨(R u92 (R u88 Z1032 88) 92),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u92 (R u88 Z1032 88) 92),(R u92 (R u88 Z1032 88) 92)⟩,⟨Z1939,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1939,Z1939⟩,⟨Z2759,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u95 95) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z268,(zb 62 1 (by decide)),Z268,Z268⟩,⟨(R Z1200 u95 95),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2091,(R (zp false [5,30] [46] 0 1 (by decide)) u95 95),Z2091,Z2091⟩,⟨Z2869,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),Z2869,Z2869⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1384 u28 28),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk109.1.2.2.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z761,(zp true [7,37,62] [] 0 0 (by decide)),Z761,Z761⟩,⟨Z1678,(zp true [22,28,61] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,6,9] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3390,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1090,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1090,Z1090⟩,⟨Z1985,(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1985,Z1985⟩,⟨Z2783,(zp false [6,17,33] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨Z300,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),Z300,Z300⟩,⟨(R u88 Z1246 88),(zp true [14,28,55] [] 0 0 (by decide)),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2178,(zp false [17,20] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2946,(R (zp false [9,33,63] [] 0 0 (by decide)) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z495,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z495,Z495⟩,⟨(R u96 (R u92 Z1456 92) 96),(zp true [21,22,62] [] 0 0 (by decide)),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3201,(R (zp false [18,20,63] [] 0 0 (by decide)) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1777,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1777,Z1777⟩,⟨bk113.2.1.2.1.1,(zp false [5,9,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3491,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,(zb 54 0 (by decide)),Z164,Z164⟩,⟨(R u88 Z1122 88),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2021,(R (R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z2021,Z2021⟩,⟨Z2818,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2818,Z2818⟩⟩,⟨⟨Z343,(R (R (zp true [21,47] [32] 0 1 (by decide)) u48 48) u112 112),Z343,Z343⟩,⟨Z1304,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z1304,Z1304⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z2993 u124 124),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,19,55] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1515 u94 94) u95 95),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R (R Z3260 u95 95) u128 128),(R (zp false [18,30,51] [] 0 0 (by decide)) u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z934,(zp true [11,22,35] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1841,(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),Z1841,Z1841⟩,⟨Z2664,(zp false [5,18,39] [] 0 0 (by decide)),Z2664,Z2664⟩,⟨Z3553,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 25 4 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z960,(zp true [11,28,55] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1856,(zp true [25,41,55] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R Z2678 u124 124),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z185,(zb 55 0 (by decide)),Z185,Z185⟩,⟨Z1131,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1131,Z1131⟩,⟨Z2044,(R (R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z2044,Z2044⟩,⟨Z2823,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2823,Z2823⟩⟩,⟨⟨Z349,(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u112 112),Z349,Z349⟩,⟨Z1313,(zp true [19,22,35] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z2998 u124 124),(zp false [17,20,53] [] 0 0 (by decide)),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,21,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1525,(zp true [21,38,62] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u128 128),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3266,(zp false [18,39,51] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 30 1 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u94 94) u128 128),bk65.1.1.2.2.2.2⟩,⟨(R u92 (R u88 Z1020 88) 92),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u92 (R u88 Z1020 88) 92),(R u92 (R u88 Z1020 88) 92)⟩,⟨Z1886,(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1886,Z1886⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1168,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨(R Z2073 u48 48),(zp false [3,53] [46] 0 1 (by decide)),(R Z2073 u48 48),(R Z2073 u48 48)⟩,⟨Z2843,(zp false [9,18,33] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u88 Z382 88),(R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,(zp true [19,28,37] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u94 94) u128 128),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3077 u28 28),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,26,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1584,(zp true [22,26,28] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,33,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3353,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 39 5 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.2.1.1⟩,⟨Z1044,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1962,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1962,Z1962⟩,⟨Z2769,(zp false [5,51,53] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z273,(zb 63 3 (by decide)),Z273,Z273⟩,⟨(R u96 (R u88 Z1235 88) 96),(zp true [14,22,55] [] 0 0 (by decide)),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R Z2100 u112 112),(zp false [6,17] [46] 0 1 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u88 Z2879 88),(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z466,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z466,Z466⟩,⟨(R u92 Z1394 92),(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.2.1.1.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3158,(zp false [17,53,54] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1745,(zp true [22,37,62] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,6,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3432,(zp false [20,39,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1100,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z1990,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z1990,Z1990⟩,⟨Z2790,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2790,Z2790⟩⟩,⟨⟨Z321,(zp true [19,26] [16] 1 0 (by decide)),Z321,Z321⟩,⟨Z1258,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1258,Z1258⟩,⟨Z2204,(zp false [17,54] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2959,(R (zp false [9,57,63] [] 0 0 (by decide)) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,14,25] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1471,(zp true [21,26,37] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R Z3209 u94 94),(zp false [18,24,53] [] 0 0 (by decide)),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z905,(zp true [11,14,22] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1782,(zp true [22,61,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3500,(R (zp false [24,30,39] [] 0 0 (by decide)) u95 95),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 2 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u94 94) u128 128),bk65.1.1.1.1.2.1⟩,⟨Z984,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z984,Z984⟩,⟨Z1870,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1870,Z1870⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z190,(zb 56 0 (by decide)),Z190,Z190⟩,⟨Z1140,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z2049,(zp true [41,55,61] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2831,(R (zp false [6,51,63] [] 0 0 (by decide)) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z353,(zp true [25,28] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1317,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z1317,Z1317⟩,⟨bk107.2.1.1.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z599 92),(zp true [7,22,28] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1529,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1529,Z1529⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3318,(R (zp false [18,53,63] [] 0 0 (by decide)) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 0 (by decide)),(R (zp false [30,33,51] [] 0 0 (by decide)) u95 95),bk1.1.2.1.2.1.2⟩,⟨(R u92 Z1024 92),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1890,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1890,Z1890⟩,⟨Z2748,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2748,Z2748⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 7 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u88 Z1180 88),(zp true [14,19,55] [] 0 0 (by decide)),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2078,(zp false [5,9] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2851,(zp false [9,20,24] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨Z392,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z392,Z392⟩,⟨Z1353,(zp true [19,35,38] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk45.2.1.1.1.1,(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [17,30,39] [] 0 0 (by decide)) u95 95),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z683 16),(zp true [7,35,37] [] 0 0 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1588,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1588,Z1588⟩,⟨bk49.1.2.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3373,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 4 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u128 128),bk65.1.2.2.1.2.2⟩,⟨Z1067,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1975,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),Z1975,Z1975⟩,⟨Z2775,(zp false [6,9,17] [] 0 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨Z289,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),Z289,Z289⟩,⟨(R u88 Z1239 88),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2893,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z475,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),Z475,Z475⟩,⟨(R u92 Z1441 92),(zp true [21,22,25] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk109.1.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3176,(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z830,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z830,Z830⟩,⟨Z1768,(zp true [22,38,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2575,(zp false [5,9,20] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3458,(zp false [20,53,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z151,(zb 51 2 (by decide)),Z151,Z151⟩,⟨Z1104,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z1994,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1994,Z1994⟩,⟨Z2797,(zp false [6,20,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z330,(zp true [21,22] [16] 1 0 (by decide)),Z330,Z330⟩,⟨Z1281,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1281,Z1281⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2971,(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),Z2971,Z2971⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,14,62] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1489,(zp true [21,26,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,17,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3232,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩,⟨⟨Z924,(zp true [11,19,22] [] 0 0 (by decide)),Z924,Z924⟩,⟨bk107.1.1.2.2.1.2,(zp true [25,26,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2639,(zp false [5,17,53] [] 0 0 (by decide)),Z2639,Z2639⟩,⟨Z3517,(zp false [24,39,51] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 28 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z989,(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z989,Z989⟩,⟨Z1877,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z1877,Z1877⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u128 128),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z194,(m.conC 2 (by decide)),Z194,Z194⟩,⟨Z1160,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1160,Z1160⟩,⟨Z2055,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z2055,Z2055⟩,⟨Z2835,(zp false [9,17,39] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z358 16),(zp true [25,55] [16] 1 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1327,(zp true [19,25,35] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z618,(zp true [7,22,55] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1539,(zp true [21,55,62] [] 0 0 (by decide)),Z1539,Z1539⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3322,(R (zp false [20,24,30] [] 0 0 (by decide)) u95 95),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 4 (by decide)),(R (R (zp false [30,54,63] [] 0 0 (by decide)) u95 95) u128 128),bk1.1.2.1.2.2.2⟩,⟨(R u88 Z1028 88),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨bk109.1.1.2.1.2,(zp true [28,35,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2755,(R (zp false [5,30,51] [] 0 0 (by decide)) u95 95),Z2755,Z2755⟩⟩,⟨⟨Z262,(zb 61 5 (by decide)),Z262,Z262⟩,⟨Z1187,(zp true [14,21,28] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2085,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2085,Z2085⟩,⟨(R Z2865 u24 24),(zp false [9,20,57] [] 0 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z406,(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),Z406,Z406⟩,⟨(R Z1381 u28 28),(R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [39,63] [46] 0 1 (by decide)) u128 128),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.1,(R (R (zp false [17,30,63] [] 0 0 (by decide)) u95 95) u128 128),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z724,(zp true [7,37,38] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1592,(zp true [22,28,38] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,53,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3382,(R (zp false [20,30,33] [] 0 0 (by decide)) u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,(zb 44 0 (by decide)),Z88,Z88⟩,⟨Z1077,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨Z1982,(zp true [35,37,55] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2780,(zp false [6,17,24] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1243 88),(zp true [14,26,61] [] 0 0 (by decide)),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2155,(zp false [6,54] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,30,54] [] 0 0 (by decide)) u95 95),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z484,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z484,Z484⟩,⟨(R u92 Z1447 92),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk109.2.1.2.1.1,(zp false [3,6,17] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3183,(zp false [18,20,33] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,61,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1772,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1772,Z1772⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,9,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3465,(R (zp false [20,57,63] [] 0 0 (by decide)) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,(zb 53 2 (by decide)),Z161,Z161⟩,⟨Z1114,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1114,Z1114⟩,⟨Z2006,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z2006,Z2006⟩,⟨Z2815,(zp false [6,24,51] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z335,(zp true [21,28] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1299,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z1299,Z1299⟩,⟨bk43.1.2.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z2990,(zp false [17,18,53] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,19,37] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1510,(zp true [21,28,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3237,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z931,(zp true [11,21,22] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1833,(zp true [25,28,61] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2648,(zp false [5,18,20] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3524,(R (zp false [24,57,63] [] 0 0 (by decide)) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 29 2 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z1005,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1882,(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1882,Z1882⟩,⟨bk113.2.2.1.1.1,(zp false [5,24,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 8 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1164,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1164,Z1164⟩,⟨Z2062,(zp false [3,5] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨Z2839,(zp false [9,17,57] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z366,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z366,Z366⟩,⟨(R u92 Z1336 92),(zp true [19,26,28] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3073,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1543 u32 32),(zp true [22,25,37] [] 0 0 (by decide)),(R Z1543 u32 32),(R Z1543 u32 32)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3328,(zp false [20,24,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 4 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u128 128),bk1.1.2.1.1.2.1⟩,⟨(R u92 (R u88 Z1033 88) 92),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u92 (R u88 Z1033 88) 92),(R u92 (R u88 Z1033 88) 92)⟩,⟨Z1943,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1943,Z1943⟩,⟨Z2762,(zp false [5,33,51] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z269,(zb 62 2 (by decide)),Z269,Z269⟩,⟨(R u96 (R u88 Z1229 88) 96),(zp true [14,22,26] [] 0 0 (by decide)),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z2094,(zp false [5,53] [46] 0 1 (by decide)),Z2094,Z2094⟩,⟨(R u88 Z2870 88),(zp false [9,24,51] [] 0 0 (by decide)),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1385 u28 28),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [53,63] [40] 0 0 (by decide)) u128 128),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,28,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3412,(R (zp false [20,30,54] [] 0 0 (by decide)) u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1091,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨Z1986,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1986,Z1986⟩,⟨Z2784,(zp false [6,17,51] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨Z308,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),Z308,Z308⟩,⟨(R u96 (R u88 Z1247 88) 96),(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z2179,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2179,Z2179⟩,⟨Z2949,(zp false [9,39,51] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z500,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z500,Z500⟩,⟨(R (R u92 Z1463 92) u124 124),(zp true [21,25,28] [] 0 0 (by decide)),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨(R Z3205 u128 128),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1778,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),Z1778,Z1778⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,9,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3493,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z165,(zb 54 1 (by decide)),Z165,Z165⟩,⟨(R u88 Z1124 88),(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2022,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z2022,Z2022⟩,⟨Z2819,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩⟩,⟨⟨Z344,(zp true [22,25] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1305,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1305,Z1305⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z2994 u124 124),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,19,61] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R (R Z3261 u95 95) u128 128),(R (zp false [18,30,54] [] 0 0 (by decide)) u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z936,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z936,Z936⟩,⟨Z1847,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1847,Z1847⟩,⟨Z2666,(zp false [5,18,51] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3557,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
