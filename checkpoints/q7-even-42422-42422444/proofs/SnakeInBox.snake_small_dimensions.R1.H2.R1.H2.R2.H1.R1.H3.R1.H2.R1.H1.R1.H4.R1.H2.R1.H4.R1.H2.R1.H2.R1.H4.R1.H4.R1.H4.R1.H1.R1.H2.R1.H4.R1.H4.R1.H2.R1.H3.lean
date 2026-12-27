import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s34265 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277119) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 8486258962213521129496) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 9150566945342316298294) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603340847750348836) (lf 7969732111551181389844) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 9150611964845915668504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214727) (lf 9371972922318135263308) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 7674755349754201849888) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456905) (lf 123151744991239) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 1116985074618040360) (lf 11745452199) (lf 11745452199)) (node (lf 118761551593620) (lf 909801899774525448) (lf 118761551593620) (lf 118761551593620)) (lf 1728691)) (node (node (lf 5972893719) (lf 136347495383051) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115739) (lf 126450682773548) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 8781316788803793485836) (lf 1826911) (lf 1826911)) (lf 3162383))) (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 15100813471) (lf 1143997876691894296) (lf 15100813471) (lf 15100813471)) (node (lf 1777863) (lf 9150639002936354357302) (lf 1777863) (lf 1777863)) (node (lf 16040911047) (lf 5903651740395191353366) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919941079177) (lf 1008898681950502940) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 9150611997831264501844) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332299202606) (lf 8781559996377811468324) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013723795) (lf 1026913083346157608) (lf 12013723795) (lf 12013723795)) (node (lf 16174686377) (lf 1116985074618155048) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568621060294) (lf 7453115184498247565320) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 16577781943)) (node (node (lf 88520954912905) (lf 1117012562409111563) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819292335) (lf 1080980466318344236) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 7969687071156861091852) (lf 17114603743) (lf 17114603743)) (lf 3195163))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 1026904284635545624) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1026940568519524410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040039) (lf 7674755344256643710998) (lf 2040039) (lf 2040039))) (node (node (lf 81605370723245044590002182) (lf 756688302966505483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 123151745237020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085556881) (lf 9150612001129799385178) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017710) (lf 7453340383171314171946) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235077) (lf 125353654517804) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 8412697174696010661928) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 7453178234893030866952) (lf 14564368537) (lf 14564368537)) (lf 14093884496544902398014)) (node (node (lf 85231410240267290920763402) (lf 1117018059967332363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 1080990361923141676) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 7453340366678639755276) (lf 53332287299617) (lf 53332287299617)) (lf 3260711))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 125355601207428) (lf 8634031073187070640152) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535388872717) (lf 1144050653250650170) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261609034) (lf 7453340374375221149722) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187857) (lf 1026904284635267083) (lf 1187857) (lf 1187857)) (node (lf 11068532859376786243596) (lf 1117018059967332380) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728707) (lf 9372063005305799114848) (lf 1728707) (lf 1728707)) (node (lf 132507124760752) (lf 7969903271426765963326) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100615985504407) (lf 1008906381418037302) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 100059450884140) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905947) (lf 8191264170624869285896) (lf 52232909905947) (lf 52232909905947)) (lf 3318163)) (node (node (lf 1279039888305586188) (lf 83565836730392) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11953868503918561476612) (lf 1144014369366425654) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806339) (lf 6493947549655459119124) (lf 6778806339) (lf 6778806339)) (lf 3375413)))) (node (node (node (node (lf 286727) (lf 3457347) (lf 286727) (lf 286727)) (node (lf 14966579351) (lf 9371702677753190219800) (lf 14966579351) (lf 14966579351)) (node (lf 1630403) (lf 8634085132875273601078) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7453250299084138692628) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3473779) (lf 1138699) (lf 1138699)) (node (lf 1384489) (lf 9150620972045170425880) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 8855491109851092566092) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 6494001601647080685604) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 125351036682251) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 7822239234749645635624) (lf 16040452263) (lf 16040452263)) (node (lf 14967054535) (lf 936825696562053132) (lf 14967054535) (lf 14967054535)) (lf 8121147495)) (node (node (lf 48929945329673) (lf 1053954472319729740) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751532957909018) (lf 954875276826345516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701903) (lf 6493929530858903093260) (lf 69825498701903) (lf 69825498701903)) (lf 3293455))) (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 1008894837821472912) (lf 8043600154838469885976) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027366537) (lf 9372062982216054931510) (lf 14027366537) (lf 14027366537)) (node (lf 131407143526567) (lf 6493992586751244533782) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 79174300680324) (lf 3359103) (lf 79174300680324) (lf 79174300680324)) (node (lf 11342766217) (lf 1144006672784883740) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192781) (lf 9150621005030519259220) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 8781442903887011250214) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 1116985075625295912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450611) (lf 8412634124301227360296) (lf 450611) (lf 450611)) (node (lf 1108007568620961942) (lf 6051198663690790535176) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 206716307161176)) (node (node (lf 7969714099905612644488) (lf 1035951068658057312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325151) (lf 1117012562409111596) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 7305631306099873546252) (lf 14967070927) (lf 14967070927)) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 6778298403) (lf 1116976278525132824) (lf 6778298403) (lf 6778298403)) (node (lf 120410282221763) (lf 1144034160575987770) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974501) (lf 6272613645666841002010) (lf 1974501) (lf 1974501))) (node (node (lf 1433745) (lf 819738704125280280) (lf 1433745) (lf 1433745)) (node (lf 128654538793098) (lf 1008922871206674460) (lf 128654538793098) (lf 128654538793098)) (node (lf 16174948497) (lf 9372026973210245202010) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 7969903260431649685546) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 136348502523948) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228309015) (lf 8486511172588747358248) (lf 4228309015) (lf 4228309015)) (node (lf 2040025) (lf 6493992579054663139336) (lf 2040025) (lf 2040025)) (lf 140203773386943)) (node (node (lf 86871821664394) (lf 1117019160754192486) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 1117021358502264876) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 7674755338759085572108) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195179))) (node (node (node (lf 581639) (lf 3506535) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 8412697165899917639704) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531337228) (lf 8634031101774372962380) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407411962059) (lf 7674755346455666966554) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 1080947482513244184) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1117021358502264860) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369477) (lf 8855491123045232099428) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007715) (lf 8191291228506517274698) (lf 1007715) (lf 1007715))) (node (node (lf 12282159251) (lf 1035927978913873974) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 1008906378532012076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765696389844703002650) (lf 5903624713299868942348) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3514795)) (node (node (lf 4228128799) (lf 1026904284635299864) (lf 4228128799) (lf 4228128799)) (node (lf 14295867589) (lf 8633995060882726027318) (lf 14295867589) (lf 14295867589)) (node (lf 6913024035) (lf 7674539170375017906196) (lf 6913024035) (lf 6913024035)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 954846689523761176) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 8486529194683838267446) (lf 15503777987) (lf 15503777987)) (node (lf 13208400242012121219142) (lf 7453277320681902964756) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 9150666008041444212760) (lf 3288670247) (lf 3288670247)) (node (lf 14966989007) (lf 9372062994310682837068) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929895) (lf 7969759141945038684196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 136347495137291) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 8486322021404397453352) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577667223) (lf 936838890701586468) (lf 16577667223) (lf 16577667223)) (lf 7986798647)) (node (node (lf 5972959257) (lf 1144026464867303500) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 1053954470104891436) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932669026382) (lf 6051225687487578062860) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 8633895965198249279512) (lf 2886000675) (lf 2886000675)) (node (lf 1777873) (lf 1080976068271767610) (lf 1777873) (lf 1777873)) (node (lf 135805189808295) (lf 6494019608349008805910) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139275) (lf 3473791) (lf 139275) (lf 139275)) (node (lf 11879653513) (lf 131948911886364) (lf 11879653513) (lf 11879653513)) (node (lf 12396716473473078771728) (lf 9371999948313946046548) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773485287) (lf 7674755353052736733222) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1946361877) (lf 100064886702124) (lf 1946361877) (lf 1946361877)) (node (lf 3959873587) (lf 8265096200508301541416) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 5903633718300100444168) (lf 53332287332377) (lf 53332287332377)) (lf 1007707)) (node (node (lf 972865490711117960) (lf 1117015860944044043) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564849) (lf 1053965465221333036) (lf 1564849) (lf 1564849)) (node (lf 140202699612319) (lf 7453232280287582666764) (lf 140202699612319) (lf 140202699612319)) (lf 3178785))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 6778363941) (lf 8486421091800106762264) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 1080989262411497530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876137) (lf 6125057707475405668378) (lf 1876137) (lf 1876137))) (node (node (lf 1695883) (lf 954846692946640920) (lf 1695883) (lf 1695883)) (node (lf 59926672416811) (lf 1117012562409111580) (lf 59926672416811) (lf 59926672416811)) (node (lf 5704933443) (lf 9150612004428334268512) (lf 5704933443) (lf 5704933443)) (node (lf 1657386792662171728) (lf 7453367408067613327408) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 30238650343447) (lf 139646432804875) (lf 30238650343447) (lf 30238650343447)) (node (lf 65425170161703) (lf 8634103139577201721384) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493337) (lf 7674593206973476683784) (lf 123709622493337) (lf 123709622493337)) (lf 140203706269886)) (node (node (lf 981871590588432522) (lf 1117024658043895920) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 918834384642457654) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062288) (lf 5903633724897170210836) (lf 123709958062288) (lf 123709958062288)) (lf 3375405))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 8412724187497681911832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968260748) (lf 8412724216084984234060) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857656139978) (lf 7453223284083444187168) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288604689) (lf 1116976279800709144) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 819747494782402600) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 9372063007504822370404) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 811059)) (node (node (lf 18143619768341) (lf 1116992772206690358) (lf 18143619768341) (lf 18143619768341)) (node (lf 991287) (lf 1080963973643681836) (lf 991287) (lf 991287)) (node (lf 122610245066955) (lf 6493920523659648335884) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 6375596059) (lf 756688303235072024) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 8412670160794827784246) (lf 14295801989) (lf 14295801989)) (node (lf 15772442787) (lf 7010483405318030360596) (lf 15772442787) (lf 15772442787)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652048) (lf 1035911484024389656) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277897) (lf 9371972910223507357750) (lf 13356277897) (lf 13356277897)) (node (lf 16040911075) (lf 7453367392674450538516) (lf 16040911075) (lf 16040911075))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 819747494782369820) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 8855446078252865290324) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574767) (lf 7453367401470543560740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403094675) (lf 819747494782369803) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 9371765736944066543656) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577716423) (lf 5903588682303826657288) (lf 16577716423) (lf 16577716423)) (lf 17114783975)) (node (node (lf 119307280507029) (lf 1117009265149542484) (lf 119307280507029) (lf 119307280507029)) (node (lf 11732412989545260630046) (lf 1008922871206674476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321435) (lf 7010456379322219577356) (lf 15101321435) (lf 15101321435)) (lf 3277079))) (node (node (node (lf 872488965) (lf 3342681) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 918817891968040984) (lf 12013838499) (lf 12013838499)) (node (lf 972891882010476680) (lf 1026937269984591930) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1892581) (lf 7453340372176197894166) (lf 1892581) (lf 1892581))) (node (node (lf 385035) (lf 136348770959367) (lf 385035) (lf 385035)) (node (lf 32438613270563) (lf 1008906378532012060) (lf 32438613270563) (lf 32438613270563)) (node (lf 15101206733) (lf 8486511200076538052698) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485231) (lf 8191291208715307974694) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190509573) (lf 116557292929068) (lf 46731190509573) (lf 46731190509573)) (node (lf 417829) (lf 8855392010868080934952) (lf 417829) (lf 417829)) (node (lf 1549304248956297240) (lf 5903651732698609958920) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 69826975227999)) (node (node (lf 32437539397651) (lf 1053967666459263076) (lf 32437539397651) (lf 32437539397651)) (node (lf 12752126112) (lf 1053967664244621356) (lf 12752126112) (lf 12752126112)) (node (lf 1843297) (lf 7453277316283856453644) (lf 1843297) (lf 1843297)) (lf 3293473))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 125355601207458) (lf 9371864807339775852568) (lf 125355601207458) (lf 125355601207458)) (node (lf 44535388921925) (lf 1117019159478976570) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039977) (lf 7010528444612839030810) (lf 2039977) (lf 2039977))) (node (node (lf 1433759) (lf 1008889888475185176) (lf 1433759) (lf 1433759)) (node (lf 59926672416781) (lf 1053965465221333020) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 9371981940512506298464) (lf 14698586323) (lf 14698586323)) (node (lf 16175194321) (lf 8191264192615101841456) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256632915856673923078) (lf 918834388870463542) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 100617327796375) (lf 9150620980841263448104) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 7453340364479616499720) (lf 16711950553) (lf 16711950553)) (lf 3195139)) (node (node (lf 18143888187405) (lf 1144050653854679160) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 1026920777309962294) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709555343520) (lf 5903651739295679725588) (lf 123709555343520) (lf 123709555343520)) (lf 3211569))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875314855) (lf 9150593950447406153752) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465227) (lf 9150593979034708475980) (lf 5436465227) (lf 5436465227)) (node (lf 1071985919098699946) (lf 7453277327278972731424) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715085) (lf 2953019403) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 1008898681950535720) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708356) (lf 9372063008604333998182) (lf 118761551708356) (lf 118761551708356)) (lf 2023635)) (node (node (lf 2214797335) (lf 126453166161978) (lf 2214797335) (lf 2214797335)) (node (lf 991273) (lf 116553870164012) (lf 991273) (lf 991273)) (node (lf 122060489244826) (lf 7453151215494289850380) (lf 122060489244826) (lf 122060489244826)) (lf 3195149)) (node (node (lf 10805829787) (lf 7822176175558769311768) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 9150539923744552026166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603340847750594628) (lf 6272631656766815633428) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 8633832914803465977880) (lf 12819095707) (lf 12819095707)) (node (lf 1468229558381068294) (lf 9371927874227233570870) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15369789637) (lf 7453232284685629177876) (lf 15369789637) (lf 15369789637))) (node (node (lf 10268844169) (lf 3359091) (lf 10268844169) (lf 10268844169)) (node (lf 8486322021408760414342) (lf 9371972893730832941080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6375989323) (lf 8855473095452583051340) (lf 6375989323) (lf 6375989323)) (node (lf 7584194661) (lf 7969903254934091546656) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940553) (lf 123154362794012) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 1144006672784916520) (lf 12819226795) (lf 12819226795)) (node (lf 14967054547) (lf 666609718919331852) (lf 14967054547) (lf 14967054547)) (lf 135255098540210)) (node (node (lf 18143619751945) (lf 136348770959418) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 131948912001068) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 5682272791614206427148) (lf 53332690034767) (lf 53332690034767)) (lf 3211535))) (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 819738698957897752) (lf 10805780625) (lf 10805780625)) (node (lf 14564253833) (lf 9371999931821271629878) (lf 14564253833) (lf 14564253833)) (node (lf 16040911015) (lf 7453178242589612261398) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11342766245) (lf 1026913080728420380) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 9371972926716181774420) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090855) (lf 6494019617145101828134) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 1035920282600914984) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 1144006672785031208) (lf 132503030800529) (lf 132503030800529)) (node (lf 999917878626533526) (lf 5534689829625983565832) (lf 999917878626533526) (lf 999917878626533526)) (lf 2023607)) (node (node (lf 119307280490633) (lf 1117012563684425818) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292319) (lf 1117009263874179116) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 6051252709085342334988) (lf 15101321375) (lf 15101321375)) (lf 3244315))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 1035911484024504344) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1053962166686400570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16711999657) (lf 8191264178321450680342) (lf 16711999657) (lf 16711999657))) (node (node (lf 1187979) (lf 756688309610414104) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 136347495383068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178579089) (lf 9150621008329054142554) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855513644349823500462) (lf 7453367404769078444074) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83572884127876) (lf 126453166161964) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228309043) (lf 9150566937645734903848) (lf 4228309043) (lf 4228309043)) (node (lf 1843417) (lf 7453205256490795139080) (lf 1843417) (lf 1843417)) (lf 14093884496544365527102)) (node (node (lf 85232590831888008332066826) (lf 1117018061242564708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 1117019159478976556) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457315920) (lf 7453367388276404027404) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309863))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 8855392002071987912728) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 8265096220299510841420) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176133265261609002) (lf 7969849208440028119066) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1140957193) (lf 1026904287253135384) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1144039658134208540) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 8855473108646722584676) (lf 1728659) (lf 1728659)) (node (lf 1007735) (lf 8191264200311683235902) (lf 1007735) (lf 1007735))) (node (node (lf 10671562903) (lf 1026920779659116598) (lf 10671562903) (lf 10671562903)) (node (lf 855784546461073558) (lf 918834384642424876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909840411) (lf 8781559980984648679432) (lf 52232909840411) (lf 52232909840411)) (lf 3326211)) (node (node (lf 1302559) (lf 819738698689249304) (lf 1302559) (lf 1302559)) (node (lf 14295802051) (lf 8265060179407863906358) (lf 14295802051) (lf 14295802051)) (node (lf 6778806307) (lf 7010456383720266088468) (lf 6778806307) (lf 6778806307)) (lf 3424565)))) (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 819738698689380376) (lf 14966841503) (lf 14966841503)) (node (lf 1695943) (lf 8855446061760190873654) (lf 1695943) (lf 1695943)) (node (lf 125909249589412) (lf 7674611227969055965204) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 9371981900930087698456) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 9150639015030982262860) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 7231871364596804927524) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252833928) (lf 125353654517788) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 8043600163634562908200) (lf 16040583343) (lf 16040583343)) (node (lf 14967054487) (lf 738671711003901972) (lf 14967054487) (lf 14967054487)) (lf 8121147447)) (node (node (lf 5972893717) (lf 1117004866834595916) (lf 5972893717) (lf 5972893717)) (node (lf 11585104749883086422042) (lf 1008918473160097836) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701855) (lf 7231799293808627335180) (lf 69825498701855) (lf 69825498701855)) (lf 3326223))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 8264961083723387158552) (lf 1335331) (lf 1335331)) (node (lf 1777861) (lf 954875276826345530) (lf 1777861) (lf 1777861)) (node (lf 127008828350631) (lf 7231862349700968775702) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318121808009) (lf 100059182366748) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750395921) (lf 9371981933915436531796) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 7453340380972290916390) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 1116985074618007563) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 8855355982071061905448) (lf 483379) (lf 483379)) (node (lf 1108007568218308758) (lf 7453151213295266594824) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 16712122584)) (node (node (lf 972865490711134356) (lf 1080987064931844192) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200551833775) (lf 1144034160575987756) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587355) (lf 7453205258689818394636) (lf 17114587355) (lf 17114587355)) (lf 3440925))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 3020234789) (lf 7822338305145354944536) (lf 3020234789) (lf 3020234789)) (node (lf 129206375243971) (lf 1035951066443415610) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175112361) (lf 7010483408616565243930) (lf 16175112361) (lf 16175112361))) (node (node (lf 1695889) (lf 819738698689216523) (lf 1695889) (lf 1695889)) (node (lf 128654337392778) (lf 1026937269984591900) (lf 128654337392778) (lf 128654337392778)) (node (lf 8855446076609906966672) (lf 9372063002007264231514) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946225) (lf 8191264189316566958122) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 116558232961156) (lf 136347495268363) (lf 116558232961156) (lf 116558232961156)) (node (lf 3691307031) (lf 8634085125178692206632) (lf 3691307031) (lf 3691307031)) (node (lf 1777817) (lf 7453223270889304653832) (lf 1777817) (lf 1777817)) (lf 140204243271902)) (node (node (lf 981871590588432522) (lf 1144040758518464614) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 1117024657037197356) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 7969903243938975268876) (lf 123710025179345) (lf 123710025179345)) (lf 3244331))) (node (node (node (lf 1122439) (lf 3539303) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 8855419023669752184856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 8855392030659290234956) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962027) (lf 7969903251635556663322) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 1116976278524854279) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1117024657037197340) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 9150639028225121796196) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007699) (lf 8781587038866296668234) (lf 1007699) (lf 1007699))) (node (node (lf 12282224791) (lf 1053942377691824182) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 1026920777309929516) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696389844702937114) (lf 6051198665889813790732) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178761)) (node (node (lf 6375612447) (lf 1035911484024258584) (lf 6375612447) (lf 6375612447)) (node (lf 15369609413) (lf 8855355989767643299894) (lf 15369609413) (lf 15369609413)) (node (lf 15772459235) (lf 7969687075554907602964) (lf 15772459235) (lf 15772459235)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 53328528744465) (lf 981868287690637336) (lf 53328528744465) (lf 53328528744465)) (node (lf 14027382981) (lf 8634103147273783115830) (lf 14027382981) (lf 14027382981)) (node (lf 13208400242012121219110) (lf 7969786154746709934100) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 9372026936926361485336) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 9150566961834990714964) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574827) (lf 7453277329477995986980) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812127763) (lf 136348770959388) (lf 1812127763) (lf 1812127763)) (node (lf 62125695639569) (lf 8633895973994342301736) (lf 62125695639569) (lf 62125695639569)) (node (lf 14967005383) (lf 909820591472197674) (lf 14967005383) (lf 14967005383)) (lf 17114800375)) (node (node (lf 5972893705) (lf 1008922873824018516) (lf 5972893705) (lf 5972893705)) (node (lf 69823216705583) (lf 1080976068271767596) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756454942) (lf 6125012663782550487052) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162391))) (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 8855256894083166552088) (lf 6644097059) (lf 6644097059)) (node (lf 14564335753) (lf 1117004865827602490) (lf 14564335753) (lf 14564335753)) (node (lf 9076870067985174806694) (lf 7453250300183650320406) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 136347495268380) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027448525) (lf 9150666041026793046100) (lf 14027448525) (lf 14027448525)) (node (lf 131407411994831) (lf 7969903258232626429990) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46731190542357) (lf 3892674571) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 8412670153098246389800) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 6051207670890045292552) (lf 66526426865689) (lf 66526426865689)) (lf 1007675)) (node (node (lf 1269787) (lf 1117015862219309152) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 1080987063388209196) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 7010528436916257636364) (lf 17114587343) (lf 17114587343)) (lf 3211553))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 125905424130211) (lf 8633995044390051610648) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634004080183119200394) (lf 1117018059967332410) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2040049) (lf 6493992588950267789338) (lf 2040049) (lf 2040049))) (node (node (lf 1302663) (lf 954846689523597323) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 1144034160575987740) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 9371972933313251541088) (lf 6107586627) (lf 6107586627)) (node (lf 1657386792662171696) (lf 7453376415266868084784) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 84022336846697872777953286) (lf 139647305891884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730988573316399126) (lf 8855464068462118993960) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885013) (lf 6494019600652427411464) (lf 16711885013) (lf 16711885013)) (lf 1148553160883421374)) (node (node (lf 18143888236565) (lf 1117024657037197323) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 954863182198292534) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062240) (lf 6051207677487115059220) (lf 123709958062240) (lf 123709958062240)) (lf 3457325))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707747) (lf 8486511163792654336024) (lf 100616656707747) (lf 100616656707747)) (node (lf 112713499443340) (lf 8486511192379956658252) (lf 112713499443340) (lf 112713499443340)) (node (lf 130857656139946) (lf 7305658338692754096160) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436088337) (lf 1143997877296545816) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 92362869407784) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 9150639029324633423974) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 679987)) (node (node (lf 13745439023113) (lf 1116992772475125814) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691323417) (lf 1116992771199516716) (lf 3691323417) (lf 3691323417)) (node (lf 122610245066907) (lf 7010429357724455305228) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 4228112407) (lf 6715371531134182948888) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 8486457137089800208438) (lf 15369543813) (lf 15369543813)) (node (lf 8634112179769926238370) (lf 7305631310497920057364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 10625756950164884619280) (lf 1053925882802307096) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564335815) (lf 9150620988537844842550) (lf 14564335815) (lf 14564335815)) (node (lf 15504007367) (lf 7674728321559367811092) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 92362869375004) (lf 2751766537) (lf 2751766537)) (node (lf 14966972615) (lf 9150593983432754987092) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 7674755351953225105444) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 92368305340456) (lf 12013707411) (lf 12013707411)) (node (lf 11879702697) (lf 1008898681950650408) (lf 11879702697) (lf 11879702697)) (node (lf 14966907031) (lf 6051162634893771505672) (lf 14966907031) (lf 14966907031)) (lf 2089207)) (node (node (lf 88520954929289) (lf 1144030862913814612) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732696719070832476190) (lf 1026937269984591916) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862875) (lf 7305604284502109274124) (lf 140202833862875) (lf 140202833862875)) (lf 3293463))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 954846689523875864) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1080980466318344250) (lf 1663051) (lf 1663051)) (node (lf 15504023721) (lf 7453367393773962166294) (lf 15504023721) (lf 15504023721))) (node (node (lf 385055) (lf 136348502523915) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 1026920777309929500) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174948557) (lf 9150593986731289870426) (lf 16174948557) (lf 16174948557)) (node (lf 140203773452495) (lf 8781587019075087368230) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704491029) (lf 116557561364524) (lf 5704491029) (lf 5704491029)) (node (lf 417813) (lf 9150539916047970631720) (lf 417813) (lf 417813)) (node (lf 15101272277) (lf 6051225685288554807304) (lf 15101272277) (lf 15101272277)) (lf 69826438225983)) (node (node (lf 50031738724379) (lf 1080989264223535204) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1080989262411497516) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 7674638245168773726220) (lf 53332690018385) (lf 53332690018385)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 1026913085091496068) (lf 8265096191712208519192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 1117021358502264890) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664420122792) (lf 7453250302382673575962) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1695903) (lf 1008889885857349643) (lf 1695903) (lf 1695903)) (node (lf 59926403915789) (lf 1080987063388209180) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 9150639026026098540640) (lf 14295916739) (lf 14295916739)) (node (lf 16175194289) (lf 8781560002974881234992) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256632915856606773254) (lf 954863185889493046) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 9150638995239772962856) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272217) (lf 7453376393276635529224) (lf 15101272217) (lf 15101272217)) (lf 3252619)) (node (node (lf 1279039888305635348) (lf 1144050653250650123) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 1035927976698921014) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 6051225691885624573972) (lf 1859683) (lf 1859683)) (lf 3244337))) (node (node (node (lf 9740061028098481635332) (lf 3408241) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127005875298467) (lf 9371954879332323426328) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 8486529206778466173004) (lf 5436465223) (lf 5436465223)) (node (lf 7584194667) (lf 7453340377673756033056) (lf 7584194667) (lf 7584194667))) (node (node (lf 11879456909) (lf 100064886702108) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 1026913080728453160) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708308) (lf 9150666053121420951658) (lf 118761551708308) (lf 118761551708308)) (lf 2023603)) (node (node (lf 48930482233367) (lf 128652189450298) (lf 48930482233367) (lf 48930482233367)) (node (lf 991257) (lf 119852807700524) (lf 991257) (lf 991257)) (node (lf 122060489179290) (lf 7674512144379207122956) (lf 122060489179290) (lf 122060489179290)) (lf 3244301)) (node (node (lf 10805829783) (lf 8043537104443686584344) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 1603340847750594596) (lf 6493992585651732906004) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3162431))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 8855193843688383250456) (lf 14966579355) (lf 14966579355)) (node (lf 1468229558850871302) (lf 8412724203990356328502) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15369789605) (lf 7969741118750436147220) (lf 15369789605) (lf 15369789605))) (node (node (lf 11342651529) (lf 3391859) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707362447494) (lf 8634112137980363456536) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7449731147) (lf 9150621000632472748108) (lf 7449731147) (lf 7449731147)) (node (lf 7584194637) (lf 8191264183819008819232) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 123151744991243) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 819747495050919976) (lf 16040452267) (lf 16040452267)) (node (lf 14564352199) (lf 720652914447876108) (lf 14564352199) (lf 14564352199)) (lf 2023543)) (node (node (lf 2214797333) (lf 1008918476045942860) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 136347495383084) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 6051207673089068548108) (lf 69825498701915) (lf 69825498701915)) (lf 3244303))) (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 15100813465) (lf 7527091320773662916632) (lf 15100813465) (lf 15100813465)) (node (lf 1630345) (lf 9150666024534118629430) (lf 1630345) (lf 1630345)) (node (lf 16577781927) (lf 7453205264187376533526) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824393) (lf 1053934678895296540) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843434573) (lf 8634112170965712289876) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 7453250308979743342630) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013756563) (lf 1053934681110429736) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 7822338313941447966760) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621060246) (lf 5682263782215928414216) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2039929)) (node (node (lf 119307817394313) (lf 1026943867054456843) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325175) (lf 1144030862041055276) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862863) (lf 6125039685380314759180) (lf 140202833862863) (lf 140202833862863)) (lf 3277083))) (node (node (node (lf 4630618117) (lf 3162463) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 1053925882802421784) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1080983764853276730) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892521) (lf 6051252716781923729434) (lf 1892521) (lf 1892521))) (node (node (lf 1187975) (lf 83565836697611) (lf 1187975) (lf 1187975)) (node (lf 95668988559498) (lf 139646432919580) (lf 95668988559498) (lf 95668988559498)) (node (lf 16175079633) (lf 9150639022727563657306) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762097385646) (lf 7453376411968333201450) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954846693886673028) (lf 128652189450284) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691405351) (lf 9371927866530652176424) (lf 3691405351) (lf 3691405351)) (node (lf 16711950553) (lf 6125057697579801018376) (lf 16711950553) (lf 16711950553)) (lf 140204310388959)) (node (node (lf 85232590957989897477251082) (lf 1144039659006836836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97322144410151951708749891) (lf 1144040757645852716) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457315872) (lf 7453376395475658784780) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326247))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 9150539907251877609496) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124497688531386380) (lf 8412670172889455689804) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133265261412394) (lf 7453367395972985421850) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2214731789) (lf 1035911486239457304) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1117019159478976540) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 8781560010671462629438) (lf 974947) (lf 974947))) (node (node (lf 12282175639) (lf 1026920777309929483) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161190) (lf 954863182198259756) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 50033349713947) (lf 5534689831825006821388) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 2214846491) (lf 954846689523630104) (lf 2214846491) (lf 2214846491)) (node (lf 15369543875) (lf 8412634131997808754742) (lf 15369543875) (lf 15369543875)) (node (lf 7181492323) (lf 7305604288900155785236) (lf 7181492323) (lf 7181492323)) (lf 3473717)))) (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 83566776385560) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 9150593966940080570422) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 7969759133148945661972) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 9150638986443679940632) (lf 2751782949) (lf 2751782949)) (node (lf 14027448523) (lf 9150666036628746534988) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 7453232293481722200100) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 128649974218759) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 8264961092519480180776) (lf 1450033) (lf 1450033)) (node (lf 16577667271) (lf 909811795379175450) (lf 16577667271) (lf 16577667271)) (lf 8523800679)) (node (node (lf 2214797321) (lf 1117004865827602443) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 1026932871938015276) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 7453160222693544607756) (lf 69825364451407) (lf 69825364451407)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 8412535036313332006936) (lf 2617548835) (lf 2617548835)) (node (lf 14564237449) (lf 981896874993221690) (lf 14564237449) (lf 14564237449)) (node (lf 135805726941351) (lf 7453223278585886048278) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112159850864778) (lf 3408255) (lf 112159850864778) (lf 112159850864778)) (node (lf 11879653541) (lf 116553870049308) (lf 11879653541) (lf 11879653541)) (node (lf 12396644407632502292496) (lf 8855491114249139077204) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203907735759) (lf 7674728331454972461094) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946329107) (lf 1116985075893731368) (lf 1946329107) (lf 1946329107)) (node (lf 417827) (lf 9150503887250951602216) (lf 417827) (lf 417827)) (node (lf 1777753) (lf 7969660047360073564168) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 972861642219094152) (lf 1117015860944044039) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551833759) (lf 1026943867054456876) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070879) (lf 7453223273088327909388) (lf 14967070879) (lf 14967070879)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 8265060162915189489688) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314784459) (lf 1080987063388209210) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040037) (lf 7305631313796454940698) (lf 2040037) (lf 2040037))) (node (node (lf 1302667) (lf 819738704393715736) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 1117009263874179100) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 8781559999676346351658) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 116558434312324) (lf 136348770959404) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638307680295) (lf 9150593959243499175976) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711884953) (lf 6494001586253917896712) (lf 16711884953) (lf 16711884953)) (lf 140204243271870)) (node (node (lf 119857371897994) (lf 1117021358502264843) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235326147) (lf 1144046255204073516) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 8191264172823892541452) (lf 123710025179297) (lf 123710025179297)) (lf 3260715))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 9150566928849641881624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411765419) (lf 8191264180520473935898) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 1116976279532273688) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1144046255204073500) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 9150666049822886068324) (lf 48933972254741) (lf 48933972254741)) (lf 1007667)) (node (node (lf 6715326495144419672198) (lf 1080963975456096310) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 450601) (lf 1035927976698888236) (lf 450601) (lf 450601)) (node (lf 12765696388194831515674) (lf 6124985642184786214924) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211529)) (node (node (lf 2080595991) (lf 1116976278524887064) (lf 2080595991) (lf 2080595991)) (node (lf 13758931077) (lf 9150503894947532996662) (lf 13758931077) (lf 13758931077)) (node (lf 15772475619) (lf 6051252713483388846100) (lf 15772475619) (lf 15772475619)) (lf 3211577)))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (node (lf 10625473221738958618640) (lf 1008889885857513496) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564253893) (lf 8855464076158700388406) (lf 14564253893) (lf 14564253893)) (node (lf 13208400238163494748198) (lf 7453340371076686266388) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 2751782921) (lf 9372062965723380514840) (lf 2751782921) (lf 2751782921)) (node (lf 13893198023) (lf 8412724220483030745172) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574823) (lf 7969786163542802956324) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5570256915) (lf 92368305225768) (lf 5570256915) (lf 5570256915)) (node (lf 11215841098488869093392) (lf 8855256902879259574312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967005335) (lf 5460866824533992112136) (lf 14967005335) (lf 14967005335)) (lf 2040055)) (node (node (lf 88520954929301) (lf 1026937272601968724) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216672815) (lf 1117004865827602476) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357932668928030) (lf 6272586616372495335436) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211543))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 9150404799263056248856) (lf 11208532131) (lf 11208532131)) (node (lf 1712265) (lf 1144026463994478650) (lf 1712265) (lf 1712265)) (node (lf 16175128805) (lf 7674611229068567592982) (lf 16175128805) (lf 16175128805))) (node (node (lf 385041) (lf 92368036757515) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 139646432804892) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 9372026969911710318676) (lf 15101206735) (lf 15101206735)) (node (lf 131407411994799) (lf 8191264187117543702566) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5704458261) (lf 9328607276) (lf 5704458261) (lf 5704458261)) (node (lf 12282388627) (lf 8486457129393218813992) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 7453160220494521352200) (lf 66526963769369) (lf 66526963769369)) (lf 25502367852)) (node (node (lf 17044376608787) (lf 1144037459715145824) (lf 17044376608787) (lf 17044376608787)) (node (lf 12819243169) (lf 1117015860944044076) (lf 12819243169) (lf 12819243169)) (node (lf 17114587295) (lf 7453250294686092181516) (lf 17114587295) (lf 17114587295)) (lf 3244321))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 125905424130181) (lf 8855355973274968883224) (lf 125905424130181) (lf 125905424130181)) (node (lf 8634058124478159274122) (lf 1144039658134208570) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081577) (lf 7453223280784909303834) (lf 16712081577) (lf 16712081577))) (node (node (lf 1433735) (lf 954846693215076376) (lf 1433735) (lf 1433735)) (node (lf 59926403964941) (lf 1026943867054456860) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107586579) (lf 8634112177562782056544) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 7674755358550294872112) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256524826167014998022) (lf 100064886734902) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642841255) (lf 9150611973642008690728) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 7453250292487068925960) (lf 14564368537) (lf 14564368537)) (lf 3162371)) (node (node (lf 18143888236557) (lf 1117024658312331376) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 981884780365168694) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 7453160227091591118868) (lf 123709957996704) (lf 123709957996704)) (lf 3522861))) (node (node (node (lf 79790579942186610048679940) (lf 3309935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 8634085116382599184408) (lf 127004935774371) (lf 127004935774371)) (node (lf 114362968211596) (lf 8634085144969901506636) (lf 114362968211596) (lf 114362968211596)) (node (lf 130857655943338) (lf 7453232291282698944544) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5436219409) (lf 92361661317127) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 918826688060948520) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 9150666050922397696102) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 13651140118577370775602)) (node (node (lf 1677910037) (lf 1144014369970962486) (lf 1677910037) (lf 1677910037)) (node (lf 8120623145) (lf 1144014369366392876) (lf 8120623145) (lf 8120623145)) (node (lf 122610245001371) (lf 7231790286609372577804) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 6375596055) (lf 756688304174596120) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 8634031089679745056822) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 7453205263087864905748) (lf 1876069) (lf 1876069)) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 10625756950164750401552) (lf 1080947480969183256) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1712327) (lf 9371981917422762115126) (lf 1712327) (lf 1712327)) (node (lf 15504007335) (lf 7674755343157132083220) (lf 15504007335) (lf 15504007335))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288670217) (lf 918826688060915740) (lf 3288670217) (lf 3288670217)) (node (lf 16040714439) (lf 8486529211176512684116) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291535) (lf 7969903257133114802212) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161191059) (lf 1008898684568207400) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 1026913080728567848) (lf 16174686383) (lf 16174686383)) (node (lf 16577716375) (lf 6272523563778688778248) (lf 16577716375) (lf 16577716375)) (lf 17114783927)) (node (node (lf 119307817394327) (lf 1008926172358901850) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732696719070564040734) (lf 1035944469373550636) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195679) (lf 7453178237092054122508) (lf 123710025195679) (lf 123710025195679)) (lf 3326231))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 981868287690752024) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 1117009263874179130) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974503) (lf 7674728322658879438870) (lf 1974503) (lf 1974503))) (node (node (lf 647199) (lf 83571943637016) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 1116992771199516700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432081) (lf 9371954915616207143002) (lf 14027432081) (lf 14027432081)) (node (lf 140203773452463) (lf 7453277332776530870314) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980732527781374738436) (lf 123151745122315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 303125) (lf 9371900844932887904296) (lf 303125) (lf 303125)) (node (lf 1777877) (lf 6272586614173472079880) (lf 1777877) (lf 1777877)) (lf 14093884496544902529118)) (node (node (lf 32437673615379) (lf 1117018059967332359) (lf 32437673615379) (lf 32437673615379)) (node (lf 4765294659) (lf 1117018059967332396) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 7969786150348663422988) (lf 53332690018337) (lf 53332690018337)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 1026913085091496068) (lf 8412670144302153367576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 1144042956669141050) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 7969759136447480545306) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 1008889888743620632) (lf 1695919) (lf 1695919)) (node (lf 11068532859376786292772) (lf 1117015860944044060) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 9371999954911015813216) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 7453367415764194721854) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615582834835) (lf 981884783653765174) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 9150666016837537234984) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 7674755336560062316552) (lf 16711884953) (lf 16711884953)) (lf 3260675)) (node (node (lf 1279039888305635340) (lf 1144050654123114616) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 46734412128261) (lf 1053942375476838454) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913040483) (lf 6125012668180596998164) (lf 6913040483) (lf 6913040483)) (lf 3260721))) (node (node (node (lf 9740061028098951421958) (lf 3441009) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 8486529178191163850776) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 8855464088253328293964) (lf 6376005711) (lf 6376005711)) (node (lf 7315742821) (lf 7453367399271520305184) (lf 7315742821) (lf 7315742821))) (node (node (lf 14026940557) (lf 3892543499) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 1053934678895329320) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 9372063010803357253738) (lf 972894631594852500) (lf 972894631594852500)) (lf 1859795)) (node (node (lf 1677910025) (lf 131950724382778) (lf 1677910025) (lf 1677910025)) (node (lf 8120508441) (lf 123151745237036) (lf 8120508441) (lf 8120508441)) (node (lf 120410617757850) (lf 7969660049559096819724) (lf 120410617757850) (lf 120410617757850)) (lf 3260685)) (node (node (lf 12819112095) (lf 8264898033328603856920) (lf 12819112095) (lf 12819112095)) (node (lf 56630151012419) (lf 8412697182392592056374) (lf 56630151012419) (lf 56630151012419)) (node (lf 1603336999258325028) (lf 7010501419716539875348) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211583))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 9150341748868272947224) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 8486511180285328752694) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 6494019607249497178132) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6198790635083801870468) (lf 3424627) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 8855473066865280729112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 9371981929517390020684) (lf 6375989319) (lf 6375989319)) (node (lf 7584194605) (lf 8781559994178788212768) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 123154631229468) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 7527091329569755938856) (lf 12819226791) (lf 12819226791)) (node (lf 14564352151) (lf 738667312957390860) (lf 14564352151) (lf 14564352151)) (lf 8523817079)) (node (node (lf 1677893641) (lf 1026932874555457612) (lf 1677893641) (lf 1677893641)) (node (lf 11585104751532957909034) (lf 139646432919596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034719) (lf 6272568601973985820684) (lf 53332690034719) (lf 53332690034719)) (lf 3260687))) (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 7822239225953552613400) (lf 15100813457) (lf 15100813457)) (node (lf 1712325) (lf 9372026953419035902006) (lf 1712325) (lf 1712325)) (node (lf 15503777959) (lf 6272631657866327261206) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879653543) (lf 1116985074618007580) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192783) (lf 8855473099850629562452) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 7453277330577507614758) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161240211) (lf 1116985074618007559) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026295952) (lf 8265060171711282511912) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108004269683425430) (lf 5903624711100845686792) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8121147481)) (node (node (lf 720660063086346376) (lf 1026943869671735392) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17114325167) (lf 1080983764853276716) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 7010483400919983849484) (lf 140202833862815) (lf 140202833862815)) (lf 3293467))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1080947480969297944) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 1117012562409111610) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081637) (lf 6125039693076896153626) (lf 16712081637) (lf 16712081637))) (node (node (lf 1302673) (lf 83572212203544) (lf 1302673) (lf 1302673)) (node (lf 1053937981793255562) (lf 1117004865827602460) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101206673) (lf 9150666044325327929434) (lf 15101206673) (lf 15101206673)) (node (lf 9372022478413690945710) (lf 7674755355251759988778) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 116558434312338) (lf 136347495268359) (lf 116558434312338) (lf 116558434312338)) (node (lf 4228309031) (lf 8412724196293774934056) (lf 4228309031) (lf 4228309031)) (node (lf 15101272217) (lf 6272631650169745866760) (lf 15101272217) (lf 15101272217)) (lf 140204310388927)) (node (node (lf 85232590957989897410068490) (lf 1117019160485757030) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1080992560946429996) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457250336) (lf 7674737324360576057356) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162411))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 9371900836136794882072) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124496039062568972) (lf 8486457149184428113996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288167125515646877738) (lf 7453376403172240179226) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3288473613) (lf 1053925885017407512) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1144040757645852700) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 9371981942711529554020) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 7969930299621600002122) (lf 974931) (lf 974931))) (node (node (lf 100615985488019) (lf 1026920779927552054) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220161174) (lf 981884780365135916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765696389844703002698) (lf 5682263784414951669772) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3482023)) (node (node (lf 2214846487) (lf 1008889885857382424) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 8486421108292781178934) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 7453178241490100633620) (lf 6913024067) (lf 6913024067)) (lf 3506485)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 53328528793629) (lf 918817891967926296) (lf 53328528793629) (lf 53328528793629)) (node (lf 1892551) (lf 9371954895824997842998) (lf 1892551) (lf 1892551)) (node (lf 61029808136231) (lf 8781415872393642328084) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 9371999915328597213208) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 9372026965513663807564) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 7453250307880231714852) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 128652189450268) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 8412535045109425029160) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564253847) (lf 909815093914058784) (lf 14564253847) (lf 14564253847)) (lf 8523800631)) (node (node (lf 48930482233353) (lf 1117004867103031372) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576148511) (lf 1035940071326973996) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451359) (lf 7674521151578461880332) (lf 69825364451359) (lf 69825364451359)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 8486322012608304431128) (lf 2885984291) (lf 2885984291)) (node (lf 1613961) (lf 1008918473160097850) (lf 1613961) (lf 1613961)) (node (lf 131407143297191) (lf 7453232285785140805654) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112159649513604) (lf 3441023) (lf 112159649513604) (lf 112159649513604)) (node (lf 11342749833) (lf 123151745122332) (lf 11342749833) (lf 11342749833)) (node (lf 12396716465226540220432) (lf 9150639019429028773972) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203907735727) (lf 7453376409769309945894) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190509587) (lf 1144006673658003496) (lf 46731190509587) (lf 46731190509587)) (node (lf 417811) (lf 8043735271623384268840) (lf 417811) (lf 417811)) (node (lf 66526963769429) (lf 8781316786604770230280) (lf 66526963769429) (lf 66526963769429)) (lf 1007723)) (node (node (lf 972865490711134344) (lf 1117015861950873696) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1144019320927797406) (lf 1035951066443415596) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612367) (lf 7969732107153134878732) (lf 140202699612367) (lf 140202699612367)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 6778331173) (lf 8412634115505134338072) (lf 6778331173) (lf 6778331173)) (node (lf 129207314768067) (lf 1117015860944044090) (lf 129207314768067) (lf 129207314768067)) (node (lf 16711983273) (lf 7453205266386399789082) (lf 16711983273) (lf 16711983273))) (node (node (lf 1433739) (lf 83566776221707) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 1144030862041055260) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 8855464099248444571744) (lf 6107603027) (lf 6107603027)) (node (lf 62129722499121) (lf 7453340386469849055280) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 139646432804871) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 9371954888128416448552) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 7453232278088559411208) (lf 15101272277) (lf 15101272277)) (lf 140204243140798)) (node (node (lf 119857170497674) (lf 1117021359777448042) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624729795) (lf 1144050653250650156) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 8781559983183671934988) (lf 123710025113761) (lf 123710025113761)) (lf 3309867))) (node (node (node (lf 1368199) (lf 3441003) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 9371927857734559154200) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114362968260804) (lf 9150566957436944203852) (lf 114362968260804) (lf 114362968260804)) (node (lf 129207851638955) (lf 8781559990880253329434) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 1116976278524854283) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1144050653250650140) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 9372026978707803340900) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 811091)) (node (node (lf 1253401) (lf 1116992771199516679) (lf 1253401) (lf 1253401)) (node (lf 450585) (lf 1053942375476805676) (lf 450585) (lf 450585)) (node (lf 104576584825607806998102042) (lf 6272559594774731063308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227913)) (node (node (lf 4228112411) (lf 1143997876691763224) (lf 4228112411) (lf 4228112411)) (node (lf 15369674949) (lf 8265096208204882935862) (lf 15369674949) (lf 15369674949)) (node (lf 15772442819) (lf 6125039689778361270292) (lf 15772442819) (lf 15772442819)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 1026904284635430936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630405) (lf 9150611981338590085174) (lf 1630405) (lf 1630405)) (node (lf 13208400242012120989734) (lf 7969849205141493235732) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 3288670245) (lf 92361929850908) (lf 3288670245) (lf 3288670245)) (node (lf 14966972619) (lf 8486511196778003169364) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897103) (lf 7453340379872779288612) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10134659219) (lf 819747500218302504) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 9150404808059149271080) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14161600663) (lf 5682227753418909384712) (lf 14161600663) (lf 14161600663)) (lf 16712130743)) (node (node (lf 84122774184073) (lf 1117009263874179083) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216672799) (lf 1144026463994478636) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913288357382577569822) (lf 6493947545257412608012) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227927))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 9371765728147973521432) (lf 11476967587) (lf 11476967587)) (node (lf 1777801) (lf 1008922871206674490) (lf 1777801) (lf 1777801)) (node (lf 16711999717) (lf 7453277321781414592534) (lf 16711999717) (lf 16711999717))) (node (node (lf 647185) (lf 100064886702087) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 100059450884124) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948559) (lf 9372062998708729348180) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485263) (lf 8781559997477323096102) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1946329093) (lf 112159514787884) (lf 1946329093) (lf 1946329093)) (node (lf 100067571941522) (lf 8634031081983163662376) (lf 100067571941522) (lf 100067571941522)) (node (lf 1549304248486494232) (lf 7969669054559328321544) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 2089087)) (node (node (lf 32437673631771) (lf 1035953267949748324) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450145) (lf 1144037459110920236) (lf 1450145) (lf 1450145)) (node (lf 9371954918371161129118) (lf 7969759128750899150860) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277089))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 92370051022980) (lf 9150503878454858579992) (lf 92370051022980) (lf 92370051022980)) (node (lf 1679437) (lf 1080990361923141690) (lf 1679437) (lf 1679437)) (node (lf 1974441) (lf 7453232287984164061210) (lf 1974441) (lf 1974441))) (node (node (lf 1695879) (lf 981868287690473483) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 1035951066443415580) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 9150621011627589025888) (lf 1745107) (lf 1745107)) (node (lf 1657386792527724592) (lf 7969903263730184568880) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10256632912558071889926) (lf 918834388602028086) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841239) (lf 9371972902526925963304) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762026649) (lf 7453277314084833198088) (lf 136903762026649) (lf 136903762026649)) (lf 3187075)) (node (node (lf 15944730714125) (lf 1144046256076603504) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 1008906378532044854) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013431976446263456) (lf 7969669061156398088212) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 3342703) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 8855446045267516456984) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 8855446073854818779212) (lf 1695823) (lf 1695823)) (node (lf 129207784521898) (lf 7453250305681208459296) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9731940489) (lf 92368305192988) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 954855485616783400) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 9372026979807314968678) (lf 117112149942421) (lf 117112149942421)) (lf 2023651)) (node (node (lf 18143619768329) (lf 125353654517818) (lf 18143619768329) (lf 18143619768329)) (node (lf 335897) (lf 112155286781996) (lf 335897) (lf 335897)) (node (lf 122060489244874) (lf 7305577262904345001996) (lf 122060489244874) (lf 122060489244874)) (lf 3178765)) (node (node (lf 6375858207) (lf 7527028270378879615000) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 8855392018564662329398) (lf 125908377182341) (lf 125908377182341)) (node (lf 55531981545509) (lf 6125057704176870785044) (lf 55531981545509) (lf 55531981545509)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 10805829785) (lf 1116976278525018136) (lf 10805829785) (lf 10805829785)) (node (lf 14027382921) (lf 8855491097756464660534) (lf 14027382921) (lf 14027382921)) (node (lf 16577847527) (lf 8781623037976501747732) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888517) (lf 3416479) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318121824421) (lf 954855485616750620) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040845519) (lf 8855464092651374805076) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 8191264186018032074788) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 1008898681950502923) (lf 10403111059) (lf 10403111059)) (node (lf 11879653521) (lf 1053934678895444008) (lf 11879653521) (lf 11879653521)) (node (lf 16577519767) (lf 6493884492663606050824) (lf 16577519767) (lf 16577519767)) (lf 2023655)) (node (node (lf 119307280507017) (lf 1026940571136852058) (lf 119307280507017) (lf 119307280507017)) (node (lf 96114251522628260181950494) (lf 1053958868151468076) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321423) (lf 7674539165976971395084) (lf 15101321423) (lf 15101321423)) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 1008889885857628184) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1144030862041055290) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175128745) (lf 7453376400973216923670) (lf 16175128745) (lf 16175128745))) (node (node (lf 647215) (lf 756688309341978648) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 1144014369366392860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353741) (lf 8855464095949909688410) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 7969786166841337839658) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108257235091) (lf 125353386082348) (lf 117108257235091) (lf 117108257235091)) (node (lf 169328146415636) (lf 8265123222106065813544) (lf 169328146415636) (lf 169328146415636)) (node (lf 16711885013) (lf 7010456377123196321800) (lf 16711885013) (lf 16711885013)) (lf 14093884496544902529086)) (node (node (lf 50031738740763) (lf 1117018060974129252) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1144039658134208556) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7231979437793722482700) (lf 53332689952801) (lf 53332689952801)) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3539301) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125355399856260) (lf 8486457120597125791768) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162629) (lf 1117024657037197370) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076604459) (lf 7453277323980437848090) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 1026904284635267079) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068532857727317475340) (lf 1144037459110920220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794259) (lf 9150666047623862812768) (lf 1794259) (lf 1794259)) (node (lf 16174948529) (lf 7674755366246876266558) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893331) (lf 1008906381149601846) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322647) (lf 9372062974519473537064) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 7969903241739952013320) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 1279038238836817932) (lf 756688302966538264) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021381) (lf 1116992771199549494) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 6272586620770541846548) (lf 7181475939) (lf 7181475939)) (lf 3309873))) (node (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (node (lf 6715398561535624495238) (lf 8855464059666025971736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7449747535) (lf 9150611993433217990732) (lf 7449747535) (lf 7449747535)) (node (lf 7315742797) (lf 7453376406470775062560) (lf 7315742797) (lf 7315742797))) (node (node (lf 10805715081) (lf 116557292929052) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1080956277062205480) (lf 16040468655) (lf 16040468655)) (node (lf 117112082825364) (lf 9372063014101892137072) (lf 117112082825364) (lf 117112082825364)) (lf 1859763)) (node (node (lf 48929945346057) (lf 136348502523962) (lf 48929945346057) (lf 48929945346057)) (node (lf 1405189058061467672) (lf 125351036928044) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 999919527894007962) (lf 8191020978444014092300) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293453)) (node (node (lf 14966595743) (lf 8412471985918548705304) (lf 14966595743) (lf 14966595743)) (node (lf 1468216364241534982) (lf 8855419040162426601526) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 13134568224772871192612) (lf 7453223277486374420500) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244351))))))
set_option maxRecDepth 524288 in
private def p34265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147bf47858e76165a03bc0c10f021e1444b888b0ed6204c03b800707fd42061ad83aea0ff03ec83e44558132115283ec06f05f6037a83dc07d1fe6086a83ac1ef011a41d283cc3471ef941de1a78f8ca0eb044c839c34f1f8541c61618011038141be25e80dea0db01e4835cff10f9541a623c80631fad10060318400a08f1e8444c9046a0cf018c00380768f171e2c060506580c605dc0aa50638cbe110a816c5bf205941867f8882a8eb7018c3ad505f8eca101282ec7810181416e3b7888b0fb60c6282cc06300f9415e0608781112e1dac03c4f7f9efe09b282ac7ff209d414e0be8f8c910b227c44286f4a0a3018c147803d00e9413e1c18398a09b3fc43ed504b82ee03ac14982e71f1941260318076a08f1ecc10a504580c600fc03b50438b7e12c2820c1e320813e360318fd110921f0c1358011000a3e327e8c0630ee61e6c7e84fc19f8209ba820c73b073920064398800a07f1b7c193503d8b7e40ee0608f999f32086a81cc11303da023c1c1834f038240a481bcfc50f453e9e1de847b002e03047d38758a06b21243e7503383de0234819480d9116203240cc805103140ce1cc81c1100621243d3503188f64042817c78301813c460608f11095940b606084b11e233c443c0502b9fe60852814c11302a50af61c182bc9ee301bc7b85027811e0af2812c8ad0fe3227c3f850239f8a1ed2810c8730f99407e15f901d8146406e3e788490efd406604980fb1fcd405e17d827ea02b1cd4447889f11391da63b488329ee30bec7b8483d913e20f2809cfc50f9522464498890a0231e24060482f913e20ba807c203075d40361bd8a30a0170cc41c88388a01303e47ba5007899e3c1a802c0ff0336021a801c49301bd400624f85b69fff03dc7de4ffd80ce1e1c3e080c10d3a09c27fdc0c11f4e1f227fcc8970f8d172e2e585269fef08c430782709feb222c3df4ff38f6a3fc6445876e9fdf019c1498fee9f8701940608fc302b51fbe45587ee8eaf0afc3e387571f613fbe01d80749fdb22643bc4f078dea1cd478388828e8322a43a04f5b9eb622a639a8f0711513fae77988549fd303f47f3c05501513f66047806704623f6415f87bd1fcb22643e44fc19f821efa7f1c0671fb13f860f281d5018202943c088970eed3ef6049804b01511d9640c80c10eca1e2a3b0c7bb0f861d5c3b0876b102e3ef27efc78501811d6e06087810f0a1d5c3ad876b10263ef67de80789fbb222c4094fdb8f86212440b4fd9846209b27ebc3c1080d3f560be8fb89fa70194076829d02fa03043c087850eae1d6c3b587971fa301d400181529f9f028c18a87791f9b22643ec4fcb81323f2624680de9f8f3f0c0604fbf9f7e03027e2c88b0f2d3f0e3cb8fc191161e127dfc7871e4e054a3efc7610fbd3ef600384009eeb024c7ba4793912e1e4a7cbc0651f2d3eee032803d01d605dc7dcc0751eef03047bb876a9f6f21cc3d24fb584a22d427c4cf890f753ece0f681529f631f5c18a4faf912e1eea7d6c06b010d3eae44c87a0901f225c4074fa981821e847d3c8990f053e9604782e501e23e727d1c067052209ac7d0c2150f76225c3d84f9f81be11dc7cec2151f3703047cccf770f61073604a81cc9f2f044c7cac0c10f0a1d6c3cb81549f27045c0b64f918eb61dbc03e4f8f8f3221cc3e04f8d82a601d47c5c7931f13225c3b54f8791321e327c2c0f11ef5098604b82609e33026478c4f838ec21f0a7c0c30706d13dfe3e180c10ec21e22130c3030591096612c801f04c1074604a81d09efb08c413541d1823e07427bdc3151ef303043eb8f77912e1e027bac05301513dce03783071ee308d413f487f8da61d9e3b3887e9edf1c1c39f8ef59dea1ca27b6c0210066095a7b5c09503a13da6355874c9ecf1c8c0b2833306cd3d961f484f88a7f14fc3954f63847e090438147698ed222527b0c081035d3d7e0b283689ebb06ec0ed4f5b8e0e3c727aac7350b8e3d5444e47178e2e1caa7accf1b00693d5e38787409eab227c4264f1d8e5a1d023f1c7351e3a1f8a7a9c7150a921caa443c8870de93d4626186e09e9f1eac418c89310613d36389874c9e97210442987f6907722ac41d4f498dea20fc44988869e8f224c3f14f45864a0c7406f45f3805e00c42f94f4386060b127a0c301058d3cfe1fa846e90170f8400b880b112e1d5279ec44d08dd21e6396873d0da222a44558878909f2244449884e9e7708dc1624f398a36144c0944f3780d6040415580869e6b046c0a14529879e14a2799c099092a0f3c22a4f31832a3cbe08b81429e5b225c3fd4f2b8196036c1144f259e4a149a794c8151e4f21cc3cc4f2583fe1c6c2db4f238d063c863008f1f8e6a216478ec89311413c6e11c823b0e053c6624b84549e2f127c06f4f1581fe07ec0cd8228908b225c4224f138e261caa788c897104d3c3e17f86c48a53026424a84508a4714a437c85229e1b104c291446b81320f242354f0b83fe173c24885b688d711ac24684508a07145428181aa9e13159c39a883b1e0f22ac44d4f05860a0b22781c23d05891996398867f087e1992780c88f10af227c42b4eff8e621a3477ec2dd1df71cd43e98881114515be398858d0ade121439e4ef98c5e3bba77bc4b5098e037a77ac88d1de722ac45441cb824e072a778c4db09ba00d2777c23d06020a1a776c68508c5) (ReplayFast.packedGroup 6 0x134c1c0868d1ef941b67c982e9011e434c6f38e571a82367401d823101da0a4c167906d057d434e0478f9305d207bc1c190dd04620b0c3e5888b21a5437e69581d71a4143760478db11c060b3c08881d705821e940e04f9383f601b40ca8f928f7f1f5c3df90db9cbe3a9c3c0cebd011a0e0c17982310f01435e046811103a607023dfc7d7010e1efc6aa90d7077141ee2e0907aa1b317bc01a418381da060c0e9902b1fdd435e752829301da019c174809301f243340b781951c120d1c7f7876b112e1eec135822d1fce3a3a7f4c50f0a163b147658f91890e415a3e9c8810fa53df60338d13002e09ac13685e706a23c1a3dfcf7d07711e0616187cb11161efa3b7c0631f221f2a060c1e9052603b41188067011e0ba404981831fde1dac3b7889711161e043e387b50fb6030415f821b06320b342538e551fd239a286ac18303a6433e3d082149efb023c17487d7010e433c11890cd02de0654869888b0f960b0c1c18d411bce43447c48f7ca1a70ba43dfc7bf1efb019c1a390b91ef943460768feea0db019c83650cf81f20ba43eb80871a9e395c03180ed070643340b781951c060a7401d80750ed6225c3e38796a19b07ec7dec06d02da03e47de50a581f202a27dec01d0153024c05447d78fae397c7de8ea6a05301b40fd819b02d93ef675e87ff85e61f26046823107060b0c3e488990ffa07bc85247d7810e3ef48148e5b07720234174806d03f6066c0b6801d022e401470482890f3236d4073804103ae3f3c16b87c3855e3a3a3c4c0e703de023417487c30f761efc424889711161e243bf87a70fae1ffc06080a503860c641ce858d094a157c39b8ecb1e163b1a814d029077142ee07382cf03aa1f3a85ac10d022e3f44851d0a303aa074c6bc50a39b56075c6fa47cf811e0e0c16187cf10921dfc7e88003014541c61749070a0f31f2c44587bf00ce0ba483c507181e20c52814c231011e0ba403681fb033605b400e900505121e648148d9d01ce0b3c3ab5029851240761a390ba9fa3023c0f78383216a07027dec2e91d4a395c04781ef07063ef473a80f11ffe36c416781d505821f3c424877f0f4e433a3d0c08f0f6e1ecc43988990f9a1e848384fcd9f9a1f227dec08f00da07ec0cd816d022e380c3cc8db101ce0b3c02081d70f474074160479981fe3ef2043c7a3010e3aac7678e611d8238e417381ed04621e6473d80f11ffe37040ea834b02f23e8a3ccc231022607b404682e700ce1e646e082cf057e1f2c44587bf06963f423ccc2e700ce0d2c1488f7d0f8221cc3cc815302ea402470a4087810e397c7538ebd1c6e02340f7838305e608c41a790a2810f0ba47ff90cd2052396c7198db503de044c1a780e720aa3a3c0438e7703aa05e4861c1ef1f32408c10a4087809e01ac07f90c302de0abc04350c3869e430a82ac067045a0a2c13587c310921e6c0ad502985d2023c11890552052388a867c0a30006070282ac231011e019c174834f219e0d3c118808f00ce0ba41c190550585433e6ce82cf057e415682a87caa19b0ba40358ea51cae38bc6d8808f03de0e0c08980e7059e0b043e487cf113221243ec87a7038207540eb8e751c0603fc02681a1010e0a2418a50cb890e4326758841f1d5d430e7cc879910e61f0403382e9052209ac115822d1d1e429e1578256a0ab222c3df8fd0a0530e0c16187cb11161efc03382e9216e3f461488f7c9f3307bc033834f20511e8e3d190c31cc101f6076807c9e7f00cc018825f1e7e052a7c6d0a70b7e3e623d1cfd11f1a3a9c7528d4f1cae38bc85b81728f2f023c04982c3045e3f9c7464173822607bc07680630706023c1748173038e1e8c75a879702ee39d407c90c88f2f07bc03182e9205241543cb50c982de05fc8638eb28f473f0c0ad858d0f36200c1cf417380c61e8c4458797205205dc0b98e75218b40247014f8d9fa242dc17990c51a82397c71180ed052607cc8258f8d1c9e05cc8048de6a18b0bcc04681ef218a0e0c11890a385861f2444c90a2a18b431475e50c783fe173411450c585e607bc7198d5520a70a4c82950b58f4a0b0a827c5b72043137c2be47a5a0421e927e8d0b5218607bc85b90c51d4e3a946a78e2f05d20a74076817d209e3f44401c849100543160f782f3217243146ab8e371b7205f40718f8ca18b0bcc0f790bb1c663554829c0ed20a542ee179806703de413c85d8f7ca1730a4485c50c39d563b3c6ac8e3905ce03b4149817d218307b485fc34b1f1942f617981ef07063df41cf90bb8f7e222c3ff50b9852a355a85bc347069238ba85ace571cc2350472f8e2305e60a4c1a780ed02fa07cc7c64821900a208279bc04f1e6d425e0269096a167225c3cf4171821e05c40a950b1812a081484e50af83f6037a856c23504b542ae20785269ff73fec1614f05812e3c122b2c5651e0d420e0339082a15303d47bd50a781ea11f406047878f0e0302852c347209d428e3fe904ea073019c81c505591164152850c55b0bb1427e084848f01bd4276084909b8922037a84cc4c50bb1425e0cb80868f2321cc3c850958d9a12ba849c08f1f854246407876aa11f018c048876520d11e0e060881d0f054236811821aa1170f048314fc19f820302844c2ed1ef9421e408881d91322072842c09705f2037a841c34704e1204e14a806301821e0444b876b00f2)) (q (ReplayFast.packedGroup 6 0xe7405283190e1a1a742c684a510f1401e07f819b1f623a3c802c04f1fef0abc7d64fb181ce0b9c11682d704d63ebc7d8478182e60b9c03e8087068208c43c08d9d059e3fdc15f478184620b9c3c08ff78f963fd4148826a9d9f3fd47a0478185860afc1c182cf1b8101f60b98fff00fa3b3c3c08e5e8ffb05dc79d407d9ffe05cc043834100fa396c7608d5503de0a4c07687fd1cee225c0c18e331c12014c7fb816f03323b247eb8ec71ffb03f40544ff7831a0d0414982e71ffa09ac1168ff69ffb03b47c1877320a23fde3e38e8e8ffb0d043fe822d1d1e3fa602a90a48ffb4024704803b01da0a4c173826b01833e0c3b9807880fb05cc7ff808706823fa40608d591cf60a4c7a08f830ee6063403e40c184620b9c1a080c1052635041c18f4305863f943fe40c184620b9c1a08f410f7a3e0c7f2877305860afc1c182cd1a82393c72a80ed0182379c3e38fef82de41623e3c7c70e460d927f4c3411fde35641498f411f061dcc8048fe91c293fbe1a090b904620b9c7a087bd1f063f943b982c3070635048048de71fd3061c8684fe19d9e397c75e82ef070607bc1188f3f9fd20b0a1b5c1111edd0d8e1b186fb06d50e667ed840682e7021c1a08e571d563a94753838305de05cc6d882cf05821f344008f4282e7395c75581ef1d4a0bbc1c18ea7010e0d040498fff1a9e03b40b98e2f00da3fbc73a83991fc21ff47018fe500a6045c161822b045e00d47468797015e03f479f4fef9cae07bc1c180f905de1e5c7f4c7cd10020e627f3cff100f101f6031807c9f1b03d47c64fe183ca43527d1c0f11f453f660f88f969faf018c83d475785ca1d5a3e7c2ef0f9d3cfe0108f3e9f9f022c7e74f7f80ce3dfa7e0c0671f811d0639687409fa30bd47fe4fbb81ca3f827d9c481211d1d8603487609efb079c7dd4f6f85de3f427adc06721790af604782bc9eaf03bc2564eed88fa410a455c09120c5229e048908a8f0b122c3c248a585e641d2451c0691fed22862418fd6913f1cb47ad417183ce05c244dc071213d22660f39064912f079c825440188f61002449c2ed1fb1222e399900a910f1cb47b748818e5a3d5a03cc06300f101d6031807480f7018c03d46678e5e199a331c72f0cc5198639786608ad71cc42b545678e62159a0e0c08d038109ae033826a857f023c15f41c3811a070a0e3c08d038d100e03484028147022c0514441812211021ffc06907fd101e0348406880b01a420241c5811a0712138c06704e109b6033826c84df019c137415b80ca056a0aac06502a9055e032815682b301940ac415380ca054a052c08b014921de2548eec8587023c16144438122110a39ec72d0e790e1e39983868adb1cc42b645698e6215a21c5c73307150e2639983888e7f1cb439f47438e5a1d0a160c08f058121d6036909690e7224c4434865912621923f5c8930fd52166449885890a7227c44d4835911620d23c7c88b0f1d206e44b905c8eab225c3aa4807912e206a3fcc8070ff11fa640387e88fab201c3ea47af900e1eba428c85310a1210642988409067214c419482590a620923d6c8530f590f1644083c490e3220443848679102219a411c8811045216e440885a8ec722ac3b1486d915621b2430c8ab10c120164028876909720144254839900a20e2416c805105921264248874908f21cc423483790e620da3dbc8730f6d1d6644c87588e6b229c39a489d914a1cd244dc89d0e69222644d87349107228c39a480991421cd237ac8890de91d8e44186f4878b20241e240178ec6005a3afc75f002d1d763ae80168eb31d6400b47558eaa005a3c4c0eb00c61e227a1c38303de0bbc1cc4f4180ce422279dc11300ca3eca79ac1e521ad3c0e07b804b1f593be603790169ddf01ac802453f8e2a14fa3fdc0971e811f5e04b8f428f8f016479a47bf812e3cea228c09908a102be04980ae8f4701bc77c427f80de09fa229c09908a50a1e0378286850701bc141428180de0a02142c06f05090b1604b82c4858f025c16342c9812e0b223cfc0971e050b2e04b82ca82db01b40b640ab812602aa056c0930159072e04a81ca839302540e441cf812a073a3c6c06f1ddd0e061859002846701ac23b80df06163adc23f848921910626172808f0ead021e043818904663aaa0c1c1e5030508ce1dc8ec1046239840468ecf05ce3e4c70a82331b82039c167804103ae407a119ce611f2638547608231011a3b3c173809301f21e646ac80ed219a05bc7f7876b112e1f1c15f82cd1fce3a5a0c4c0870fae1efc86d82e9031208cc72b8d411b3a396c727829301160b3c11882bf1f9a41c2119c1ef0466019c1c08d551b6a39dc0768293007207540c68789a05601d21c0c08d05d20e0c11882c307020a4c83c438185d2350c85d8d20846702341748ea51a9e39d46d8838301da075401c82cf0f4506261748f9320da382472d8ea51aaa344c6da8111007602340f7806701da0a4c0eb818902de3fbc3b5876d068e3f3c44b88990f1209bc81982d90f3e1fec3c6826b0702070c1ce813d04661c3480341899d4a35547c98e0903f601b40b6802f003a06243ddc22d1d1e1de612f865104ad062614980ed00ce07bc046803b05d21de40c48fe91d911de60eb829301da019c0f7808d007604441748fef0ed61db444b88990eaa1e7c3dd8779002e07040e180a50146) (ReplayFast.packedGroup 6 0x7941738067031234d4036820721ca074c0548d2b019603f46ae8f8d1ac23cbc0cc8d5f0b82086c3da90891fea1b243668fe31ac6183487150e58522024c07882e700ce3e9410a84770f6a1ee47fa87df1fc60c6430686970d92358c185909701be1d2407e8d6108fa3572871c749212d43867e290dd86963cea7ddc04508c211ec7dd500b85a6402a86dcf3521af0cac1c350d5885e10946e18fa71b891e4627687908013395c0048ea4a1a73c9c3ae50bda17a11ec0388ed2a13f427c23d80711d8943363f78888a197038482c50c990361e2c3b58819219103de07b8e4ea19301e400383fea04716f410b902302a942f623e90bd04163b6285ec47708fe42ee06f830b1db5427e23e909f04163b2a84fc47708fe037c1858ecca12f0c2c362508b8f62085281bc58302aa40dc0e1508985ca1ee43ef83188f230ef409e87910eb93a6633b85eb0be2097a168c009052203de004823105ca01f407b80ed05a23a646d582cf00720afc3e58ff11d3a01d2835c3fd08fa41766e2851b1b993a661d9807c85a303dc076800905ca01f474c82d11d3b023c0c38df502de019c0c9817d1d063894103811702da142c1a0850f1d0a3d0473f81f11a1f3e0c1e642d19d3203dc076800904620b9403e877f1ce2015416881891c4a081c08b8e9d019203f47408d0f033241643b587731f5e1f7c1358341075e1c6c18c86cd1d0e02bc0a5874908de135c20b85209a1f045c6874e9d8efe3f3c7384d0f82da0d0474e8f408f4b07043d282c285a33a6407b877f1ce2015468780ed001208c403382e5011e01f46fa811121a200ec3b5876d1f5e3fe43aa8f8704d63f8c15f82c30bce0d0438882d1070a417409e84d11e0d18160b6802f04be095c32786050cee2a3282ec1b70152206c06480c701fa0ebc815ce811f7b11fc23e8e870e923a1274cc0f7001201f474c9009030e3ef2802cf1b04bd3ef607681731fd237fa74ecf830ee6416274ccfbd1fd21dfc11882e5031238b40ce81951d3a37fc868876b0ee23ebc41b826b214a015c74c84ed06e214da7decfe90efe07f411882e5201241746ff90d10ed63ebc13583411f791dfe07682e5059a40aa07bc0090462023c3bf80f7200a36ac16780e70ead401680280f501ce422a802c231011e40148358d20a00b05bc07f9005211141ae167875681ef03dc8354ff788f639fa767cecf0f9503de07b90971fd203d48048ff681ef1dfc07b9097a01234ac19e8fe91a9541b6366831881ef00247f4843701ee0b348048dff03163a723bfc77f01ea039c836908b9b9210d4690506d8efe03d48368d43086a3a02836c0091ffe3fa411882e51a960b3415f87cb1fea09ac1a0908b1a563e4c836508b867a352a83cc1891c8141d638d874aa0bb0624716833d1ba93fde21a8e1d1e630cf474d477f801208c4172807d20ba3cc46d58d43059e0afc3e590351fea1dfc13583411fee41d40c48e25040e045c0b64ff79b56428c83c8df49e6308c41728f311a420b3c15f87cb206a3f147fa877f04d60d047fb8f931a6a07b408981549fef348486f90791a553cc67fb804d0462023c3ab82cf1e62423a7fbd0891fee066c84782cf2115423e0c48d8ca11708c417282bf206a1dfc0c48dd51b1a01040eb80a29fef013c07f8ff6a11308c483dc08f02e61d5c1678daca0f30104051505d801241748048d4320ea3c0c0b982af1ce141d60cb9062a0db062469a505da0ba41ae7ff8d42a0cb1a0c42950638312389282ec0f91ffe34ac19e8d4b1f9f01540544eb19e3e17fa1e6c487202106261a58f411f1e3cea07bc2310311002603e80091cea3f3c1e684351d6203dc0c884371d6503de07881e505ca023c07b8db103aa08543d98fed1fca0b3c825c0a3000a0afa07bc09301ee08cc21b84251d663abc2e0806920751df63be87b70429406e41d85830acd3f3e0048e7501e2406c6a78fcf00c603c40f282e5011e06340b98e8d00aa02a407e8eb120b2410e3b587710ee6206c3db87df0436129c18c50338f6a3fc482c446d83ca074c01d8788815711b4055502b845e00f415f906b00e9406e0048e7501e23ffc7e7cdb103aa0b3c172808f1f9e00143ab500b808608bc051901b057d08ce119820b1d6a11f48654173811e0b34805400985ca01f40b98db1059e039c00483cd051203fc8038e0303ae0104051877b0eee3f147fc82bf045e3a340278eef1f5a38bc0b7836d1e7500266d880e7059e0b940048e0303ae01047e747d986f6231a004cdb10012353c01c80e7059e0b94160c3151fce1f6a004d02b1d1a068407f805901ce0b3c0fe82e5011e0c543ab87d9001200147f28fcf058206dc7bd82330052050a815c0e7059e023c805c22f0ead0f3614e8d4e87970f341e587029fc301d47c58f3a82e705cc7f48e8c82e70cf486240878e3616843a5407d810e0d040b9807d1fc1401e07f81a1009a3eb23c0c1d706d501f603e83b88ef3227442885c281830b9c14580e700860b5c7e7407d82e60a4404381730f02396c03e8db506c6039c1a090071aaa00e40608ec11b6a0d8c6aa82e7068209ac137822b002208b474787c72016382402c8778a03f194412f500b81ce07bc04682e700ce061c8058f7721a11f1e0eb8e09032a1f1a80bc8251139402e01c80e705ce3f3c16c81ef00f21dac3b6877321663cb47f687df0386))) (q (q (ReplayFast.packedGroup 6 0xeec3cc8db903ae402c09e80a51d26139c22b83d71da21ece02e860907f11e660468067012603e43cc8ed30efe183c40d8edb03e21d5c76c479982220234210841d082e3b5c76a8ed1217a13b440d81b70279039e0048ea71d7a0bb40338e5f01ce39e421a8ed501e607940468425086e3b4c76b847b0b82206c3d8821703aa3ffc6dc478f81e612923bfc477091242ea073c0091d4e3af41188e5f011a019c0738289051a401c7498e11085e013c0888ed11dde011c71b842521ba3b4c3ca875f877a1d62073c00901ce1e64302cdb901d2129621a8ed481cf002475e8ea71cbe062471b82ed0f3236e41a280e6836b0abc7538231011a0bb40338e9300860b4c8058425085e0afc0da8ed31da240d41de875e868b01340278e111d2606560eb900a81cf08c41768eef01ce0d047a087bd1fca030615f82d3018103de23d847d1da6146c76c40e785da3e4c70881d7201603061578e92801301f4004806705ce03dc72d808d052203040738d5501da06340c9817d030e39dc7648e331c1240246da850b0072143c7658ec503e23e42073c3b31cee064421b8ec88183002407b82911cb601f40738e7703ca03046aa81951b6a0b6601c81d50f11065603382e7011a0a4407881e5218238cc0ca8ec7043a3ff20cacfd71d92142c765847d2079030673b8e5b03ca0b9c1c6819521ba38cc10381830efe07540608e8f05b23e8c11590a685b3396c73b80f105ce0a440ca90dd1c6607940ea82150f6a1e3c3d98fed1f56019c04687b110361ee43ef8319062a0b642528341068a1812252c1d5032e067c7048ec90222010486d80a5027a1fd425284ed1046118a302ce5b1cee07540f28d1302da04340e0833ba19a0e1a0cac1e501e21e4c3d8821503aa060e7ff8db481cf03dc0c180e701da36d43cc8d54830701f40fe800901ee0a4472d82e7030635548608e331dce36d401c80750ed61db43b9880f1f5e3e1c3ef833b017a07c47658605033a06547648e090222075c09e84ed1d860a4417383190d92105c7628ee904da3c5e00a84069dd318347748ecd0f77127c87146058522355401c80750ed63ebc40782e7218238cc302801d02da146c1a08ec504d600541ff46058522355401c80750ed63ebc17390c11c661814135822b0f750cee1488d55007201d43b68f871fda1dac7d790b305ce430471981fd011a019c1c6881b06763e3400e816d1e2e0d04137433b833a06547648e090222075c0e181c1027a029405184cf067613b434683870fea1fdc411884108c611f42b34f8d80ce0b9c04682911aaa00e403a876b10363ebc8608e3303fa18141378f179e2e3b2c23e84871d8e10747624f178c1a11dc28d8ec508f612247638ecd0db2438a302c3411f26382419e86051d1d3b9e07b8ee69dd3183c28d8ec49dcf0874852475786163c5a34bc5eb0ced18161a083710c09087602980550d2d060e00480f70522396c3cc8db50efe060c0f68e331dde1d5c10e47c39fb6101210ec77f043a3bba3bfc04d009e1a5e70482d1867a3a3a0c1c0f700120a4472d82e705a2066c0d08e331c12044c1a58f3b030641543cd8e8f1f0609ac115825685a310d407f8fad01ee1e646da807d00120a4472d8ec705a21a5c3abcf9306823ec43e14697811a0b9c0338e3306963cec7938787213e239c466872306d21bfc33b42d181fe3eb410ec2af1cb636d470481d701823a3a0c1c11105ce0d2c82a87c281ef002411880f7059e039c04782910ead03de00481831b3a0a4410e869701ee06340c882d08d2f40246f3818703160b466a084371cd5087600481830522367403e82d101e205cc72a80550d2e078c05e81e703d6388c7368fff1a821dfc05480fd1cd2087410780af08ae4164687d0610959087608b8d0f033239ac2e090330439343e0b6850b068239ac7a085c10f821edc10e477f8d2e07ac73681e3052203c40b98e5505ce379c868876b0ee63ebc3ef8f4106320d047e780c901fa0ebc73487490d9a39ba34bc0f1052205cc72a8055011e3ffc6a086971bce3dd407e8ee91cd11a5e07882e700ce43443b587710ee6206c3db87df0152086c18c80fd094e39a2168c1831b3a393c8048de7067a3fa472a4183811e0024173806700fa0b4407881e50efe0a440c1816f032205e40c28dcb1b1a35e4103811702da142c1a0850f1b9a3d046878dc483070a4411880f1011e41ec0f282e700ce423c7738d21030635e402c8f2f0332372c82c876b0ee21dcc7d7881b0f6e1f7c7f1847704360c6430685bd0d921a5c6e690e31b9d3b9e148908f046203c483d81e5041a013c77390a31dd7065c7974ee7852208c4078907b05ce019c7d2821508ee1ed43dc8ff50fbe3f8c18c860d0d921a5c6e7830b1d321b0a3bfc2d1001201f47ff8f8d031a0a4c0f280f10efe014c8448f750192031c07e8ee71dd3410c82c4ee79c823ba477381991e5d3ba614980f120b203c404782e700ce1dac3b887731f5e206c3db87df1e823f8c10d8319068216f434b83af1dd21d247754ff38b8241647f98216a1130a4c0c4504381e2023c173806720851dfe149877f03ca03c404782e700ce060c6ff8055015203f470e904321953e360f280f1011e0b9c03382911f1a05bc0c88179030a357c69a8d2b040e045c0b6850b0682143c6b08f411a1e356a7c6c0f1052205cc6a58055011e) (ReplayFast.packedGroup 6 0x82c0d141c185da023c0338f9e8347390c243847d1c7e107c83c411583ca07b4712407d80860bb4118808f00ce002403e810101f604140848d411ab2350c69087891aba0e0c0ea87a10f4a0b0c0e0821700063f943bb902f0946029203ec04305da08c40478067001201f47308d41022a393c0f48fff1b3a068c71183c5068e08543da87b90f621edc7fa8803103609c41ce84770c1a1cdc7e88e6f0db63c3a1e2c1d91bce07160268eea83473ffc6ce81151c9e07a468682ed0462023c033834f0346379c02081d902e2043c3ca879b1e4e1d747f68f871fca3e0c3c3904b014a04f413882d507ae13442f383fd078a220a0d1c34f1ffe367408a8e4f03d20bb40478067038a395479b81a31cd610d42128e691cce170423d903a879b3d043e08f2702b10716176823105a60afc3e58fc502b1045617682311ffe36740e28e2303363cdc72a82d3022907161768231069e07cc0e28de7200e0a241558f411caa1ef41698fe5057d07161768231011e019c020810f02a61e543cd8f270eb23e0c3c3827107fa10947334115851a0afc1a38ece80fb010c1768231011e019c004807d1c221e2472f83cd1a0235646a183831ede1f3c3d082c3022a0b5410b87cd1fca3edc8178889203607121e6c2ed20161e241e68e7b1d2e0aac79b878f10ea3854020877d014a10bc21a8edd08c23b7a3c7ce7b0f123aac0d18ee10f1e1e4c3d88217086a170476f43cd85da402c118878120723a4c75281971e6e0f347384e5f81360bb411881d52146350c73d804d07060b0c3e58fc51f32389485a81970285384617682310ffe38446ac83830f0239e41614e1185da402c75b8e970556013c8038eef1c2a38e47088e5f1dca3af617f86db064d3ade176823107063dbc3c09039058604343e58ff51d6e066c8148f37068237fc7a08289200d1ffe04d82ed0462075c3ff8d5921be03de1c182c301ee1f323ffc7ff1c2a013480381a1051206247978e389d6f37548038289216e3d02755c43703553a961e68df49d270f347124e798f9a34ac07bc80101ed397e176808f00ce07b47ef847f1c6f10d476f4e119f8a0cf43c78e9705563bba54dc23105da0afc3e58ff5051224361a38f408f2f01b4857478fa1ba38e203ec07d00851e260f781e51cf518167ff80a91a86014c0e98d2a80fb0024176823100fa3704119c38303de0d1c79f407da0323ffc6a58d59051a4072021c0091cae010c6a7807d1b6208cc3c48e7503ca18140718039042a1ed47f890488f1300241da82328c0b07541da8e748467010c6a7807d1b62038c01c8ea51cae3aac11981c10ed64122119ce571d4a010c6a7807d1b62038c01c904903aa39d40eb8e031d561dac79680f79e860d047c990b680fb010c6a7807d0012406414d8e8c80fb00240218d4f1cae03dc73a82330c0a00f403e460583ca1e220e0c38305de42cc7fc81c100220b0a119c0fb03a63dd470141c1870607bc0e040f78012010c7528e5711ea353c80c8e8d007a03ec17783830f2e1f2c7f8807a80873a9472b800900d6040407b82891ffe36c43028e7503ca075407283cd1d56010c746804f1e6e24340cb81a31c5e3acc08990231d6a082c11982f11d6e2a6c3ab423381ca04040f281d5079a3aac0218e8d1e6e065c717804f05121e3c1198a9b8056095a486c0091d4a03dc7ff8db11cae181473a81e503aa0a2407283cd1d56010c746808d1c060104486877d01460adc8238f34921b013c0728101042a1edc12b802b047608cc33b890d0f0d010e0728042879b0bbc1c183cc8c0b36c41448ea5200e380c30288f5876a3aaa302c781045608bc746804f04ad03de0048ea51cae03dc73a8fff1b6207547088e8d0c0a0aac54b82b71535181672b8ea501ee39d47ff8db10012384474682ab0c0a3aac73a8db101ca395c0ea81e50202023447b88f504663e72708c0e503aa0794021c04305a61df40514db985fa082c84e4d5784161d5a3ccc53d09ae3d923c7c1e5011a01947ce477f8b8212b2302c2ef07063ffc6d881d501ca0f32252d0b71e850f360f290ce868b0ef41ff40f780120ed407b41b58d4e037a07bcea51cae002475583831ffe36c40738e8d0556013c7778363216e2c12073c22f0f02380c060c2b1200d01f680c8e8c801300247538e5f1d7a019c176808d00fa03046ab90b9031a064c0be81871cf23b5c71b8e1120123e4c6dc83410a16038c7a08ed90a1e3e0c0f883cd1da503060b78ea701820a241468e93009e10dc7d68ed701fe064473c40c18182039c3c78e7881cf1dfc30240c19d7a1e646dc80e71d4e0bb41a2816f01fe3eb47648e3701ee3a9c04681b504620bb40339011206a030207bc0f709493b2604682ed00ce07b40c0834b1dae3d0421984231f063b548188ed28f331dfc073ce790322039a3bfd0091c22062c073c4371dad01f60048e5f1d7a3a9c03e80e71aae42e40c48e370f3239e40f2877f05b236e2689c76b20b11dfe04980eb03ca081c036808d05da019c82c876b10361dfc07e80f71da91dfe85e877f1daa107476947999d7a062471b879901c203bc0718ed51b72024c20e8ed307023b6c3078d128703081c03683809a270bb47f18f8301521dcc01b807a8f33062471b820700da08c404682ed00ce41643b5876d1f5e3fe47f68f871e823f8c16183411f263844088803b0eaa)) (q (ReplayFast.packedGroup 6 0x716777900706c638240eb8a9883330d1c179822d04d61f047938f991c660cf443a8e08822b3ffc6aa407da0323a3a022c0430012011403e81150332367414a80391a1a0e34176823100ea1dac7d78ff91e820b0c15f833107120b548664199852a04540cc81c501f6024c17e82ed1f5e3d047f183b50696393c71181eb077639b424f849b1cde183c733419981f6024c17e8d1305da023c0338faf10363d0423b834b0776388a08ac295033207c40f281e305fa0bb41e683b5022a36ac742803900ea1dac7d78f411fc60d041d787491d0e183c28d8e7e879b06641da80fb012607c40f280bd03c60bf417681151d0a01b41dd875709363a1c73f860f0ec23f8a0ccc29507c20bf4176808f00ce0ed40cc80c702120f341fe80391b5637247eb8dcb0a1641646e6876b08fa206a1fec23105da1dbc161808f00ce01d43b587711f5e206c3db8f411fc60d041d7902b05b208546e481b920d61d520ccc2ed05fa023c03390590ed61dc47d7881b0f6e3d0423b8341079a081c1dd83af005205b41fe803f007200ec6e18dab1af2086c0cc8dcb1fae16f46e48dcd08261d246e284891b9d0ff617e823105da1dbc15f90590ed63ebc7a0834105860f3410383af00ce023c40d8477077600a40b687710f6e0ff416c82d31f7a3a043ae8327124a1b7433a475d855a39c2236c7e3067d0ff61768faf1fc6019c047881b046236ac2368215043635e40dc81990eaa372c1fe85bd20b90f36176908f05b20f321f0c3b5052a0bf404980fb05da019c04781bd0ed6206c23b83bb0f260f341f0846d0eb90f8607d8f74879b430471243bb80da081c06f41bd852a416203ec04500fa002402181bd1cc20a546ce803900ea1dac7d7890c838b1dac82890191ca906f6730829501f60d1c7a08f830ee601d401b80a883131c6c2d0874e80fb011402182ed011e019c004807d01f604140848789037a370473d8edf0072075414a81891fe601d471c8ee10ed6142c40d847d1dc506f6176823107060b0c14a876e80fb0114021829500f906de3ba882d0961068e6d687811bfd04f66c687811ba901f6022804305da08c40478067001201f40d181ef0f1207146e0803900ea1dac3b68faf1ff23fb47c38f4105860afc1a081b7037a0b4c7c980a50eaa3a5c70a8457077604f427383d70f663b720e2c1ef0f1240240e0ce15067a406474b41a38012010c02283b7034640746e082d91cf5068e0d18e7b08da3dd470a41a385da08c41c1876f058501f61768231034638e41c182c30f963fc482880751c5a00e403e41a385da430203ed0191b190116021800900fa068c6a08101038a388c0e08289051a21d472a8de7085e10d402790191cca39a421b84251dde367402284611cd6399c72781d9014a13b41de877b101a0f820e0c1c51c460f340e046058d6e1d2a1e6c0bd040e040403582fd05da0ed472781eb1cda0ac443a860501be1d5c24d8e6f1cce183c7f187c50ebe0c9a0e0c207020201ac17e83b51c9e0f3443a8de70c0a07040ec8fff1b3918166f38e4f012636740ec88f6879b0404103806b05fa0bb4118808f00ce0aac72a83cd01be11dc8178fff1fca367416982be879b024c6ce82d3067a231c0cb8de6838b0f340e282ed011e019c1da8e4f051a39542178435203239947348425086e36742308e671cd611ec2e08f10838b07141e6c1e7078b0ed472741c586960f320d1c1a3020203ec0828d211a8607540f28101021235740828d4301960bb40478067064a08543d8881b08fe11ec23e8d631ab6358431087491e1d068e17e82ed00ce068c1da8d4303ca0f14144828d1a96406469081d5042a023c3d881c510350f160d183b51a86079417683c51a6a081c03682fd0c0a34840ea900b0382352c15688f68c0b0794049860503811d7e40286c90d3d0f1617e82ed011e019c0f690dd03123c9c1448787038b0c9c36d86df1ac611fc6ae41a385fa0bb4118808f00ce068c1da875f040e071480583c5051221d43be81e51bea39c408880411e6e067c21784251d0639f43c88e7e8efb0a24176900b00d6019c3be804f0f1e422c047881b08ee037c015890f0d2e096a3c7c2ed0462023c0338df5022201042178435084a39f47408fa71cfd1df614482ed011e019c73883270db61b7c7508e9b042a11fc7cd43c5840e0bf43bb8e7103ca0f123bbc06b055623dc06f8aa5064e1a9c33a43c5840e01ac17e83c51ce1071604d81c48ebf0ed403382ed022a1d7c04787771c4a10bc21a84251c7639047dd8e3e8eef1ddc3be82148eef0bb4047806721ba3c9c3c38435084a3fdc740475f85da08c4047806703aa389408990dd0f2a3f9415f842f084a027c73e875f1cfd1d7686e8dd483470bb4118808f00ce0ed40d18fff1b5607943ae828910ea35e4088842f086a370c6e4804721a91d761da8fff1b560794103806b05fa07141e2c1c1078a107e04288f6878b00a4103816d06823e847a042178d4a19d20e2c1c52145068e176808f00ce04540d18d8d21ba3c9c3c38435084a372423d8dc4834704540d18605042e40641e242178eba024c03582fd05da023c20f820b0eee3f640899037042e1df687087b48eef0a3480c8e9e8ebb4064268c28d1ce1107e176808f00ce037c23b90e11fbd0f161468e2c8347024c08a806b05fa0bb404780670c0a062471281c11f3a) (q (ReplayFast.packedGroup 6 0x81c743848f02da39fc1a0860f0f863d02051c0f7007602ac0518d411c9e03cc0ca8e68814702ac07b80b70166038402182ed046200ec0b7800901ce03a407d8d011a86028c072821305fa06440bc8d21027a357c69a809300da045c10383811b7205b444d8d631ac20d041ab835f0a0e356c7a087030c1e1ef43e087c50bb6224c7f28847100a0b0c2c985950d3e0e142b087390d0e3c1a07dc0f701c200ec0b78149001103a621a81a281cf02ac07b80e71a8603cc6ae40e79ffe0702055c0f70156039c6a090090439039e0d080ab807605bc00480ab1a82379c79b81c48157010c01d800901560ed407482ed02de028c79b8fff022a039c0c180fa81d30ed421980a2815700241da80f7001200ec02180ab01d20bb40b780a31e6e08646d6828d022908660218fff014506860218009076a030405140f7807603dc0d08219031a393a10cc1a101ee010c01d82190076010c07b81a1031a029473d42338be2436210cc2ed052a063474e4111830e06346fa40a5852a029207bc04305da019c047803b02de002407b81111a82350c0f281a304320424051819102f20bf46af8d35022e081c285816d1ac20d042878d5b090e40447c18f4111460a246b186dd064d08660f282ed0462019c0478d5d032205e46af8d350a16358423e85bf205e206c3c38fe50f62211c16185930376086210ac34f1e85068e6a181851a55065621981911cd504460048101008600ec0b78111029301341588fac814b0bb405241118222393c0c28de6822305bc79b82ed1ffe428c088900b1bfe061473841119af206146d540f780860bb4118803b00120524088843501ed04460888d41076a028a088c1111bce10cc0c58e6a8307062c77041498012010c17682310292060c07bc0f71a81028e1768231014503de1da80f71ab1060e060800882930024021823100ce00ec0b780ab02923504695818b1abe04148638d61076a07c423e804b1ab10526004803b02de3cdc0a481c51bcd0526004803b008604460b78f371ffe0ed4176811501f6039c6e081951d2d039e118828d034502ae0b78d5d1c3a3cdc79840438076010c6a780ab031a39d2055c0431a9e00ec05580e31b62061c86240ab8076010c6a781931d6605f471780090a163ad42878eaf090e395c0f8806311ea023c177804b0f160054022c81907fd010e01d816f008601340228e75032205e47598e2f022e14f40a4404b811e0bbc1c18ffa808b002401d816f00863cdc7468e57201236c407388f4808700ec7018043030a39d2021c009007605bc79b8e8d1c06395c11780431b621e0447a404382de0ac4781403b8012011401d80431aaa03ac1db8e76808700ec02281a11cee03940c1403b808a002402580eb00760edc727403b808a012c07180eb016a010c004803b015636aa058c2951e8102ae05583b51b8102ae14a80a4807701140708f75008a012c0218009042a0a5417e809301de03ac11880b1016a038403383b51bea3a04088803b20c6081c1c0889b1d0e39fc3078fe30f7a1d641de8e7d00ae02aa10ac045009603ac0218231016a00240d08e7b1bea0e0c01d82c30f963fc480c8e71051e01ea0d0c3b70011012e02280430012012c6a081a11cc23ffc6ce80e50789068610a8fff1b3a039472781a1200e3cdc72a82d31535085610a821d9b3a03a421a8e68842b379c80c81c5867a3952025c0090762012a0e0c1c101ca03cc6e441c19b5603a4740413d851240fa025c13d0096010c1188045016a028c0e08e7b01e638da0e1c2b110e9070611880b501c20e0c16187cb0f9a3fd4400890d051221d4252413d809600240218231008a02d406080a384663562025c0430462011405a80090096028c09e87c9038104f609e81111ede37040728e7a827b37d40728d788147010c1188009008a02d4025813d1ffe028c0cd8f37022a03ec0888f6f051a3a5a08ac0a51c2a0cf474b40a584620292051c0a3022a03a471b413d9ab20dac6954115846240e409e40a39b8240e46c6404b8146012c851901901f6074c26840fb851a37fa025c0a3051208c43ff80fb009634846e08eef051a013c0d1404b85124064025828d1a95012e0258eee81f708c408a8fff1b8203ec6c641158462356469a80fb87063e6480982c2814703ec11880a5014503ee07d87ff1ffe40746e040fb84623564052c383068e3b3c16140a39c2a074c73d407d8d5a1d2a022c0450012010c08a807d1cb60a540518db5076a39dc0f282d8814703ec10e80a880fb04540228e5b008600241868ec105e607bc14a8347218206647198e8f00fa0bcc14a834703323a3c0f7830d022200ec03a876b0eda42cc7f690191b6a075c051407d9c1201f46da803900ea1dac3b690b31f5e3fb41358011038a028e05181c31dfe02920e2c1d51cee1f1c7c9407d85e60a541a3807d033308b48288f8904d5045600483b1001201146aa81011cb6023402180671d820bcc0f78115051210bc21a8ec31d8e109476283bd08f63f7c7ee84070c1e3af47664115808a355408a8009008a010c72d8ec1042a06647478f37009e0aac6da83470202071473b81d5218638cc3bb81611531066608082b1033108560228db50086002472d82ff1d9a3b041a381ef05e60404046806706360664747804f038a39dc0ea82150f6a1ee43d88ff51006206c137869d0739) (ReplayFast.packedGroup 6 0x244c0678041075e275c4d181bb07121fdc3d6803903b604ac09d899901c7135c2a084fa8073390420f80cd005205b471f89730662144448980cf00820ebc4eb89a303760e243f98f47041a076401c80e31bbd00e620f80cd005205b471f891303b239044b983310a22033c02083af13ae268c0dd83890fe63d1c04b8095032e00e40718d3c8073039420f891303b239044b98331029e14440668029019e01041d789d7134606ec1c487f30fd60d4c7a3871b0e6605b40b78089003600ac01c829500ea1dac19f83370296135c38185db10e6134c26a8754808300a4066816d0126025c04a8e3f122625cc1988e391cb236641c487f30fee3d1c3f58841008204ac071c94d05a60cfa020c09512e600a4066816d02de053c4b68de3033a40a47318d3f00820d4c37387050e1e27744eb874f134616042b44041812602546cc80e300820a5403a8771106e04ec29b4e398376399c4d146198c321c0a288c38d083e390401480cd02da38e4285854d0a221d3c71d4e399c820334014816d083e399c71c8e4903760e34399809901262a944b9839113ba1c6c0c4874d0d1e395c4ea894d0d0e367c23884a11cd7220c3b386d09b3f27544d980d10186024c04a898f0996367a730c733219a0e2a72bc68f12e60cc47b486a51392273c2f2894d0d020aec1c586631c9721c43fa487f90fe220a724ce3f122538ee4b9839113b938e671f89a29b3f12a40508d9e9be3220c42d85f89bbf024c04b80951b2a39240ec8dde9b4f21c433141cb8902072a2b0c5610cc522a6454873e9313262434b898693af026404a84df0b5615fa4cdc099012e085a19dc733067525b6049809512da275a20fc029019a05b42a58e67083e39b24c8c2251cad25b671c8df103ae369a20fc0cd005239ac3e68e4102da033c73082250bb2174c72b8581075e25b44c8841f036126460498095037626444cd839113af38ec725499183761ccc2678569108621043fc888b213212e44eb89911ce31a1444e496d8e6623ec4ad81bb099e15a4420889d213212e44b6868512b1398673587cd1c82025473781bb06e2256c730813b1bd539be1b888fa883f0dd420f4e6b9cce39ac736c37112b939ae0958e410e660dc447d81bb1cd624c4195889d0e6a1eb43f487f903be0cfc169838a9cd724c4732c099012e1a043458e6512d539a62c285689ccf026404a90209ccb1a5c4b34e6192b614bc4b047698ed213c272fc7671105396e3d084ee9caf16842e94e558d4a1b82727c729111e390e42b88530dd217ea720c955019a00a40b68e3f06e2260a71fc7150a9a1caa71dcde303b2366271cc1d303aa35ca71bc301047a0a02717cf8b02a538b617d8235053e0a0219dc68105760cea121c243048a1c0a712c23505460a02711c4810782101c84384429c2b0424265475580ce08b43aa4e11890a38261e0860f080d380e30784049bff350422a4df58122120c40d4de785e607dc7ef417f82fe05626eac5bb0b29373e386873e9b9b04146e5c1fd01bd37260828dc583fe037a6e1c2f90f7d370607f804f1f5936ee3418d429b5b01b46d64db588b611646ba418383060ffa6d8cd7d02fe35926d6c0710a4536ae24e874a9b3b041c07c8d7a838711ec0e184049b1b18bc1434d6390a222726b0c0970606037a6afc6731e65043e08781131acd35760328f949ab7017401a4d5985ca0c547e690269aab0b9411782cd057d353e0f38fc702b1352e17d82a5064d350e2ee85fa90c3184c43088549a83137c2bc414d823207220a3c14d003a051a69ac6930e7d34ae1f485009a4313647b24d1389b213e2686c3050f7d340644187670dad2a9638a872a953716142e2490f89b213ea47bc7070e5123d611285d8918f1134051439f8cfa0e7a449c82f10ae17e437784ee90eb136427f480d8d1e1cf2402c7230a551ffe39183668fc7135c27e47d187de14023e7c08503611f3626b84fa8f9321b43e847c78a9e13e23e1c3f50c151ece391816506cd1e9627887a1906622723c8c5eb0ce11e3e22685768f131eb444e47818e4605942a585248efb0f5427c477b8e4605942a085248eef16142b5476f8f5e077a3b6c4cf107e20c4278475f89521a14232475d89b215da3abc20303911ce635780de8deb0ecc2ea469f86161b0a34ec13b03bd15ce1f784f88ac321c444144d1824a0722209c41309f112963f787a888671fdc420856a87fb0c0c3df43e18e66222419587ef07150f3680a8728878b0cac1c5439f8122023c2ef8666870b133c2b6436b8606403a16cc067102e3f747c18fdf001a09b216ac09305a303e406f42ab803a095a10ec61310ce1bd210cc383073d084e07780e301da36ea0e5c3c1038b101c0e1d09100f107060ff81072135068e03288a11e52056a0d0c5ed0ce1065601f840703074244824414985fe1b7424986c2827b047c81441158b52044626f857681f7080408f81c881ef15cc0e540e98e361d32073c2ad207d03061a48152815707cc1a781528147137c2cc857680e705b428581b0808707e40e4403b8392073409385768013002401d804300e635541db818d1ced01ce08080731cee05e40c28e3303863822039c07301823822039c16f1e6e0b42021c03b02de002402180f701c202dc051807301d603bc07183b71c9e3a046d58093022205f40528e251cf6045c17e83810776))))) (q (q (q (ReplayFast.packedGroup 6 0x20547ee8f271fbe002c0aa4e7f8bbe19f42fd4e4d8bba17e26d4c2f320ed366e6cd8e4d03ae36a26cdc1d903a6366a73ec79302a534e6383873c9a4f11343384d2583da3e5a68cc71b1cf1345e68b8d271a2a07546924d179a2e34640eb8d389a2f07640e98d169cf709443458600838b005400281c49cdf01b40358e6e832b0ef40ca4e7781ae034c038806d1cee16da73cc07100da135c2934e7789be149a737cdd11cde061473ac1791a4539be0368dd100d634c669881751a4d37460c6818702fa374247fc2711f1e056a45ec8ff117924fe125824f127d39b67328d4d9a9a0dbc1b688be9a9b23241bb89169a8b01bc6a2829d05363a226a2c06f00d6353414b8d449ccf17743418f069ccb01bc03683a506c5398e1528fad003e09fa730c771102a419c1ff4e5982fa42fa72bc76104d939261168e4185ea09b271ecfe7105538d62f686789c67189c7124e2b860e42026f1c0cb01921d243634dd9879211426dfc71d0e9936ce7b1827e9b43158c0e3411383da044c0ad4d9f87a61c0a6ccc5750a51365e1768270822b111408a4d9587ee01643054d8f8a8617446d68ef68983089c26085d49b170e940c44d83893219a41e984529a1b03ec29244138b4214ec2e884d708261482565c2b5087619e24eec88310e21982468c8d113d204d456548d1826204ec52e48bd917a04ec46848ff826204d447f498f80de0a0401580de92fb1c643a549798e121ca24b3c4d712c31c8c381495d8bbe17e24adc71d074a1d3a275c6ef09d617fa4acc5eb0d2e34343384473889a11ca4aac82510b9246e34680a111f7220c41184688a8b1c8c29044cb8b0a159a1f4d01710ed05c634885e50cc1028e1f283f3006900e602b80ae805b216443e4009801200b44c1837112a900b600489550a8a194c3208979126a034406780c30132025c4be865912360c9c016831104ce3a9c34b8ea312f61b0c32f8ea8805b25dc4be8935019e030c00d802b12360c9c12d8311049a099c7444009801204bc0048171014625344898d3d0072033c06680990126025c0158095131e02841f482bb139e1a5c01689a30376378c6c18287069217b46cc86790d620eba016c9c3131e033c0668093005a006c020851113320fe41d789dd07b60e446df43e98072033c0668093012e02546ca8d8703760d244d18db30a220eba004c1710662028c01c8099012e3d4c4a680090082268c1f4898f0996273c15d843f1b4238ca265c0a31ea605c400483e90082268c4a68913131e00e406780cd0126025405081bb1b06367c1a4899b075e36621f4c09901260fa4239400981463d4c4a6817106621ccc4cc88fb00122754343888310e225644e782bb09960cec4ee838d12b6272438c874d0d1e198c2ef86391385256e38885e51e0d256604c80970cee176c2f68f070e222722004c0090132024c25d847092631c647b448fb8132025426684cf0afa268a265c33108b70e4419d400981463d4c0b8803901a2033c061802b0012132c31e86570c920a1c22d40098072028c0b88f53129a26cc4ac800913aa195c324845b925a263c4cc894d005a006c01589c307f2096c1ed824d11f500264c789990132024c016801b012e02542548931139e002434b89c307f20f6c22d4931866224c24acc0cf005609fc322828692630aec19d83491c69116e22d834b1d5923ee715834b1d15067633f819c916f1774783445b88b6363c22c8d8a88b7116c22e8e3c8a8b033c015827f0c860a1a15cc4a90ef105c6051897302e20ae4733895c85730ae447d443d9ac6171215cc961019a030c014801b012a06ec29f8e3f12b623341148145042204cc6ec4171814604bc4b941398e261564395412f8a8a2a92051c039013224c46cb837111f625844b3812f01462572097c95b1cca22dc39980930112025c04a81bb0e6a22243d7883b070a34f44ac80a1087a36546c181df03ba0ae409c812f21a605c24b3c04112ba06ec4b34e3b85a6077a4b3ce650e661cd43f48099012e0cac1bd8e61119a0aec2a8822512d606ac34b812b12ce094419f4e218972176269ec099012634f26f1cd830696364a6d0c349067513be41984ee9b2f365c73744d58d1a13526cbc9310e6600e46cb83711cca256c39a80410f5e25740dd84d71bc636842dc80cd0186025446682290422076c0ba8e209b43135c04980950a8236840508f6512b1378e2968535119a3d944ac80a103be0774095820d0355365e498852f1b2e20cc6f14e39911e1ca26f1c099012a04ec27884cd099e0dc42be895c9bbf1a3c1c6874c9b2f1ccc44e83711cc924c61b889309a7f02140d74d3d897211c24a2c099012e1a2433f89410d2e25124ebc85b0fc9262629d87cc92db37b40ea8d6a8edf1dbc39a48378496094449047558132024c25f84708a23026404a859b0af5135604c80970d021a2c4c444d38a62107e26784f08083026404a8040833b177c15d8197887e199a020c4d90af900e606780cd1c82107c2888041075e00a44eb871b0e6605b471f891312e6268c19881bb07121fdc3fc884100721b9c3888569139216043a586b10d56273c4ea867b0e6900e67208511083e0334014816d1c7e244c0678041075e275c4d181bb00720ec404a80970126365404c801b1b2e253416682bb1b223a644e740399c82107c066802902da38fc4b983310a22) (ReplayFast.packedGroup 6 0x2c0e1288b02a2331e1c4238592a22f21646dd511586de29ba889c4a91ac52ee65dc867b0d0219f45dd4fbb9f7644462ef866292bb1cbc78f895c9b4f220c2ef8da6a21f099c309510d9e9a127c7ca510b8b66102c291506f896641ba884c40b0d85118e21f8462a20f1494293849b0b6d441618280e8a2070c443695101907615a287fc3eb08dd43f642988ad0e7943ee396872f19f943e624b8452a1ef12842c085c289a704d42694b9fa1ee1a3433f8b9ea1ef31a43408b88a1eb133c2b450f38a2a1c0a734c6e71cb531d62678e6897632ec433f868117152ec663a868d17613b16762867b0d022e82878c687079943be387873ea1db0c4416e50eb86e22c227c9c37116193c367c98f0ca1d31244222846ea1cf0dc446450e580da01ac0d650e386e2257a870c3711415437e2f286910cc5436e1c683b8a1b30c341dc50d5871a1d3a869c36f11d9432e1b890ca9dff135c77f50d186f62882751c37b1d452e465c8867f0d0219ec5c94ce999d21a0433d8bca97ff0dc45ff50cf8d2a1b42866c3711805432e1bd8a2a88cb12a4050846499d333ec3438bc8991302846834bc784a23c825c8cb9119121a345e34b918d0a1a1c5c84bb999d21a1c3418bb899d333a43458bc6a18b08440ed50b784a242da57cc251049e2be2861cf4721831bc419f50bd8dfa1be485e50bf86f628b2587c37106f22c3a780cf010e5142f613d8632a16f20247a38859067e42dc2ff50bb86f22bc285cc7070e12321a85bc3d5025613fa85ac541150142ce09590af8a5a13ea437c34710de219430950a789b2017402c84fe90bb1a2c42944ef89de2172851c3711831427e12883db1e414246095833ea11f0dc45b4508b86e22dd2844c52f1809421e1289026a10321646a14e638202398a581c24f160541ee19487110ec541e626f85449fd33d1c4188fe9067d41c626f906d8e460594292506b8e3e103c29043ed89be1482053c0a707d9419e02a80aea0c708942e94d9f87a2367a82ec37116c5119e0508466a0ab0ca419f50538932037a828cefb05bd412e4eb833ea08f217442f87e91066410e19f86f309e540f678088f6a073123424c86e0a06f093c6a147a18f4213d2819c13b0f4940c61e7849508a540ae383870d19c9409e39785df0cfa409678f85fa93bb1cbc2ef867d13b912962528f34a0471c6c381501d86e20de458a4f69813200d40a18f688b8b1714427c84f0e51406e1b88c14a0330dbc600501789c200d280ac1651dd1404e21585d0a01f12e42e8500b851a184a803c4f3106621727fec71d06c93fee38c86329fef1bf437b85209fe71a544434fed848e182a7f4c6f309e13f9e2ee86831be13f8e38686950e793296656869519493f6e1798e589fb31a4c34d8ca69faf04ec09a89ee9fa3133c2654fcf89c61c0a402c4e302d220127e6c40f1d953f1e1bd837914053f063488caa9f7b0eec0d54fbb90e222c439f4fb395d604ec6594fb18d2a373a7d3c3eb0c153e961b88c049a9f01946a74fa38e5a214c44788f69f431a0c39a4f9f8cf633b27cec13b15d13e661b8837b06f227ca7cbc20d07713e56389874e87db12f41f684749f230e4444590250e7d1dbe09d876e9f1b33ec3418cea80e70824039404b83de012a7c4c0ef1fad1d9624387649d1b1c347464e6181de398272cc2951cb13e1e07a906c9bcf019c6f34dd588fa37520e1c0ef0385068e0fa81a284330bbc10c4f7585ce414a7b8c0ef1f653c0e3418f029cc70bec7314da183e23682701c4891c05373617e8dcc9323151c4c840e78212039a060c1f301810af617782bc9ddb03cc77648ab890a22aa453c481114d1e160fb878491470bc445148a180d22282757c05d1d5d3a7e1028e9e9edf081474d44138e36104a715c2071c5505c633d81709a9704046a54d8d861236326ebc61d1bad2516346894481ef081407b479f86021e7a7b4c3c909fd3cfe3078e569e6b023404783c49e6712a42e14f318e5a220a797c73311053c7612882de9e23153c2ec4f03849e17ea77fc53d09f13bd61d28dbe9dd721ec3694ee98a96148a773c24d0d16350a772c2fb050901de03b8001001e060a771c23505053b8614a817d117d3b7e1a58e6511913b461de803f052a0d2c768876b101e3ebc20380bf04dd3b767c590489db71c041b44ed9853e3dc276bc0fd01593b5616690709da71264182866d0d85395e0e28e569da305f403d4ecf845a0a341354ecd893e082c3a485b69b2f08c46cb4ecb8e36137c2d585209d9316ac6a04ec780b2052a762cb9f0d0e32b2691c18b1a453b0e41f884110b222cc2fd86e51e393b0665483db19093ade479888711d93ad62e084b09d6708b4179826a9d5f0ab4304823704b53ab626c85789d5308140a64ea78e0e3bd439e4ea58a5e393a751ca3706e22a523fdc23d0ff53a8617983471f813a7e24b85750b6d1b062f7844b0ce10f4e04c806d06c20d647b1870307a600d235fc6bf01ba1b02430c5dd1b761a544304dd78dee1bf41538f6305f60a0202bc057015134b6696817d1bad1d96046806903e21d941a24e9d8d1217e2720c60f1c81358e6b185c89d3715d47b54e9983ce03c46ae4e9783ea0552749c0d300460722747c34f112d3a3634a86109d171c0437d852a9d1308c47bf4e8785da3f8a0ccc28f03313a1600984069d0705ec0f3821a9d03)) (q (ReplayFast.packedGroup 6 0xdec55c89e720ae091c48088ad10ae36ec3288ad492030a8c7d8838d22ad22c632c8aa089e32a846d68ad5203e13c4458830d15b61a0c396890110f61b4c34a90569203419456d48b19b5a2b545508659203e13c456d88b10566196456e837b120d22c656e86830e0e2414550890104c62b0413c8ad70bba22c2560cadd06e22ae2483c08513cd13c6190865915ba1c1c48384f106e20dec55c89e70c7e2b5c7aa8fc90566020478a838d07422b0406f86a715b21a6c33e8fbb05762aba78ac3631e2a0ee27e4c3211eaa18fc56b85dd120e13c4131827704e60aa47e48ad921360e341ad86a701be088c0d787d70a5a19cc34788868d4f40e43538670a1370ee411180df0f3e42563538672a03f2a8432c8add06e20dec55c89e7203e1bfc7af50578c8a2b5a80fcaa10cb236b456e83711572176c56a8707120a2404131827915ae195c56d86831163218434a82510c26219c43288b110fa3f8c7d890cf0da611f40fb90a89f931c1c34d861310c6215c73f8251155d3dbe32b8ada9eab087c7a5c3a307713c9643388b09b5b1944550439583ee0e546d64db790a6218a6d6c0f508fa3dea4ecc05d1b6d26d67a58568935f07e404a81071f9126ae07a90949353018c82b499d854208d413f40b1869602c24c9c4870689262e23d834492eb040c035820b213525c604b830101bd25a624082c987820ffa122c2c9058a09143384963823e3dba4afc1f502b5255e2f58672923b01bc0358019004a407c15948d98aae3c4a464c0ed00f122ee3b89048906b0dbc4b843e98d0a0fa238ac489045a25aa29bc43b0ce112ae1288dba89470dc41bd88c881af0cac1c440618e0a1be427880d700e201b403587150e461c6c46c891d13b225c41b788ed0a8206bc6d6820d1e4a344c47685411b5a160439688bb09ce01843cc83ef131626fc344843d1eaa1d0429b84ab09460e5c1ca88351fbd247646c871b0e3e1c8c37c80d700e201b4035837106f625a44ba88c90e5a15040d78dad1e4a344c1ea879907de255c4b189038bba1a2478f8e9c911b01ac01180191119236646c8903123a1c8c036806b0046006444690e6923b0dec481c8d90e461c544b891a321ca434a46cc7230e2a23644b8836f0a9623b246cc72306e20dec2a588c889e346844d784f10e46438a278d1a1135e13c4380806f00da0da4871488d829606b2278d1a1135e24744d591a9135201c403685270a5614b446c858112f2264c447888d105e3bcc7f189b512be267426784f10276240a4afc71b00e201b426f895e9cf314f473c48d9a34226bc2a088d892bf16ac295491d92be195c48e51a992be191448e519d8aaa46728d3c06f00da1bfc37b8368a34b1ccc195876291b30dec46c51a3804600640a551a192be196448e47698ed21ca24afc37906da0ddc4d7895f11b2467e2ae8716a33b0fbc689519b860a090c16351998c5e4562430c70d10c13e1e1758f86843307bc10c4f7586963dd289dc67d2275444633e911098931cb46244c5d8e5a31722b2c7310ac9410617b90409f7f01947df4e8180ca3a02730c3471d6525ae30783991c81060e0bb8e611e4e2264009800303051ce60468d2487031ce41c085a10a86175a1c0c96b096a0e040435197a31a1d3a1c0c4c7098a06242a185a107020c2c291840f0d85465638c86bd0e99464608390028e73464439c83b30e9d1ce639c85cd23221caa8c9c2272319464638987399842089480646ad8d5a1ce27a7c4cf026613c47a78f5ca31f0bfc6e4518d87520e9c06f518b8b3617528c4c08502ca152c0d649f986f60de44fc51878b0a22020aec15d06d141b60b2906d230b1c043ff46fb8df21bec09451838e46149a8c0c6ff0dee0d9a8bfc62d0e0545e626784f29d7f095c11a8f5e9d2b0aec1f04c638a6a318a16ec2bb05b93a461fa847498bb1ccc3978c5c98931cc43998c489b7b1a8c3394db7813245e26d7cdaf1d7e36f41698e949b5f36bc16682d71b6d36be6d782cf1d2125868ad8960a2fb16046a0496189be2582827d04f0af534de17c82ff0ce534b617c82c4830f0aec1c341759a5a061c0ba8d36a2f7080408f816c855700bc1555179879200d28bbc52f147545d61bc837b141145ce18182c6a2e30f44228516f8dfa182a8b6c68f0ce545ae0b28f5f0ffe0c1c140516986161b1a8b3c38313e94596390915b0e05458e165915f0f214586195833a9f9f1c8c7e7515f8cee1aa4162515b8666456a8aecbb50b0a2ea28adc3350069456618482809b9f1c8c27183350e051d0e3a18dcf1986161466b515782ca0d8a2a2c54522ab1c8c3808364a2a714bc5e9407780d201da8a6cecd2299454608d811d0e05453e195832917ad45361048362a297048429351498462012a1fcc6850799009e00c802700d601c41fc8438a28f13942295145899e44028a1c36d22830dbc503513f84a22f0a89ec251049e2c0289dc5df0cc144e6396872f196144de2ad90989c43150c710513584a22f2a880d101111144ce456873ea14312e4850511b8d22446a898c37b14e144be2f28662a17f0dc485f4bfd86e22ff2896c3e709fd44ae3798568a24f04ac893512986f64382854c2e92151449e1ea8500a24b14f43e6512386e22c627afc7231ebd4486349911aa23f1a2c33e8bc8a23b16cc3a5511b8d16214c444902710f621b436982cd2221) (q (ReplayFast.packedGroup 6 0x9bc3e087c51e4e206474281569cc712242178d75068a20547938e6302de3cdc1a48dc69e6f05640f98dc69cc710bc6ba8489086e35f41a288151e4e3cdc6b590f91cc60d041da8d73030207cc0ac50f987f635b414691b8988703fc2178d75077a43e421a8fad188635ea87cc0ff085e35d4244806b0042013c6b591b71ada10dc6be8435068a35ec4088fdd0d9a03d47f2882b095e12c422b845d0b7635fc0ff849721f225c432e8d551add46de14591b6a4933e1c6c0819b085e35d41de848907fe205440b88471f0649246b882b1086e3cdc84d8d7d1ad60d0439183b51ae60bdc7678d6d06b2375c38185151afe07dc39d8dd4a493360424480ff033610bc6ba83bd07fe3f7441581fb0d9a03d425885b90451491e21b8d7ca48b03bc03c4dc7876a35ca621cc431b8e3452921c66d0ff549062448404a47f05e479d523d87820efc6bb84191ae93a260478e88a4770a4c68a92398fb63e1e21a8d7a8fb70a4491b87db1f0d48de30784891fba3fd491ac407002a3902919c0f505ea0a4c6f95231890211ec6bc8d7b013225d2917cf751ac948b682c8d14a0ef35946d8907692c70ecc6b981ef03e6359c4b18d64a457088c0b652299aaa489e3cf8d6ea0b735c46e3c2eb01ea0a246f98d6d0d9a0a8c6b5803d20b601e2621c28905520abc6b687151ad50e662178d75084a10d46bb8dc70c1e0ef41cc808f05ea183c451848905120d0484d8d69085e35d41de8067086a10dc6bd8d7d080e03cc7ee882b1fbe1dfc0f581e508ba35fc4b18d668c3f183c1de8489080d186630f861893cf037c356807d09221b824f2c72f18851d0e4f289e70a5e27b239fc73f0e0e1d0a714ca171b131a345274d858d161a245cb4d3f8d12283a28cc5330a6a3252286c54b1a7d141628685050e05144e28985191ec518562ee8614920f2f3c5db852f17490b4e48382d3059a3622483cd85059e38a2480c901120d48967eb8a66a447147c3815221a2b61ffa90fc16b1c3b1c8c2924aad9c3a04c409a8aac9c3b284409d89e098871cc43998c429c3736d470d445da43a387422e8d7aa43b118422c8d789c7b03bc71e8f14a43705dc0ac521983ce056275ac47b1d69014e029814a905320a490bc81d0881485602d814a9e2b116478a506181de12c48309048a427122c7be52119aba3a0400983fe9c9f2da41288c049ba316dc6d280de9a6337447278d30a13308941dc45c989521722827c0a102760782722c54f213137ee1f78efe91bb0dec46e4ded87aa3bfa6d2c0d1019a026404a904e9b470b4c1678dfa9b37026404b8e3488d30284234496d92da376a68fcda31c8a075c6f64d1d83ae36920eacd9b03a9346e68e92111a360b3468f5211859e0b4c6a44d538132025c33b4d479fba101a68ecd1d1a8e0b5c6a9457f89be15fa907c03300620cda906c13f02be15040d6520b8e5e19fc42944e580621394904c57d1cea15da903c09701321a5a902c5ab20e9480e09587cf8a961f3a900c5bf03d6086a8ffca790952295a753c5811d4d47f66dd8613048e098c159504da09a3e1a295c4210a5547ee205852695f32be45d6824b168d47e61bc8b08a3ef0de44fe51f586f227fa53aca7514e547ce19e9081a10220226f8c5dd1be1257633e895ca3e316cc03e51ef95ba04ec64d4d8f8b3e363a8f6cc970a6a297a8f5c251150147a6297853314e5479e09a8acca3cb14bc2998a76a3c727b4566853115b93de607a8f7887170cac15d838aa3c31c3c39683911151477e2f68672a21f1c4488751dd8bda1ac433951db8afe03ec29551d9849a39fa53aca750c8229e28e8c3d10ae2115253ad0cb23a2474c53a51d1942a47448438a70a3af136427d8e398afa3aa42bb4893912638e28eac053015d474e3588ef4a3a318ec31b89fd06f229e28e7c3f509f1463e24f918ea39b1c6c2da874ea397137c8b851a3a3420a648d151c99eaa0e946df83b904461ab28e3c4d71a731c8c0b2852696ff161469c4af396fe093c579477b89ae1dea8e2c9890a76470e02d84f8a3830e4419883869b7b17b46de51bf8db63b4a08cc119023a15e28dec6950e1a21e28ddc6a303413cfe04b83052321364e0ec81d31b250a86150823506b60c1c13f4df389123cfa6f7c6bf0d86127c3a74de5860a0b1a0eac1d51aed37766ee8d6c83ab37cc0ea8de49bbb37740ea8deea37335d46b68d77236f122411683bd12d546d64e18251129946ce06f802b04fd468601e91a0a36300f482451af8f6e1f723ebc02f0fad46b621385d88487090c16251ab8c460a028d4c2430fad468e8268314a3430a6403a4f11884e3c42873c38d1f2d43962ed86769e23083478850e38142287a869c331071139d610281c89c9f06141068dd11ce9371e23f84891b8d181e3038e4e9ef30bac7bc8f869ab308bc1668d5882e735c46b581731add42a60f3908d02a53dee04782e5059a3dea84dd029003a3bba7bfc23d060209fa64ecccd193a14bc67242d985b2101c00780151efd415e6eb8e2d0c15170e245847f0b8540e6226857ca03f166c2bc4fc986120a127ddc71f081e18ca7b7c165035d3c5623c84ae9c9f017412f4dad8d062b6e72786e50dc6409256cd17b0a552b0624b84509203240450a852f1421241e5d18bb50a62287a480c5350a662e62458c27906c513c62788aa11ede2a844588add06e2) (ReplayFast.packedGroup 6 0xc441938d70a51f034c066827b05360d640b383cb1ad54a363118d810c4e35dc244928d1a2a036413f823524514a366bb860d03c60d0494651ab81b246aa8b3cd1503c608d46b5803d251e459c6b981fd040e080c6b48d65021e03ac03a8f8b02a9459e68a8235251e08f46b792911ad207e48b38d66a52308f46b78d15046a4a3c6b5803d01d601d43b987df24273b54909528f9ad60a64909d2131ae14a360ac879d10321012945c0d9251605843118284a517031c06c8fad003e46aa944c1fb032235a24c9c9930b2a4a1e4238814a50b35f46d8818f03f635a2941c18d1ad207ec940c17d1ac949fe6b281fb031a35a2939c48908fe106c6bb440d8ed61e4c06042758d1e0d0406380d904fe3dfc14282351ade35ac04782f124e6103413a8d14a4e70d246b95213818e3af26a7c1e305ee12247408d4f011e003c6b784070c1a38da7dec7fd1acd140e1068ed9077110360fe820b1ad2484c6bf427584ea0c1c015801f002e3eb42818d77084610347de4503803e09d400b8d691f5a08f46b78d8105e2023c2448625086a3d8c6bd850301e635fc0f59272a3a319cc8e8527d85e236041728d710c463a0a07bcf87085e35d41b083591bae1c0c00b8d6906b635cc935834101e603dc00b8d6901e60d841ac8dd70e06048c1ad8d730682040415282fb1c6e0a046b7801f084a49b47d68d7702c201a492b40f78c1a189c3118d771b0201a423d83bd05ee101c40a8fdd10023f7c1ce808d0e76359c07b8d7ea4f338b4914c29b1ad548060828796a37303bc8dc509b85120aa415382a30c4634546b88d6b007a3ad46bb92450ed63fe4731909aa3730634900509b9ae20c24361865d24513ad601e86230942105c75a8d750cba49143b58ff9100e35546b78ed31af2117423c83bf088140a61538d709d6b0c248844d4b802e35a407983fb086e10bc6be8d7523723b3c75a86c90d9a352c6b84ecf88f620ac7ee83449357188c8ac42af8782101a137c77f1af108b615283b8834b0d246b240ff884635da00bc0ff084a35dc0d280171b0235cc1168d7105623af2116d0f904de35b411682af08f63e1a157c42f1aea09bc6b690f9068a26ac40b8d651f06426a116c2af1ad610d421783471d9e35ec6ba87c508f60ef40224017a4f240a415882af1ada35ac11680171ae20b9c76787c5103206946c0830b18860d1493dc42f1ae949e60d28d810616310c8148d6d085e35d41a288171f060ed46b882e71356359484dd09b03360d046e08ecf1ad540a6212826f1aed106e20d8d7a827b1efc6b54049884635f200bcd6b068235b4033834b1aca04f48148d67021a10bc2128435011a35d46bb8d7b009211ec1de8045002d49de1c181c6a4eb07cc032834f11fe3f7c7e18ff5002209c247fc00b001a23fa937c3070fb635b207ad26f01ea023c17192738c1a103c6bb806920bd49c617182fb05fa35b46b98231069e09c47c78112a4df3604244840f1aed49ae0f381e9051f35941ad8d72845f08bc176828f04d9486e0848d7b08f611f49328d769d07040468a803d020a35a40848d7b01c203240f3817724d635b4741926d05020a1c144834100ea46c67c5921a9d0703840808d15020a35a49358d6d02ee079c01e80c9236235dc7418281050e0a241a080750ed61e4c0ac51b1820a35a40808d15021235ec07081829d0703840808d15021235ec0828d6924d635b411f824102ee14146be91b10b821dc43db8e82a4db11ec23e8d770a2635fa935c1e705da3962934c16f02ee05b46b24f3785ca0b348d14de383ea07c40f58d651ace35a409e8e631a292016183802f024a20143818fcf0e3e0a1a402c10d005e053c04a830700de18a4140828705120d0493481570f3a3c9c40c877124d635dc4028d571bc619a479b526b8406025424e80df084a038491652699aca06040be8d7d086e34523d1c80f0f261e8c1a0835b1aca05f40ac47a38f461e346bb92678c1a1012932c51b1afd40b623e902ca4c739646b652618cba0b1a92fc0991af210d46bd925d884a1dfc6bb525b80d6040406f523f86820d6c91f8d64a4b31824856525783d2023c177878710023d0c92ac1c91acd494e33682c6a4a3023c1778fdea49f19740b9524d883a35ea925c41d1aed356e04181b087970f2c6ad524980de468403a8d6b006e08d401f8035079635d2918c1930a1635f290ec35b1ad91dfe2178db501e611e421b8d7d0efe20ac8dbcfdd12d143e617182e505ce0bac6b78d6d1b0208f415491aa9cc735c407a8299007a01e43b5880f1cc635b491990f89cc735c407a8299007a01e43b987df0ed6203c731860d1dde43e66c084991e6f25a46bc4eef9ae20a6407a82eb20b61b3471b83171d0b0b346b74e63a0d235e424c92411b01072e01e81ca9887121c9188d7e935709bc6b68437085e35f46ba82e703020a441a584351af6262c40a88171e4e3e0c0ab801104d509be0d28d8101fe01ac1fd83090c460aa41408285086e007c01583331f5a3bbc2918d570f65069634792491aca398c6b88c4302de09bc6b682a90d1e49246b28e631ae2310c0b7826f1ada069424480ff00d610bc6ba8345102a3f74793882b13560d041a48d7303fa0c1c8d9910b075d26ae035815702b2043c0f181f303ea02546b98d7f060e25d406f8d7b092e48744d5426f85d6122491d860f0696)))) (q (q (ReplayFast.packedGroup 6 0x1260fc8d77009203dc6b6817f1af6004423e8d7f041635cc1048d65069e07fc6b48205021e03bc2e0817b215100460bf8d7b01de03dc6b681e31a06059c0798d69017200446b982070406082c6b2810f1afe16fc0bc80ab1afa35740aa82f50f3a20b441c884b1dda12b429c8dd50d0a214c3839132815702ac68a81f901fd00460bf8d7b01de059c0558d15017203cc6b481f91aee03dc6b6806703c60bcc3c387b7002235941048d7f0b7e086c21192891af9004607b8d6d00ce05fc6bd80ef0172078c1798fdf1fea07e46bb834f04e200442118fbf040305ec6be40b982fe35ec07780f71ada023405c8d670402080c6b292751ae502ae0798d6902fe35ec07780f71ada189404680010016359c10082031aca35cc0bb8edd01551b7682c876b0f264372312c0f31ad205fc6bd80ef03f235dc07b8d6d0c4a360431084171aea1b7417982ed05ce35cc6b78d7104163cec8df8d7f208a11742df8d0e8dbb05fc6bd80ef02ce03dc6b681e3102518960bf8d7b01de07e46bb80f71ada019c0f1928305ea3f7c7f88269a08a36a2079c17f1af603bc07b8d6d03c6005c0fd81fd1a2a35947ed8d7281df03bc07986dc82cf07e46bb816704cb109468a41678c4a03dc6b682f304d209946b98f3b1d56059a312c1f91aee18944c58da9882e35d24c5d28501ee35b403381e3007e411476a876b04ce1e4c40d808d0016359c0a982011ac918960fc84211aed165614a8e5683f303dc6b681f91aca081c6b982f303c608046b3808d02fe35ec0fd8d6901e608246bf8067205a1b2423d8787108e3f7c7ee85bf01b603642ca84051c061cdc30686c51b0107e60bf8d7b03f235a423d80f303063454312924683f305fc6bd847b01ee07e46b6462582fe35ec23d80f71ada18946b481f9802e07e40fe8d151ace35cc07788a48c4b05fc6bd81e301e617040bd908d02f603dc6b692190c4a262a0bfc17f086a34520bfc17f1ae6082c6bf8f3b040e3594101810f03fa35a407584271aea00fc76e8e9682ff03dc6b681e305e605fc6b28201041207ec6b38d7f1ad202340758da91f7a1ec47594fbd81ee35b403381e31036121c9254eb3843616f42188d7c9b5349fc0bfd28301ee35b41a782f303c636a40bf8d6901d639626d4c0f71ada1e6c7c1829501ee35b41a781e301b236a475980ed1ad6039c6b84f3b83fa081c6b481771ac93b5694280f71ada019c0f18fb9011a359c100820320ee35ca4c5c34f1ae509d69298d7881ef09d407b8d69002e07ec9408d1481ef09d407b820d1316345415281791aca081c1dc498b831a09d607b82752051212607880ed0dbb35a400b8d148d430aa468a42758d4209d43c980f70c4a35cc1518d1502c635aa312c1e3040e080c3128d6484eb1dac13a8d150d430aa407b427581ee0a9c1518d711ad603b48d0417f83f607e46b28f3b1acd059e0fe8207040635a47de8d6482c703b417491a3059a489a07bc0f7018e05fc103820903f635cc6bf8d6902ce34540b181611f5a007c94791ab12b6360439d8a0882cf05fc0fd8d69031a059c0bf81fb1ad203ac03182091afe081c6b980f703c6031c06c80750ee63fc43ef827504fe3dfc11a8d6f1ad63b549288d71091611f41938d810dba35ea13ac16b02fd059e0bf80d901a6033401e803f1ad635d411a828104fe1c841ac8167079505fe07b8d6510923604350827502fd1a866b280171ad24a340b183410d4235920cfc627050105fe6b280f703c63454941898b01d6067c6be817f1d573c9c3b890589c5f38cc6b54849909246aa6e1c17d1a2921266b280c7003e370c42481629b87359468a8dc31a2a35941068177033e06a48b34dc382fa262a6a7c47d1351262e6b481fd1ae607fc6bf81f91ace03644c5827f23560d046c08f3b0f36200c820498b9ad207f46b981f91ace03dc11e8d6f0706087c4fa419f9a2a03dc0758177033e36048d58235047a35ac6b7803d00ea1dac3b987930fbe262c9098d729317078c1018625821e05520cfcd1502ee03ac07b81e324e609d40cf8001000600f47df8d6b05d60bc46b88dc31add067e0bb80f704ea03ac0f1819f00ea002c717419fa506018c07b81e301d609d47f08fb91ace0bdc1018d7282c7031c06c827f003e3eb40b180171d5503de0f180c701b20a244c58d65040e08240fd8d731afe35a46a7862501ee0a1413f801f1f5a067c6be928b0b7a3604245873b085e189c6ba89931aed03de1448d4f0c4a262c6b280c702c23eb40278d6b052e03dc6b84d4f931635940fd8d691a9e3454947c191248d353e93f898b8512353c4c58d1502fa18926a7c289018e036413f801f1a9e05bc7d692831a29353e1448625084a0a2406c82850c4635dc14486251efe35bc04781e31b02122417880171ad210d46bd80f32421262e4c5860d002e35a414486230c4e36046bb8d4f251b05ec9234d4f885e35d41a080171ad23e1c24483bd01e6353c2038d73102a080c1058f27021e257c6bf498b8512031c06c8281050a007c424c3411f5a05bc350c0171ad210bc21284351aea35dc6bd92191e52262a312c0d91a2a189471292288c4b345403181e3018e036430686230c4e18946c08d7709124a346b28207040208240fd8d731ace35fc6b482f70e7602340758195205e40446ba8fe510921a84364928f04fe3dfc1158d6f057a) (ReplayFast.packedGroup 6 0x35e4422c8452445130e28d8d7708f635ec26184811af1130e71584c31b06147438147c18f0a212c08f8d6703de072c6b68067011a02d43c38dff1afe1f0423d87dd8a3635da3e0c12102461e1408f8d6703de023405a81cb1ada019c42587870052008c008847701be37fc6bf87dd0f8200bc6bd909d020635c468a829306321b249268d77090235e4715860d1d0e3a069298d6e9c571b0c36286690e8a1c0a6ffc47d090e379e9268d769097008c014801101c203bc06f84931af51e1608f8d67039635b401180290022360442580e101de037c6bd848f092212346bb8d7f1af2158c3c24dd58cba0b1c6b747859c224a1c3c2484b9b02047c6b381ef039635b4033808d016a1a8480887871fbe3e0c4238fdd109635dc3078407002a420a425c11f1ace07bc01180290022146c2878d7f1afa1cec3c28dd50abe158c6bd8d7920de14a2138cf1704e11a86090811f091612246bf8f391aed18c680888031e8518ae1548d150a470a9c82d41cb82d2048c090802f050e072c6bb82a58c5618c438141cb8246048401782871abe360413f811f1ace02d41fd82a505523454350852303e235fc24b84911af235ec0e5905a8d4303b48144629a4c2110a291cd5f055234546c0848905121834046875a854b00bc13f86a10052008c00880df01c2048c090802f050e357c6c0848904fe0a24306811f1ace023405a82a50eb50d861518d6a854b00a4011801101be07c40f28d7f1ad236746e4905a816b0b8c1528d81005e212c05a8623050d02d61528d8110960cd405a86291f9d02d61a0884b017602d4171810d005e0a0414482a71ae20ba46b9835b1aca1a840be8522854b0a9442582e3005e1a3c1758d7106c20684158c2a70501072e6bb828704fe3b643068289056235ac0e58d1486c30bac6b8884b05c600bc1b082a704fd36360178d8d0cd2373a1b0c2a505e235bc3378dce854b212c1528d8105e21fec6b742a590960b8c086802f1bce127424f84991aee35fc6bc8dff050e0d041528d6512be3ca44b442a5805e212c1718dff050e048c1b0835b1ae6466c1524dff9bce1aec30684991af2127c6bf849d1aee212c171810d005e00441638d6f05de35cc1d78e2b0682068c6b24de790960b8c0118029005e004406f82c71ade0b946b8862306471b0c19182809abf18a48bf484b9ada0bcc6b982ed0fae35ba422c4990cd237fa2c9c5bb08fa03bc416884b095a115c29484170abe35d428285928c4b34542dd847d01de105c6ba90450a0a1dac3ba8845105a164c7ab855f08ae14a22c8ced31add141603885bb01de07c40f581f71ace35a46b98095032641143ba882d0c4a12546e68d71081e125401f85bb08fa03bc82290610ed61dd436486cd108a20b46c08f57212e115c39b85290abe1642120c0630b7611f4077881b104e3d5c31284570a52157c88c423f8a2635fc11f82410a0a35f42dd8d81047a35bc178808f08fe03bc20b84251aea345403188291abe137c7b1851f1aca36c40fa8f77208920a623f84a11af21174312865f077e20a26a3c06500ce48746b24d0f88fe12242428d7b1aee35e404c889a880335a40708d7102ee079c1a08011053a1004291ceab02a5100608681c9021d0a961778d6e802707cc7f8806501de49446b7876b101e002c009881b05e60ba46b68d71054a3454291860d0c5e10046bb42a5854a188c71b4d0383e605dc4c591b1132703bc824498b83e601940778001000e000c01e81531ad61e747e28e2d103218342008d770c5e3604464c47f05ee3f7a41cc067011e03bc14a83471e823fd46f392511afe07cc6b28813a46241623b2cd6f1ae61dac7d782951219039e17c80e68d330a4c4644523854e38da0e8c5bf03d635dc23d81d113263b3c34a8eec83a316fc0f585811aee0ef423d80ef0022101c40a8fdd108e20ac77684371326164c34c855f0eca359c0e8852280bf35d46bb83bd08f601a404c80ef0022125c4098d81107235a402f806b0202496c83e908505fa35b46b78d730c1e07a46a3925080bf026424b88131b0220e46b48d771aea004468a898b0c1a183c6b68e2d05f641f46eb82a71ad6017c71b8ee5050235bc0178e8323a20f4c6b2498b88f603bc0c68194907335dc23d80ef0022005c0828d1520fa35b430782f50b29204e24b8d771aea128400882ff24b6345421c86db102635a4082920120fa03dc6b28ed11ad9204e36d8011092e0bfc92d8d1508f603bc41c860d1026065241cc47b00d203bc76987bb1ade35cc04781e905de3f7c7f89045102705dc2858d648c4b03bc2508d7908ba11e4256453985fe400a103c0eb031e41220bfc48900d20bc4047817f03ee07e60b38d7282ff03bc244806905e2023c40d876b02fe07e43078d6d1c5a35ac01e927900f107e604782f1091201a4077905e82ff01a4077878b1032499a0b3c0ef076a35a40f58f9b237103de07b8d6d01ff0bec153832681ef03dc68a860d08f603bc03480110c1e360424f82ff0d861eec32e8d7301fe421406f8d6f012a08c40258d6681ff0bcc0368d6503e6396207bc011002e35a492f877f1af2125c83e925b1ada0bfc3078d8081e73a041ff40499f06365a008c17f1af603bc0fc8d7701ee35b4008847d1afe0824105820503fe35946b98d671ad20d3c0248d1502ee1ff405ccf270ee209a2055d0451ae9)) (q (ReplayFast.packedGroup 6 0x44e014802f0022044c17d907d1136343c0918d7a8157109468a81a51e4e1dc43cd8f83016a08540558d71016e044a055c04b0842105c6d880aa800b001403c421585261a64002c00504d506960258d65034a07d40f38d7f1ad2005c68a804b1aca04342848db102ad06960258d65021a054c0d28dc2840310846d841a5802e108c1008d688227012c6b28065016a04340d282fd05f235cc6b781f3011e044c1a88fde83973e3c6cb41a58096359405a810d004600a400880df24b603840828d151ad205dc0f381531f7e059e79380011175048e23c8d811af218bc6c68322823f012c0d241139f8a056a076c2870682044a033c7a710060852025c0b5021a00c408f81210246359c046804b01da059c6c082ff06160c141848d711ae635bc6b688490706019c0e58d770a3635fc4228d791b42120c7d441cb8096059c6c082ff1ae20c246b68291061635cc1828d6f121a012c0b38d81061235b4033811f1ace0c2c6b983051ade0e0c11882ff1ae2212407680dd011a02d408680310f7a3fd47f28fab1fbe0b0c0e384810cba072a0b3c2a50f7a012c0b38d7105f635b417e8d7305f235bc1af8d77068e228a1afc04b02ce35c417d8d6d00ce03b408f8d67011a02d415286a1205e0d46077924c854b047c6b3804b02ce35c417e8d7305f235bc1c182fb1ada08c407680dd016a04340188fe51f560b0c0e3865d0cbe072e2af84551af1059e0918121005e059c6b683511aee072c15281690505072e0b38d6d0396345414e811f1ace012c1838d73060235bc1c188491ab20d821a8c10d023e359c02581671ada0c1c6b983011ade0e0c0768849011a02d40e58d1500c612243c38fb7038e157c400829d061a0e6c7bc87370e7635ec1dc8f0b1afd072e02581671ada0c1c00b90d882cf059c149923b03de34520b3c84902ce35fc24581cb1a2a48e40f7c4251aed072e0768067023e359c04680b51fbe3f748088f83039635dc3079234839703b408f8d67011a02d44d4803f1b51059e0b3847f0912379a0b3c067109203b4025811f1ace023405a90111f06059c6b980ed023e359c046851b1aee183c7504167860635bc1188e410fb903b602580dd0192047c6b380b5004600a405981f103ca07bc6bf8d691ae6355c00b8dcd060e360468a8d711ada0a4c28d8df31aed012e08f8d67009635dc07681f124c903b60258d77023e359c0468121016a143c79c8417083a10946be8d7f1aea35ec1208d148097012c6c081670052008c00880ed01be03840e58d6d023e359c05a860f09120d446b481e505b10d460708219802e37cc68a404b8022012c6b9821902d20eba10cc0290046004407680df01c2012c6b981cb1ada019c08f8d67011a048c09080b500621cdc3a387490e0635fc0f8835f1af2120c2b18787108e165a0b3c1cb1ada059c6bb84250579059e014801101da072c6b681671b0248ec6b8925b0579059e018811f0242048c07680290046004406f81cb1ada186426180e1009635cc0338d67011a02d410c870306a21d246bf81f10f0e1e2c423882102ce35e41afc6691d2d0d4636286db052235c210cc74706be0eba0b3c1f10782158c221865d22d21cdc2cb40ed839635b4033811f1ace023405a847701da059c10c83bf1aee0d446b7839905790efe10c81cb1ada03b40b38d6f08ee019c08f8d67011a02d424d8495093a35fc6bc8d8103e2158c3c58821115648f415ec2951a2908660e58d6d01da059c6b7847700ce047c6b3808d016a08646bb849b092a12746bf8d791b0207c42b1865f0f16208415e4219839635b407681671ade11dc033811f1ace023405a821906a3360424f84991afe35e40f891b71fbd08661188477023e359c05a8e410c1e1f14744881903e20d446bf83c1092e35e2076c04b1ae6086468a80ed01d635c41a6c3b51ad108660778f8682cf11dc0e58d6d023e359c05a816703e207946bf8d69093e126c00b8d811aee3454307859482cf11dc0258d73039635b4033811f1ace023405a90111fbe1e2c7c18fdd104208646c0834d092a125c2468d771afe35ec3078351002a0ef47208d75247635c421781671a290d4623b8406869b047c6b3808d016a11dc0e58d6d00ce1e2c4108219005e0b1c6bc8d8108ee023405a80670f1620847ef8fdd0cba0af42b18d7f093638246bb42bd88ee110c1e083bf1b5235da10cc477005e127424f84991aee35fc6bc8563078218a2025c1cb1ada019c08f8d67011a02d4086802f03de1e1442587c11f6e012c23b849d093e12643c58d771afe35e441085631b420f041c18dd50885012e3c281230242186401480230022037c3e08fb70f0a212c08f8d6703de072c6b6812302420434018802f09863aac0258d791c560b1c78c8d6f0abe49da025c0310f0a3aac425811f1ace023405a81ef039635b40338121024600a4011801101be130c80890350f8220047db810d005e360c16386c71ade1cdc3a282310706086415e87030096071c1a8834d0bb61a042b24d8380ce197428e87030cd6360a755c7851096047c6b3808d016a07bc0e58d6d00ce00c409081230052008c00880df09861e2c41087c11f6e04340178d7f1d5635e42b18da1070635bc163866b0cba1c0c22183c10a3e35da755cd671c563a5e2bc84549c57019c32e866d1b0745246b744c3898635fc24384831aee) (q (ReplayFast.packedGroup 6 0x15d46bc855f025235b40558d770096359405a860f24ea388c6b9865f060635ba0abc0dd017235fc0258d65021a02cc07788491af635c40b382ff05f2056c6c08d6f0f2a20740bc412982520c046b7808f016a0bec6b88849009635941838d7303e604340ab82711ad105e60338d67015635dc2af8575114e35e20abc0171a2a04a417d8d711092012c6b283071ae607cc1808d6f011e032405c8d7f016a04346ae816f218e36c2094c0b91afe019c6b38127024a012c6b280b5021a00bc08f81291b02357c132828706823f0c0f988051ae504a609480b91afe047c0558d7700963594086802f02f234540d1860d080a205440c8f270eea09a413f834102fa055a134c04b1aca0a240e5c17d20b1068e0bc8d15015635dc0178523050105e60338d67024e00c400e8023005200bc154827f050218748b24129817235fc08f804b1aca008c01480111af607042488d6901be079c0818d1502ee02ac6bb80b500ed047e01180290022038407780df092235ea05cc02f017235b408f830702520d0413f8179109240a20bcc0671ace160408f8129068200bc05c8d6d060e0a1c09381251abe068c6b7808f1b02183413f804b1aca07d40558d7700ca02d408680231aba1e2c31588191af622846bc8179135e35a20d1c97d06d504a605c8d6d023e0c1c0258d6503ea02ac6bb80671ace049c09280b5021a00bc4af879d103204a47e1808f0122003c6b78d79080e18343fd82870cde0d743814129805e21240d181cb1ae1047e05c8d6d005e35cc08f8129109235c417d81a30397183415841299ae602ac6bb810d0096359408f895f0f3a20647e280b91ada07d40338d67024a019405a802f1f8649440078d6f080e0c0430687ff050d02e613480b91ae202ac6bb81291b02183c0e5804b1aca07d405a810d034623fc7e141cb8096359408682f905fa35bc6b9834f0396257a094c0b91ae2012c6b281f5016a043417f884b04ca3f0c094834f04eb371c6b44265805e023c04882751add04a605c8d7105fe212c0258d6503ea02d408682708173012c6b281f5016a043442480b91a2a005c6b481291b020994138c1791ab90996017808f012235bc6bc81c78cda3792094c849009635940fa80ab1aee02d4307923b05b102e6424804b1aca02d40fa8e5880cf019c1328d81025235b40258d6503da02d4014801105fe212c05c925b1cb2345205cc2651b02012c6b281ed011a02ac6bb8065016a11dc24c878b1af220641644067809635940948d6d069635c403381291ada02ac6bb804b1aca008c0148011017235cc0e3847708f6310c06f8d9d1a2a225c6b441c79ae2212402583511ac902e60338849025235b40258d65114a02ac6bb804b1aca008c014801108ee11ec06f8d7b0206367468a8e8f1ad1019e42482651b0204a46b6804b03661bec6b281ed015635dc08680310022037418583051ae635bc1a7838300ce02e40e38487090211ec2af8d7f1af235ec22a86b92002138c2e54265825235b40258d6503da02ac6bb80b50c1e12241af83611ae2212491c82711a2a0d3c1328d7286c30d7c0558d77025235b4307804b1aca0be49388d6e86bf02ac6bb81291ada183c0258d6506be0d2c0d1435f809635940948d6d069609c60558d770912012c6b281ed016a0234032878b103240447c181291ada183c13841a3815635dc0258d65021a008c014801101c203bc06f8d7b092212346bf81a31af104a6017812906be21246b882fb05610d7e094835f009635941b08301060e35bc6b9834901710d86046804b1aca07b405a812906be0434017828706823f0a1afc0ab1aee012c6b28023005200bc00884770912121c23d8d811afe35ec1849191213a0a1c06f810308023452094c1b3009600bc1af830706c209fc19a84e302510d861cc8d7106be0c1c1b0804b1aca07b404680ab1aee019405a86231b020aa424482a31a2a206c6b5876b02fa46821ccc02f07320a9c77c4399811a012c6b281ed016a0d7c183836100ca02ac6bb83991af611ec3c38f27247e0d321ccc35f060e0d84046804b1aca02d401180290022042406f84771a4a10d41da8d3086c318340558d77009635940868023005200bc00880e101de212406f8d7b1ae2124424682a71df235fc6bc834103450d7e02581b30df600bc1af88491ae20a9c77c833506cd0d7e0258d651ae6188c6c0811f015635dc244835183da02d4046810d1f8502e60258d65011a07b405a80650c6102ae05c80ab0c4e35b2152c48f1af509a6025834b1ac9099617e83031ae235bc42482931d1102ae0258d65069602aa0d2c2951ad9059e0258d65004600a40088166817302e492641679b7204246b9907d069e35b205cc1a5009635940118029094203bc0b38d7f0a12109468a8db1017202f40f381f303da35a46b98d671b9a35c420b8d75208a1dd44168201095e115c6cc845c84031b2436687bb1b01055601f80ef1c7a12bc6bc84571b3102e60b38d7f0a12012c2128d151b6203bc6b2810d017205520b3c0ef009635940fa847d04ca012c6b280b5021a08040aa81671ab908060259280834b02ac1a0804b1aca00bc06e8287069635b2055c04b1aca02d408680ab08ee126c24a848f1afe35e46bd81f5012203bc7e14113884235f2055c04b034a3c9c3b884251a2a02ac6b681131ae20804091c84904d1) (ReplayFast.packedGroup 6 0x205c40c8f830eea4164002816f023d048e1868d81093235e424f8d7f0782024403480ef08ee08d411e8d6b1ade0b9409181559fbe3f741ff41239bc603b60fa81f7051d02de05b849d054e08fc0cf40b78292004405b40eb8022126c07582fb029202da075c42100c635c428d85131aca36c4091876b0eea3fc43c9882d01d60a240ad828701da0d046b38159017a07cc6b9820102aa36a20adc0ef060e0c041848d731ade36040f9808f119103ae141828106820c1c0ac81f31ae5019e0c6926b01d60d0403180490022056c6b882fb24ae343c0338d811af6059c7c4847b08fa35f46bb85091afd059e14d8d6b0c4638b2033c109002211dc033907c82b70c3487341579c4a35aa0a4c1051ad206340a482a71dc905460398d7e829338b46b5803d020a35a40848d7b00c60384064926b053601d41538ff1050238dc9368d6f24a23a0c147413d9e6e35ba094d26b0435049e01e80e1040e01e46b48299020a35c2092c29305ce212402480111fe23fd482c821502de36c408fc34102d9043e6ba803f0526080471e8d79021b1dd4416852d05260b9c42484171aea164c6bf851b1aca040c6b982011eea02f40f681551acd040e6b281f320ed04062f5860a817300f417588491be601e46b6876b00de3fe400882eb1aaa37cc6b789711ad902961848623131d01ee03d8d7110921b642498011086a107421884271a2a35dc6be8d75053a064c82c83bd02021dac7fc880f1f5e029408381031ada04346b78f3f017202f41a2410d820e124c0588d650f2e019c1ff4103802201bc31189711c4a1b0c6b78d6b0cba3552052c4351a2a01ec36c8493021a35b408180a4821b10c421a81b11ad201ec6b88d15053a21246be819320b21dac7d78101009200440868d6502da0d047a08d6f05ce06344248341033204f2086c34b112d040e6b8829d1ad2063406488490c4638943618d6b0cba05cc3c6840102c60a3a080c84906160c141848d731ade35b41a382911e823ebc3b584351a2a064c82c40b980d601b49178d14814b35c4424801100de0c24311898f12e20a8c3618289249d01ee05286211aee188c6b684351a2a183421884271afa35d401f83bd0022064c14a8ed100f635943b5806d101e01940338406814b10c405240b7854e263a052c4930db23c3c052806b00da01bc68a8d65035a36c476f8d6c814b124c36c8f0f1e26052432e8109002201948428095240e35bc6b3865b086a0a9c68a8d6d014a35cc3a4895b001102ce17d827f06b635940be80b31aee0a0430680110c463604687819501d60d32059c2fb033d02ae7fc868f00220c1c0598d6f0cbe02ac6bb86271c6635ac6aa8d71054e0a04015823f113635ea059c485016e35c415380b31c6d02de0488049109202cc3c6835b1a8e359440d81ed016b1d5c6b340b3901e183431382af1aed02ae18383c1101e3fe4242865f015635546b580b31c4902ae24288070782229c2af880f1ae202ac059c60d080d02ae1538793009200447728f6b076a359c91f8d6880cb042429c404b9a2a02dc05e80bf00ca019c008804b05fe4272033c0991af21204925406580de498a025cd691a2a35c402584770022037c0328d6d00ce100468a8177016e02fc2818d6b0c46468c3c68e8480cf35a468a80651ada11dc008804b01be1d2403380ab1d3e35e42408d770c5e132484b40ab80221d240258177016e01240878899075e3c9c1aa835d0ee20a74924406780223bda032c0b7017a02fc72c404b86120c2c6b68e8f1ae5012601880ab1aee019c6b38125024e012423b8489090e120423d8d811afe35e46bd857508aa114433487030e8a12e474f404980ce359c0258d65016a04340118029002202e46bf804901663604132849f01be01946bd8d9d2162040c6b48d711a2a05dc74c4065809202e46bf80b31b02099408f804b1aca02d408680651ad2079c1384065820201240598d8104ca02e46bf811f025235b40558d770096359403280b5004600a400b918f1a2a35c48648157102e20647c18775042a054482c4157815635dc0598d81017235fc08080171a2a012c6b280b500ca012408f8265219225a44b18d78820302cc6c081291ada02e46bf8023005204046b48017231e34541498d70820301240598d8104ca02e46bf811f015635dc0258d65016a04340f381831aba4a3468a40b3817235fc024811f00ce359c0558d770096359405a810d003a008c0148011016635c48588d7b02ae0a240ad8d6903ce060c68a925b0202125c7d68d7902de02446ae415b809202e46bf80b31ae2012c6b281291ada047c05a80ab1aee183c93a8dc682af012405c8d7f015635dc0948d6d0c1e047c0258d65016a0b640f382191ad102ce0558d77025235b430780b91afe012408f804b1aca02d4011802924760b640f38d69002e070468a92331af501260948d6d015635dc0258d65016a055c02481791b02183c93a8d7305fa0c0c6b88d6f247649bc7438d7b0f8a2064708861f1af211ac6ba404981ba04a46b680b91afe02ac6bb804b1aca043405980ef109235ec6b8816705fe0be40ad8d811ade1e6c307804882f304a46b6804b1aca02d4086830b060a35cc6b781f3069e424a0abc1291ada02e46bf80671ace012c6b280b5021a15d46bc809102ae05e46c0830b1ae607cc839417982ae019c6b380b91afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffa055c03d05320b34160405f80de02940078d150022017c6bd8fcb1af202c46bb829d015502c602f924c8157017c6bd806f014a003c68a8011015635fc248897101be35bc03d8d810cbe02e46b582a31c4a366c49240ab8902024402f8d7b014a21240078d1500f6360417580ab0eb626a4306803d02ad02ae0078d150092004407681f703ea35cc6b280ab02da1dac7f7405f814a0c340078d15016235dc02f860d0c46360482d80b7053a003c68a9245006e00fc01e81551ae902de3b5880f2481017e0588d77014a0c340078d15002238946b5803d053249143b987df1dde017c1408123131d017e0588d77014a0c347128d6b001e345414c803d248a1dcc3ef8eef1b02212484d86c900be02dc6b7405f85ca017a05bc06f014a0c340078d150022398c4b840b1814a21240078d150c4e38cc0758d6b1afe00f414c847d016236043668173022502c6052800f1a2a38cc6b582990c4e004424e8eb50cae263a052c00f1a2a35c405280e71af602c46b682fb0c4e02da058c00f1a2a0a540738d7b1ae2029403880b1001e345400880ef1ad603fc6b78e871f5e1dac0ac80f51af2026406f82ff05fa36046b9847f107103d60778d6b01fe35bc6b880b11d0e3ebc3b5815901ea039c6bd80a500e2003c68a8011087611e441c8d7305fa037c491861b0c4219e46c0865f12490566176808f01ce35ec6b880a5001e34540318477093620e40fc8d7e81ff03d40738d7b1ae20294038800f1a2a004484281591d5e12543648d751af200fc71e40ef81ce35ec6b880a500e202c40078d15002203ba07ac0e71af635c405280710162003c68a801105120ab41538d6b1ada03be077876b1f5e08bc7248d6f1b02127484240ef801e345401e924481cf35c420e80a59aee029403d8d8101de35b42138d75077a039a077c0a500f6360407a800f002201bc15382fb131e46cc83e90851b36025404c8d6f1ace35e432f897b070635cc1ad83b5034e34c447340e781ee12244b58715046235ac0738d6e814b03d46bb80b1002235ec07f8d79014a35bc04b908520fa35b40368d65001e345483488190eea03bc0ad8f7105e635cc1da8e6f0379056e0f381f304e902966bb80b1001e34546bd80ff1af241a440b8f83014a056c6b640a5856a35dc058800f1a2a35ec07f8d7920d2204440e80f500220a9c6eb80a520fa19e46c0809505e2197c4538d671ee206fc4bd415b852a3a1a07fcd7b01ea004404c907d1ada35dc05880ff1b020bfc06f80251d0211ec0078d1501de0bb42ca415985f20c9a07fc00f1a2a0bd414a800f1a2a03bc6f940f7801e0af207ac0b11aee03d406e800f1a2a03dc193829b052a35ac6b682590c6a38b207bc0b11aee03d475e84771aee003c68a80b101ee35ec0778761038a36047208d6d01fe35e424b8d7f02fe489a07fc4771aee02c40078d1501ee35ec07781c50ec236047208d6d01ea41a47ee881901fe20ac3ba86c9248a12bc01b803d1b6a055692c8d6a81ef02c407a80dd207d03d60078d1505120ab41538d6b1ada00f407a8d811c921f147d788190ed649146bd848d1c2235e207ac00f1a2a00f403d81c31af502c605880f71aed02c692680f51ada02c424e8d8105ea05e2058c071001e34540ac82ad1ad600f407a8d6d051200448428d6f011e0bb4922876b1f5e02c46b2851b02b635fa07bc0f51ada05640aa8d7b0642003c68a82ad1ad600f414480f7248a35fc3b587711f5e1edc73091b904e905ee9348d6882e716ec0db924482b303d46b6801102e61b6c36f831d1b0235ec17a860f1aee01c421084171afa35d40bc908501be35bc0ac809910520ed42e08d6882f3126c24a8d7f1af202440ad417381ea35b475e83271b020bf417c860f1aee05666b78d73001e345420e8d7b08fe05620adc4171aea10846be800f1a2a141412041598eca20e20aac07b1b02183c92540f5854e0bec07a903f1af503d630682a71c6e35bc00881551b020bec4c780f51aee003c68a8dd702fe35fc07b84970cee35e432f800f1a2a38b46b582a705362bf43248fb482ab0a9c75e40f585f6003c68a80b7054903ce7b1828080d349946b24017806a0f1c1e780171ae9017e1668316802f3c546bc400f83de017c6b890f900d2359421a8d7b002e35a4077924708f6079c0bd80f3001e4842079c17b01e5017e00b8d6924be03d402f8d8081eb10d46bd80171ad2004421280f504de35da02fc42f1aea10d46bd80171ad210946bb81d10efe35fc02f8d7880d301a47c3411f9092086a034c0171ad20124008806903d607946bf8d670a3635dc3bf8e9b1af101a60348d71085e055408f8d7f0a36017a0aac0171ad249746bc411f80d235c400b8d6924be004407a8d81084a10bc6ba801703a235a207ac49905fe496a034c1ef24f610dc00b8d690efe35e423d806921f203bc6be85c1032203d410d8d6d0f6a1ee43d88291246e1f7c40d82d906323604047860d0d92164207ad0f9002e35a46be82a90efe35e41de847b00d203bc0c880f31aca03d46b582971a9636043118fc91c6e49ac7bd8d6e81e7079c07940f5809201ac04c804f046a00d41e882a9002e35a415083d31ae63b8c4ce8f7f03d2188c07a8d6e800b35dc6b682e700d203bc23b87db1b02126424f8d791afe02441e08155009200440f581f51ad2359400b8d1512d2) (ReplayFast.packedGroup 6 0x3840078d1500c63f7c7e28017000e3594002800f1a2a01240088d9d1ad21ff492a4017800e35940f9800f1a2a0d0400b8fd31ae100fe11a83ca802f00140078d15000e35941a081051a0635a200ac01510363efc3b580032091005600280071aca03840078d15011e002c6b781531d5e3c9c6ba877120890036003826306c5001e002800f1a2a001c0828d69031a005c6b6800f1a2a0a5400b8d6d001a3ebc00a83411e8235bc3918005000e04146b481091af603240078d151a5a090c115850704d635f405d8f88802f003c68a8005000e04146b4801506b635cc0338d6f029209ec6964015800e00140078d15002a35b40a4871f002d0056008804902da00140038105001e0054006880f000a001c0828d69021235ec070800f1a2a012423d8e0312d210146c08d790c1a46fc6b782ed00ee07ac0a84017802201240b6800d101e001400380c9001e34540a48ed90c1a35ac01e80171b66145c6bb921b0809005e002800f1a2a001c0a4860d021235ec0828289038600560d8850f1aed00360028007020a35a4070800f1a2a0124008876b001a35b40a4871f002a35f42838f63002e3be4934803e802f001400381091af604146b480151afa142c6bf85bf001a35b43d880e1001e34540c68128802b00140078d15000e00346b681490e3e1dac0828d6901c203140618049031e049c8228d6b1aea3b6411a8359079500363b5800f1a2a0a540028007020a35a4070800f1a2a063482c4007800e35dc28d8d7f0a1e35f40078d151ae200346b68293000a038409287b5105600546bd847d0b7612b425884171b6a1b346ba8d791b0202c4310810c802b001c6bb851b1afe143c6be8d71001e345400281071ad2063c0f585bd023d001e6b8800d1ada0b9c0078d150526001c3b5880f1f5e005c03c826d002a100a00bc0070ed6203c6b8800d1ada0b9c0078d15000a0a4c7d78049002235ec085847b07fe005413583412455001e0078d151ae200346b68293000a03840248011000e3fbc0b64007801e34546b8800d1ada0a4c00280e10682001c4098d7e800f0b9c0078d1505260014243801703d635a46ce9245042a001c02287c4802f0014070800f1a2a018c16c807900e635ea006cd71000a0384061800f1a2a018c0248011001a05b4391835b06b235cc174829d00d235dc00b876b249248c40c68d7f1ad2121c0768d9d00e743240009244802f01a46bb8d71001a0044024816d06b21c8c039860d0c3a005c38185151afd01ce796800f1a2a0044024816d053a0d6c6b982e90682001407080c900c638946b580731afa142c6bf848701da3dec6fa839d1ade35e439d92431b0101ce0078d150326058a034c00f1a2a35c40088049001a05b41ad8d73000a03242878d7d0326058c717400d800a03240b2800d1aee145c28f8f630c4e0a1a006c16502de35c400280e10192003c68a800d0ed646846b5823504fe00fe1449058801b203c0b2816f001a35fc0078d151ae2001407080c9002e1834712878d027a35aa00bc487101e1012006c0050192003c02485150a3a01cc7b18d9d050e11ec9334005800a35dc207803f1ae600340558d7b000a35dc0078d15014a005c6b68293109201a46b281f51afe14246be8db120b2105c0874069815635ec03d80051aee005c6b680a51092003c68a850f0a3635f46bf81930b7618940928d79105612b420b8db4807f00340028d7703e607dc034400d815635ec03d80051aee01c405280171ada0b9c0078d150526212400880b71ade02e46ba803f016226a43b58091001a3ebc6bc826b092a35841a38d728173001420b8d76816f01ec05280171ada0b9c0078d151092018c0478fdf001e345405280171ada0a4c0558d7b1fe202c46ba80051aee105409240b1807e4912055c005249501ee0028d77249a02c46bf80a5002e35b41738849001e3454149807b0156040c6b980051aee01c423f84791b0235e404c8d568163029400b8d6d05ce21240078d15052601ec05581031ae600146bb8071002211f424584831af636046bc830b1f9502ae0028d77015635fc23e841a815700142848d7680f700146bb851b1bfe35fa03cc60f00bd00160028d7b014a005c6b682e7001e345414988491be6017e03d8d80800b0fec05280171ada0b9c0078d15052621240089233000a11ec6c08e570c1a017c6b78097060a037c0368d65015601e404888b51af2195c76940ab83e602c46b9405f802e35b40078d15014a0a4c173847b1092395c30692331b020fec002823100be35cc18580ab016235941dd80950132359c6bc81f1078235fc3a4850b22d2049432e87cb103e0b0c0df844281630c2c00881ed1ace025474980de8157005c6b6808f08f6003c68a80a505ce0a4c424807980c6432202fc0171ada08c423d800f1a2a029400b8d6d05ce0a4c02f826b0f8a3ebc3b58699000e011202fc017068e35b200bc05f0612360405280791af61b3423f83011ade023c1838d7305c6033c0378849001e34540558d6b046a02c405b8d77002e35fc20780ea802f003c68a8063009207dc6a7881b006e209c00b40b7861a003c68a905b016e413492240b7846a01bc0078d15009200dc01f80351aea0f9485640b1801e345414e80a480f3017c052800f1a2a0a741848d811092003c68a841d084e35dc6ba8489077a00fc03c876b101e)) (q (ReplayFast.packedGroup 6 0x121c0bdc6c90ace20f442685c7041a0ee41d487bb20de3ae20bcc33107fe20447ee8fe51fbe0afc1c7838682ef099c38883310e6614bc2968883113a1cd4433876710821fe40bb85db0dde17942f38bc901621a3c73586170176129c2dd83fb07fe3b2c4088ba9103a11042b340b181d219cc1c680b082ef220c43387111e0e443c267868f240a2ea20b3c1491ea614bc3288645177a2f0c34185dd0e222e14399833102cd05d62748f0682b31a54396815882e716047f1416791123f9c274876282b3214c73588ad02b1058e2d5815b89be1e3a0acc5bb1fc50526296814915ee056438b8b651c7e0dcc508415982aa2e8a0abcf6722b105561bc8af682930c342dc86590ca219145d1890117362e7404287090bba0554483869502a216ec7f188ad029222ba0aacb9d0bba1c24341852d0e3605543478b7902260dc4399832b10c62d94783861102ca13341fd852682ab3bd40a9c37116c905462ee87090d061b4443d887d0293215c43291fc827b14c409a813d026a11b209ec6f30f4904ce26c844d1c7213fa008c5eb00260404239823700aa0042094d18d239a1ab2093c6231f91049638c85a50d761d2a091c8ad0fe220f489583888137026c1698e2705ae38c208fc0f90159044e3998852821f1a9477a410d83360d8a082c7190e9d00f615d803c8207202437485f881ff047480b40f7845a0d8a07ac2231ec103be13b83a122ad03b63318e4b070d03ae204872309ae0fc420c915b241a3d7c7b1803481cf1e247ae40e18a9642aa060c033058a0b2c18286c0817f113410b40bd8a5e0f3205dc4a90da102e633e8da6816f1a943a640b58d5206d2059c3db1d3902c615a838681571b9c37187a4814b016402781ac80f711d423883c908a901e609987a480ef00c4010814280eb2f2c5da84a9172901ce04c806f0612414a034d1e923d9019e04c84971b89018e25c847480bf292c526852f14ad012e5328377167500b634185dd0da200b42fc4049865619f4128838b05763c740eb833e808b135c8e7403f8d1a0284828403d8cf6437a01bc68f12ad005e3438734802b0aec8e04013889a19da008c0a9019203f479e82c6801f1cc48a2400d8dfe1bdc1b2400b8e5a1a5443f400782ea06040c98d22800b0c2c6e540038d7e1b1424c86768003000c1a0800d1ada001c6b28001000a002c76c8d6b24fa35bc18f8f7e8017003c005800100220012001c00f001600040028003002335c408582eb00bd000e0068d6d0002001c6b28005018a030c0078d15009205240098d73000635bc93e82f11ad6360476c8235053e18b41aa80108007004c6b9800d1ada000c0038d65001e34540058d6902ee00140708049047a1d5c6b38fe1006e00f46b5829f04ad004e00281091af600346b68003000e35940078d15001635a40bb8001017e02ec07082f71316360403a876b002639f2006c00100920bcc6b980b5000e35940028003001e34540058d6902ee038436e4003801e34540d28001001e34540018d7305d20bdc6b881671b01000e00080bf001e345400680032451002e00080bf000a003c68a81051ae20b9c1748d6d1ae6002c0068299000635aa005c001000a04146b882e91ae60b946b782eb1b020b9c6b680bf0176003c68a800b000a003c68a80071aca03840e5400b8f461daa000c0071aca0014070800f1a2a000405e800b002a3672005c001001e005c002810b0016492a00bc001017a001c6b2800501c2003c68a81091af60056931800b1aee003c68a847d08fe35fc6c0862f01d5002e0038d65000a003c23d8489090e35ec6ce8d81009635fa001c005019208d414482810e420314061800f1a2a01241aa83cb053a35d40598d708003001406280c3001e34540248001001635b40018289001a0d541ae829d053635c46b58235002300fc0598d74801b0a240038d65000a0384064800f1a2a0a147b98d6b053235c408481050c4e35ec6b481831aed000e0038d65001e34540be8003000e35940f68d67000201243ab40038002002c6b6800d000e359400280e1001e34540318fb9000600f47df8d6b0682005a006c049011a02d2005c00f1a2a001c6b2817d0002002c006876a801703dc005400d8f26001c6b2804921ba02d2005c00501c2003c9164001800e359400280e1001e34540318d7303e600046b881051ad205dc0058d6d069e066400a8d6a8017001c6b2800f1a2a00140008d71020a35a40bb800d1ae6038476c8d6b007a00447be807500161032008c00f1a2a3b646b5803d000a001c6b281051ad205dc0848d7b03e6038403182891efe35bc9288ff113250006006800f1a2a000414c8293008a35ac11a8d6c80030014070800f1a2a018c0038d651ae607cc0008fdf1fea206c3b580111ada0d3c10a4011801a003c68a8011007a35ac00bc235000a0324151827e8023001c6b28d7303e6003c68a8063000a03847ea8001801a35cc0038d65000a03140078d150092023c0488001001635bc6bc80171ad608dc4ec8d75008a00443b5879302fa0302022c0050192003c68a8289052609fc6b64011800a03840078d150092004405880751b3a05ea00bcd73001e34540038d6502fa003c68a800b000e35940f9800501c20d24022400d9ae6003400b8d6c808b054c7c591a0802f005c0468d67009200440e440178682001c6b281f3000a) (ReplayFast.packedGroup 6 0x31aa160cadf0a5e2b3a15fc5a3243d0af6207822e857310a47b742b182564622157cfd7244a04c4567404d82ca06ac7b7804d02950ab635a81a0855306ec26789b521a50a96067915b0549086e562813b187d03c60788315235e086a152c7231f024882151c4d709f10a86417841e853f08340cd429d853a04c48f3429d94ca04ec4f6429b86f629ea14ccc2b0a5e30ba149cc690cf631aa147c53318c50a0e5948683165509fe66f8531196509ee1f5801084f3137c2d58ec90e36343213acc150cfa307a138ca4f0d062952137c4df0b563b2438d874f204609b610184d084d703ec6a042698b6636aa133c3911101099609f814100690016083800481c31c7c07042418892139211fc68105b908f6384861484771a0c8de41c38aaa070a11ac09320fd08c611d8606845f15048e3422d8a7a1f42115c71b23e1087626b91c484331a2c85b42178e120fe210ac72d2241081e397911a84031a2c78e41f9874e44120fac371228507ce02c8f5880b7050c0a3805b1a2507c610f83b883df1be476d41ed897243fa0f5c3db0a5e224a0f3ce69017907961ea891a83c71c6c3a7906b0a420e9c88441d78d2a39aa0e8c5810e961a3c05d41cb8d563bd203ec5af00f9071634282b8838705041f884fc81771a1405d41bf8bb617e20dec27704f21b0a0dbc1bb220106d63438808800b124c002417782ee13e20d2c2270bb1068e34390ec833f04ec27a419b8276076a0ccc2511a8506562fd89d702ad063e0c78cf50d3633ea0c7c6930d2a33ca0c6ccf919fe1a4467e403b807615ea0c1c0a11df60b820c0c6b1034105fe090833682fb17747f18f251d1905ee33b8671060a1b1204dc09b05a6361a0bcc2ab1d8d05de2e88f0d0ba5056676584171a25055e195833e81e70d9c1b4830701e505561598153860e0a1a0a4c68f2409002e005852d154901fe1c6858120d9002e0a4852f02aa05242dc8153120e14bc03f800b02b1054e0a4852f0b72240403f852d02a63bd40ab868f0da621ec0898b7882ab1a0c5cd865102a9054e0a4852f02a505665ce864502a9055e49c893b0d921a143418ec517122e6c1f5865102ce04020a7c5ab20e105265d181490c8a18e45808bbd029e093c341888310123c8c42d8f4709da430478141498b72240403f852d02ae1a3c0a486d30ece3cbc5c241498d0605dc5de8b730ca205220abcbc3174616e40ac89071dea053c9028b7317520ca438884cf02ae19447338bbc82b32e8c03f8159178616e4480807f0a5a05dc005415997861a54386872d16e60ca40ab8651177a1a0c2ee86d310f6215c44284e90bf1055e5b9814986da2c02058c391170901fe29681490a5e3d4c2dc890101622dcc0bb830d1eaa05944a6894900fe191407780f51786037c885815880ff05247a9852f0a5a16e448080b116e605dc1868f5502ca1c8c4a6894b129214c45808313061e059c0ab8639081e03845de901509be138c2709185049e16047668ba9071a0e9485e89070b6e00d47618c7508ee01fc14e8d251a65055e2dc89010a5e2f0c0ab9157074a05660ac890682af14bc5e185b9120205644838ef5074a055a0b3c16502cd05de0b2894d12921b24342868319d22e545de83eb0ca217ac30581679eda02948ad8ebe829f1ccc5c240b1829214bc7a9816716020d042dc8901061a14b436480b1120e1c3c0bb81790d0a1a0c36786cb172a2ef41f586390bd6182c5e18ee304ce05ec7f188af11661fac43288510c2e443c2e383fb0de208341dc838d06a6053c0d78ee9086a1eec75d417b8b02056c8ae41798a5e3d4c5808177061e0c4c29685b902f22f0c38f840f02f616041f6915c82f714bc5808177178617b4207871f068205ec34786331efe19ca0bdc52f178618e45de870f061e0c4c298852d0d9216e443c873d094212a425385c100ea22b44578857107a1fac7818bc30c722ef42f6840f0e3e19744a3894d1296252437785e102f6098c14586330c021ad435983d51e7a10e45d480830996037c22081e30f0505ee5e18639177a178437886ef0cba1c3c4a3894d129625240bd840702fa2ea42658c7508821ce44108353072e1e2a0bec5ed081e1c7c26f8d27022a1134070878f0c461ad4238820905a239ca0bdc71f0e1e251c4a588111fba20747ef8441072e3f441a98ba9029e137c07041798cba1c3c580894712961b242dc860d04ce1a5432d81791fc621e445688af094212a42538075107a21941f58617221e3cf41e186ef17520ffc2b39217102105e634a82670e1e162c2c485bb0f161b4440c887d10ca185c88783c307fd05de5c28bc90d261b2467491e0816314bc7a98b01170a1ccc1988177178618e45de868311061cd442d87f901622f2414b8e7e816317b435880b082ef3d4c2978b8506621ccc58083410a5a1b24306871104ce196c0bb867b0d0a1b3c3658ce9172a17ac1f5860b1dc6058c5d4817b099e05e410e417b81d20ff433941798bce1bbc5ca81631752099c388860d061e0c4c4a3894d1296252418686b70d7205e4421886b02f6185c1ff88111fba20747ef84410b0e159a0bcc5e70bd21bbc13387110c1a0c3438d830f062625344a485b90ff205e430b886910a205f42c08ecd1f2e171a0bed197010612f414e8d5082f71ae42c1817b087625620bccb85128e25344a5894907f63b2c5d481790902))) (q (q (ReplayFast.packedGroup 6 0x137428f4523a3ca326429a8a628a3f095412980348a3b08940d8451381b2031c193450f86f62812286c7091789142e2ce85d4857f135c29d82be8417082c2db45099c6e456433945078a9647ea0b0c3a302c114165d8852f173d014602881ac808b150402243ad8e3a0eb42d3874e8a0727a452780a1142d13ee538852f14b913de1bd8a8a89eb089489b44e586f628021a4c3490d020d2a24bc4971d5913861bc8b46848b091433a44c98aa223d2261c4d91c71125e24b84d91d5215f225bcae3177e0284640437d81f615fa012c72523ea0df401289fe8963136438144af896e132406f44ad86f22d5a0b0c16106c5008e01184a7a38613ea240c4d9090106961b581a501bd128e4ad849f1de912562a18085044a3dba247c5a10009122e2cc907883071a340c14489863e0ee2243c37b14b9057619a815c890b1af435d80de8903429c802447f8d0a444a23ec72d115111ee2c0877a88f30e34076447786f22d4a237c37b14fd11b6095815688d7373c90a4003800619ca22fc3a302c222c222cc3d505e5112634980ba88870f54220c4a91235048e1c891870b0a06ec0914425931214ec151812b084905de26b8176886f14ec1514177931214ec0bb44259e22076a210c3911de61fbc44085810842434a211c5850e8110860d98eac883706ec20cc8890fde222a20ac3251ea101f638e895b00fa16c41b983c2881b04ac3f140d387aa034a203c71b0b561d3a202c2bb2221100e21d857c880309440ab43ff863e0c6c06f43fd874a3bd403283b887f337bc3a643f790aa21b48884005800a1d2a08cc90f0b36046402d43f1895239aa1f6c7190d621d4a1f3c5b301bd0f461d28009077d08ae2d386c30ea106062268180825308ac09441f3848e350a00cc01903e5001600c80048627006418942c780320b1a132c01904c90a9600c82a482cf00640b340eb803203aa033c01900cd03fe00c80fe816b006405a4129803204a2032c01900c90f3e00c9220879700644f343c7803237421e1c01923910f0600c9196877f00648c643bd8032464a1ddc0190d590e7600c8960873700648ad4399803241ba1cbc0191ed1028e00c80a2871f00646e443878032358216ac01905a9070600c81c086e700647a240df8032037a1b5c0191ded00d600c803486c30064778435f8b020bc2181c59b203e451c2bd40bf8d4a113405f8d27048a1bdc18180b686bb09440ca412580321c64092919686ab0f6c0f586e50dce13bc74e4353871a035a1a2c58100d90c5e15a8672851b39fc1a2885e84af1be48b883170c0908ce2f686b10cf107461fb8d9509fd0416057803900aa0402009c44d002619d42f687ba81ab1c0c00c8232806f0ad401b40c58d6225f2038c5ab0a4901be38c81050e960e3434783870de2198a036c7311e1101ae1f384f8804b0dec5aa4023828613ea00cc0d50032152438b86591a99006600c802301aa050c0e880d500e201bc036837b094639940f791a70e4600942968526804b01bc036802506c60e34035832101aa01c406287210c661a3c75b41d181aa23b4035806f00da39bc1da8363106901862cd874a804b009406a80611251051637186eb0ed1034e780860080d701ac012837b06e2247406940d586c20d541af80d481a7245c14688be80d70094494806f00d60acc32b835d0c8a091c4e889bf138e1a0c6a1885b1e5e25fa030c37b117d009e0e88f32804b009401380611cf1031647688e911e63fcc4724027804a095c14680230032051406280d30452009a146c06f00da07bc1a94257804a0a2412b83551a99095e1448e6d01ab01b42a5888c804f39bc1b5402581aa0a3400c80270046050c012828904ae01bc036806b0c9224fc1b988bd1ba634a47708df686e70edc722436b86f223b206ac28901aa0314193828d851a0a2400c802504ad0a3614682951a890da62ac871686c3156c036806b044a06ba013c225004d0d7e29e8d1886bb19443268928804f3914013435b8e6220221acc3d51a25009e850802686ab0184038806d0a9639dc77440278ab6131401341eb8d1207aa013c649004d0d4e038806d0a96460a146c06b1a8a0a341488d4886a319ec34886d0869f17b43588ffa8093215442f87ef0faa1fa402442438ce219dc1828242869b0dec50a41f3a2a213dc0f9412982524634074434b86f22bea1a4c37916a107660ec896c868f06ec1f041d99a3e07640e98d90868b1f5411f431d8142000218cc74b075d0c5e2b8849722e10c562a785008627099427e411d823a3b1a187c5d903fe1742183c5eb055a05ea002c74f0ba600142e843019d8e485430542fb84222b0a17cc72d0e66318210bc733042d0bde22f84590cc10bce79e90f70f1d0bc626f8524859f000470682cf1c250bb67038e0f0d9a382a173cda30001002e5cc800b1741063e5868b170a5e2c220c6c18f0319015e238805708dd0b961728c7f0d1a2ef2172c68b0d122e52171d11f177a1a0467542e181020aca16ed1cf0dfa1f0a16cc5551a550b5e2aa8d2085a708442988f4e85a31a0c089419b8fe61fdc41887ad1082107c0cd85bd21e90b3626781bb0e66003c3d285bd01cd0a860db86e7079906ae150888e823712a436b404d8a9605940d58f6f009a021401784e3023603848b542cb8a5e107a164c1650a190b1e8ad80350be2259a161ccad0cfe) (ReplayFast.packedGroup 6 0x726328876306e247e43b183710ca21c9432481e7203a205c1bc856515322c4c09d872f039214b40c7899116321a4c4028e6a902f19ec3428be883cf194480e810107aa1d8c328872506e23e641bc8b09160e2a64342813b102e20440c7814503cd205e1128815885e10ac0d888138b6e48523b1c6510f8e0fbc32481010c7220441b88379203a2c1c5888b13241612a43b1481186f23e4a407c6e10bb20c3c05ac22701691f1e1f7916f0f8d18161b88604900f160425085d0800b1c6c2d080090009201625088f490071c9475142e9843e0ba2400c3d107710ba611187c481e30ba407847fd89c61c6c8a590228fe710ec34787908cdf14cc547426b9c6e000a11ac26b0cdd01ee11a807a8fe3280c4f88a01140a00f44fa46118c22286a3f5c6890d162d8a3efc6890d162bd23eecafb0d1a2ca23edc38d1b7d1f467ff90091edd1f2e2978b9a8f8b481c3de47c3823e3b5c2ec47c18a821f8a1fbc3f71cfd0fb68ee91a907d91ef635c86b701bd1eee15d833b1bbe15823dcc84d10f6009a3c6c53522ed0dd61ba8b6485071e341418b52833b27c450189f7033a27ea3dbc3a723291ed60b182688f6314cc51f42d385a62b823a1cc7918da14c452b42d399a2330465082d3150116263a185350b111e9e641868919c51e8e5518aa1153e0afc54e42698e36137c2d592050e9e0c2c36182690932476a360cb2f017a2cfa0f5c6c10d4207aa141c68505051e7615a879b88761a5a3cbc24d20491e561ed89028f271a243418bea8f1b1a24141478b8e662c723c1c78315fe1a34595478987de04023c3c0bb14b51e16398873316f508ae06c80db075208aa292c525172a1a145e547838d0e1a1457a477f83f21efa3bac7310e6628f23b9cf8d0cfa3e7a3b8d11710111dae38a8a908cbf197c36847398d7603740bd461d8e7233aa247c6770ce21ae43df428789c6123a0a9c28702a618723b4cca10a6233423b2c7330e5e316a101cf0504c21d320e6c1cd040608143a745258d1a1a1c64640ff806a03fc08b85248e8f36143a342eb85d63e12170c2e101bd1d8e43d83508ec3176c18241eb8dc61ccc0f58c508eb7454c5eb47578d162dc239dc6830e761a2c2978ba08ea710c42158f3c8d4314f413c41eb986231340f58c3a8d331a6435047498d121a2c5c5474799021a345df47458e5a1cc4665474187b6401c059473d94b2299c15f8a7a8d3f1a7c5e5868317791cee345868317651a6634c8683142d1ce662982bb17791c7e341868b15611c565448695152918be657862f18791c2e3858fd919491ace36d86f319d913ae44187a11cb6216c27540c18bde0304359470b996a3f0465846fb8e5a43f2379c6830d12323236fcc9303762b3226ac4d5128a24da182c677060a19c236ec68b1b111b6e342868318fd1b660a2862884e309c4342868914fd1b468af8670889f00c422792088d9b1c6c35b911c8d971cc43998c468d8f1cc43998c408d831cc43998c448d7b33ec8138cec8b3b1cb42ce42418482369401a46bb858a000a35ac5350a5e2352359c44b0ced1abe34989dc8d5b2a24654853119ad09fe13f8a90885b10b423a46ab8e663152354c6a90d0e1a143418b8c8d531aa45dd868d18f91aa6344868b17251a8634c8a1c8d3f1a1c3458cec85a32f345df82d1170d1a66343868b14fd19be29585248cdb0aec5614663967a2c8c5a78a09168a0b4c55446619a2e0a542d7432781ba032c193417b9bb205ea22ec45d1c36386232fd09508a118d631983b8860b0c1416240e581ca40ea319c0c901b208a2318c2bb0ac118be15d8ba28c5b0bfc36143038e661e920e4c72f0cf618a2030c3ad0e3a166c030803b0932114c1818031039118ae38487070b2918a605583cc8c4b29d453d46238bb63fb2310c20d209d187e12382de8c3b0c243a6417582ea0f32151c3d50545186e8448bf08c3319145844103911e224442b810280e3137c38d80708c2f17e430ac6ef09e50a8e2a082a28c231a0433f8a0e8be731942548c948b6b2d9420f8b66891f17cc81143e78b6a0f9a1aac71b091d0afe297835482ef0afc0bb460f8d063932134c71b04d1183626d912c836f1ccc0db45618e5e15820f3c52f03cd039e39980e686470c2419140b98e5e02e224bc4df1c710bd617a8df288cb1a34232427584ea1a0c33d8c12829b130c22980db029a125a2f3c719081e137c2f345b381d216cc1df460786f62892302cbf70a6628ca0d3c223034d18062ad88f48be3089485045a38b4614bc29a8a268bd3302c2978bf68bcf16ac56c8d408b970dc451745c1825621d22dfc7330e5e2f72249c55b010a147218cc49109260c622ddc1890d3e021a2dbc1b1022e06ba2d8c70b0e1230422d7cddd1b26347472343bba39a0eec07445a78e661cbc58f45a3945614cc5f7459d8e5e44e42978cdc8b2f328c2978cd28b2b32ac2978cd88a33301c2978bf289f7146427d45938932015a2c8cc0f0a5e2fea285c2210a15162e2c58b6b0cfa2dba2c5c6810d16304a2c4c5331591161e37785fe8b071554689457f86e22bc22bac72f0e6915c61b8837b146505de2d181768acb0dc41bd89f28ac707fc06f455f828e00022acc1890b4213041df453b8d023a52161c9570d2e1adc228429385261a14161453986120d92293c6ff01e50eae1d586af1b7d04462d5811089bb)) (q (ReplayFast.packedGroup 6 0x5d6002800d02ea05dc6c586a9004a45d4396837906f627c44fb8a0504a206d47918f4710b20f6c1aa89f882ef00146c5817686ab094473d902507aa1bc4848831486872a1c0cc8a1c82ef05d400686a9000a03fc0a3817711a20dec2818a8300023e8c08f8ed70a5a17620bbc005001a03fc0a381750d520dec322817715160abc5338a2114b20944685879482ef1cb44048859068605dc5078a51095629521a1ca63142212ac52f417787b61e5473d8a1882eb00146c5800d0cae009429b91750e5a18f41bc837b140227c42ee811784a2409207fc54f0e4610dc0bb821d0f9a0f8c0a1802f0052045c07f82a50b3e0692002c34302ea00140068b0f0a8e00141a1901d0d0626441bc8371082e2c1c5788b090e5a427a1a1c0051f3105562968354800b19140028547001a1c9432d41198dd61d02002c547001a00140aa81750a5a1aa485f834302320dec1b88a0b145e28a412885dd0e6240921a1d0bf0d52200c1bd872d101221641b88a0b033228ba0dfc90f1a26016c1ea81bf22a105560028547001a05540bac225085610da0aac6a91f46021e2098802800b151c00686a9010e14b40aa90bf000a0dec104872710061cb44298809115a216430285cb1f621774726879502ea0d0c512420986e2289a043c547001a05542a186a90a3a16242d78221044e16840c4808707a2127410445af8b42175a2c4c4b5098e0f440c44155844a02142ad81548a3b3e8c4014209a2163fdc3fe816c835f0ecc3a841558a3a16dc0d7814b242a007c00d90630412146c21c836b0636055484c4397806600c401083968a8f195c2a3457386f224ba2a3c4f51f31136e1b887ea889f1364227406b89b601aa20dc733083503ae075822e860f0374183419b8276066a191c0cb064514de1bd828a8a4f088c1dc450d8e364472282c7e3167113de6668ce3017631ea235c311030510be59e82bf169d10a63448683191d105e1bc912281e7135c3918165045e070c079840907350fe61db880e87df2edc5cb82bf17490e76188811a86eb3b9c1ba43138fbe1f7217ad20f1b3d0a4e2a39062851738a436e8d3e84d71f2c5d641d5845e189c7af41c98e4605a4271910681e307dc078417b8d1e14da0aec4d70a8215ca030c4d70a820c4a006c6391bf619440bd815d039200341d281d500c201a4324852304d618ac62e838d051622a48ba41d58ca207540e4872302ca182c101c6fd0a4d07560e4815d0a5a0594217860308d606b20aec1c9001a0e94324817b18ba057414981d482bb0724006864900c205ec1d282f50099003600683ef02ba14b48b784f8801b18e4030817b0392080c006839c864f0fe4316863484071944101426b8e161a54348866e840701840ae820302f619242ce850504d5057631c832700c205ec0e4815d073b3bd425186490c5a18d4361415d8ca20c9c0bd839c814710bc305400d9dea1c743248def019e0c24006836502ba182c19980a2864f18e4101c65104060722149c88f1722214a101d15702ca3d9c3d9918105020cd430580cf014501866fd81c902f6018410183a5079219241c686511722317439389f922ea214c29988ad0ec634d47e342038f8e18e40bd81c90c920c9c20b820285170a4c29987630cf61a145294203839205ec03086490a5a0c9c101865105150c9e0e48d8b0ca2018484c817b0c920a2e5c88c5d04d727e4444853310da0de43f842618bca18c2030c7c70a8605ec0e48061074a31743248b911f460f3437387090c7232ac8198ae680c301840bd81c9040619245c886510c720c9c3168ef51009080e112863911ea13dc21488130a39018603081c904060e944ad85cd0771080e324817b00c2156c328850c80c305ec0e482610c9218e41d29099028e018477a871d0e6e0d041fc8203039a032418480ad1b5e2ab47068e131c02385c6f58e0505163d6a130c17b0b1231741308649172218e43e18daf04d5162632490990ca205ec286cb9110090f26112804c829b475c4878d1307920532284c22f076240c48eb4301a2a20c0220bc71d1dea0bfc1fc439d900a105c1ce44f78c16415c00644178d023f1a1d8c4d70a821c8c0b29106873b0dec308410d821a0aca17acc5d172208347d183cd0e1242e466c911319ed09ae7d1850d0799084e2d5895a83cf1fec8b9836482f704041f7817a821b04341dc417b8ca205ea0eac8f712f213da0e7c9f90a6614bc8fb417b8bd6040490381c902f634dc324863907e60f941cd83b10e461ffc1b2895b04d505ee40a81c903ce0e7432481010c72105c213842f07e60f9490385eb07360414391870302f60e94161879f22a905ee6e781cf242a1c8c392862b189205ec06e80030f3e0d947af838d0766162429189010cc2345c0ea85af0d0e198c10982f511510e7608083f3240e07241f2839b0c7219242f58509064e0e740bd83b10e710e76903839c8a1304041f9920703920f941cd85eb0f060ecc28487398ffe256a284c1c9020217ac324863907e6481c1f2839b0f060ecc40a850903ce05ec7b38f2a8a1314247fe8738902b04041f9920703920f941cec5eb07391e0e0808649039220541dc83a522ea1e0c7d148059f4645d20f3c1c9020217ac90383f307ca079c215839b07661ffe39190f30ffd1e0e1bc87828ec70de4502442b885646b22b2c7310e662f520f3c4272025) (q (ReplayFast.packedGroup 6 0x2f020a8c93517022e0c25480ef1ede0e3c0a841eb9c8621ec05d81eb0e660cac39a90251e421fa42ee83d5067e0b4465341eb98ae17740f5902482e7085c00686570d5205cc82e825106e20bae0be873317a105ce08c800d001614bc10b86570d52001405781731e5e0dc442d8b6516da37b472640af84a20dc4057873306561cd48128f210fd217741ea833f0a320b4609587c0815f1d6c5ed8ab709ae177405081c3204a02bc68342b181de059407a83e684e31c242ee861304c6455a08cc00d0cae1aa40028119171631cc1078c2e823300140058657001a085c13886a90a5a0ac45d78aaf16fa2ecc38487330656399c08c8df1099a1df45cc42b180063bd4347895b0b020e94005852d000a09443938e4305621ccc8128f210dde17741ea83db15ae325c68981b719710ac643d8863189a312c36985dd0c260c34131810c84e3003435480050207423c1288371180e040c5eb4217801a195c354800b0a5a000c002811b0e3a3bd434782170a5e14d41388a51141e28e4107c5dd04a2083a138c271095202ec735887b0e661dd442b81bf147509c61a18a4704d7216c7974217801a001400186570d521cdc1a6825106f618940818a3e841f1ccc812411b8d52432c29a90e104a20dc45118a2f02071ccc84040f186e2181a005c64501e2002c001800d0cae1aa456d825102062e3c4bc888f02262dda081c6a915b6094415f811b12b6160410787330dc61e140818b78841f0f340e287091781046e56d825102361ccc0b9c37116c1046e1b883cd0e122db2078c645000a195c0788b8b18ee09446d640f18cae00143a4817517662ebc10b8b7c8017000c002800d0cae1aa400580f112b6160408d8adb04a20dec50e8a0d0e660712078c53701e1046e56d837b04a2283a078cadb04a244a2005cadb04a20d32001c005001a000c00580f119a6046c29685351506135c0e184b7015e00346408cd30cae33bc254868502e60c3468083711a12306470a84910ef505ce4e290a31eaa03ac68983b0823700343a3800d1902334c1bd8a83023633bc254837118323154399847b0ef1046e35583cd0e1218fc67340f1801a000c0788987000a31c4383872d0016195c35483cd06e214d45f2820f149d03c632286570e0e1cb4002800d0006002c3548853079a21ec45680f102360dc40b984a9219e26dc1078c1082e726ec107901a82371cb438383cd01e214b46668ccf1f623f8c1b8838d0b0241b460240f1a26214d453e8a7f0952433a01cc37b142d000e3228657000610a401c8c870bba2e5c12890250e6630d201cc11b02e603c432b800308520014296800b04d600e4254827105371cc426b81c3015e0a6c4a98bab1a2603ac845429b84a23222138c731156a2b4c1288d13084e344201cc73115da2f3466482510142344c01c8d0684d70dc413589cb041e3072135c80910b237c46a183d504a2344c5ba82c9043e0ec20b9c657000610a4002811b0a5a002c66c85dd15be2edc12880a1204a341c39880391a2632f2078c657000610a4002811b053614d45498a8b095217744f78a2104a202848128d071dae3442001c657001a1aa4396800b06f6000c078864506e21cb4444817d1de609445c98b8f16c605cc3bd417d901240947a386f10bba0cfc1588be681e3195c00686a9141e2024128864510b2350c52840038c8a000c32b800d0d521cb440488591e8e046c296800b06e203c40be8b6d1286083e0758efe82fb1cb46f68df081e31cb41288e7b204a0f54378840d067d000e0018657001a1aa41bd86450e5a202442c885310f6227441283430952112405d90cf0d1e28644f58a8504a2119401f902508760ad42ed86788007195c08d852d00160dc4002800318ee09ac5f1898501de1dec11781650b020fec24d80f502fa037c22f8c728007001414484f10cae0034354837b06e21cb44048859041e000c5d983550e5a214c43d889d0f5a22247798695219e3f9c8f98fb11fc621fc23080f103c1000e042880910b209448438183007e40946a1830d056a176c32282b319aa301c13b8002841f0dec53b8a1504a236ec3228a72823709c4006874702362e5c0bac25115b5046e138800d0e8e0014144865715b609445e68bb7156a253c4a88175041e0b44426887b023602ec2e182ea84e3195c00686a91f4509ae1bd8a4c82071ca408183d50b0505d623f85c90dc6213a005c00b000a00341388597001a09c4005800504d6195c35481750e4a0214296872d0e6a220c1b887af0ece186c7b78645041a3274209852f07de31c2209cc9f0be6433a1f7c52f209e2b52138c00b0cae00343548fa315c6328c09d86d8823317743ca813b0231002e002817504e2195c00686a906e2002c392872d0dd21bb4483859104a246242fd812b2095002e32b800d0d520dc4138800502ea220c42d800b07de2e241288d430c8a319a1f7c00d0d5214bc5c5864504a2350c639400b801a1aa4002888310b61cd43f483ef0c8a002c1288d430bf62fcc37882b1067d0fbe29783db0f2a39ec1aac645175d09c60028657001a1aa456d8fa304a20fba0bac005001a195c0ba84fb06f62a0c1388fa282eb1c940028657001a0dec39e82710e5a3e8c441852300be1d9c32280690d2a1e543c3400582ea08940028355057313242a882b9086d0d560ba83c9000905de7d18b0315b5) (ReplayFast.packedGroup 6 0x6b402b41c38d161e5a0d6c1ad0a5e204202bc057042a23dc1b8889510a2223c41e882f0e5a21740e14215842a09d615f829b0562195c1b885f504ea0b42158c3710cae0ac215fc2bf0cae0a6c39d837105a31cb402b889d108220cc441885b0e6a1fa40e9884d0512070c3ad8e7b04a2055c6a184ed04150a6e32b829a859706ec63a42bf801203c405a837105630dec078872d02061cd43f485f1144e288c50589e306560944152c13b067d0a6e47b888f00ae0dc408181d2816b0c8425f86e1101e1a3c05a852d21b6221a148c29110c106b61b891f880af0dc415281ad00ae1c1c39680f1203a20447cc8683017a0b5c8fc421581e217c47cc41ad854a0dc407881ad042a14b4690421580ae040c7d141ad8536015c0818fa3035a17a421d82150d5e2dba10ac707042a09446048ea517e90a6e02b810301e2113414d81ad9f4614b42d184972042021407d81ac854b0dc402b80f102063e8c29681338b32403a081c6830ead015e07886571f32040c02b83710bea162c396870701e21c941e6852d1a420de40c74057897e015c11288f50d1e17542968ea682070dc40788657089a46ec08188110e0e1cb485d868b017a3c7c078813317e60dd4584429ba3ae04cc296903c8533177483d4283836640e2140c6cd0ab104ce26c844d026648241ea802f0ec217e213bc3811845074e4298e4304a21e1202bc4bf0a161d5420a86e100ae11141b9417b96fe05ec26541c395562da45b28b670a5e0b2c63a81d31535040e25f844d08e23cf402b80f9085503c62fa80f0816b088405a40f18206070c1b880af0c8a03c400182470f260baa0e1c103038509c63db87bf23b901260248e7e8387195c057411b87aa1f02081c2770006096414082710cae046c00183710c8a1a241238adb0a5a040c15f81c30e66409479088090bba0f547a38bf308da1f8a0e1cbd30e36135c0e1900482371a24001824715b6191408d42719322000c123865706f20dec1b88571141636b4296827114450a061bc83710006091c5ba8657184e36b42968be104e31a24399832b036a3c8c8128f4707aa0f6c2ee827084ef1cb43448003048e0dc41bc8adb1e424094404852d07aa0f6c37885dd1e8e09c619f812b0a02082e30c8bf283d710ec26541ab8e5a1aaa0ccc2731ebd03ae075843682e71884026407d86724092013c13b035623da005c3db09e50016050820080070de4005800d0006009c0128005168e2ca403e819916a612a43c58e6b02e61a3c77a8b5680fb000c006800b1242009c0128005062607ac396873116ae01f45a041eb924205cc5ab83a51dea0f0c08781cb0776455c7b3832282e72d1c39b8707017a2ccc15e8172804f002c001800d161d002e1bc81eb04e2000c002820b00160034140802715ea2cac1bd825113ee09dc6d64027801a0014001800b041609c40f5828105060a9401382991dea1ac42d34299801a0014001800b041609c40f5828105060a940138733053214b4554829b085d0a6656d825115e5009e15f872110a6009c2968298804f21ec4268adb02ee09440138afe854b45d477a868f0d62169c429887b0176143a141c2bf0e5a3e8c429889d0a5a14d443d882505060a6614c82bd15ed0a6644e882510a621ec40488591e8e0afc12890871cf640941ea85db0de20cfc095850501761a3c28087a3166e1194565803e85071cb44f88a0513be0854128803f017611947e382b50d1e10ec71a428195f22c9c813837b169627f414091d3169d0a063968809204a3c847a386f107aa0f6c19f82d1166109de29782bd164909c6001800d042f0de4189420b80060014057837904161ccc1b88b0484172044344880910b215fc15f83711cf637b458441eb8c7a002a0dec72d101106762ee885910ca402c6a1419986f20a0a057c37906e22c1a005c003001a1c9400580af06f20dec189865b1dea0e9435283ab0b4e22244368213021a06744fa40af800600147cc84db06f20dc45838af104a202bc56d417382ca1dec11784d70812102c0e182a5021a3bfc105804101d504368ab8f670501002e0868003000a00340b98379062605dc296800b0a5e066442d88830e5a15cc0798b3c833305f459a819915ed002e0058b4f10b63cc20bec22f09ae05940be84090386142406683a3079d05f6391816501e6080c6a94173800a000c26d8177021a0de41b88b07015e2bc20acc5810df504360018005001a45d429b872d1f46202442c800b0a6a0de44f881991401002e57c8d4306f22d22001c645000a0034005800302b205cc32b810d04261b1a086c00d0d523bd434784a312b60e94404885310ca21ec27b8709021a0c3418f831b0da626ec1f3410d8d1e04341dc826304ee1e7c0de82230c26019c8724173801a002c002800302e6195c7d2852f02fa1ccc36386a1187105f63548371113a186c5f28b6b1576305441284a91bda11a20b9c00d001616c432b86a9079a1ccc1b88bd882b30014006800b0006056477a868f04261b1c32b86a910a621ec898837b149e02ec53f41598016003485f415186f6293a005c645001504661b88a228017002c2968003000a003432b86a9042e0464297808502e60d040a8817d04a205620bec95b126e0ac20acc52d02fa1cc4399829902b230b20a8cef50d1e128c4ad83a50d5207ac12881511e5e219c3b380bb04e2))))) (q (q (q (ReplayFast.packedGroup 6 0x5063998c58827f3fac307410d889a090a081c4eb0dd21bac27785fe81e7094403a407b8aa201ea05ac0f3028204fc05a40f38cae0b6407980190aaa243c36586450de61404034c3d500d103ce2ab8716816b06641178409006901a61328df11785016e354865505c9009e2aa828e8033006401385f5003600ac12f8d3d0005009e00c80270fb21a2c02d80690d6a2372013c019003600ac2fa802704b604342fa8019004e02d4345883701e6040c0bb852d15b5040e00d8029029617d4015825b000602d441b868b0ae60824120817b1f4503ce0138019019a01042a08177076102d61bc891481571cb404d402780b6006400d8029004d016e00c85f5003600ac07940278296462200cc02700b61a2c069805b0d1619f400c80270bea362c868837b05161a6405a8a1a80b7006401385f5015614b4393805b04b2034c0018d8b0972388412891750ba20c3c113872d0b02167c06f90250df6176c2ee868f00c209f47dd405b86f60064055805b004e040c6c5872702ea1cb444e88091066072c5098aad1422133c09284f3067217dc43941cb9106216c1288265024a350c276864514bd05d686882af14de09443988124820702ac00c852d01ef1664245841d0ba1016e01380190bea087200cc02700321a2c06985f506f6195c34c4019804e1c9400c80ab039e240408182510e66016a055c019004e01a61bd817514222ab4055821480b704948f9864500d1006601380f700b614b438e87cd00ee1e6477f80030462006202dc0f700b6256c2c0802706f61dd40ba83cd13c2284c50686e7036d03de07b805b004e0dec0e590d101a61cb440488590f32191400181f31431072e1bd852d04a2072c3968280839709442968a6f0e620a0207bc02702ea3e8c86840d386f20dec4f8405b89b2034c29684a7121e009c2fa805b005e097c690800281a71e6401385f50006091c24090a70e0a097c017814301a621d2013c5f5004e03dc12c810d8be2000a07bc0270bea03dc2f884f50d5103de01382a30a5a01ee11285d311ea05940778f6f12ea03da013c5f5004e0964001829b00f609d4043872302ca013425d821f0446027c20581150a0e40548c29001076a1b8204fc37301be1b841d0830922ad021e1d281cb0756043203dc027053601ec296809f02ee3124043817b911220ec0e988ad0e4e0de413486c1067a409c790902509da176c3778b3702f62cc2043c379010d05de0b28ef5074a3d9c8ab9185233234e204fc1650e461c9c29685f504b2000c1788581013e1cb437d889f11061a3c1c6885b2302349c1bc826902ee2bdc09d8a9682ef0de41348e7b210e13b459b409f8a5a137c69c83fb02ca1c8c17885ad022a084c02680e1044616541e383a10f66455c2688263207208f42ce8db680f7009c2fa8259000605dc77a83a50946084c7b39157239a456424286b104460ff403d83b881370944092402781360a6c01386570e75027602c825e804f0a6c04d809d013e195c34586830e3e2e9c0138ba0813b027408ec0ef0549027e2a582b0813b1a2c34186571799026e14d82a30a5a026c39b82bf0e46059407780f523120b24042821f220e072406f811d242a102c00183990871026e15f852d02ca03bc07a809b07ce256a04dc0ef03320b140b287230a5a0a240b7872506820b244838c49058202148c4820d043e227409587d1220e1eb40f09185023a076c04f809d076a346c7f0809a857f14b4158c16501de137c69c8e1d01ea0b2424d856285473e8c14d80ef05460a961d2895b07ce088c24442a395b605d4151833d01562e92151c175042a2e9214dc5f501490a3e128828184ca449c0924277888e091213ac68b0d060de457f42698bea0de40928af904a214bc57b421d843a26240a1802f01e7097c07942658d162f1a0bac68b02e906661998198814b1e6426b854102ca1c8c00180a52009075625d8f3c81e71e64001406186f21392028c1650a8208bc07981d508220ccc1cd806104ca014212ec37b0ec5086e015801b04b908561e68adb067a0512105c4df08b1082639687330436342a0d6c6830f4d05562258034824b2024861902480bf1c94147805e82071e343d88c3681e30ea41d383bf07961bdc3534087967a14bc5a7405786e203c43cc808700ae06b43ad86570e660cac2f486831106202442d8f4706f217d4081852f16ca09446a1820a82072ae45f78e4f0549015e0928057020605542b283cd11061b9442d82a30bf1055602b80f105ae0492081c68b04ea040a02bc05702aa08242b28adb101220c4128833d0b69082607885f50206162c00486a5082a04a20aac057024a152c13c405780ae2afc5f08bfb0e6604ec314868b16e9049604380f1024a1e642d14125842a03c43cc81250aca0822092c057100604942df900d0cfa0f34384837b0bce172a092c0571006058c078408781e2015c04385f106f623340aa408780ae03c409285f1010d049602b826904ee19f4092856501e217c4104c3cd0dce0dec104903313c505560aa880284d303c42f880f11a7a015c1408802824b015c14d80f1024a17c407841259006166c28884c1024a04a4134429b918e03c203ec07d116d09d632b90ba80af015c3cc80f0842b1a2c1bd8a0a83ef1cb444e88410e6a1fe43d78853115a06ec0db80e7071215bc0ef81f70726039202bc21504ea) (ReplayFast.packedGroup 6 0x1a8c223879f082a05841c39156821f049481285dd0c7a0386654813b15c903660d9835280db3d4c00c888310b6004c03680d9049e04946a1813b1952059426f80e081b33d4c00c87350f5e05bc009834106fe249c4958b3b16421fb40e5813b07be0f6409282490eb201340dc829e80db2274420888310b603641278f03024a1bbc09d8c9b196e30f40368c9281b32d345af8b3b16860b2c590404782560b62019c01900263d4c89e80330bea1a7c011816f0682036477a868f008e390c43d81432206317c7d9810e82872e14055810f8e66049206cc0191ea6004c0b7834101b1040e09d8b3a81b344f42fa869f05f204940239027110640943e985db01563ecc0d180d91f3a18ba06cc8830ece1f4c0d18311056a45b436940ab974604ec559403381b200647a98013004605bc1a08047015600cc2aa8176806744f43b285f50d3e409c0198e430d7a04ac43d810305b2322a06cc0191ea6004c2fa869f004602ac06c91d305f2009a081c311073a060c56e40d98bea196a055d13d0bea1a7c5c28733012f049479080498256046a023d13d0bea1a7c1bf892712562c045908aa70fda1ccc1328125204a011c09685e10bc61d62011cf530046006404b8377049e287c34580d900920a740558a488093012401184c50a9e0fe472240d98166287a055c1950bba18f454440979ea6004c00c8aa7140e04c458082510d162c840ca85dd0c7a2d62024c0ab00263d4c011801900920ddc50f829d012e0362055c02300263d4c00c804906ee093c0798a1f0156036654a810f016702cc52440ab8d161cb404b889d210e0994812812b10822a341ea86ef0bba21d45448a6d03d646ea024ca0716022a9c098809716be043c5ad80491641025e34580aa80db16140db402382063d4c00c801301f21a0c12785f504b2008c0a3829d02d5008e7a9810306ee006450f806d01f203640118169152a1c741d684a31dea0e9429c81a480db040c00c8f5301f20ddc0a18a6500da287c341824f0622390c43d86d30d1e3bd454a872d012e09920a1c0191ea6040c07c80d91ea60ddc00c8a1f0d0605a40a18a9482d31cb40b441039ea6004c00c8b5d0d06281c2fa8259160209440818b3b026a051c0b5cd0b0249040e07f810282d31a0c14741039ea6004c00c8b0104a203640ac84d71ea6004c00c8b5d169a1a0c5038f65165a39c40928851031606142e440d98a8614b40098f53003214f406c806d80323d4c07980f906ee299450f824f0d060c4484381031c862a341ea83db10f6295c36986d70d1e128477a8f3d152a1c5453681a1099e161421d806c81b32cec5038b5d169a1a0c0ac80d916010566396873116be084c5a141439dea1a3c1bb8a1f14920c44083c1131dd503e61bb8a9081e70ddc53c40b58d061c3434a819d10fa1b4c14b8290812f13b409240238e020cd40114013803217d405a8013003600a432c88f11306244c0a181310126006c04b802b012a46d44a6825f03b237e46ed82e707060ed46fe40b3951a01244f640138cae004a03ecab31eba2ea2034c1bb01ad00ce87d85f50d3e026a009c659003202d40098d8b0066191414e812b0bea1a7c17c8069062900ce32280190026196405985f50d3e362c17c88091e8e00cc2a180f705f204940ed913f099e094403e870d179d02ce05a80ff0027195c009405b82ae2922019cc3d08022e8a009c0130066191405a816b016a006432c829d0bea1dcc0a386bf21f60634404885900b6387c13f86ad0956240202dc019016a196402d818d21f617d414e87730a5a1c8c0cc81c90f4a137c37381590469004e32b8033016a006407c865904260a7426f8723016611343c7810724121f5c00940b38c8a17d434f82f9101221640cc81fb227e44d42ee80f3016605d46484107a0721e3c07d820509a20d9a07cc033016a00640f98ef5074a256c8e686b10f7a122407c81070cb20a7436581bf014f1c8c06080a708e20f3c1cd81690a2a0f4c1b241f3806602d400c865903e507ee3798124837f1bcc0df41f38c8a1d1414e81c98bea1a7c0dfc199113a20cc09281db083e094448040d984a204f206ad04b1b7500ce32c8657006501de03b860c806700cc05a80190f321d9406a864501b205ae38e814d9dea0e94251832681b317d43b9818d10a6222443d88ad10da03641c6873f19fa33fc67c8c910bbe257417b835081b314f426b814d02d6487c06c8362829b14f426b81c90045035629e814c80b72f3c67e8cff040e33e2019c799016a016c06a83a300660c847a581fb230a0d8c8c082730f3e1b441cb865e806719140198ef512b6453406cc1ff037d00ce06d80d90d8a091422880330bde1aea06ac05b03a60e9426b87230a7a07248838357094e03520dfc2a71e95016e0e98723074a006417c80b50bea016c40488590a7a06fa0f0c54301ed076e6618c47175217741ae41d78e661cbc52241d38a7a135c77f84a707c60f3c0b482c6816b196400c80b503a6195c4ea41d3816a00644c180990052006c34182c923120834489812b0296130c07389a2816b125405a404984a2012208bc68b022d072e7908809067a21644188616816b047405a41998bea1a7c6548ba3041e30f205ac0b501df021407791890592152c10f82230562072406f9215081640540e0843882f704ec0ab41758e5a075a03ec5dd00f9)) (q (ReplayFast.packedGroup 6 0xe841db8006803f363c06f40078a86089c11080ff028e0a74003836b096a173c21a841d028e0a7439185210a8a472c71b8309060e04dc0c681931a5d001e2a187230ba216640038dc11f5a028c173801f00420fcc37f85eb158211740f386bf05da3232003c0070a3610e41f983e50c060e6c3ff40638a8612e40f683eb00c604cc2e890a50b3e008402a810108a901d61b4801880a3089402840278032018400980750c822ef45aa8095049617c40138ae118fe06ac23584f519d901d600c806100260da404a84f50cb501863288019025e362c2dc801319e22b840308ca10a8603dc6298cc10cae06ec267813b0e5a2ef44de89c10d3e003c18183e10ede039c2c6858f056e0644072406180f603fa026c075143d006600c807f0026018403c852f009a152c0bb8093095a3e8c0b58143042d0136030804d003201fc0098649004901e603e801900fe004c4fc809302d1018600c807f002613840498182809b01f400c807f009a024c06981cf04ba27e403c868712b6084c2c0863900c21c241e685c5028a06143ba40938a96053c0b3800c80f3034c0e7825d00f245d2026c013004a11dc0b4854b02ee14bc026407d803201fc6fd809680f31a1c7d1404d80260d2c3438fa30959012e31c806080330064009804b009a1924668404d8096192403f804b00f201f400c854b02ee0be40098b55177a092c6298cf11942024c0ab87e10fd220ec39a82e50976004c6508c5315c20134165821f0446330408a809e812704ec570407d8a9605dc3cc82bd02f901e60a5804a80eb295c0a3829d015a0c744f6404b80fe006408e804b176a337c5a680f30496024c05d404b803201fc03c8525021a012c04982f9113a1cd444187ad0fd21d9c092807504960be4026820d00fa04d4827839d15d504d6563817b186501f66598c6d08d62b3203ac01900fe01e4086804b0126149417c889d0f5a214403a8b850a960594391804d015608342e3835f00f904965808b2d167605cc553404b803201e4292807f014a012c07c8377062247fc0c58d008097006403f80a5021a012c03c8525023a2d745038b2d02b214c409e81350f42071412383d50b0218e4080895b16b22d6c04d81251641043600c807f1bf6047203cc01900fe04740a780ef003201fc08e814f0f320294025829d00f2092c1bb810d03171ccc524410d8e6a1fa402d40798e46281c55381590a6201e426684cf021a2d0a052c0a51601053e1f586390e4605942a5820302ce182a08ec01316aa2ef41258ced0d3e0254188854b18a604740bb87331e5e33c477e8767056a1b4c34786950ce617b467240879ffe047c043414b80fe00640098649012904763b28b55177a092c30e8efc81e703cc5a640ef814e03e434380a4814f2d743438b0081372d7c1bb8a94812b026c5aa40939dea0e940a5407f8ca2024c03f801306f629c408e80ee8127195c328809300fe004c77a83a512b6128c08e8213239a160436383ff07720834319822905aa070432286c303a6029c27d86a90879024e328865700fe006400980ef00da191400987070e5a0dec04a8a7f14fa02f452e8799012612a40ba407f80fe0064009865119a101fe32b807e81df152c16480ef043e0ac41d8407f8032194403f41258bca1a54343863080ff004c676869f0c8a01fc09282c90a964624106814f0256314c57080e7198104963918013074a084c629814d03a60b4a03fc01319e21cb4672902b0d2a04942a586fb00fe22a2092c01319ca33c454081250026339434a902b0e5a1bec45488530b0216141c6887b1982137c3c78c7f09521b5418683b9041a074c3b48d6283070de41bd89fc82d71c1c3968013012e0d2405e8168828723dc44a8851111e20bc0098379163a2a8c0a1819f04162d020b4c3791665054622692088297455c7b389aa828704ec3b682ca821b2c04590810d16b61a0415d888920660f8443686ef0366100c333410d8bd6043209bc29d028e0b3a096cf050cd6071c8b1412585c6187467585e50d361582087c68104c103ae40687908177338439683110d0e338477e8853056a21ec881868f0d26255c66d40a586ee287a04dc3771501025e00980a5004901ae03582dd09ba473a04ac69f06f61a62049c15118fd01b6541837b19e101262f58d2680671a1c72f9102804713642f584b1089e07441cd40198a921c5a009cf53002600642fa8023012a006c0148093125a086c1bb824f11e200cc112891303b20ae40a540339ea6008c00c8013125a260c1bb88f1049e01244a68097133600ca024c01900263d4c011892d1366260c399824f117202244ea86831226012477a8e43024a4094791868f10f604ec09681370bc2178c05d880a80933d4c011801913aa1a0c009892d13061ccc1bb88f1049e244c036812500923c8a019c033139d025e4d9894d0d16260c399892d049e025c0874087a3aa06c2013c3ad044a0ff43004023804e008c07583c880a30ae41e44033a3b20aec42a83f70fde1a3c3ed90d6804f00cc0118f5300260064043805119c22ed439680270d162b7464d813b0135009e5da868b19c21cb40134051810e0144087d13d0bea0be4087868b05c60b945598bcf170a2e8c055814302ae2f0c3f287e10fce1774386885b1076469442885fd059613341ea84e905e62ea20b0cae9027632ba0a1d1bb1b7a) (q (ReplayFast.packedGroup 6 0x35020a0c733187904fe3428689182904f6326890882730de408441378e66037a09ac05d200904ce5b5805716e504b60038c16822f177408b4125824a152408c412582321c5c5118659026500b608c802d027200c2016c135148e00b4522867b03ae046440488590c9a29040968a0c805b04640928135148e046432086591486047c09b802d0eea093c012402d8bba04d45238683005a28ec29e91d71a2610ec1ea887712aa17e2016c135148e12a41ed8149005904de08c8659023e19045218713147204dc3ba87530e5504de2ee81c3141904d6329811882670db408f412d84a239fa092c64d148104665248007023104861c890ee823f27c44fa8121140e047c329810c823f1ccc08f89ff04a200943208a008243047c01389fe823f19340778a06823b001c20b40dd8d1a119a06dc0db01b9039604580e48237078c83a41158cfe118a02fc05f0e85037606e8318821b04345028e3f01362d72087c131218904361b780071629042600390ea81ff19fc0cb40fd800e204206fc687113902a61dc81f104461212039c4051bbe061a032c991075d010e003836d184900c60218c4f000e2f5c32c80308087001c1b88bd680770e54369403186da2c6a00ec5110b3603f4032822504420ef4113803b01be3e543a7875100e61ae417f86f9203e010c017801d006202a422980ff0ba204241f584748213097c21682b3008103fe07e859b00ca088401d8511077a1d4411380df0d721d3c37c901f008600c425c845280cb03f42cd918b00ca1d4426383d080cb462c263806501fa2002032d18b01fa1444084806507a2473207ec59b01b603f48c5848d007503f606d859b007612640d740f982ae001c5ef40f788ae000a079c7250c760102077c725008103b600380e116b500e601c8b2c81c30db4610409f800e3082020c041013d034e346880881a3295c87189ec819f2af41b68aa6808305bc02040cd8c8a011a05fc2bb06621c442f28691007a21bc07640bd85b60cfa008c011180102ee60b825116e502c60038057217d02b631c8046814b0a742af404186ee001c7cc804081470dbc003837b1579027e0038f9903ea28d204dc0072039025e0b68121050d024e15a91dc80eb2e640038bef013e026c04b8c9906da2cc403a864f0126325204fc733186d026e1b88c9a812f025c32a8c9b012e009c3258c94812f2cc4329837919350256343824b006600dc77e409384a2009203fc2850e3236ca024c079009101f68598b3a804300845a6407b8b6641d203cc00700ae2c3a03acb310c86325a035c311049a0a32030c70f0722108a023c047000e306c1b6865716b1011e03a8ae500c2335c5e18007183633d43438047190a0284254832906de2a241b68b590ca2339489f806b067e04ac0a0811b11f501ae5e18cf50d0e1fa40a08734808f01d40038c1b00d633940a08329227e2f0c67a868710123d1c1b7833f008e2a22035c075000e306c4e4836d06de2d64544855500d501d603a8ce5000e306c1b6865116b101d6070800718360ca45e1868b227e01d419f8c850fd201e467987350e5a1cc467c8163198501e65e1868b0ae901d622b8ca901c23b0419f90470fce17fc419861480c301d4661806118b22b940dd8007183626441498cf90b020e4444582a90fee32a43d6842480c3001c0308c1a80eb001c60d859905260182036c68f062e4702031c2b50f3615b2030c36f1511014655e813b17f10136596824b1729012e1ff82e0809344f45aa824b177901068a08b1680730db45f6401f803e168c5fc8531181900ae0588b72805308e40bf4027800e015a012c6830ee100460088c25089a009460b80490d2e04b401784df02a100965b98011184a02fc614872d089a46ec60d85dd0d16094475883d503a90046364827b184a00440b18c288023305c341844d09be1e3c008858107aa009c15a903903660092013c6970cee305c2f68c1b027e3f8a008d0390f1e08142c081b3089a25cc87480111e7a11cc60b84a101fa1a0c06f82ad183608ec61486b90cea0ad4012c3e117bd00861b68c0c803f168c51a401b83fa07fc7ca4013a3d6287a003c01f002618e400f801b000e034406780cd0186263c0b2805122ae07bc1d283c70f01004e00d8007002624841bc919f1385006e32284950ca2001c04c802b002625dc4db816500363bd41d289410d1e4604182810f1371006e00380130cb2270c4d389b70e1225dc3998021132a02f42978979111e20f44e289a712ee00a400d802b09aa242c12082cb133d008606680410761007e0038021003e00941bc837711e10096461837b1259007e326801e8043194400fc013000e238c1bd8377138619644904019a3fe2a42003c00700a20062003c0191b16004c003801f004a192400f800701a6097434391750026009400c804b0e5a1c1c1e6852d10a622b40ba88071fc5007e32b801f03c2006200fc651003e001c00c801308de004c392806d0e0e00e434384e70b7223447d1853311be23844f48a69099e290419581f6803f19440038019002603fc24340078032362c0038639004d001e0138019000e05741e44007804e192400c80ff00ea018404d80071c42150c0778147053a1cb405287c30bb20004250801f01f20c44680401f954e0284596400780c201d400c80a501fe009c0318227009a047c1108227003e) (ReplayFast.packedGroup 6 0x1c5b9836d000e00cc612803b0d16192460b403b800e0db4144803b005a2f7c55e81bb0a7630840198c250496024c40483e11e8e216415a80f91b7a04ac0288047045a40dc60b403b800e0db41448377146a01f41258051000e024c07c87e91e8e1cd4069868b0d022fb460b827b184100ce144800706da024c343831104963bf415a880910b200cc347803b0ce602542ed8f03182d00ee0198289184200ec056805a80fb0db4144800700fa024e399804280fb0b5c8ce853d0b062fb460b890f07aa093c344812b1d62430c404406d80da01f404980b3198e3c4c2ae809914d502ce03e8093014b194c32b802c81471a0419587ba8127023c32480070123015c5fe408f800e2ffa03ecf5300fa1944016808d800e0de41b88b0a80fb01f403c802c80fb01f4660800717f901f60038057175209443658025019901b60368ccb154a001c601806d1996157488a406d800e4332035c079162d00ee34880e0801f003c2c0871b0e9d00b60368b42801f00b403b8043080e1b2c035803b000e0624010808d041a023c5a18aa7014e06ec0db80e7001e10f4266807c811f1b2c003806d06da2dcc55e8687036e039c21e84cd025642bc028408d805a101c03b80430d9601ac01d83b9061a03a4347808d000e0db40198b72811b029c08340778312101c1bc806b01361c6c3a7858100ee022e07e80790a5e37ec0844077800e0dc45858af115322c142b28687054101ae003802d00820024035812880db001c1b68c0080d70c94293402d8ca601ac326802c80d71534789402d8e263d340038127221a101c04c811f005a0db451488cd146628b41278a0b04b2278c0e6806b062206ec5188e511ca61ae414a851324b634ea02dd027182e0db45aa4043800e2f7c1b68b208073001c01c403b8086043200fc099000900663878f90802f04dc412875e800b005c50f8a81000a02ca00bc005151a1924548867b143e04940038041146a18ec05f8046800b049400c8247000a0a740ab8f470e66023c54881b5143d001600c8247000a2a0447880171e8e016c095804104aa094c1b0860909fd005e00b8a57011e2a4434281250e66202200bc01f0fd20494399808f1522005c50f401f80ee001454083f50032091c478805b0256010426e84fe803300145408789000a2a042f58fa7000a2a0406881050149004e254868502020f541f487f31cd5001608c8007146a27b401d8a95011e2a443418733002603142c0806d14ae287c0688005037629b400e8a790032071447d852d06b2007a002c7190d621d341c690d30fea1f4c049800480db00ec54a80130e321ac43a6838d018a16044f691dd0302068415a8a6d0876435c0dd84328027001c51a8047011e17d439983291522004c06a812b053a022c2fa80131b76216450f80d314ad00ee0468023011e2a4439b872d0d0623ac832887b115a0db403685ed008e1dac7f18fb102ea045c01d406d811e2a443969065115a3e843fc812500da0482047c657008102360038a34811714f469540898496068a011c0070116008c00380570ca20222045c02306e224641bc8022811325941b88023804604bc48880dd139a028c4e0864913a602244cb867b0e5e0234045876e811324444a580dd139a028c4e0864913a619ec04680910116023c4c0838b0fea1f4c411887101120b7c3118666814703744e680a312950376488894b011a022c04789811e6a1fd43fb87d310461eb4100869d1382265c324808913a60404343861e8147022c047839f0f920802011c091011a008c05180dd1342043c4cb81310709043e01180a301ba02340458911027a07743d487ef021d04f6051802301ba268404c88ef027a276c0468091011e050c2b6856b099a16042de85410e361d3c0e691a91cb9050e01180a301ba04c209ec023014603744d0808d01221ddc098c8430ff2043e79a898081bb2a9471f80dd021e02642a988d2821f0244046838510861fe441f883109a63cd446740dd9c7e026446b40a39ea626c2011cf531222008c4ed872d011a022c4a580a30e6a22743b787af0faa20944cb81df01121702051c94b0d0e1a2c4e986491381008e046808b0146008c4c08f350fea1fdc3e988230f5a244434e81df132e04ac43a894b01130f54048808b011e08044e080dd07ea2632011ce3f028604c409e81451c7e1c4c044808d0116023c79a87f50fee1f4c3d682010d3a043c47088d3119618dc0118647029905161b78e3f0116023c4678f350fea1f4c1b682011182193c470413d91fa022c0478f350fea1f4c100813c826323e4046813111b2231449984a5021d04c60a28aa5026204ec2ae88d2828b023404581df0f521fbc79a8e3f0287026446740a3936224f44828aa50a5a050c051808d011601d409d869d1fd21eaa051c8d90145050e128824b134a193c48f40a391b602661b7809906f605bc05180cd0081028e04c8377000e190432c8b1081333d4c0b780410ca2028c1bd816f0262001c60b80410cae309405d86830bba001c0ca8bde80bf02640aa405d80ba013c21c401f8a5a2a94003801f028a1c6c0a1807b00820324063831f06de051c0e6829d23c6299453c8a6d023206ec6f082cd0d9e1a146f4839900bd030e06380c901860c942578e54828b23c44cc8531136501ee366871b078201ec35c83e68287084c2d5807122f6)))) (q (q (ReplayFast.packedGroup 6 0xb467e8ae90246027a006c001003d000e0ad802c80030dc400080790cae009c0038001001a3064383872d182a000c03087990c3643c45b54061800e000403c8027001a000c7d28c1518321cb45f2813f0952220c3b38645219e3042001c007001a009c0008c190e5a01e439280b1010a01c42f882250ab62f9400185b70f9e04cc02e8ec680031944019800715e201c4006811d0e0e1cb403080770e4a37ec09c813b10a6223c2a58001160e17c40c787288003115c07b80a1010e05e400040778ca2001c0198af10d0e192404d4071800e0dc40138abb0066194454c406d8aee00b2032c5f50bb617b40d685fa803302ac317813b0cda0582007c00f005a2b8400c8c5300da33c420d812c801f003c03e806680a310840164019801e019c2f882e4801f001c0368c1700a200b426f8071008e003c629806d19e233b403286db0d2a1dcc141801880e300cc3228b5480db01b466880710be2019a036c071001e1e64036407381c6150413c812b005a055c0dd8e3b07c101c663f8bbd15c202840338c53001e1a7c676899119a201c400b8ca1087604ec08882cd0059003e32b800e80e333b463f873300e201cc21d875d23ae160429681c480e71ccc738882508ca2ef2038cced0e6631fc35987350f5e12a401681bb00e2246c5de407187aa01c40508bbc80e307740ef8211025642d43f1406d95c21a7c650813b18a61ccc1668f2f111200b443887ef02c616ac3da8ceb0c3a01ba00ec01d0059019e058801e80b30bec01840578d1e1a54049402d800e3d4c02b805915a23004194802d19821a0c033806d0e5a2ea41288071197606f47a39019067e001429e812b05b21f8c2218c6e80e301647a98ba900da1cb40338ad10f3231bc80c805d0009019e02c8f53005a33045688c9300ae04ec3418c01065201b40de8f47067e09445d4402d9ea60164328802c80cb1a548f0405d899210dc25081e480b30244328808c80af3d4c02c805d198e015c65f405f87b6161c005405d814a024402ccf5300b2331c7a98c0106da195c5a140598c92023a02ac3010001014e0139134809f014c006804f15d2058402a80ed0bea003462d8cdb00b6331417182cc80ab0034027801e80a7014c04c8a6080a7003471f8cae809f3c4c04c80330aba196408f40418d6e09da01ac09913220012008c0111841003e0198b548013002438c86b107661d32004c00f001a001c04c80350446002403d40358cb20012014c7312201006e1288c52801f3d4c00d865b0186003c4cd83b501e1006e00d82230051006e01a87c505d2006c02040358f22255c0fc8067035d00a63268040801b001c014800d00e612f425983d100ed00a6029800d00e200a438d8035011243fa01ac00d0196164c2864029800e014c2f5800d1f4e014c90380290e3600d403d85eb060208dc4ab825301de0ba42a58d5a806b00a438d84d71e3500a60068053240e00a401a83f506c2016402a850108623a4201ac0530bd6003438d830100520304903807b09c60324063851f006a013c1cc805f00ba145c07782230351017e392854b008100a602985eb0e361c0c19b86510555003638d805300e20034003805f0bd6123c12b82f50a521c0c56080291d15017e04180070e3601942d2805f01b61bd2032c053010619242dd808b07520e9c0298083000e0194079408b8312020e03980530c9201c4029800d0efe3db416189e50e362e44003803301fa02bc04d808b10a61ee2039c65100a5017e3a7849f0e99014e003805f00e2015c04b80530006096413885b10cae1aa4039852d01521c6c04a405380be0024058854b00f61e640418223097a01e418f81b10b6e014c0854097932202c202fc0b10e3602b404b800700ae01c404e85b10e6e01b4398854b1772017c1e64097812e02b632b8078812f001c04e822b0b76150c8858991012d017e054879909ae017c00140a986e2186a04ec64500f1025626b805e81130bd422a40818e9a10541df40718b56350407d871b00e2137c295405b8e36152c90280710b56016c2038fcd06160df432b86c30cd209ba039c73700da1cc41e640618066026408f405f9e3604d404e84fc807700ec4c880948077266401d8129018600ec6578681187a18bc02f87f510e201841d28bf906da195c59d406181d224c4347912f008d017e195818707160e3420386de8077050465986871112220c3f7886d0fa600ec657871b187a18bc1958073007a022465080470c762cea01dc03b000e2fe201dc03b133201ec06380c90d9a32cc0a0836d167619446508251004a0dbc023800523ba1e7c025403b99661a1c61e8113000e00cc04c88ad17f22cec002805f196e00ec0308267192606cc8be405f848e30f434387330e6a1fa40ab812b00ea0cac79787d310e22fe40548caf026e20944cc8271008e0094650825304aa17ac247843b159a1194636805f00f6057c04081a68153266422d803d067608fc65b8047071a0c3438c80a90e99025604c8a648047008c3ac40638fde20ec0dd80630789024e8ef804680fb166414940618e5a106202dc4df081616a4290405199e22b84668812318a500ee65b807500c230f2019c379006600ec789836d06ee001c2ae86410ca619345178a33145a093c3418a2304d636ea01dc36d06ee001c71f8641146e28bc329864d146602d4516403386da) (ReplayFast.packedGroup 6 0xd403580cd10123d1c01d80330276055c128800f0026194402e400b80120094195806b0072032c07780a5004e028400580170062017c007400b80720024052806b004e03bc012832b0e36033415d8033021a002c0038073008a041c09540458e661c442f280f90b0203dc0dd812280171c6c01280cd0fc23d1c3f7835b030e03dc86a400980160024060400b807202d2004c0cd004a01ac399803511121fbc40488311e8e3cbc43888230952011405980d5013200cc00280c3009a005c004807b09120e3406b81b30236480c005404d819a009479788710e3619748b0838d009a03dc3a7400b899e055c8bc800b048e0f5400780590202005a02cc115087e0f6c0b88109001d013600b843f004a0aec066803d01fe199402386ef0d1e1c641a2874a806b00d40038021013e453c0628651001e0944035807501e6013202ac4ab001d00c638d85eb020a0152012c099000a00944c88030804b01f43478039010a033403c835b10b2022402c8e71104a021c0388465087610fc00b8013001e006c01280650ce101f602c80cd011200e41f8808480f3016401c801d010a021c0188043011201c42208099000a01f407e4059807202140448731003a00c425480870e5e005c02c8ed7020a419c00d8d1080b301c408b872f002e002401c808501121cc400e8031095201e40218d091a0a0164002807b086203d407d811a80fb0f541ed807d0aaa02da066c03901d902be39a87e9000e04b202fc251009b0f6c19f90470fce20cc02f40238e621cbc07b8003002d004634388891de6037c419806b0cba00441238251001e0404081805107aa030c057870f0882038c026401190123d1c19f809906520cb419780db0162004406880cd20861fb41ee83d70045038e00181130b0203aa070c0e10115029e01980a6811b1ac4023407f801e0944015406b9bf601ac31e807e80d7038c29f800f008e177403f8039000e135c046872d006601ac02d83290431038e32b807f824218e4090864509ae001c090853f0092003c20780e30f6e01fc1a79027002d038e29f879901da3bfc1ea80e31e41014603b824b00a104b619f803306520142090cdfb0a7a135c09084f88257003c029905500e5048689283d50a7e04ac3cc8007001e011c076812100a6183c42d82511e5e021a090c047001e177407685ff10be1fa402040578716005a01fd1c102420ad402b40139106004c411824708ca1e7401f411f80e204ec03e408d823e0232094c695008d049e23e8092824b133c01d80a88247133c7a490f4823f0db40564083809e01a40414117810e028404440e182760182036c11700da04ac097849301c1045e036812f006603c607880c280db04ac4c4402b80560272017c113060a045c036802f1ce900b60d9802c823b044c08c411b822203dc016c579005904662bd802c822f15f40164113889a00b2088c4df0059017e344805e80d7001c0354021800e0082068c03301a1043e01c811a82171c641f641098c72011a083c63b008d040e12880fd8ca2003a020c041067d02de689802c8103022c058839100f9019e7b181528073194c32b803880830cac19480828073019c38d899b0d4a00e405b84bb1caa0bf4020808080cf005c31e80470bca1c6c01980670146016a07cc74b0e9e1a3c23c40f78b5600b201cc0390c920124019800f0d1218f402385dd0bf6216c7978066803300cc056400180020062079c00123dd003e000800e80b3000402c40578002015a008c0010021006e000801a8077000401d40438002010a01cc0010071033e00080ce81e3000408140058002001205dc0010175008600080208057000401540478002011a026c0010099029e00080a68157000405540ef80023eca076c0010a4903a6000862e81cf000434f40e380020be2070c001053903760008ce881b700044b740d58002244a069c00113590346000837e819b00045f640cb80023232062c00118f1030e0008aa68183000456340bf80022b7205ac00115d502ce0008ab2816300045fc40af80022d32056c00116bd02a60008ba2814b00045e5409f80022ed204ec001179d026e000894c812f000466f409580023032049c00119fd02460008c60811f0004670408d800230a2045c001196d02260008c32810f00045c240858002317a041c00117bd01f60008c3c80f300044c1407780022dca039c001184901c60008ac280cf0004590406180022bba02ec0011659016e0008b0080a3000458b404f80022af2022c0011599009e0008cb2802f00040038c21002e019c62d8bc905c6003c128804515d2009c67e841b003d01160008ae90656009c67e90fb19b61cd444487e9000e0cfc61081610246014200fc07d0059005e000801702c2001c027805a802f1924000800d15d2316c5e4802721f633ec0228c8b0142017466d80170876038c261801e80b700046108329004e33f45e48ce9037a0db47a38b5b067e0944328800e804f000462d800115d21ccc04c8005004e33ec02d8bc919d204dc0da87ad1e8e01ca02dc00102c232bc01a8027000e308404c800519b62ba4674836d059a2d6c02d802c804f0004013804f8c9603b201ac0010069009e013899100cd009e0008c5b004e195c000873317922ba4007804f00c233ec09b81b50f5a3d1c039806680c300041714027800203b200fc00119b6)) (q (ReplayFast.packedGroup 5 0x3ca002c009001a00142f880230e6622743d688890fde20ec006816f000201d406980bf099e3d741a381bb00d200a42b681e905de1dbc24180e4800b0cac01187330e6a1fa419f8001003a0084081809e8003008c39987350fd20cac000800501c202740058018800b0004399802311121fbc42988ad0656003c054800701020cec0028016801f001c001800f00460056027801187220092007c0230e66000c39a87e9110621c4195813b067e001c00780170d2647840178076801f000c39980230066001c09d82cd000216e4008802b004a01da005c103067d000638d80230e6622243f7800b0002160438d87330046000c44487ef1076220c42d81250ad2159c0db843b016600cc061800f071a0e0c3a680fd0d1e02e4255808d002d003e19590d706760ad400b82330d2e015402340018002003c3288733004622243f7871b0e9e0e344ad80cf00d2002a000c733004622243f7871b0e9e0e3486b82b501ae06cc4ad80090002005c8ee811d008e049414c808280031ccc01188890fde1c6c3a7838d01ae06cc86b874b0d1e220c438865d0bbe028c89d800101d202cc21d82cd02310016001808b007e02c2001c033000a195c0014005800619240018039015a1cb4011804901e202ba001c003010a009c05a8005012e1ccc011888910760b2c42988ad0e6a1fe400380730222099c44585810059000e042832b01261c6c05a8005012e009c01180a50006005c15d80150376066c1c5401581ee046c08880f90e9e09b42ed90228007024c07780b5010a001404b8015004e008c1668002800b005404c85f1000900c63f784cf0376018c02b401580460024049872d0e6a1fa40428015001e014c0778156802b008c0048015010a001c03980930e1e1cb439a87f90722470401b8126802b005c011800901261cb439a87f9014a0024049800700e6005404240258e1e0094094847c805f00f405d810700a100963878733111211f43f7868f0d26470400b82b523bd008e011803301da0094346865700b9008e01180e70046003c34580258066195c02d40238c92009405a802701de029406e80850bd60cac01184cf0376018c3d487e1017a077a012c6c9014e1a0c07e4023822200ba009c0230011002e07b800b0235000e07b8002801703643a74009804a1ccc066800900163cbc44488710fde004c00b8031007a0aec023834701ee01ba018c013006a0024012806b019a02a40558099059a001408880f70a96043a009c0250e6600d403580cd001620247a380090e361b3400980a9013602ac04c807b059a055c002800700660324063811101ee091c02d804b0216019a009c0250e66) (q (ReplayFast.packedGroup 2 0x408f8023012206f4003cf47000e0102002c0010ca2006a000c003004600040048005000e002c00a806080170034005832b00461ccc39a87e90002002419f8007000a22240078081005601fc018801e801f002c011873311121fbc0068069003d002e01180010012001c0028003011e004404a400980da) (ReplayFast.packedGroup 1 0x7a9806b000600040434003800600040214003800a002400980010006047c00381b48013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34265 : (runProg 6 (evenMask 217) (s34265,get4 s34265 0) p34265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h64 h94 h96 h100 h107 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34265 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z4763,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1788 u36 36),Z5486,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7091,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨Z184,Z3830,Z184,Z184⟩,⟨Z966,Z4892,Z966,Z966⟩,⟨(R u7 Z1990 7),Z5742,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),Z7474,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4093 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5071 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6007,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z556 28),(R Z4415 u93 93),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1459,(R (R Z5230 u86 86) u93 93),Z1459,Z1459⟩,⟨Z2401,Z6900,Z2401,Z2401⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z794 96),(R Z4783 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5504,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2645 116),Z7173,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨Z999,(R Z4914 u78 78),Z999,Z999⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨Z2850,Z7556,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z427 65),Z4168,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1226 96),(R Z5113 u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2236 107),Z6725,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u121 Z3059 121)⟩,⟨⟨Z583,Z4643,Z583,Z583⟩,⟨(R u96 Z1584 96),(R Z5274 u86 86),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u107 Z2433 107),Z6928,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z4820 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5560 u93 93),Z1894,Z1894⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7278,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3979,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,(R (R Z4972 u78 78) u93 93),Z1047,Z1047⟩,⟨Z2071,Z5826,Z2071,Z2071⟩,⟨Z2873,Z7654,Z2873,Z2873⟩⟩,⟨⟨Z481,(R Z4232 u86 86),Z481,Z481⟩,⟨Z1341,Z5166,Z1341,Z1341⟩,⟨(R u107 Z2272 107),Z6773,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z620,Z4687,Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z5304 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z7003,Z2472,Z2472⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨(R (R Z916 u86 86) u90 90),Z4864,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1937,(R Z5586 u93 93),Z1937,Z1937⟩,⟨Z2740,Z7364,Z2740,Z2740⟩⟩,⟨⟨Z334,Z4027,Z334,Z334⟩,⟨(R Z1102 u30 30),(R Z5045 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5852,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7783,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z525,Z4344,Z525,Z525⟩,⟨Z1387,(R (R Z5208 u86 86) u93 93),Z1387,Z1387⟩,⟨Z2308,Z6871,Z2308,Z2308⟩,Z3326⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4734 u78 78) u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1734 u36 36),(R Z5430 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2515 57),Z7057,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3627,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z749 71),Z4767,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5490,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R u116 Z2602 116),Z7112,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z194,Z3839,Z194,Z194⟩,⟨Z970,Z4896,Z970,Z970⟩,⟨(R u7 Z1996 7),Z5747,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),Z7490,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4099 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5092,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2220 107),Z6083,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u57 Z3020 57)⟩,⟨⟨Z561,Z4540,Z561,Z561⟩,⟨(R Z1470 u30 30),(R Z5258 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2409,Z6906,Z2409,Z2409⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z806 u78 78),Z4805,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1857 100),Z5508,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2652,Z7204,Z2652,Z2652⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3880,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u116 Z1006 116),(R Z4920 u78 78),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2044,Z5781,Z2044,Z2044⟩,⟨Z2855,Z7587,Z2855,Z2855⟩⟩,⟨⟨Z436,Z4182,Z436,Z436⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5142,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2240 107),Z6734,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z594,Z4654,Z594,Z594⟩,⟨(R u96 Z1589 96),(R Z5290 u86 86),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u107 Z2438 107),Z6939,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z873 26),(R Z4824 u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1902,(R Z5565 u93 93),Z1902,Z1902⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7295,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3990,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5014 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u100 Z2075 100),Z5836,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2878,Z7674,Z2878,Z2878⟩⟩,⟨⟨(R Z490 u90 90),(R Z4246 u86 86),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u28 Z1347 28),Z5173,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6795,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3257⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4704,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5308 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7022,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4877,Z935,Z935⟩,⟨(R Z1950 u46 46),Z5713,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2757,Z7383,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),Z4038,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z5052 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2138,Z5857,Z2138,Z2138⟩,⟨(R u57 Z2942 57),Z7834,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4350,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1391 u92 92),(R Z5215 u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2318 u46 46),Z6886,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3337⟩,⟨⟨(R u7 Z713 7),(R Z4745 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1749 100),Z5460,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2522 57),Z7063,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,(R Z4774 u86 86),Z771,Z771⟩,⟨(R u107 Z1805 107),Z5494,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2634 u52 52),Z7122,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z975 28),Z4901,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2012 71),Z5752,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2826,Z7508,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),(R Z4115 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,Z5097,Z1195,Z1195⟩,⟨(R u107 Z2225 107),Z6383,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z565 28),Z4552,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1566,(R Z5264 u86 86),Z1566,Z1566⟩,⟨(R Z2422 u43 43),Z6918,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4809,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5539 u93 93),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2659,Z7227,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z302 7),Z3884,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u116 Z1015 116),(R (R Z4934 u78 78) u86 86),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R Z2055 u36 36),Z5785,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2862,Z7618,Z2862,Z2862⟩⟩,⟨⟨(R u26 Z452 26),(R Z4196 u86 86),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u57 Z1248 57),Z5150,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,Z6749,Z2255,Z2255⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z598 u92 92),Z4667,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5294 u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2443,Z6965,Z2443,Z2443⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z882 26),Z4854,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1919,(R Z5574 u93 93),Z1919,Z1919⟩,⟨(R u116 (R u100 Z2708 100) 116),Z7307,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4010,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1080,(R Z5034 u78 78),Z1080,Z1080⟩,⟨(R u57 Z2091 57),Z5841,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7706,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z499,(R Z4251 u86 86),Z499,Z499⟩,⟨Z1359,Z5179,Z1359,Z1359⟩,⟨Z2281,Z6813,Z2281,Z2281⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z651 u93 93),Z4722,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5420 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7038,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z4883,Z943,Z943⟩,⟨(R (R Z1974 u110 110) u118 118),Z5732,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7405,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4044,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5058 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5862,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z2946 57)⟩,⟨⟨Z547,Z4362,Z547,Z547⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5219 u86 86),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2332,Z6890,Z2332,Z2332⟩,Z3355⟩,⟨⟨(R u7 Z720 7),(R Z4751 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1753 100),Z5467,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2551 121),Z7073,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z782 u32 32),(R Z4779 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1848 100),Z5498,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2640 116),Z7146,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R Z4906 u78 78),Z982,Z982⟩,⟨(R u71 Z2019 71),Z5771,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2834,Z7540,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z418 65),Z4131,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),Z5101,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2232 107),Z6716,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u121 Z3055 121)⟩,⟨⟨Z576,Z4584,Z576,Z576⟩,⟨(R Z1574 u32 32),(R Z5270 u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2428 107),Z6923,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4815 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1866 100),(R Z5545 u93 93),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7259,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3966,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1028,(R Z4959 u78 78),Z1028,Z1028⟩,⟨(R u100 Z2067 100),Z5818,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2866,Z7624,Z2866,Z2866⟩⟩,⟨⟨Z458,(R Z4214 u86 86),Z458,Z458⟩,⟨(R u28 (R u26 Z1290 26) 28),Z5154,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6764,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3228⟩,⟨⟨Z605,Z4680,Z605,Z605⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5299 u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2454,Z6986,Z2454,Z2454⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4858,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1925,(R Z5579 u93 93),Z1925,Z1925⟩,⟨(R u116 (R u100 Z2712 100) 116),Z7334,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4022,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1092,(R Z5038 u78 78),Z1092,Z1092⟩,⟨(R u121 Z2115 121),Z5846,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z2910 116),Z7720,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z518 u43 43),Z4328,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1381,Z5185,Z1381,Z1381⟩,⟨(R u100 Z2285 100),Z6850,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3319⟩,⟨⟨Z663,Z4730,Z663,Z663⟩,⟨Z1720,(R Z5425 u93 93),Z1720,Z1720⟩,⟨(R (R Z2506 u110 110) u128 128),Z7053,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3546⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3826,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z952,Z4887,Z952,Z952⟩,⟨(R u7 Z1981 7),Z5736,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2771 u125 125),Z7438,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4055 u78 78) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5066 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5868,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z552 28),(R Z4404 u93 93),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R (R Z5225 u86 86) u93 93),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6895,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R u71 Z733 71),Z4758,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,Z5471,Z1763,Z1763⟩,⟨(R (R Z2581 u52 52) u58 58),Z7083,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z4764,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5487,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u116 Z2589 116),Z7101,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u100 Z185 100),Z3833,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z967,Z4893,Z967,Z967⟩,⟨(R u7 Z1992 7),Z5744,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2783 62),Z7475,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4094 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z5072 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2216 107),Z6031,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z557,(R Z4416 u93 93),Z557,Z557⟩,⟨Z1461,(R (R Z5232 u86 86) u93 93),Z1461,Z1461⟩,⟨Z2403,Z6901,Z2403,Z2403⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z801 96),(R Z4799 u93 93),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1853 100),Z5505,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2646 116),Z7182,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z268,Z3877,Z268,Z268⟩,⟨(R u116 Z1000 116),(R Z4915 u78 78),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2032,Z5778,Z2032,Z2032⟩,⟨Z2852,Z7567,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),Z4172,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1227,(R Z5114 u93 93),Z1227,Z1227⟩,⟨(R u107 Z2237 107),Z6731,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z587,Z4644,Z587,Z587⟩,⟨(R u96 Z1585 96),(R Z5275 u86 86),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2434 107),Z6932,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z4821 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R Z5562 u93 93),Z1897,Z1897⟩,⟨(R u116 Z2701 116),Z7280,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3980,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,(R (R Z4977 u78 78) u93 93),Z1049,Z1049⟩,⟨Z2072,Z5830,Z2072,Z2072⟩,⟨Z2874,Z7661,Z2874,Z2874⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4236 u86 86),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 Z1342 28),Z5170,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6787,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z621,Z4688,Z621,Z621⟩,⟨(R u1 Z1675 1),(R Z5305 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7010,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4865,Z917,Z917⟩,⟨(R Z1945 u46 46),Z5710,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2741,Z7366,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z335 7),Z4028,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5046 u78 78),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5854,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2938 57),Z7784,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4346,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1388 u92 92),(R Z5211 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2310,Z6873,Z2310,Z2310⟩,Z3327⟩,⟨⟨Z705,(R Z4736 u78 78),Z705,Z705⟩,⟨(R u100 Z1740 100),Z5457,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2516 57),Z7059,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),(R Z4769 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5491,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7113,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,Z4897,Z971,Z971⟩,⟨(R u7 Z1997 7),Z5748,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),Z7493,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z386,(R Z4100 u78 78),Z386,Z386⟩,⟨(R u71 Z1175 71),Z5094,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2222 107),Z6115,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z562 28),Z4546,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1472 u30 30),(R Z5261 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2411,Z6909,Z2411,Z2411⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z4806,Z811,Z811⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5532 u93 93),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2655,Z7207,Z2655,Z2655⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1008,(R (R Z4922 u78 78) u86 86),Z1008,Z1008⟩,⟨Z2045,Z5782,Z2045,Z2045⟩,⟨Z2856,Z7599,Z2856,Z2856⟩⟩,⟨⟨Z440,Z4183,Z440,Z440⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5145,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2241 107),Z6742,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z595 u92 92),Z4662,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1597,(R Z5291 u86 86),Z1597,Z1597⟩,⟨(R u107 Z2439 107),Z6940,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z875 26),Z4849,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1903,(R Z5567 u93 93),Z1903,Z1903⟩,⟨(R u116 Z2705 116),Z7298,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3991,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5015 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2080,Z5837,Z2080,Z2080⟩,⟨Z2882,Z7675,Z2882,Z2882⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4247 u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 Z1349 28),Z5174,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6800,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z647 u78 78),Z4708,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5310 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z7023,Z2485,Z2485⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,Z4880,Z938,Z938⟩,⟨Z1951,Z5714,Z1951,Z1951⟩,⟨Z2758,Z7384,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),Z4041,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5054 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z5858,Z2145,Z2145⟩,⟨(R u57 Z2943 57),Z7836,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4356,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1392 u92 92),(R Z5216 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2319 u46 46),Z6887,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3351⟩,⟨⟨(R u7 Z714 7),(R Z4746 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1750 100),Z5461,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2538 121),Z7064,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z776,(R Z4776 u86 86),Z776,Z776⟩,⟨(R u100 Z1845 100),Z5495,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2635 u52 52),Z7124,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,Z4902,Z976,Z976⟩,⟨(R u71 Z2013 71),Z5766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2827,Z7516,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z398 1),(R Z4116 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1201,Z5098,Z1201,Z1201⟩,⟨(R u107 Z2226 107),Z6471,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u28 Z566 28),Z4562,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1568,(R Z5265 u86 86),Z1568,Z1568⟩,⟨(R Z2423 u43 43),Z6919,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),Z4810,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1862 100),(R Z5540 u93 93),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2665,Z7232,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),(R (R Z4935 u78 78) u86 86),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u100 Z2057 100),Z5786,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2863,Z7619,Z2863,Z2863⟩⟩,⟨⟨Z453,(R (R Z4199 u86 86) u93 93),Z453,Z453⟩,⟨(R u121 Z1276 121),Z5151,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z6750,Z2258,Z2258⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z599,Z4668,Z599,Z599⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5295 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u107 Z2444 107),Z6973,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z894,Z4855,Z894,Z894⟩,⟨Z1920,(R Z5575 u93 93),Z1920,Z1920⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7309,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R Z5035 u78 78),Z1082,Z1082⟩,⟨(R u57 Z2100 57),Z5842,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7712,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z514,(R Z4252 u86 86),Z514,Z514⟩,⟨Z1367,Z5180,Z1367,Z1367⟩,⟨(R u100 Z2282 100),Z6818,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R Z3263 u125 125)⟩,⟨⟨Z653,Z4723,Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z5421 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7039,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3531⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,⟨Z945,Z4884,Z945,Z945⟩,⟨(R (R Z1975 u110 110) u118 118),Z5733,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7416,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4046,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5059 u86 86) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5864,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z2947 57)⟩,⟨⟨Z548,Z4364,Z548,Z548⟩,⟨(R u28 Z1402 28),(R Z5220 u86 86),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2334,Z6892,Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u7 Z722 7),Z4753,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1754 100),Z5468,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2556,Z7075,Z2556,Z2556⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z783 u32 32),(R Z4780 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1849 100),Z5501,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2642 116),Z7147,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u28 Z984 28),(R (R Z4907 u78 78) u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2021 71),Z5772,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2836,Z7552,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),(R Z4136 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1213 96),(R Z5108 u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 Z2233 107),Z6717,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z577,Z4588,Z577,Z577⟩,⟨(R Z1577 u32 32),(R Z5271 u86 86),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2430,Z6925,Z2430,Z2430⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z4816 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5548 u93 93),Z1871,Z1871⟩,⟨(R u116 Z2696 116),Z7266,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3967,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1032,(R Z4960 u78 78),Z1032,Z1032⟩,⟨(R u100 Z2068 100),Z5821,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2868,Z7626,Z2868,Z2868⟩⟩,⟨⟨(R u26 Z459 26),(R Z4216 u86 86),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5155,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u107 Z2269 107),Z6765,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3231⟩,⟨⟨Z609,Z4684,Z609,Z609⟩,⟨Z1659,(R Z5300 u86 86),Z1659,Z1659⟩,⟨Z2459,Z6987,Z2459,Z2459⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z913 u86 86),Z4861,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1928,(R Z5582 u93 93),Z1928,Z1928⟩,⟨(R u116 Z2714 116),Z7337,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4023,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1095,(R Z5039 u78 78),Z1095,Z1095⟩,⟨(R u121 Z2117 121),Z5848,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2911 116),Z7722,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z519 u43 43),Z4332,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1384,Z5188,Z1384,Z1384⟩,⟨(R u100 Z2286 100),Z6863,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3322⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4731,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,(R Z5426 u93 93),Z1729,Z1729⟩,⟨Z2507,Z7054,Z2507,Z2507⟩,Z3547⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3827,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z958,Z4888,Z958,Z958⟩,⟨(R u7 Z1984 7),Z5738,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2774 62),Z7455,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4064 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5067 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5869,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z2957 121)⟩,⟨⟨Z553,(R Z4408 u93 93),Z553,Z553⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R Z5227 u86 86) u93 93),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6896,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3375⟩,⟨⟨(R u71 Z736 71),Z4760,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R (R Z2582 u52 52) u58 58),Z7084,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),Z4765,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5488,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u116 Z2590 116),Z7103,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u100 Z187 100),Z3835,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z968,Z4894,Z968,Z968⟩,⟨(R u7 Z1993 7),Z5745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2786 62),Z7476,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4095 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5088 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2217 107),Z6043,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3018⟩,⟨⟨(R u28 Z558 28),Z4528,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1464,(R (R Z5233 u86 86) u93 93),Z1464,Z1464⟩,⟨Z2404,Z6903,Z2404,Z2404⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z803 96),Z4802,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5506,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2648 116),Z7196,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z269,Z3878,Z269,Z269⟩,⟨Z1002,(R Z4917 u78 78),Z1002,Z1002⟩,⟨Z2033,Z5779,Z2033,Z2033⟩,⟨Z2853,Z7572,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z430 65),Z4176,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1228 96),Z5138,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2238 107),Z6732,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3071⟩,⟨⟨Z590,Z4651,Z590,Z590⟩,⟨(R u96 Z1586 96),(R Z5276 u86 86),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2435,Z6933,Z2435,Z2435⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z4822 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5563 u93 93),Z1899,Z1899⟩,⟨(R u116 (R u100 Z2702 100) 116),Z7293,(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3983 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4978 u78 78) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u100 Z2073 100),Z5833,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2876,Z7667,Z2876,Z2876⟩⟩,⟨⟨(R Z488 u78 78),(R Z4240 u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1343 28),Z5171,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u107 Z2274 107),Z6793,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3254⟩,⟨⟨Z623,Z4692,Z623,Z623⟩,⟨Z1680,(R Z5306 u86 86),Z1680,Z1680⟩,⟨(R (R Z2477 u46 46) u64 64),Z7016,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z4866,Z924,Z924⟩,⟨(R Z1948 u46 46),Z5711,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2743,Z7371,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z336 7),Z4030,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5049 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),Z7786,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4347,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1389 u92 92),(R Z5212 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2313,Z6884,Z2313,Z2313⟩,Z3328⟩,⟨⟨(R u7 Z707 7),(R Z4741 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1741 100),Z5458,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2518 57),Z7061,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,(R (R Z4770 u86 86) u93 93),Z758,Z758⟩,⟨(R u100 Z1797 100),Z5492,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2613,Z7114,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),Z4899,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2007 71),Z5750,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2792 62),Z7495,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z387,(R Z4105 u78 78),Z387,Z387⟩,⟨Z1182,Z5095,Z1182,Z1182⟩,⟨(R u107 Z2223 107),Z6271,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u28 Z563 28),Z4547,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1553,(R Z5262 u86 86),Z1553,Z1553⟩,⟨Z2415,Z6911,Z2415,Z2415⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4807,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1859 100),(R Z5534 u93 93),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2657,Z7209,Z2657,Z2657⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3882,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u116 Z1009 116),(R (R Z4927 u78 78) u86 86),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z2052 u36 36),Z5783,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2859,Z7607,Z2859,Z2859⟩⟩,⟨⟨(R u26 Z446 26),Z4184,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5146,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2242,Z6744,Z2242,Z2242⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z596 u92 92),Z4665,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1598,(R Z5292 u86 86),Z1598,Z1598⟩,⟨(R u107 Z2440 107),Z6953,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z877,Z4852,Z877,Z877⟩,⟨Z1905,(R Z5569 u93 93),Z1905,Z1905⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7300,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3992,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,(R Z5019 u78 78),Z1077,Z1077⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨Z2888,Z7677,Z2888,Z2888⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4248 u86 86),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1352,Z5176,Z1352,Z1352⟩,⟨(R u107 Z2278 107),Z6807,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4715,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5311 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z7024,Z2487,Z2487⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,Z4881,Z940,Z940⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨Z2761,Z7385,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),Z4042,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5055 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z5860,Z2151,Z2151⟩,(R u57 Z2944 57)⟩,⟨⟨Z540,Z4360,Z540,Z540⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5217 u86 86),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R Z2320 u46 46),Z6888,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3352⟩,⟨⟨(R u7 Z716 7),(R Z4749 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1751 100),Z5462,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2544 121),Z7068,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u32 32),(R Z4777 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1846 100),Z5496,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2637 u52 52),Z7139,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z978 28),Z4903,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2016 71),Z5768,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2830,Z7518,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z405 1),(R Z4124 u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1203 u32 32),Z5099,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2228 107),Z6713,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z573,Z4568,Z573,Z573⟩,⟨Z1571,(R Z5266 u86 86),Z1571,Z1571⟩,⟨(R Z2426 u43 43),Z6920,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4811,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5541 u93 93),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2693 116),Z7233,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3903,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,(R (R Z4936 u78 78) u86 86),Z1023,Z1023⟩,⟨(R u100 Z2061 100),Z5787,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2864,Z7620,Z2864,Z2864⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4200 u86 86) u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u121 Z1277 121),Z5152,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z6758,Z2261,Z2261⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z600,Z4670,Z600,Z600⟩,⟨(R u96 Z1640 96),(R Z5296 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u107 Z2446 107),Z6976,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,Z4856,Z906,Z906⟩,⟨Z1923,(R Z5576 u93 93),Z1923,Z1923⟩,⟨(R u116 Z2710 116),Z7314,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1086,(R Z5036 u78 78),Z1086,Z1086⟩,⟨(R u57 Z2102 57),Z5843,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2902 u64 64),Z7718,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4316 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1378,Z5181,Z1378,Z1378⟩,⟨(R u100 Z2283 100),Z6823,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3317⟩,⟨⟨Z654,Z4724,Z654,Z654⟩,⟨Z1712,(R Z5423 u93 93),Z1712,Z1712⟩,⟨(R (R Z2504 u110 110) u128 128),Z7047,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3534⟩⟩,⟨⟨⟨Z162,Z3824,Z162,Z162⟩,⟨Z947,Z4885,Z947,Z947⟩,⟨(R (R Z1976 u110 110) u118 118),Z5734,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7417,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4049 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5062 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5866,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u28 Z549 28),Z4366,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1403 28),(R Z5221 u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2336,Z6893,Z2336,Z2336⟩,Z3359⟩,⟨⟨(R u7 Z723 7),(R Z4754 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5469,Z1755,Z1755⟩,⟨Z2560,Z7076,Z2560,Z2560⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z784 u32 32),(R Z4781 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5502,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2643 116),Z7158,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R u28 Z987 28),(R Z4910 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2022 71),Z5774,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2842,Z7553,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z422 65),Z4162,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1217 96),(R Z5109 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2234 107),Z6719,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u121 Z3057 121)⟩,⟨⟨Z579,Z4622,Z579,Z579⟩,⟨(R Z1578 u32 32),(R Z5272 u86 86),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2431,Z6926,Z2431,Z2431⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z4818 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R Z5549 u93 93),Z1876,Z1876⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7267,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3974 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R Z4964 u78 78),Z1044,Z1044⟩,⟨(R u100 Z2069 100),Z5822,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2869,Z7637,Z2869,Z2869⟩⟩,⟨⟨Z462,(R Z4227 u86 86),Z462,Z462⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5156,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6767,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z611,Z4685,Z611,Z611⟩,⟨(R u1 Z1663 1),(R Z5301 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6988,Z2461,Z2461⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z914 u90 90),Z4862,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1931,(R Z5583 u93 93),Z1931,Z1931⟩,⟨Z2719,Z7339,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),Z4024,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1098 u30 30),(R Z5040 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),Z5849,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2914,Z7770,Z2914,Z2914⟩⟩,⟨⟨Z522,Z4340,Z522,Z522⟩,⟨Z1385,Z5190,Z1385,Z1385⟩,⟨(R u100 Z2288 100),Z6869,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3323⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4732,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1730,(R Z5427 u93 93),Z1730,Z1730⟩,⟨(R u57 Z2509 57),Z7055,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3548⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3828,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z961,Z4889,Z961,Z961⟩,⟨(R u7 Z1986 7),Z5740,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2777 62),Z7462,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4067 u78 78) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R Z5069 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),Z5871,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z554 28),(R Z4412 u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1414 28),(R (R Z5228 u86 86) u93 93),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6897,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3376⟩,⟨⟨(R u71 Z739 71),Z4761,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1777,Z5482,Z1777,Z1777⟩,⟨(R (R Z2584 u52 52) u58 58),Z7086,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z4766,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),Z5489,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2596,Z7107,Z2596,Z2596⟩⟩,⟨⟨Z188,Z3837,Z188,Z188⟩,⟨Z969,Z4895,Z969,Z969⟩,⟨(R u7 Z1995 7),Z5746,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2787 62),Z7478,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4096 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z5091,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2219 107),Z6047,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u28 Z560 28),Z4532,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1469 u30 30),(R (R Z5234 u86 86) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2405,Z6905,Z2405,Z2405⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z804 96),Z4803,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5507,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2649 116),Z7203,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨(R u116 Z1003 116),(R Z4919 u78 78),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2038,Z5780,Z2038,Z2038⟩,⟨Z2854,Z7582,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z431 65),Z4181,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1231 u86 86),Z5141,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 Z2239 107),Z6733,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u28 Z3081 28)⟩,⟨⟨(R Z593 u92 92),Z4652,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 Z1588 96),(R Z5289 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2437,Z6937,Z2437,Z2437⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R Z4823 u93 93),Z864,Z864⟩,⟨Z1900,(R Z5564 u93 93),Z1900,Z1900⟩,⟨(R u116 Z2703 116),Z7294,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3984 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1072 u86 86),(R Z5010 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u100 Z2074 100),Z5835,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2877,Z7673,Z2877,Z2877⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4245 u86 86),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 Z1346 28),Z5172,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u107 Z2275 107),Z6794,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3255⟩,⟨⟨Z625,Z4702,Z625,Z625⟩,⟨(R u65 Z1689 65),(R Z5307 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7017,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4867,Z926,Z926⟩,⟨(R Z1949 u46 46),Z5712,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2744,Z7377,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z337 7),Z4036,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5050 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5856,Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z7833,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z531,Z4348,Z531,Z531⟩,⟨(R Z1390 u92 92),(R Z5214 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2316 u46 46),Z6885,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3335⟩,⟨⟨(R u7 Z710 7),(R Z4744 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z5459,Z1743,Z1743⟩,⟨(R u57 Z2521 57),Z7062,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z762,(R Z4773 u86 86),Z762,Z762⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5493,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2632,Z7117,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,Z4900,Z973,Z973⟩,⟨(R u71 Z2010 71),Z5751,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,Z7506,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R Z4108 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1189,Z5096,Z1189,Z1189⟩,⟨(R u107 Z2224 107),Z6327,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u57 Z3031 57)⟩,⟨⟨Z564,Z4548,Z564,Z564⟩,⟨Z1565,(R Z5263 u86 86),Z1565,Z1565⟩,⟨Z2417,Z6912,Z2417,Z2417⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4808,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5535 u93 93),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2658,Z7221,Z2658,Z2658⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3883,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u116 Z1012 116),(R (R Z4930 u78 78) u86 86),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2053 u36 36),Z5784,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2860,Z7612,Z2860,Z2860⟩⟩,⟨⟨Z447,Z4188,Z447,Z447⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5149,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2254,Z6747,Z2254,Z2254⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z597 u92 92),Z4666,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1605 u93 93),(R Z5293 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2441,Z6955,Z2441,Z2441⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z879 26),Z4853,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1914,(R Z5570 u93 93),Z1914,Z1914⟩,⟨(R u116 Z2707 116),Z7301,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3995 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,(R Z5020 u78 78),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z5840,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2894,Z7699,Z2894,Z2894⟩⟩,⟨⟨Z493,(R Z4249 u86 86),Z493,Z493⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨(R u100 Z2279 100),Z6812,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4716,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1698 65),(R Z5312 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z7026,Z2489,Z2489⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4882,Z942,Z942⟩,⟨(R (R Z1971 u110 110) u118 118),Z5730,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2764,Z7387,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),Z4043,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5056 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5861,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z2945 57)⟩,⟨⟨Z546,Z4361,Z546,Z546⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z5218 u86 86),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2321,Z6889,Z2321,Z2321⟩,Z3353⟩,⟨⟨(R u7 Z719 7),(R Z4750 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1752 100),Z5466,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2550 121),Z7069,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R Z4778 u86 86),Z780,Z780⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5497,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2638 u52 52),Z7141,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z981 28),(R (R Z4904 u78 78) u86 86),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2018 71),Z5769,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2831,Z7533,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z415 65),Z4130,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,Z5100,Z1205,Z1205⟩,⟨(R u107 Z2230 107),Z6715,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u121 Z3048 121)⟩,⟨⟨Z574,Z4583,Z574,Z574⟩,⟨Z1572,(R Z5267 u86 86),Z1572,Z1572⟩,⟨(R Z2427 u43 43),Z6921,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3425⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨(R u65 Z843 65),Z4812,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5544 u93 93),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2694 116),Z7242,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3914,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1025,(R (R Z4952 u78 78) u93 93),Z1025,Z1025⟩,⟨(R u100 Z2062 100),Z5788,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2865,Z7622,Z2865,Z2865⟩⟩,⟨⟨(R u26 Z457 26),(R Z4212 u86 86),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5153,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6760,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3211⟩,⟨⟨Z602,Z4676,Z602,Z602⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5297 u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2451,Z6978,Z2451,Z2451⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4857,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1924,(R Z5578 u93 93),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2711 100) 116),Z7326,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4019,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R Z5037 u78 78),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5845,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7719,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4326,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1379,Z5182,Z1379,Z1379⟩,⟨Z2284,Z6833,Z2284,Z2284⟩,Z3318⟩,⟨⟨Z657,Z4728,Z657,Z657⟩,⟨Z1717,(R Z5424 u93 93),Z1717,Z1717⟩,⟨(R Z2505 u128 128),Z7049,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3545⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3825,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z948,Z4886,Z948,Z948⟩,⟨Z1977,Z5735,Z1977,Z1977⟩,⟨(R (R Z2770 u118 118) u125 125),Z7428,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4052 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5063 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z5867,Z2171,Z2171⟩,(R u121 Z2955 121)⟩,⟨⟨Z551,(R Z4400 u93 93),Z551,Z551⟩,⟨(R u28 (R u26 Z1408 26) 28),(R (R Z5224 u86 86) u93 93),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6894,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R u7 Z725 7),Z4757,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z5470,Z1758,Z1758⟩,⟨Z2570,Z7082,Z2570,Z2570⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z790 96),(R Z4782 u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1851 100),Z5503,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2644 116),Z7169,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z264,Z3875,Z264,Z264⟩,⟨Z997,(R Z4911 u78 78),Z997,Z997⟩,⟨(R u71 Z2023 71),Z5776,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2848,Z7554,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),Z4163,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1225 96),(R Z5111 u93 93),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2235 107),Z6720,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z581,Z4628,Z581,Z581⟩,⟨Z1579,(R Z5273 u86 86),Z1579,Z1579⟩,⟨(R u107 Z2432 107),Z6927,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z4819 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R Z5550 u93 93),Z1879,Z1879⟩,⟨(R u116 Z2699 116),Z7272,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3978,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R Z4965 u78 78),Z1046,Z1046⟩,⟨Z2070,Z5825,Z2070,Z2070⟩,⟨Z2872,Z7639,Z2872,Z2872⟩⟩,⟨⟨Z470,(R Z4230 u86 86),Z470,Z470⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z5165,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u107 Z2271 107),Z6770,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3233 u64 64)⟩,⟨⟨Z615,Z4686,Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5302 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z7001,Z2463,Z2463⟩,Z3501⟩⟩,⟨⟨⟨Z87,Z3783,Z87,Z87⟩,⟨(R (R Z915 u86 86) u90 90),Z4863,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1936,(R Z5584 u93 93),Z1936,Z1936⟩,⟨Z2735,Z7347,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),Z4025,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1101 u30 30),(R Z5041 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5850,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 Z2923 116),Z7782,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u107 Z523 107),Z4342,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1386,Z5192,Z1386,Z1386⟩,⟨Z2295,Z6870,Z2295,Z2295⟩,Z3325⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4733 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1732,(R Z5429 u93 93),Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z7056,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3829,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z964,Z4891,Z964,Z964⟩,⟨(R u7 Z1987 7),Z5741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2780 62),Z7468,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4082 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5070 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5872,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z2962 121)⟩,⟨⟨Z555,(R Z4414 u93 93),Z555,Z555⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5229 u86 86) u93 93),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R Z2347 u125 125),Z6898,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3378⟩,⟨⟨(R u71 Z740 71),Z4762,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5485,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2585 u58 58),Z7089,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34265 ok34265)
